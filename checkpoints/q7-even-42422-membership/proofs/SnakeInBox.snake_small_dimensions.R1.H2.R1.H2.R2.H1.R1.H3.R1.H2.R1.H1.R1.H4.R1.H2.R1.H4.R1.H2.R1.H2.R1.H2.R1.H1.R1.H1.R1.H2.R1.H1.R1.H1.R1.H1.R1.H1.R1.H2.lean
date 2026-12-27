import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727060930661) (lf 57349) (lf 57349)) (node (lf 963870386017198214) (lf 3473693) (lf 963870386017198214) (lf 963870386017198214)) (lf 7852204085) (lf 59928551661581)) (node (node (lf 22541666164741) (lf 8389566565) (lf 22541666164741) (lf 22541666164741)) (node (lf 86322065875085) (lf 3375425) (lf 86322065875085) (lf 86322065875085)) (lf 864792845361676440) (lf 14564368533)) (node (node (lf 1946296333) (lf 68727732019293) (lf 1946296333) (lf 1946296333)) (node (lf 56628540203047) (lf 3318163) (lf 56628540203047) (lf 56628540203047)) (lf 105015911243935) (lf 68725718491165)) (node (node (lf 1224988445433233416) (lf 3227907) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7315365901) (lf 3195259) (lf 7315365901) (lf 7315365901)) (lf 12027736550504854519879) (lf 1153045214564942040))) (node (node (node (lf 2483200005) (lf 62129856897103) (lf 2483200005) (lf 2483200005)) (node (lf 119307280507017) (lf 3260711) (lf 119307280507017) (lf 119307280507017)) (lf 4228325431) (lf 1695823)) (node (node (lf 110512261111943) (lf 8523800663) (lf 110512261111943) (lf 110512261111943)) (node (lf 52228882882575) (lf 3342663) (lf 52228882882575) (lf 52228882882575)) (lf 16845856939) (lf 14967054551)) (node (node (lf 918813498284261508) (lf 140754468896988) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1035927981531652230) (lf 3424613) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 175926223028280) (lf 1135030266232471708)) (node (node (lf 15944596496389) (lf 3358983) (lf 15944596496389) (lf 15944596496389)) (node (lf 61027123585039) (lf 3441023) (lf 61027123585039) (lf 61027123585039)) (lf 1646665) (lf 7315693605))) (node (node (node (lf 1006706695) (lf 132507192090831) (lf 1006706695) (lf 1006706695)) (node (lf 50031738724379) (lf 3457325) (lf 50031738724379) (lf 50031738724379)) (lf 12819292311) (lf 122609439695047)) (node (node (lf 1006739467) (lf 135805122822326) (lf 1006739467) (lf 1006739467)) (node (lf 122608365592727) (lf 3457357) (lf 122608365592727) (lf 122608365592727)) (lf 8389107765) (lf 119311307448473)) (node (node (lf 43433863536651) (lf 14093884494345342271550) (lf 43433863536651) (lf 43433863536651)) (node (lf 97318121808009) (lf 3211631) (lf 97318121808009) (lf 97318121808009)) (lf 46734143692805) (lf 69825364418639)) (node (node (lf 117108525703317) (lf 3375377) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 2064508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118760746303624) (lf 13208400242012120989734))) (node (node (node (lf 11208351879) (lf 9372026984762366017710) (lf 11208351879) (lf 11208351879)) (node (lf 1286173) (lf 3424565) (lf 1286173) (lf 1286173)) (lf 3825639465) (lf 745557)) (node (node (lf 11476787339) (lf 69827243499579) (lf 11476787339) (lf 11476787339)) (node (lf 10773348927599102173188) (lf 3490133) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 69823216705567) (lf 1810525)) (node (node (lf 113811198713999) (lf 141304359002305) (lf 113811198713999) (lf 113811198713999)) (node (lf 58827831894059) (lf 3342709) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289221) (lf 140202699579551)) (node (node (lf 30238247673863) (lf 3326231) (lf 30238247673863) (lf 30238247673863)) (lf 1080969475564880040) (lf 129206509478091) (lf 8255266859)))) (node (node (node (node (lf 1106053) (lf 8389533805) (lf 1106053) (lf 1106053)) (node (lf 31337759301653) (lf 3440927) (lf 31337759301653) (lf 31337759301653)) (lf 3557072917) (lf 12249124504285601153036)) (node (node (lf 40133852274697) (lf 7852564533) (lf 40133852274697) (lf 40133852274697)) (node (lf 86321998758028) (lf 3506497) (lf 86321998758028) (lf 86321998758028)) (lf 8254890043) (lf 16443416773)) (node (node (lf 42333143932933) (lf 68727329235005) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144912193109417990) (lf 3440993) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 140200551833775) (lf 123709890928845)) (node (node (lf 149534722342920) (lf 3293443) (lf 149534722342920) (lf 149534722342920)) (node (lf 1351139265865924620) (lf 3309947) (lf 1351139265865924620) (lf 1351139265865924620)) (lf 12027736550504854511622) (lf 140752589652184))) (node (node (node (lf 9463472261) (lf 62129856700463) (lf 9463472261) (lf 9463472261)) (node (lf 119309428007061) (lf 3408169) (lf 119309428007061) (lf 119309428007061)) (lf 4228309031) (lf 52232104534031)) (node (node (lf 92919001325701) (lf 7986667575) (lf 92919001325701) (lf 92919001325701)) (node (lf 10551960965571011592206) (lf 3457353) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 35738222026781) (lf 14967038151)) (node (node (lf 1171471) (lf 69827243728959) (lf 1171471) (lf 1171471)) (node (lf 31338833174537) (lf 3359079) (lf 31338833174537) (lf 31338833174537)) (lf 141300197744817) (lf 53332690034767)) (node (node (lf 46730922074117) (lf 3490055) (lf 46730922074117) (lf 46730922074117)) (node (lf 11142328850567594852366) (lf 1179664) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1477220814650114056) (lf 13134604257418382180388))) (node (node (node (lf 1543626759) (lf 132507192058031) (lf 1543626759) (lf 1543626759)) (node (lf 50031738707979) (lf 3408175) (lf 50031738707979) (lf 50031738707979)) (lf 9076653869361651826838) (lf 122609439694991)) (node (node (lf 1812062219) (lf 206716105818168) (lf 1812062219) (lf 1812062219)) (node (lf 999903581552459918) (lf 3408207) (lf 999903581552459918) (lf 999903581552459918)) (lf 1564735) (lf 977398781112287384)) (node (node (lf 43433863667727) (lf 141304358887615) (lf 43433863667727) (lf 43433863667727)) (node (lf 792726454291169416) (lf 3309935) (lf 792726454291169416) (lf 792726454291169416)) (lf 55530505150469) (lf 105785658228184424664186958)) (node (node (lf 99516339626117) (lf 3490065) (lf 99516339626117) (lf 99516339626117)) (lf 8781505959233624260750) (lf 58829174317131) (lf 16577781959))) (node (node (node (lf 13356032135) (lf 202317723713644) (lf 13356032135) (lf 13356032135)) (node (lf 51129237069837) (lf 3506487) (lf 51129237069837) (lf 51129237069837)) (lf 4362543129) (lf 1753300)) (node (node (lf 13624500363) (lf 13946306040904549089338) (lf 13624500363) (lf 13624500363)) (node (lf 98967322140804) (lf 3539287) (lf 98967322140804) (lf 98967322140804)) (lf 69823216607263) (lf 68725718605901)) (node (node (lf 96217938911367) (lf 141304224686305) (lf 96217938911367) (lf 96217938911367)) (node (lf 129204361715851) (lf 3277175) (lf 129204361715851) (lf 129204361715851)) (lf 1026937276696404100) (lf 1144037465621446814)) (node (node (lf 47832447049751) (lf 3473689) (lf 47832447049751) (lf 47832447049751)) (lf 450613) (lf 128656686547147) (lf 16040943819)))) (node (node (node (node (lf 1089541) (lf 7315693645) (lf 1089541) (lf 1089541)) (node (lf 1261038683667218452) (lf 3178789) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 12416622757) (lf 112713566560397)) (node (node (lf 79791760533807327459983364) (lf 139104664461525) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 120956816359564) (lf 3227973) (lf 120956816359564) (lf 120956816359564)) (lf 3959775259) (lf 1761367)) (node (node (lf 86321394720907) (lf 14020088513050675216444) (lf 86321394720907) (lf 86321394720907)) (node (lf 100616656707719) (lf 3539297) (lf 100616656707719) (lf 100616656707719)) (lf 9371810785588483047582) (lf 123709890863261)) (node (node (lf 97316510998665) (lf 3391749) (lf 97316510998665) (lf 97316510998665)) (node (lf 34637770743847) (lf 3416479) (lf 34637770743847) (lf 34637770743847)) (lf 127008023060679) (lf 194620672491620))) (node (node (node (lf 10000375941) (lf 69826438291535) (lf 10000375941) (lf 10000375941)) (node (lf 972878684850667656) (lf 3522857) (lf 972878684850667656) (lf 972878684850667656)) (lf 7986405415) (lf 61028197523471)) (node (node (lf 110511187435657) (lf 13798732086115580952630) (lf 110511187435657) (lf 110511187435657)) (node (lf 87421577519247) (lf 3195211) (lf 87421577519247) (lf 87421577519247)) (lf 68723570860061) (lf 14430036119)) (node (node (lf 17043571204103) (lf 69826975227999) (lf 17043571204103) (lf 17043571204103)) (node (lf 1333088032240467976) (lf 3539303) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 140750441922744) (lf 69825498701911)) (node (node (lf 46732801187861) (lf 3293449) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524477583) (lf 1376296) (lf 97318524477583) (lf 97318524477583)) (lf 119310502125765) (lf 134155788124324))) (node (node (node (lf 4764917767) (lf 140203773485263) (lf 4764917767) (lf 4764917767)) (node (lf 10404369013426501148682) (lf 3522863) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 4362543159) (lf 131405532684431)) (node (node (lf 5033385995) (lf 2056315) (lf 5033385995) (lf 5033385995)) (node (lf 3557105701) (lf 3539279) (lf 3557105701) (lf 3557105701)) (lf 35738356211759) (lf 6241869851)) (node (node (lf 87420906365067) (lf 9445881521099734106334) (lf 87420906365067) (lf 87420906365067)) (node (lf 1400875) (lf 3457393) (lf 1400875) (lf 1400875)) (lf 11953940565911115702276) (lf 123710025162959)) (node (node (lf 954848893111279748) (lf 3277077) (lf 954848893111279748) (lf 954848893111279748)) (lf 106114751783057) (lf 58829040082955) (lf 1925227))) (node (node (node (lf 22541129293831) (lf 24696987758) (lf 22541129293831) (lf 22541129293831)) (node (lf 51131384569877) (lf 3473723) (lf 51131384569877) (lf 51131384569877)) (lf 101717107875993) (lf 6241820693)) (node (node (lf 1140957195) (lf 140204578791611) (lf 1140957195) (lf 1140957195)) (node (lf 1368103) (lf 3178845) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 68725987057749)) (node (node (lf 6420178585566483398790) (lf 1157564759124345056) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2885984269) (lf 3408249) (lf 2885984269) (lf 2885984269)) (lf 56630151028807) (lf 193520556818524)) (node (node (lf 87421443301511) (lf 3195163) (lf 87421443301511) (lf 87421443301511)) (lf 1499317) (lf 51132458688581) (lf 15772246187)))) (node (node (node (node (lf 4630585349) (lf 69826572574827) (lf 4630585349) (lf 4630585349)) (node (lf 84122774184073) (lf 3326245) (lf 84122774184073) (lf 84122774184073)) (lf 16443154597) (lf 990904631520952460)) (node (node (lf 92918464454791) (lf 138554908639444) (lf 92918464454791) (lf 92918464454791)) (node (lf 34636696870927) (lf 3162439) (lf 34636696870927) (lf 34636696870927)) (lf 12819325099) (lf 7986667591)) (node (node (lf 112709673787525) (lf 140754468946164) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005338427527) (lf 3260771) (lf 127005338427527) (lf 127005338427527)) (lf 1441187619047702584) (lf 139103053717661)) (node (node (lf 96766755192972) (lf 3482023) (lf 96766755192972) (lf 96766755192972)) (node (lf 61026049810447) (lf 3539325) (lf 61026049810447) (lf 61026049810447)) (lf 118211393151111) (lf 15705358564))) (node (node (node (lf 13221666949) (lf 110621361578709332567834702) (lf 13221666949) (lf 13221666949)) (node (lf 32437673631771) (lf 3326251) (lf 32437673631771) (lf 32437673631771)) (lf 12416639143) (lf 12322920480632667160590)) (node (node (lf 7379382255801213173892) (lf 135805189939383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122606218076303) (lf 3342667) (lf 122606218076303) (lf 122606218076303)) (lf 4362575901) (lf 123709622509721)) (node (node (lf 43432789811215) (lf 14093884496544902529118) (lf 43432789811215) (lf 43432789811215)) (node (lf 92919941079177) (lf 3457387) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 69825498701855)) (node (node (lf 10182981059645284720644) (lf 3522827) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 131403519221903) (lf 1671244) (lf 131403519221903) (lf 131403519221903)) (lf 118760746303684) (lf 7449927719))) (node (node (node (lf 10134560903) (lf 140203773452463) (lf 10134560903) (lf 10134560903)) (node (lf 102815008776331) (lf 3277107) (lf 102815008776331) (lf 102815008776331)) (lf 35737953542185) (lf 1071970524325265550)) (node (node (lf 10403029131) (lf 68727732002907) (lf 10403029131) (lf 10403029131)) (node (lf 55528088969221) (lf 3277139) (lf 55528088969221) (lf 55528088969221)) (lf 69823350956079) (lf 8255135819)) (node (node (lf 96216999387271) (lf 9445881518900173848766) (lf 96216999387271) (lf 96216999387271)) (node (lf 3959775243) (lf 3178869) (lf 3959775243) (lf 3959775243)) (lf 125908377215173) (lf 123710025097375)) (node (node (lf 1237015) (lf 3211543) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 12175256455500821782538) (lf 7315742763))) (node (node (node (lf 40134925950983) (lf 16175186096) (lf 40134925950983) (lf 40134925950983)) (node (lf 10478164998020038606868) (lf 3244351) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115288604825) (lf 12544308438262509764628)) (node (node (lf 5167489035) (lf 139654822969530) (lf 5167489035) (lf 5167489035)) (node (lf 30239321546759) (lf 3342685) (lf 30239321546759) (lf 30239321546759)) (lf 140200686117047) (lf 68725987057693)) (node (node (lf 7600842271574581174406) (lf 3162371) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7315218445) (lf 3506553) (lf 7315218445) (lf 7315218445)) (lf 56629748359175) (lf 23623114844)) (node (node (lf 118209782161559) (lf 3326235) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 51132458688525) (lf 7584194667))))) (node (node (node (node (node (lf 90117) (lf 62129722662989) (lf 90117) (lf 90117)) (node (lf 963870386419851398) (lf 3490077) (lf 963870386419851398) (lf 963870386419851398)) (lf 4094074917) (lf 12249124504285601153092)) (node (node (lf 40133852209157) (lf 8389566549) (lf 40133852209157) (lf 40133852209157)) (node (lf 121506572230805) (lf 3408193) (lf 121506572230805) (lf 121506572230805)) (lf 1531963) (lf 14832804037)) (node (node (lf 42333143965709) (lf 68727731888189) (lf 42333143965709) (lf 42333143965709)) (node (lf 56628003266567) (lf 3342687) (lf 56628003266567) (lf 56628003266567)) (lf 140200551866543) (lf 105181121531399715726983244)) (node (node (lf 1224988445433233416) (lf 3252619) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1351112876378849292) (lf 3219847) (lf 1351112876378849292) (lf 1351112876378849292)) (lf 12027664488512367419398) (lf 123709958095064))) (node (node (node (lf 4630683653) (lf 62129856897071) (lf 4630683653) (lf 4630683653)) (node (lf 119309428007063) (lf 3309863) (lf 119309428007063) (lf 119309428007063)) (lf 3825655847) (lf 52232104534087)) (node (node (lf 84122371432581) (lf 8523800631) (lf 84122371432581) (lf 84122371432581)) (node (lf 52231030431767) (lf 3375433) (lf 52231030431767) (lf 52231030431767)) (lf 16845856923) (lf 14564384967)) (node (node (lf 918820095555379338) (lf 2089087) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1384489) (lf 3457381) (lf 1384489) (lf 1384489)) (lf 175926223011896) (lf 1135030266232406172)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142112669538808283150) (lf 3473791) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 40136939708425) (lf 7852564549))) (node (node (node (lf 1543577607) (lf 132507192090799) (lf 1543577607) (lf 1543577607)) (node (lf 32437673615371) (lf 3506477) (lf 32437673615371) (lf 32437673615371)) (lf 12282290327) (lf 131405532717255)) (node (node (lf 1812045835) (lf 7986913337) (lf 1812045835) (lf 1812045835)) (node (lf 855771350710796430) (lf 3490125) (lf 855771350710796430) (lf 855771350710796430)) (lf 68723570810909) (lf 123709622395033)) (node (node (lf 25840603750407) (lf 141304358985967) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716705222793) (lf 3244399) (lf 101716705222793) (lf 101716705222793)) (lf 55530236715013) (lf 52232641437727)) (node (node (lf 99516071190661) (lf 3408145) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781442908838841073806) (lf 2080894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 118760746287240) (lf 16577847527))) (node (node (node (lf 13355835527) (lf 8855513644349823500462) (lf 13355835527) (lf 13355835527)) (node (lf 15944730714125) (lf 3522869) (lf 15944730714125) (lf 15944730714125)) (lf 3825639449) (lf 745559)) (node (node (lf 13624270987) (lf 13946306041455445885018) (lf 13624270987) (lf 13624270987)) (node (lf 99517145063557) (lf 3359063) (lf 99517145063557) (lf 99517145063557)) (lf 34638307647519) (lf 53332555817037)) (node (node (lf 96217938911371) (lf 141304358904033) (lf 96217938911371) (lf 96217938911371)) (node (lf 10994736881380318601226) (lf 3162487) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 125907840311429) (lf 140202699514015)) (node (node (lf 47832447000599) (lf 3375385) (lf 47832447000599) (lf 47832447000599)) (lf 1080961229026295952) (lf 113813212455051) (lf 7181262891)))) (node (node (node (node (lf 1138821) (lf 7584194637) (lf 1138821) (lf 1138821)) (node (lf 31337759301641) (lf 3473695) (lf 31337759301641) (lf 31337759301641)) (lf 7852171301) (lf 100344827939107644646129676)) (node (node (lf 40134926016521) (lf 68727329300565) (lf 40134926016521) (lf 40134926016521)) (node (lf 990878240020267148) (lf 3522881) (lf 990878240020267148) (lf 990878240020267148)) (lf 4228341803) (lf 14295802005)) (node (node (lf 5167489029) (lf 68726792364093) (lf 5167489029) (lf 5167489029)) (node (lf 100617059377319) (lf 3473761) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 139103322218709)) (node (node (lf 149534722326536) (lf 3318163) (lf 149534722326536) (lf 149534722326536)) (node (lf 11068532865973654683660) (lf 3342715) (lf 11068532865973654683660) (lf 11068532865973654683660)) (lf 118211393167559) (lf 843877))) (node (node (node (lf 10000343173) (lf 69826438324303) (lf 10000343173) (lf 10000343173)) (node (lf 828746454143238280) (lf 3424553) (lf 828746454143238280) (lf 828746454143238280)) (lf 4228309015) (lf 61028197556239)) (node (node (lf 110511187370117) (lf 69826975162455) (lf 110511187370117) (lf 110511187370117)) (node (lf 10551960982613777399830) (lf 3490121) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 68723839311931) (lf 16577716439)) (node (node (lf 17043571204107) (lf 69827243663455) (lf 17043571204107) (lf 17043571204107)) (node (lf 31338833158153) (lf 3424615) (lf 31338833158153) (lf 31338833158153)) (lf 141300197695665) (lf 69825498701915)) (node (node (lf 46732801155093) (lf 3178761) (lf 46732801155093) (lf 46732801155093)) (node (lf 11142328850567594819598) (lf 1245208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1477220814650114056) (lf 16443547845))) (node (node (node (lf 2617368583) (lf 140203907735759) (lf 2617368583) (lf 2617368583)) (node (lf 10404368998033204142090) (lf 3440943) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 1515577) (lf 131405532717199)) (node (node (lf 2885804043) (lf 206716105818168) (lf 2885804043) (lf 2885804043)) (node (lf 999903581552427150) (lf 3440975) (lf 999903581552427150) (lf 999903581552427150)) (lf 35738356244527) (lf 6376104027)) (node (node (lf 81604190059559036492267526) (lf 141304358756543) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 828755251310133384) (lf 3375473) (lf 828755251310133384) (lf 828755251310133384)) (lf 55531042021381) (lf 105784551419033653416149022)) (node (node (lf 117108525670533) (lf 3522833) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783081) (lf 43435877294091) (lf 16577781927))) (node (node (node (lf 7305658333200028598407) (lf 202317723713644) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 51131384569883) (lf 3522871) (lf 51131384569883) (lf 51131384569883)) (lf 3825541145) (lf 1744981)) (node (node (lf 7453250302387237781643) (lf 140204713140459) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 125356406538405) (lf 3359067) (lf 125356406538405) (lf 125356406538405)) (lf 96111964126363120197550110) (lf 51133398229021)) (node (node (lf 113810124955783) (lf 141304224686273) (lf 113810124955783) (lf 113810124955783)) (node (lf 128654538793098) (lf 3309943) (lf 128654538793098) (lf 128654538793098)) (lf 1026937276964839556) (lf 1144036915261587614)) (node (node (lf 10256632915856673923078) (lf 3490073) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 483381) (lf 128656552321162) (lf 16040943787)))) (node (node (node (node (lf 872488965) (lf 8389501005) (lf 872488965) (lf 872488965)) (node (lf 10330428896601853558792) (lf 3227941) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416622741) (lf 121509793849485)) (node (node (lf 79791760605864921497911300) (lf 139104664461493) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1302559) (lf 3260741) (lf 1302559) (lf 1302559)) (lf 8254873643) (lf 6376054855)) (node (node (lf 112709673787531) (lf 14020088513050138345532) (lf 112709673787531) (lf 112709673787531)) (node (lf 127005875314855) (lf 3162467) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 139103322218653)) (node (node (lf 792713258540826760) (lf 3416479) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 25841409253391) (lf 3441021) (lf 25841409253391) (lf 25841409253391)) (lf 118210990497927) (lf 1892581))) (node (node (node (lf 11074117765) (lf 69826438291503) (lf 11074117765) (lf 11074117765)) (node (lf 972878684850651272) (lf 3244331) (lf 972878684850651272) (lf 972878684850651272)) (lf 7986405399) (lf 61029271330831)) (node (node (lf 110512261177481) (lf 140204310323415) (lf 110512261177481) (lf 110512261177481)) (node (lf 105014032031895) (lf 3244363) (lf 105014032031895) (lf 105014032031895)) (lf 4362575925) (lf 16577650839)) (node (node (lf 25839664226311) (lf 69826975227967) (lf 25839664226311) (lf 25839664226311)) (node (lf 1333096278779019272) (lf 3359083) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 140750441922736) (lf 53332690001951)) (node (node (lf 46732801122309) (lf 3358987) (lf 46732801122309) (lf 46732801122309)) (node (lf 131403519221927) (lf 1425454) (lf 131403519221927) (lf 131403519221927)) (lf 110514274869385) (lf 1892455))) (node (node (node (lf 4765048839) (lf 140203773485231) (lf 4765048839) (lf 4765048839)) (node (lf 87421711769739) (lf 3162419) (lf 87421711769739) (lf 87421711769739)) (lf 31339772715033) (lf 131406606491791)) (node (node (lf 5033517067) (lf 69827377979499) (lf 5033517067) (lf 5033517067)) (node (lf 2751766533) (lf 3162451) (lf 2751766533) (lf 2751766533)) (lf 35738356211743) (lf 6376087627)) (node (node (lf 96216999387275) (lf 9445881521099734106302) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959808043) (lf 3482023) (lf 3959808043) (lf 3959808043)) (lf 117111747322053) (lf 140202833862871)) (node (node (lf 954862087519273109) (lf 3293461) (lf 954862087519273109) (lf 954862087519273109)) (lf 132504104607919) (lf 58829979639883) (lf 7449976939))) (node (node (node (lf 40133315338247) (lf 24696987756) (lf 40133315338247) (lf 40133315338247)) (node (lf 51131384569869) (lf 3506491) (lf 51131384569869) (lf 51131384569869)) (lf 106115288703145) (lf 7852433477)) (node (node (lf 42332338626571) (lf 139654890217706) (lf 42332338626571) (lf 42332338626571)) (node (lf 30239724216359) (lf 3195229) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117051) (lf 53332555767837)) (node (node (lf 7600770206283894702214) (lf 1157564759124345024) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7315218469) (lf 3424633) (lf 7315218469) (lf 7315218469)) (lf 43435608825863) (lf 193520556818524)) (node (node (lf 100615985504407) (lf 3244315) (lf 100615985504407) (lf 100615985504407)) (lf 1532085) (lf 59928551710789) (lf 1126030764498567338)))) (node (node (node (node (lf 1409392645) (lf 62129856929871) (lf 1409392645) (lf 1409392645)) (node (lf 101715094462613) (lf 3162407) (lf 101715094462613) (lf 101715094462613)) (lf 16443154581) (lf 112713499443340)) (node (node (lf 110510650499207) (lf 134705476960436) (lf 110510650499207) (lf 110510650499207)) (node (lf 52228882915343) (lf 3211591) (lf 52228882915343) (lf 52228882915343)) (lf 12819325083) (lf 5839052823)) (node (node (lf 112710479126669) (lf 1153060609606975708) (lf 112710479126669) (lf 112710479126669)) (node (lf 819750800968704134) (lf 3309923) (lf 819750800968704134) (lf 819750800968704134)) (lf 1441187619047702584) (lf 139103053652125)) (node (node (lf 96766755192968) (lf 3514795) (lf 96766755192968) (lf 96766755192968)) (node (lf 34637770711055) (lf 3359103) (lf 34637770711055) (lf 34637770711055)) (lf 127007486173319) (lf 1876069))) (node (node (node (lf 13221798021) (lf 110620845065368920025317422) (lf 13221798021) (lf 13221798021)) (node (lf 50029859676187) (lf 3375405) (lf 50029859676187) (lf 50029859676187)) (lf 12416639127) (lf 12322920488879339945998)) (node (node (lf 7379454313395251101828) (lf 139654554501334) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 122608365592731) (lf 3375437) (lf 122608365592731) (lf 122608365592731)) (lf 8389140541) (lf 119311441666201)) (node (node (lf 43433863553039) (lf 14093884496544902529086) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716705222823) (lf 3506539) (lf 101716705222823) (lf 101716705222823)) (lf 46734412161093) (lf 69825364451407)) (node (node (lf 10182981059645553156100) (lf 3293453) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 131404458746023) (lf 1687630) (lf 131404458746023) (lf 131404458746023)) (lf 972888033719779464) (lf 7986798663))) (node (node (node (lf 11208302727) (lf 131407143362735) (lf 11208302727) (lf 11208302727)) (node (lf 86871888846986) (lf 3309875) (lf 86871888846986) (lf 86871888846986)) (lf 35737953542169) (lf 1071978770998050958)) (node (node (lf 11476770955) (lf 68727731871803) (lf 11476770955) (lf 11476770955)) (node (lf 3557072901) (lf 3293523) (lf 3557072901) (lf 3557072901)) (lf 69823350956063) (lf 6107521051)) (node (node (lf 113809185431687) (lf 9408965512754617893054) (lf 113809185431687) (lf 113809185431687)) (node (lf 7181131819) (lf 3195253) (lf 7181131819) (lf 7181131819)) (lf 117111478853765) (lf 140202833862815)) (node (node (lf 17044108140551) (lf 3227927) (lf 17044108140551) (lf 17044108140551)) (lf 132503030800529) (lf 12175328513094859710474) (lf 8255299691))) (node (node (node (lf 13745036271621) (lf 140753663541424) (lf 13745036271621) (lf 13745036271621)) (node (lf 10478164998020038606860) (lf 3277119) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 864792845495992488) (lf 14832836821)) (node (node (lf 15944059559941) (lf 2072701) (lf 15944059559941) (lf 15944059559941)) (node (lf 56628540153895) (lf 3211615) (lf 56628540153895) (lf 56628540153895)) (lf 106115691307167) (lf 68725718556749)) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4093943821) (lf 3539321) (lf 4093943821) (lf 4093943821)) (lf 56630687948871) (lf 141302345490653)) (node (node (lf 100615985488007) (lf 3375389) (lf 100615985488007) (lf 100615985488007)) (lf 4094107701) (lf 59928551710733) (lf 68726792478797))))) (node (node (node (node (node (lf 90119) (lf 7584194661) (lf 90119) (lf 90119)) (node (lf 1253401) (lf 3522845) (lf 1253401) (lf 1253401)) (lf 4094074901) (lf 12249052438445024641036)) (node (node (lf 40134925950981) (lf 8389566517) (lf 40134925950981) (lf 40134925950981)) (node (lf 121506572230797) (lf 3440961) (lf 121506572230797) (lf 121506572230797)) (lf 4228358203) (lf 16443482325)) (node (node (lf 5167521805) (lf 68727329366109) (lf 5167521805) (lf 5167521805)) (node (lf 10846928735012546469894) (lf 3375457) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 140200551866527) (lf 105180088500219139439820828)) (node (node (lf 1224988445433233416) (lf 3260675) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1351139265865924644) (lf 3244411) (lf 1351139265865924644) (lf 1351139265865924644)) (lf 12027736546106405347334) (lf 140752589668572))) (node (node (node (lf 4630814725) (lf 69826572574799) (lf 4630814725) (lf 4630814725)) (node (lf 101715094446217) (lf 3326247) (lf 101715094446217) (lf 101715094446217)) (lf 3825655831) (lf 43435743043599)) (node (node (lf 92918464454789) (lf 7986798679) (lf 92918464454789) (lf 92918464454789)) (node (lf 52231030431759) (lf 3408201) (lf 52231030431759) (lf 52231030431759)) (lf 1126004372998013082) (lf 16577667287)) (node (node (lf 918820095354028164) (lf 69827243729007) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31338833174565) (lf 3506533) (lf 31338833174565) (lf 31338833174565)) (lf 106115691389105) (lf 1135028616360984732)) (node (node (lf 46731190542357) (lf 3424519) (lf 46731190542357) (lf 46731190542357)) (node (lf 11142328850567594852390) (lf 3506559) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 180324806475844) (lf 7852564517))) (node (node (node (lf 2617319431) (lf 140203907735783) (lf 2617319431) (lf 2617319431)) (node (lf 50029859659787) (lf 3522861) (lf 50029859659787) (lf 50029859659787)) (lf 16577388711) (lf 113813078204559)) (node (node (lf 2885787659) (lf 25233899636) (lf 2885787659) (lf 2885787659)) (node (lf 999886538786652302) (lf 3539277) (lf 999886538786652302) (lf 999886538786652302)) (lf 8389107741) (lf 1008925627905638600)) (node (node (lf 43432789794823) (lf 141304358985951) (lf 43432789794823) (lf 43432789794823)) (node (lf 6789194545579406164104) (lf 3260783) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 69825364418591)) (node (node (lf 117108257235077) (lf 3440913) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715651726) (lf 1663051) (lf 16040911047))) (node (node (node (lf 11208417415) (lf 9372022478413690945710) (lf 11208417415) (lf 11208417415)) (node (lf 51129237069845) (lf 3424567) (lf 51129237069845) (lf 51129237069845)) (lf 35737953443865) (lf 185823505596500)) (node (node (lf 11476885643) (lf 13946306041455445753914) (lf 11476885643) (lf 11476885643)) (node (lf 125906229469349) (lf 3424599) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 68725987057755)) (node (node (lf 113810124955787) (lf 141304358904001) (lf 113810124955787) (lf 113810124955787)) (node (lf 102816082649227) (lf 3211639) (lf 102816082649227) (lf 102816082649227)) (lf 125908377182341) (lf 1144037465621446862)) (node (node (lf 30238650327047) (lf 3408153) (lf 30238650327047) (lf 30238650327047)) (lf 1080969475564880016) (lf 129206375243915) (lf 109412288176133265261412394)))) (node (node (node (node (lf 1138823) (lf 68726792429645) (lf 1138823) (lf 1138823)) (node (lf 10330428896601853558792) (lf 3490079) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7852171285) (lf 12249124504285601103884)) (node (node (lf 40134926082057) (lf 68727329300533) (lf 40134926082057) (lf 40134926082057)) (node (lf 120956816408724) (lf 3547567) (lf 120956816408724) (lf 120956816408724)) (lf 4228341787) (lf 16443416725)) (node (node (lf 5167620109) (lf 14020088513050675347548) (lf 5167620109) (lf 5167620109)) (node (lf 96218610196615) (lf 3490145) (lf 96218610196615) (lf 96218610196615)) (lf 140200551768223) (lf 123709890928797)) (node (node (lf 97316511015053) (lf 3326211) (lf 97316511015053) (lf 97316511015053)) (node (lf 1351139265865875468) (lf 3375485) (lf 1351139265865875468) (lf 1351139265865875468)) (lf 127007486189767) (lf 876645))) (node (node (node (lf 11074084997) (lf 69826438324271) (lf 11074084997) (lf 11074084997)) (node (lf 972861642219094152) (lf 3457321) (lf 972861642219094152) (lf 972861642219094152)) (lf 7986470967) (lf 61029271330887)) (node (node (lf 110512261111941) (lf 69826975162423) (lf 110512261111941) (lf 110512261111941)) (node (lf 10551960982613777399822) (lf 3539273) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 4094124061) (lf 14967038103)) (node (node (lf 25839664226315) (lf 69827243663423) (lf 25839664226315) (lf 25839664226315)) (node (lf 10920724715757726105608) (lf 3457383) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115624272048) (lf 53332690034719)) (node (node (lf 29139004465157) (lf 3211529) (lf 29139004465157) (lf 29139004465157)) (node (lf 91277957943849737030778894) (lf 1277980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 180324806475784) (lf 16443547813))) (node (node (node (lf 4764852231) (lf 140203907735727) (lf 4764852231) (lf 4764852231)) (node (lf 10404369013426501156891) (lf 3457327) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953558569) (lf 131406606491847)) (node (node (lf 5033287691) (lf 25233899576) (lf 5033287691) (lf 5033287691)) (node (lf 8191210140077751713934) (lf 3457359) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356244511) (lf 6241869899)) (node (node (lf 81605370651179753903570950) (lf 140204578824383) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 828759099802173576) (lf 3408241) (lf 828759099802173576) (lf 828759099802173576)) (lf 11953940565911115726917) (lf 105785658228184424664186910)) (node (node (lf 117110136348821) (lf 3178773) (lf 117110136348821) (lf 117110136348821)) (lf 97318524493969) (lf 58829979623499) (lf 15503777959))) (node (node (node (lf 1122313) (lf 202317723713644) (lf 1122313) (lf 1122313)) (node (lf 33537050976269) (lf 3359035) (lf 33537050976269) (lf 33537050976269)) (lf 106115288719529) (lf 6241820741)) (node (node (lf 1155085) (lf 140204713140411) (lf 1155085) (lf 1155085)) (node (lf 125355601207428) (lf 3391835) (lf 125355601207428) (lf 125355601207428)) (lf 96114251522628260181950494) (lf 68725718605853)) (node (node (lf 113811198697607) (lf 141304224555201) (lf 113811198697607) (lf 113811198697607)) (node (lf 128655344099466) (lf 3342711) (lf 128655344099466) (lf 128655344099466)) (lf 1630279) (lf 1843297)) (node (node (lf 10256777044238889312262) (lf 3522841) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 483383) (lf 128656686538890) (lf 16846250187)))) (node (node (node (node (lf 1409359877) (lf 110016824881924623630630988) (lf 1409359877) (lf 1409359877)) (node (lf 1261038683667218440) (lf 3260709) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 16443187381) (lf 121509793800333)) (node (node (lf 79791760605869319544422404) (lf 139104664330421) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 17044242358287) (lf 3293509) (lf 17044242358287) (lf 17044242358287)) (lf 8254873627) (lf 7986733143)) (node (node (lf 112710479093899) (lf 14020088509751603462204) (lf 112710479093899) (lf 112710479093899)) (node (lf 127004935774343) (lf 3195235) (lf 127004935774343) (lf 127004935774343)) (lf 1581121) (lf 139103053717709)) (node (node (lf 79724123619464) (lf 3424517) (lf 79724123619464) (lf 79724123619464)) (node (lf 34637770743823) (lf 3473789) (lf 34637770743823) (lf 34637770743823)) (lf 127007083520135) (lf 1925349))) (node (node (node (lf 13221601413) (lf 61029808201775) (lf 13221601413) (lf 13221601413)) (node (lf 1269787) (lf 3260715) (lf 1269787) (lf 1269787)) (lf 93696104730989123407757334) (lf 12322920488879339946054)) (node (node (lf 110512261243017) (lf 140204310323383) (lf 110512261243017) (lf 110512261243017)) (node (lf 122606218076311) (lf 3260747) (lf 122606218076311) (lf 122606218076311)) (lf 35738221977629) (lf 9076798002144061472918)) (node (node (lf 43431850270727) (lf 69826975096895) (lf 43431850270727) (lf 43431850270727)) (node (lf 1333096278779002888) (lf 3391851) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 1153027620231119024) (lf 69825498701903)) (node (node (lf 10182836931263069331460) (lf 3391755) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105015240155279) (lf 1572928) (lf 105015240155279) (lf 105015240155279)) (lf 119310502125705) (lf 7986864231))) (node (node (node (lf 79187223900077411688054791) (lf 131407411798191) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102815008792731) (lf 3195187) (lf 102815008792731) (lf 102815008792731)) (lf 3825655849) (lf 1071978770998051014)) (node (node (lf 80396297311661228071944203) (lf 69827377979483) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 6778331173) (lf 3195219) (lf 6778331173) (lf 6778331173)) (lf 69823350956087) (lf 8255168603)) (node (node (lf 113809185431691) (lf 9445881521099733975230) (lf 113809185431691) (lf 113809185431691)) (node (lf 3154468875) (lf 3506545) (lf 3154468875) (lf 3154468875)) (lf 125907840344261) (lf 123710025162911)) (node (node (lf 954862087250813060) (lf 3326229) (lf 954862087250813060) (lf 954862087250813060)) (lf 132503030849681) (lf 58829174300683) (lf 8255283307))) (node (node (node (lf 22541666164743) (lf 141303419363505) (lf 22541666164743) (lf 22541666164743)) (node (lf 10478020865789331144716) (lf 3244349) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 106115288703129) (lf 5704818709)) (node (node (lf 1946263563) (lf 139654890217658) (lf 1946263563) (lf 1946263563)) (node (lf 25841275035655) (lf 3244381) (lf 25841275035655) (lf 25841275035655)) (lf 106115691372719) (lf 68725987057741)) (node (node (lf 7600842263877932630150) (lf 1157564759124213952) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4093992973) (lf 3449251) (lf 4093992973) (lf 4093992973)) (lf 56630687899719) (lf 193520556818524)) (node (node (lf 118208171548823) (lf 3277083) (lf 118208171548823) (lf 118208171548823)) (lf 1532087) (lf 42336231399437) (lf 68727060930667)))) (node (node (node (node (lf 2483134469) (lf 62129856929839) (lf 2483134469) (lf 2483134469)) (node (lf 119307280507029) (lf 3211559) (lf 119307280507029) (lf 119307280507029)) (lf 1098979476296204436) (lf 120960038027404)) (node (node (lf 92919001325703) (lf 2023543) (lf 92919001325703) (lf 92919001325703)) (node (lf 52231030431771) (lf 3260743) (lf 52231030431771) (lf 52231030431771)) (lf 16845889723) (lf 7986667543)) (node (node (lf 112710479093893) (lf 140754468946140) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035927981531660455) (lf 3342691) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1441187619047702584) (lf 1135030266232471756)) (node (node (lf 96766755176584) (lf 3522821) (lf 96766755176584) (lf 96766755176584)) (node (lf 61027123585063) (lf 3383707) (lf 61027123585063) (lf 61027123585063)) (lf 1035945575462789254) (lf 7852630117))) (node (node (node (lf 7231862348606289805445) (lf 110621361574202983892762670) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 32437539397643) (lf 3391789) (lf 32437539397643) (lf 32437539397643)) (lf 16577405111) (lf 12322920488879339913230)) (node (node (lf 7379454317793297612932) (lf 139654554501302) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105014031999119) (lf 3391821) (lf 105014031999119) (lf 105014031999119)) (lf 68723839311901) (lf 123709622493385)) (node (node (lf 25840603750411) (lf 14093884496544902398014) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318121824393) (lf 3539307) (lf 97318121824393) (lf 97318121824393)) (lf 55530505183301) (lf 52232909873183)) (node (node (lf 86321931657349) (lf 3211535) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384938639) (lf 1835104) (lf 131403384938639) (lf 131403384938639)) (lf 110514207752328) (lf 7986798631))) (node (node (node (lf 13355786375) (lf 140203773255855) (lf 13355786375) (lf 13355786375)) (node (lf 102265051635850) (lf 3326259) (lf 102265051635850) (lf 102265051635850)) (lf 4362543157) (lf 1071978770998018190)) (node (node (lf 13624254603) (lf 69827243630683) (lf 13624254603) (lf 13624254603)) (node (lf 6778429477) (lf 3342675) (lf 6778429477) (lf 6778429477)) (lf 34638576082975) (lf 8255135771)) (node (node (lf 96217938927759) (lf 141304359002353) (lf 96217938927759) (lf 96217938927759)) (node (lf 7181000715) (lf 3277173) (lf 7181000715) (lf 7181000715)) (lf 125907571875973) (lf 140202699579599)) (node (node (lf 30238650343447) (lf 3277079) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607889) (lf 12175328519691929477130) (lf 7449960491))) (node (node (node (lf 22541129293829) (lf 17181843632) (lf 22541129293829) (lf 22541129293829)) (node (lf 85837127663780156267462668) (lf 3309887) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 833265998702641304) (lf 14564368581)) (node (node (lf 1140957189) (lf 68727732084829) (lf 1140957189) (lf 1140957189)) (node (lf 56627600613383) (lf 3244383) (lf 56627600613383) (lf 56627600613383)) (lf 140200686117039) (lf 51132995575837)) (node (node (lf 1187857) (lf 3195139) (lf 1187857) (lf 1187857)) (node (lf 7315365925) (lf 3162491) (lf 7315365925) (lf 7315365925)) (lf 56630151012359) (lf 141302345490649)) (node (node (lf 118208171532423) (lf 3391773) (lf 118208171532423) (lf 118208171532423)) (lf 3825639461) (lf 59929625468997) (lf 8389501035))))) (node (node (node (node (node (lf 141837671120900) (lf 68727060930637) (lf 141837671120900) (lf 141837671120900)) (node (lf 13745439023113) (lf 3359007) (lf 13745439023113) (lf 13745439023113)) (lf 7852236853) (lf 12249124496039062568972)) (node (node (lf 22541666230281) (lf 7852564565) (lf 22541666230281) (lf 22541666230281)) (node (lf 121506572181645) (lf 3473729) (lf 121506572181645) (lf 121506572181645)) (lf 4094124059) (lf 14832803989)) (node (node (lf 1946263557) (lf 68727329366077) (lf 1946263557) (lf 1946263557)) (node (lf 10847144912192706764806) (lf 3408225) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 105015642808479) (lf 105181121517887267174711324)) (node (node (lf 149534722342924) (lf 3285391) (lf 149534722342924) (lf 149534722342924)) (node (lf 1351139264657915916) (lf 3277179) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 12027736550504451858438) (lf 140752589668568))) (node (node (node (lf 78582687194285503361908741) (lf 69826572574767) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 119307280490633) (lf 3375401) (lf 119307280490633) (lf 119307280490633)) (lf 7986421815) (lf 61029271330891)) (node (node (lf 110510650499205) (lf 7986798647) (lf 110510650499205) (lf 110510650499205)) (node (lf 10551816850382935736334) (lf 3424585) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 4362575931) (lf 14564384919)) (node (node (lf 918820095555379332) (lf 69827243728991) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 22542605918217) (lf 3539301) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744825) (lf 1826911)) (node (node (lf 29138736029701) (lf 3457287) (lf 29138736029701) (lf 29138736029701)) (node (lf 11142328842320922066958) (lf 3539327) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1477220814650114056) (lf 6778560549))) (node (node (node (lf 4764803079) (lf 132507192058063) (lf 4764803079) (lf 4764803079)) (node (lf 50031738740763) (lf 3359023) (lf 50031738740763) (lf 50031738740763)) (lf 16577388695) (lf 131406606491851)) (node (node (lf 5033271307) (lf 206716105818168) (lf 5033271307) (lf 5033271307)) (node (lf 999903581552459926) (lf 3359055) (lf 999903581552459926) (lf 999903581552459926)) (lf 95509714830349899919687708) (lf 1008925627905638552)) (node (node (lf 43433863536647) (lf 141304358887647) (lf 43433863536647) (lf 43433863536647)) (node (lf 828759099802173604) (lf 3285391) (lf 828759099802173604) (lf 828759099802173604)) (lf 46734412128261) (lf 69825364353055)) (node (node (lf 117110136316053) (lf 3457297) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715618958) (lf 50033081294923) (lf 16040911015))) (node (node (node (lf 13355901063) (lf 1974385) (lf 13355901063) (lf 13355901063)) (node (lf 33537051025421) (lf 3473719) (lf 33537051025421) (lf 33537051025421)) (lf 4362543145) (lf 1761493)) (node (node (lf 13624369291) (lf 13946297033705294348346) (lf 13624369291) (lf 13624369291)) (node (lf 125905424130181) (lf 3490135) (lf 125905424130181) (lf 125905424130181)) (lf 69823216672799) (lf 53332555816989)) (node (node (lf 113811198697611) (lf 141304358772929) (lf 113811198697611) (lf 113811198697611)) (node (lf 129205167055019) (lf 3252619) (lf 129205167055019) (lf 129205167055019)) (lf 954875284611965060) (lf 1008928926440472734)) (node (node (lf 47830836371463) (lf 3424537) (lf 47830836371463) (lf 47830836371463)) (lf 1080969475564830864) (lf 129206509461643) (lf 16846282987)))) (node (node (node (node (lf 9262121092) (lf 8389501029) (lf 9262121092) (lf 9262121092)) (node (lf 1261021641035644936) (lf 3522847) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 93091568025198314593222676) (lf 121509793849541)) (node (node (lf 79790579942186610048679940) (lf 13724936101521842143284) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 120956816408716) (lf 3178821) (lf 120956816408716) (lf 120956816408716)) (lf 8254906427) (lf 9003002018649834291348)) (node (node (lf 81000833945388945089052676) (lf 14020088513050675347516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005338443943) (lf 3514795) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751548590) (lf 139103322218701)) (node (node (lf 97316511015049) (lf 3350935) (lf 97316511015049) (lf 97316511015049)) (node (lf 1433647) (lf 3391869) (lf 1433647) (lf 1433647)) (lf 113812943986823) (lf 876647))) (node (node (node (lf 13221568645) (lf 61030076637231) (lf 13221568645) (lf 13221568645)) (node (lf 972878684850667668) (lf 3506473) (lf 972878684850667668) (lf 972878684850667668)) (lf 3691307031) (lf 52232104501263)) (node (node (lf 92919001391241) (lf 69826975031351) (lf 92919001391241) (lf 92919001391241)) (node (lf 10551960982613777367054) (lf 3162443) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8389107771) (lf 16577650887)) (node (node (lf 43431850270731) (lf 69827243532351) (lf 43431850270731) (lf 43431850270731)) (node (lf 1333096278779019300) (lf 3506535) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 1153027620231119024) (lf 53332690001999)) (node (node (lf 46731190509573) (lf 3260681) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015240155303) (lf 1294366) (lf 105015240155303) (lf 105015240155303)) (lf 180324806459400) (lf 15369543845))) (node (node (node (lf 2617434119) (lf 132507191861423) (lf 2617434119) (lf 2617434119)) (node (lf 10404369013426366930954) (lf 3506479) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 35737953558553) (lf 122609439662223)) (node (node (lf 2885902347) (lf 25233883192) (lf 2885902347) (lf 2885902347)) (node (lf 1351717) (lf 3490127) (lf 1351717) (lf 1351717)) (lf 69823350956091) (lf 8255152219)) (node (node (lf 81605370723245044522893318) (lf 140204578693311) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 828759099802157192) (lf 3441009) (lf 828759099802157192) (lf 828759099802157192)) (lf 11953940565910847266820) (lf 105785658223678075989245982)) (node (node (lf 117110136283269) (lf 3195157) (lf 117110136283269) (lf 117110136283269)) (lf 132503030849705) (lf 50032947060747) (lf 1108016365720617126))) (node (node (node (lf 13745036271623) (lf 202317723713644) (lf 13745036271623) (lf 13745036271623)) (node (lf 51129237020685) (lf 3391803) (lf 51129237020685) (lf 51129237020685)) (lf 106115288719513) (lf 7852499029)) (node (node (lf 15944059559947) (lf 139105067163835) (lf 15944059559947) (lf 15944059559947)) (node (lf 125356406513796) (lf 3539291) (lf 125356406513796) (lf 125356406513796)) (lf 106115691405487) (lf 53332555767885)) (node (node (lf 113811198828687) (lf 141303419248833) (lf 113811198828687) (lf 113811198828687)) (node (lf 4093992997) (lf 3375481) (lf 4093992997) (lf 4093992997)) (lf 47834058006599) (lf 193520556818524)) (node (node (lf 10256777044239291965446) (lf 3162395) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 168229171806260) (lf 1679437) (lf 16846250155)))) (node (node (node (node (lf 2483101701) (lf 1957999) (lf 2483101701) (lf 2483101701)) (node (lf 1261038683667202056) (lf 3309861) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 12148056213) (lf 120960038027460)) (node (node (lf 84122371432583) (lf 134705544077493) (lf 84122371432583) (lf 84122371432583)) (node (lf 52228882915351) (lf 3342661) (lf 52228882915351) (lf 52228882915351)) (lf 94905178124558541550600218) (lf 6376054807)) (node (node (lf 86321394720901) (lf 141304224768245) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617059360903) (lf 3228003) (lf 100617059360903) (lf 100617059360903)) (lf 35738356260921) (lf 121510330736797)) (node (node (lf 792713258540826760) (lf 3449251) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 61027123585067) (lf 3506557) (lf 61027123585067) (lf 61027123585067)) (lf 127008023109831) (lf 1925351))) (node (node (node (lf 11074183301) (lf 69826438094895) (lf 11074183301) (lf 11074183301)) (node (lf 17044376608779) (lf 3309867) (lf 17044376608779) (lf 17044376608779)) (lf 12819308727) (lf 12322848423038629232654)) (node (node (lf 6198790635083801870468) (lf 140204310192311) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105014032031887) (lf 3293515) (lf 105014032031887) (lf 105014032031887)) (lf 68723839311925) (lf 123709622509769)) (node (node (lf 25840603766799) (lf 69826438225983) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716168335525) (lf 3441003) (lf 101716168335525) (lf 101716168335525)) (lf 140750441873584) (lf 53332689936415)) (node (node (lf 10182981059645553180693) (lf 3490059) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 131404458762415) (lf 1638472) (lf 131404458762415) (lf 131404458762415)) (lf 119310502109321) (lf 7449927751))) (node (node (node (lf 9597689991) (lf 140203773452495) (lf 9597689991) (lf 9597689991)) (node (lf 102814874558603) (lf 3227955) (lf 102814874558603) (lf 102814874558603)) (lf 3825655833) (lf 999912930287337614)) (node (node (lf 9597722763) (lf 69827377979451) (lf 9597722763) (lf 9597722763)) (node (lf 29139809902597) (lf 3227987) (lf 29139809902597) (lf 29139809902597)) (lf 35738356146207) (lf 6376087579)) (node (node (lf 87420906365063) (lf 9445881521099197104318) (lf 87420906365063) (lf 87420906365063)) (node (lf 7181033515) (lf 3539313) (lf 7181033515) (lf 7181033515)) (lf 112713432342661) (lf 140202833862863)) (node (node (lf 954862087519248516) (lf 3162391) (lf 954862087519248516) (lf 954862087519248516)) (lf 106114751733905) (lf 58829979607051) (lf 7315742795))) (node (node (node (lf 40133852209159) (lf 17181843694) (lf 40133852209159) (lf 40133852209159)) (node (lf 10478164980977407000588) (lf 3211583) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 101716973658265) (lf 7852433429)) (node (node (lf 42333143932939) (lf 138555311341754) (lf 42333143932939) (lf 42333143932939)) (node (lf 56628003282983) (lf 3277149) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 53332555702301)) (node (node (lf 7600842271574581174410) (lf 1157563658807279808) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7315365931) (lf 3473785) (lf 7315365931) (lf 7315365931)) (lf 47833655336967) (lf 23623114846)) (node (node (lf 118207768879239) (lf 3293467) (lf 118207768879239) (lf 118207768879239)) (lf 12483739828) (lf 59929625469003) (lf 62129722712141)))) (node (node (node (node (lf 4630618117) (lf 69826572574823) (lf 4630618117) (lf 4630618117)) (node (lf 101715094462601) (lf 3227943) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 120960037978252)) (node (node (lf 110511187370119) (lf 8523800679) (lf 110511187370119) (lf 110511187370119)) (node (lf 34636696838159) (lf 3293511) (lf 34636696838159) (lf 34636696838159)) (lf 12550758555) (lf 12618104422856248573974)) (node (node (lf 702640716170477700) (lf 139105000128732) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1035927981128999046) (lf 3391845) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 175926223028284) (lf 1008927826794610844)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 61026049777679) (lf 3408255) (lf 61026049777679) (lf 61026049777679)) (lf 1035945575865442438) (lf 7315693637))) (node (node (node (lf 1105927) (lf 140203907735787) (lf 1105927) (lf 1105927)) (node (lf 50029725442059) (lf 3440941) (lf 50029725442059) (lf 50029725442059)) (lf 12819292327) (lf 100949364644899552838074382)) (node (node (lf 1138699) (lf 139654554370230) (lf 1138699) (lf 1138699)) (node (lf 122606218043535) (lf 3440973) (lf 122606218043535) (lf 122606218043535)) (lf 4094074909) (lf 123709622493337)) (node (node (lf 43432789794827) (lf 14093884496544365527102) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716168335497) (lf 3244397) (lf 101716168335497) (lf 101716168335497)) (lf 42336097181701) (lf 69825364451359)) (node (node (lf 99516339658901) (lf 3244303) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010555477762724118670) (lf 1966192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 972888033719779464) (lf 6912794663))) (node (node (node (lf 10134610055) (lf 9372026984762366017742) (lf 10134610055) (lf 10134610055)) (node (lf 102265185853578) (lf 3391797) (lf 102265185853578) (lf 102265185853578)) (lf 31339638497305) (lf 712789)) (node (node (lf 10403045515) (lf 69827243630651) (lf 10403045515) (lf 10403045515)) (node (lf 6778298373) (lf 3391829) (lf 6778298373) (lf 6778298373)) (lf 69823216705583) (lf 104576584825608357357895706)) (node (node (lf 113810124972175) (lf 141304359002337) (lf 113810124972175) (lf 113810124972175)) (node (lf 32438747488267) (lf 3309941) (lf 32438747488267) (lf 32438747488267)) (lf 125908377247941) (lf 122609976598687)) (node (node (lf 47830836387863) (lf 3293463) (lf 47830836387863) (lf 47830836387863)) (lf 864788446912512144) (lf 12175328519692063694858) (lf 8255266891))) (node (node (node (lf 40133315338245) (lf 2007157) (lf 40133315338245) (lf 40133315338245)) (node (lf 10478164998020038557708) (lf 3350935) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 864792845495894168) (lf 16443449557)) (node (node (lf 42332338626565) (lf 68727732084797) (lf 42332338626565) (lf 42332338626565)) (node (lf 30239724199943) (lf 3293535) (lf 30239724199943) (lf 30239724199943)) (lf 140200686117023) (lf 68725718556701)) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 7315169293) (lf 3187075) (lf 7315169293) (lf 7315169293)) (lf 56630687883271) (lf 141302345474265)) (node (node (lf 118209782210711) (lf 3440925) (lf 118209782210711) (lf 118209782210711)) (lf 3825639445) (lf 51132458639373) (lf 7315742797))))))
set_option maxRecDepth 524288 in
private def p700462 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35765ba8aa69a8f03b469ac291175906d65da8469036925ee0038d47151d06d65da8d351aba06d4080897a9ac701cc6afc13503112fa626584cf14a72fa45d9497b975a1c6c0828bb8836b04040da422b8e6a25020dacbbd17822eac37083ff0896006c0cf8bad036a27344bd8a531abe1c5c334877916162c344cc899b138e2a2422883ef0956147c26484cd099e2ebc5e181f50ec20b2c115812900da06226b0c0730b5a01340c44d5f87fe006c0da89cd12f6294c4bc8bad177a2f045d586e10896067c0768bb901e6001c01f8d5f08a22ebc1f784cd0ef212ac6584d5f9abe19ec38e4d5f846602a40078253051135765da84671761356e4c18a809ab306246abccb90ee9336e66d81b89aab34344e04d5387de263c52e4d5185560ab4024800712f225f44bd897f139a27640dc865f03d9353e66981b89a9b2c146a5cb9d158d352602383309a8f2dfc4bc4d45973a2a026a1c69703d935063bc8d3f98c221ba69ecc610ef134ee4cc8b5110e534e641288709a47348c04b819c9a6b2ed42348d349a6f195c5dd4d3597522eac0cf8bb50896119c62a8bb1015e08cc33d86a70cd1315e04b8c569a6734b46424d3182ae003a64dc099193534be4c18b049a5b19ec3344d2b99c6147a694c99b161a1de24aac95512ae1f0c5ed4d27875621bc692ca47173a2d2a691c199033a054462b4d2187a20f745d98bbf1a3f209c4354bdd97ba2eea68ec1890752346e64e89c090fb21f45df487790ee2efa68ccb7913d72c3c4f54d1783be31d428e4d159712344e58089f69a2304e40c44d0f950234365ce8a069a1704a40a4819907aa2eca684c9a3138133a61278ce90cc90c2e5d8830b1765212e40b884b0c762eea683c2f5074534164c080069a070624680cc770a3133fe27984f907ed2fee1d48bfb074533f64b5887c90f7213c43d4cfb8faa23a2673c007049e339c4c04cf9930200fc0034cf79082211c3cc4cbb99761dda4fcc98f13f133d60ee82af0842085257acaf50e0d33ce5b38ad699e310ac10a4cef958e2e7455145038a0621341e34ced811a0852650c845194133ae426887a99d32b5c673cb6713e52df65bf8b7c99cb1484671cc7f0ef1338663f852099bf2c3c5444cdd94a60fba569c40d0cee06ec4e6897b14a62b4c1f782470cc9336e4e88cd997e6001a506c99b1419335e3ae884b0ca9335626981e5055d334e33289cd16fe2b4a668c22d087608ca421c84910861e6205ac0b51761333e5c18afa999b31dc28f4ccb8a46332663c8872998f076410a4cc592461d92661c51f198331dc0c44cbf8d661aac1634cbd8ef232ee0c48cb9961632de5a989c6996b0624659c52318ef31dc4e34cb19622147c657c99f151532b603a82f5042a32ae19989e9145b2d4c5164ca9992a1de2653c97b15a61992603cb0d180e244a652c80b1947318c4374ca1907e1e62646c727191a2efa64fcb05193b2e745234c9b814a003a64cc9f316ce295a64bc6670e393256630887299272d4c5a84c91842a323e6388b08991b1ce439b8bc31776212c4ab4c8b9776212c5df4c89858e0b240ab8200990f103448a4c5398a62452642c22f046601641014c838a3a32063b98c7f951231f65878b0c98f7147c63ccb5118ef2d4c5434c75842a31ce5428c7196ea279a131c263175a08d40cf80ed051131be3a9895512b21f9c47b4c6d96ae0ccc518c99f146131ae5c68983973a2e6a0d5c8d70dba093c4f9898314ae2b5c1f781ab0cc931a635c822e98cf2e445c740a7814e2eda632c87318c71dbc630cb5116a62c2a62fc9551785317639387350592057c5dd4c5b8cf63166350866898af028c0074c558896119c628822a98a72e3c5c88a8298a302bc5d84c4f8ae618da626c5730b4d27be4f78b7f1399312e26484db175e05741654c498aae170a623c4bd0a3d311608c880b1771310e3ab885d02c21972616c817104a30b41e24509840e16ba281c5030a1131065e685ed01d20f2261fc70b0cd130f63ab885d12ad30ee28188ed12a930e60ec819f040e30de1158baa986b214c47589528a1314241fb4c33899a1462618c1a1034a2fd2617c53f0a762fd60038bf50cc930b60b08bba985712d425483ee985305640a9800e984f04a40b082ad0e8e2eea612c35f027a0ea2611c3db10f9308642988590f31307e44088ce983b0e2460dca0114832d4c5204c198b8617042aa85570f3216540074c1797ca170c2e087810aa61aa43344c15922a233c5c78b9116e1304e01e800e89fb13f45d94c118ee2303e3068c0d960e2af65c88abc981705840cb4c099406301e5878b96980b21ec5df4c0386a20e22600cb1b0f212ffe1a983a897c71be45f18bdf15a62ff65bf8b5897f71ee41834bf98f3a1e941c64bf7800e262c4c44bf595b22fce5a3898492a325445e14bf188da11cc1fb4bef90862eca5f6cb0717d72e444fe4be9909a2f0a5f3c5c10b86154c2aa86690b22155c2c98799001e17940754be58d6e1af43344be38dce1bcc3324be18df21de25efc66f111d2f762f0861c97b7111c0fa88c097b31a3420d889a97a711a45e980b517550c3e5d8830f17652f5e2ab865517ab178c0074bd38896119c1a5c34b17612f462c585590cd12f3e2aa861e979b038c2f64bcb8caa197407185ea9793202c4394bc7919e231421388b0978b16bc2d280470b11) (ReplayFast.packedGroup 6 0x3426684863c9c07228444f85870cca380c54d4ec388ee06fc1194ec1910622045634ebf92d230fc3c24eb982563ae24cdc9c90666266c5174ebd9106069475dc2171a32233a75cc0ef046e060406a89c1173a26ca75bc2f705ea2c6a32bc5e30cad3ad6435899316ae374c4cfc99f14a116ee30a81190226003c04d85930b753ace26d8eb182721d1c1574eaf8bc2195a756c58b0cad3aae0c0827f010e067c754c22d17553a9e4388ea5830e3a8e5aa8ea1961e272274fce991189264e4358b4d13262e3c74ec913122a3a6e46b88d51d33220c4428a5c9bd7035c6f54e978e1219a274acbe50f0d0b0e748806505853a4e0ce81191a62066a52eca5d07dd3a4616182c90d5a0802747c6f50ee93a3609b873919753a2e0438cba9d130e241c6835306ae0b4416a8d809d0f154c2aa86690f321aac3e74e858c2e16cc32c4e8388ce1482740c4671bed37162378dc49cff132426b8e7d85862eba4ccc18b138e26645438e329cf7132472e453382c6096428082c88a072ecc2818bc2890314dc5f884f30a6511fe24083f108fd39e610b8e77933e27b273ac239046e3642739c1df1c852d8e5bf8b6295b32b643324e719caa244a162c2c5175d39be1638bae9cdb25bc3c34e6b89b6311a734c993046a27f413d40b5816a2eaa733c1df0429382e4068e0a9a47348c5d74e659966062a731ca8b0b5e267c5564e6190fe1a3a72fc2cf06693976666818a9cb7386c0c54e598dda08ec13d4bd59bd62f5272bcac116a62e5272ac8d311aa35fa555c99b155532661f78c9904a1394e26c813b1ca333340c14e4f89b224fa726c6651c062872667c27f13fa264c4e1818a8a6b11b429a474d8cca1d346678ad49c9715c42d64e49901a391e29e860c9c8b11a46fb4e438cca2b645a381db130a001a677c63d19de16b2720c5710ade37e46f28ac9157a182271fc23b046e30ba71ec53d154b16bc3068abd154937e631d8df90c7938ee4c98b8f12290f1e15f82c1078d38e629b847519fe14ca71bc5cb0b8e15bc5fa491b92362f0271ac4bd1c67119c2914e318ade16b230fc61f177138be1e38bb29c5b25e40034e2b8a7a16ba6a2cd45075138a6005800d0179389e005800d0175389603684c91bed360e5d985011b05265e4cb89e7042d388e2998bb49c43147470fcc77030538760c28e1b933e272a553caa7132e27140c545078a0e2eca70ccaa30b4d385e09d8cb49c2b02b4050800e87870f0c5d94e13950e148a708c4d91c1936d64b78db49c1f195c32e87e90bd5383610b8c730a410f261e48bb299cf0abc15681db19cd26065b389809c17220448a4dcb8f9e1e624c3c9871b95382609d84d9198535566aa82ac9c0f07bc702c66513b2380e5c18ad496371e4458d80069ab714746ad8dfa9c031c9c3c14de3827613646814a258dd22354488498b8be6378a4c4c98b0b4e262429f8006931f263c5124d879b0e27826ffc3ef03de37f652a8b8313b137ee49f894111a62354563c8a1113e35fa4d1c1831382268c563863d0c7615c46fcc56f1bc937de66f818a9beb135c1564df38ade233c2d68df19afa2dda6f7c63b1a1306146848ac69bdb0c241f78a1d17062952117c22f046601646f5c029001d37a6225846708d22ec45d5823301530274054800e9bcf08bc5d547598eb21e0a6f2c5c70b9235fe33287911afe2b626f1c5390be21a3c43f89149bc31d6c4ab4ddf905221b26eec9571785376e25e85229bb3344426d8cdf9392337c2904dd78f7e16b26eac81309820e326e9c2f309ca0eaa6e8c35309be0ea25fec3550751275e4478bfd13ad373e61f88eb11661e626e6cbb10a6e14cc2788bf09b972c643c84b17962e1e426e4c7591775371e2b7863c9b8b11d41fb4dc389e209541634dc18b8e172c617453589ee14d26dfc2f10f9d36f627885309b7706640ce8151193536e638a86689b6f1ce426d82ac9b6b11a45da4db3813e02ac0074db1837636be4c589d29b5316240038a9b170625f26d3c66b0cd106d60768da6815f06d46d480ae9b5b147c253845107dd36ae04581889b5303b40cf8da7852204045d64a5d94ba19944c78adc9b4b261c6d1ca5907dd3686003814f12fa2e0c4de4d9f8aa206ec6cccd99152536761e78cea9b372f545dd4d99930e27425eac61f0c3a00bc5ea4d97826a15cc0c485a71b2b35744e24d9392b22f0a6c8cbf307dd02be5da8469015d302e1e68c0a9b1f334c0dd4d8d84b21292698c1511a61362e42a8bb29b13267c507498d800e263c4c64d878f22263c58e485790ae2f0a4bfc97f153536163e387989b07141c1fb4d8187de1e4452c8d7f968e2c626a2cd45148d35f64cc8aa89af720f45a2c987168935e6286876305952fce0038bf314b10f161e28bb2888f111c1004d6f84a60a2a057c1b5176a02bc6b74b519af221c2057cba9177a119c5d88b51175e03b46bb826f04da02bc6954b5197562ec45a88bbc9af323143da8bc6815f2eac05784d717660f340ce4d77833e34d25a8c0af033e03b41488d69175a2eec1378779161626645a88d73176635d641488709ae702bc6b8c3cd0325254e4a98bc2963726245808b1a97bb2f745dc4d6f977e2ea46b78c2398462ec26b7c467176935b66a58a8094a7136c26b8a529ad7282c566cb53159935a60af81949acf274c5808b5e832705740c94d659612)) (q (ReplayFast.packedGroup 6 0x2ef24b4cbbf177a25a45e0496d976a2f044b68bbc92cf2ed45de896f177d22ee5da8bbd12ce2f0a44cc9231175219e47d88988d93168410286c885d323ec43385150eda25da130c32305d1049e130817d0bde049a614cbb318522ea21f3c32302fa219c28a83e6824709842f7817d024522f66228ba890bf1884433892310bd16762d0859c8b3f18842cf4863924622f21c7c38f10ce18844314861871e219c491886098432f0c6108bb285d70c8c17546598cb22eea1e0c3c1176530665db8c1917712f2e2f78bcb177523de47d88f691e723ec49188f2979b18845e64865871e1884491886491f3248c47c495b92b62f0a61ecbc317662eec61e8bbc84bb098412e425b8526098412d4c3597662f0461a8bc2851b0a345d6428985122eb2145c28b17590a3e1478bac86cf0d9c5d9436586ca2eca1b4c36917650dae1c7836a923f247c5e0491992322f021dec3bd17650eee1dd8bb2866f0cdc5d8433986722ec219fc33f17610c365d9830d17610c7e191831e87630ec45d9431986322eca1d9c3b317650c5618a8bb0875f0ebc5d94321871e0c82189c31317610c461888bb0862f0c5c5d9433d867a2ec219dc33b1761144e1c782931246144a18ec323071e0c7218dc38f06460c6a101c29304050806102820083a7081413081d288fb0c8c102847c88f70c8c28a847a98772f0c5e08c3b176513e65da84f917850aee15d8bae8a4b14945da44f3976a13cc5e143b5876a2eca277cbb309de2ed227acbb509ea2eca160c2c1175d25264a48bc2857b0af45d742b7856e2eba294c5291769149e2938bb48a230e3c14989230a2a1442287c38f0a2a248c287450d97862ebc2868bb28a0f141c5d74505978614145d74501975e14045d944ff976a2ebc27f8bc289fb2ed427e8bc289f72ed45d784fb176513de5da84f7175d13c65da84f1175d195632a8bba8cbb19745dd4c43977a2f0c5d48bb318862eea2b1c563177115565dc8555176d2f5e5dc8bbb17ae2eda2afc55f1771154e5dc8553176d15862b08bb88ab7156c5db45579772155c5db45598ab22eda2aec55d176d159e2f785a10acd25c647d876d1246219c4b84c279752309c5d94c2d975230b45d9434f869e2ec2119c233175508c61188baa8a5b14b45da45bf8b7e2eda2dec5bd176d170e2e18bb68b8317045db45b98b722eda5e9cbb717a62ec2490c9211781247648e8bc08a6f14dc5da45318a622ed2297c52f176902f610285a1064602f22d9c5b3176d02865db80a1176102ce5db8ba901662ec2055cbb701562eaa112c225175508861108baa81632edc5d480b11755029e0538ba881472ea40518baa815b2edc0568bb0832306445d4434186822ec205ac0b5176d02965d880a5175102665d48099176102de191820502fa02da05cc17d040a168405c43e3871e219c0be832307c50f861918515071e219c1f042ed86460bb223fc3230a2a081423f460f8c1e2ee2308c6111771179e2f38bba8bcb17945dc45eb8bde17aa620c62118822eca2f6c6210bd917a631085ef0bd1178e5dc85e3177502ee0be85a1064602ea092c2610bde049208fc26102fa047a090c5ef02fa04820b9c62102fa0a4c0b94171871e0a4c0be817082eb0e3c310817d02e905de1c7829302fa18840bb42c985922eba166c2cd175d0b2e1658bae832b06545d4419b83362ea232dc65b177515ae2f7856a83af09840eb41d5840a07520e8c261040a07422b4c5a10ad107f60fe8bae83ff07fc5d741f5975e07d45d5476b8c42248c149876a82f70e3c310829302f505e61c782930c4205f40bc43e5871e219c28a817d07c90f7e1c78515064605f41ef419983322ea20cbc197175106760ce8ba8823b2ee408e8bac82272ee40898ba882332ee408c8ba88e371c6c5d646138c262ee230ac61517711c2e5de870b17811c665e0871917591c4e5d68bc10e262ef261fcbc1187e2ef238bcbb90e2e2eb238acbb90e2a2f02384cbb90e122ef23bdc77b17791c3e5dc8bbd0e1e2f0238fc2610bde1db438f47218eda23ec13087208e232ee45d6871117791c7647d876d0bde1c72391c8fb04c21db42f787228ebb2f0c3ae8bba8ea32eec3a88bbc8ea72f0c3a98bbc8ec32f0c3b08bae8ecf1db414986210ecd33163b6862119891da63b6892305261da23afcbaf0ebe2eea3b1cbbb17861d8c5d7494b92962f0a15fc2bf175d1d6e5de8bc30eb62eba4bacbbd1b922eba3aacbaf0eaa2ef23c4c78917791e0e3c18bbc8f031e045de47878f0e2ef243cc879177d1c9647d82610bde1c924b9c8fb0a2a248c433897290ab23ec49185150eda25d21e9cbb3176a0f4c5df43cb87962ed21e8cbb517520f445d943d9976a2efc1ec8bb087bb2efc5d483dd17691d9642a885b0f310a463b282ca845b06fc1f98719112a0a34148868f01b2156c6d9800f04be07c41164ee7922a244c44288d707dd3b9623487791dc72334770cb091dbf2dd45b94edd9012202c38dcbc10e362ee276dc7390eed3b660c58187010e04dc1e542c7858e08c416580df1b653b5e0c58187010e04ec1e5cbb107962eca76ac6bf0d7219a2769c08b010e2edc361c6c317553b464768dc50a613b3e044818a92af23ac42889569d9b1b0c765c7870f121d4461f495992b21d7433449598cba256435786689d9310240dc4ec78272061a762c13b1ba1) (ReplayFast.packedGroup 6 0x3b545de4e279da62ef25e1cbb517862f047688baa92af2eec5e0895717852efe5d58bc1176e2ef47668bba97732eec5e08ecb177925665e1895917752ec65d68bab1d862ec25d4cbbf177a3afc5e046579772195c5dd45bb97522ee42dd8bb69b6b2efc6da8bbc90872efc4218bb29c2b2efc5da8e6d1779383e5db8e15176138067008bbc9b872eb45da8dc3175d37865dd8ead176d2f565dc8bd51775373e5db8bb91d0a2eea67bcbbb19ee2efa6e6cbb91d0e2eda2f7cbbb0bde383a650cbc319422efa117c22f175508161028e91175d0b0e10282c3175d360e6c18bae9b1b36345d74481976a2f0c2408bb09b932ebc5de8de117850f1e5d783c7176514ce5d98533175d14d65da8baf0a6a2ec26e2cbb51b9a2eba6d9cbb71b662eaa6decbb51b7a2eba6ddcbaf17723a4c5d44db9975637145da40a9975602a45d84d9d976a2f0c71c8baa8eb32ef45d787591775366e5dc8eaf1775362e5dc8e97177916865e08bbd1b9e2f0a191c3230b420814714417d864616840be8e269a672ef474a8bb685272eac1498d3294a7294c5df4d7997762f0c5d98d79175d35ce6cd8bb899372ea464d8bb098af2ea462b8baa9adf2ebc6b78bac97d32ea45d88dbb175d14565f48bbe815f1db428a80ae92ab2f0c5d58955175d21ee5df8bb310f62eea691cbab1a462ea2223c205088d302e5dd8bb11752302c5d94d7197562ecc5d88ba91ae62eba6b4cbbf17662f0c6ce8bb09a632ec45d98ba91ae22eba0c9cba91766064c5d74d2197762ea46b48bae9a172ed46908ba899ff2ee46dc8bc099fb2ea46988bae990b2eac1498c8499af2efc5e18cd7177533ae5df8d0b175131265dc8c49176d31be5da8cff178523ee5e188fb18de2ef265fccbf175d212e5e1884b177d33465e18bb319d62efa64bccd11755322e5df8bc119fa2ed2634cbab18d22ef2644cba9040a32245d74c4b9766312c5d44c5d975231745d74c558eda17bc47d8c968a07140c5df4c51975631545d4485790ae2eea42dcbbb10b62eca42ccbc310b22eca422cbbf108a2f0a424cbbf10922eca622cd8b177521465dd88511785214e5d9885317852fbe5f78bbe90832eec4208bbe907f2f0c41f8bbe91e323c45e148ef91de2f024a6c94d178523ae5e088eb17850a0e1418bac839307245d641cd839a2eb20e5c1cb175922ce4598bc2916b22d45e14255975a09545d7489191222f02449c8931781245e48b8bc085630ac45d742b5856a2eba159c2b3175d0efe1df8bb2916f22dc5e141fb83f62eba44ac895178123d647d892311e9097e149825e838b07145d541bd975606f45d641c1975607045d641bf975a06fc5d541c7838e2eaa0e1c1c3175507e60fc8baa97b72eac5ed8bae83e32eac0f88bae843308645d541f3975607cc5d74471976211c45d546518ca22eea326c64d177516462c88bb68b1b2edc2c68bba8b2f165c5dd485d97762ecc42e8bc2929f253c5e148ed978623b45e0450b9786142c5d7446f976a11bc5d5447997562ed423c8bb088eb2eac23a8bb488ef2eac23b8bb0843f087c5d5421b84362eaa111c22317552f9e5db8be717710b9e1738bb085cb0b945d84347868e2ec21a4c34917610d161a28bb0869b0d345d842e385c62ec2239cbb108e62ed2236cbb508da2ec25f8cbb117e22ed2611cbab18a22ea260bcbbf18462ea230dc61b1771164e2c98bb683ef07dc5d545958b2a2eda2cdc59b1775026e5db809b1751027e5db809f175502765d5809d1761025e5d580971751095e12b8bac84b309645d74253975a094c5d743b987722eca322c64517750ae615c8bae8c9f193c5dd46538ca62eea0a9cbb302a62ea20accbb302b22ea20adcbbb02b62ea20aacbbb02aa2ea20b6cbbb02da2eca0b3cbb302ce2eea0a8cba902a22eba0b1cbb302c62eba0b4cbb302d22eba0abcba902ae2eba0b5cbbb02d62eba0b2cbaf02ca2eea0aecbaf176605745d4470d977a1c345d646c1976e1b045d546bf97561afc5de48bf924622fa3abcbbd17861d5c5dd458b9776162c5db45e1977617845dc46438c862eea320c6411775191e3238bba8c9319245dd464b8c962eea5e8cbbb17a22eda2c7cbb70b1e2eea2ccc599177505865dd8bb302c22ea2423cbbb108e2efa5f2cc8b1785213e5dd8bbf109e2eca0b7cbbb176605bc5d7415f97762ea40af8bae909b2f0c5d9884d177d0ede1db8bb286870d0c5d8418f831e2ea21e6cbb317620f345d443cf97662efc1e78bb087b72efc5d883db175121d643a8bbe87ab2ecc5df83d517510f5e5da8ba907ae2ec2295c52b1769187630e8bb88c2f185c5dc46198c322ee25e7cbb7179e2ee24bbcbb9177a305c5db47858f0a2ef2114c2291755089e1138baa8d872edc3618bbc843b08745d546bb97561aec5db46b9977a1ae45d546b7977a1adc5db496f976e2f945de45b78b6e2eda2dac5b5176d16c62d88bb68d7b2ef435e8bb68d8f08143b686c68d8b1db42d086c482372eb45dc811b17510a1e1438bac850b0a145d6428185022eb208bcbad022e2ea20c6c18d175104465d68111175104565dc8115175925164a28bc28efb1df45de477f8efe2ef24a1c9431785251e4a38bc292bf2f0c5de895f178125865da8bc312c22f024aecbbf178625745e0496b977e2f044b58bb492cb2efc5e189651769258e5df8bc312c6))) (q (q (ReplayFast.packedGroup 6 0x364c24e88f69fbb19fc62c4fdb826e32ea7ecc28f051a00c40ea4e419c8218f27ebc029024928f619a8a3d172228a27eac453066533765bf8cdc987301b461c4e2d96fe38b27e9c4ff1b253f462a985b89f9f1cdc3998fcd8bbe33ce3328cf315653f2e5be89cc9f93396c5884fc7826e061a7e2c3570bbd2fce1d5835717e53f0e6f381d71f8308c40158de69f7f059432d4fbd89e213dc1fb4fb58b723ed42e04fb99f7218227ddc8ed12a53ee66f28fb785aa0cd27dac02f0ad53ece39c84e9026e0ab27d8c28f051a00c44914faf88960d327d6ca851f572dd45154fa986220fda7d3c89b123d3e962e085c30f8a1ebc3cc4fa38e4e2fb2526cb5314993e8631d8f9f8b8a18727cec4d90e6a3e6e6d2851e9f3317843f94f9782520e7c32d8727127d3bd64ae8ef49f2b09541464f9399ee3e4609d8f8f8e6a3e3678a81869f1718d47c4c5f10b4d106620c87ad05dd3e162778f849f0f17ac32c4f8589ea0fda7c1c4fd1c5d12661e18e2f09320db27c0c0df051d3dfe4508a5c9efb097473e4deb80ae37aa702ce0503d93dee49c8f7991fa23227bbc4ef0a593dd63458d349ee701642244f7187de239c52b8b6717093dbe09c863a9edb201c4374f6b8a1a0f227b4c7c7063d3d9e0438f6583163d8e75188709ec32c0450b4c2d904e30b27afc21506660764178806a9ebb20343d189149eb7213c43c4f599192249c4884f57811a085410b8335119a233c219869d034a0b545f18e071eab1cac3b94f538b1e19627a8cb0f161a1dca7a7c5bd0b8219f42b54f4d8c2216f27a5cbe50cb93d2646a89129e8f1d8c32e4f458ec6196a7a1c4d90a3d33e65b38cf89e83023419a88711e7f28ac5ba8b4e9e77178478fc59b0f3136b65838cc1972228f25f9c3551d6d2aa639a858f1e15074634581d0951707d47374a5183ea0b1a4f3c8d1123d272e6608e82930b272c4c2806d1e3d26164f3887d12d2272c43c895d07f20fc477487c714a2224c17287b1069e112c23b81051516022403d806f0ab236b45a989c7030e04a44c2884f064204dc006858f0b821b1c3af85ee95173c7c4e5c87d10f2279c4b4895d14a2224c1728f3b0f6214e479f884f0e6a1ddc5888b0b151a2d4c54589ed1552272c1a784770112365c2d3856f1e81272e43e896913ce21e44ae8a511e763cfc42787350eee2c2c5a98aa916222a344e589ed15160b9444987b10ac614e41fc806d1b2e32ec2d381390ade3d041a3805b17e602e4007871b037e3cb27a0c3f9089611dc2908e6d04293cfe43e896913ce21e44ae8a5105ca224c3c9879507e20fcc26c8f4100da3c6c1a3844b1e7d3d0626c8f3b05ca224c3ca83f3069e112c23b80891e7f37dc080871b1db1294640b8cf710861cd426c813b0eee32ec5888a8d00da29447748f3d85e20eaa79dc89305ca15543d84f39823a003a79bc5390c2d3c5e39a8f14993f1ddc64f83a2930b1cd40978777000e2c444c28a8d168e2a2c52c8f170a413c7e43e895d12d2279c1fc8f1e9e6b01b472280b49e672c443bc4f31933e2e9a78fcdad020a3c7a4e4c9c9071a2c3c5214f2f9a6a03641464f2d84a60a32116c6c104593cae44788ca9e532ef43c04f278e263c965de87889e4704ec0c34f21996e061a78fcb53138e062a78eccf710823c4a78dc05b06413c6638c86689b5b2a1c58587770ef21cc439586ef0cca2b6c5808a5b1b5a3c5e26784d507dd36b66d685209e2b271c5a98b0b0eed3c4e4498e949e1f205c6024bf389722fca743c07f1b212fce28f8101099e13540c3818b07de04d4097807f17e5279e60b8f0f014a326c743895d13ce132426c84db18520efc06d8be89e2312e429149e79e1e308c4b484690a422a245878b0d0eee3c3c611806d12d211a42908a8516ea279c10a81d912ba21e41f883f30e4e1cd439c884f02be143c1654f0f9d0e3ba2786c4c909b2136c0ae8e2e9e071c9c39a873902be196a743cc1707e225a44ae8f0300da02646118339067e11a443c87c70642213c421873511263a1a785c7350e72057c7834f098d422f2a781cf0310f13c1e39387350cb93c0e78183f10f8e0c84030819a9e0b1b843b94f0390f20ef40cd4f018222045c0074e4f906e393a77fc4d70a3d3bf639a84d919c13bee23b8ef9837e30da670cce10eed3bde4cf83aa9deb32846024ef38d0234d2778c6e11a693bbe12982c89ddb11a4775c77918ff31fc2914bc188d22f02774c34908220d3276ec96910f93b6647c891e9daf163c32e4ed58136066a769c89f12813b463d88798965b2d4c59687c0975f183429d8bae9d9b15b42d64c2b97e630aa765c56d00d53b0e3f28b4d17222cd275fca0115832d4c5604b7396e62dd45d04eaf94b230aa756c89f12713a5e07681969d2b23e448c4e939852066a748c0bf001d39b62678e6c9d0f1ddc5888a8d13da085c742c19f083939b626a84db1bfd29565c18a5507dd37f60f68dfd07dd36965448bed98fa1dda5e0cce30a392eee39a8776976f1de45f6827e976720443c88ac7163209046d24baf8c1a182429e8de4975b25746b44bab99ee21da491c41b0d1a07523b6c0ed020a040438d828e8ecb388c29b84ef17e118865dd876517650a4649186210eda0a445d7422d976e2eb45d5822d178138e676e8bac976b3b645da42c7976e2eac1638bae9c533b5c5da4bbd9756) (ReplayFast.packedGroup 6 0x1f0659787c095d32cc43e04ae796561f02572cb290f811ea658f87a895c72c943d44ae196461ea256fcb270f512b7659087a88f232c743c84ad7962a1e4256acb130f211b7e57686de94e72bbc36f4a7195d61b7a34fcae70d3d29be574869e94db2b9434f4a6b95c61a7a33ccadf0cf129a657086788ccb2b743324a6795ae1992532cad50cc9125e537849694c729cc24b4a6194e2125a52fca6d092d10d6535843494af29a421a49b994ce10d24dbca650869103e531840e936b297c20749b394c2103a1f7ca5707dd03564dc80d4935326dc06a49a7936a03524d2c9b301a901564d480549343269c02a499d934a01524cac9a100a9009e4ce802693232644013497d932a009a003c97d000d05e65f8853682ef05e40068176a16742cc27f4f9787363e5a52cc80d14b138362348e0ca0e71cdc839505f901e417a708c0891c21365e0398d969d8b20dc7624c27984e05727f9c0cd1fe53f7e3528fde9f9f1b4c7e74e97820a3a5a62ec73918b92f4e2338bd299d704e46754c4b89b2312a6fac1371be9446639a8e0098a311a46284c2589ba309288bc467119d44564b690d8a22725846ce511192c212023b2c3cb0ec9443e4ae887c977f25b45df510d823634826bcc16f1af1442e1e7887c982f257460b5109822235ba764c0211d91074601c81d0888f1acc223510789f60f12882cd230226315a87cc46f09ee43e2881c25515171d845454fd38e4e1cd47e951019b66306287fc169001d43f635d85b89e73045479c50fb838219a287cc1f3089143de251828ea1eb040437c9084a1e71c5c33450f19d32233a877c4fb02de38ba876cd35051e06f4875c253001d43a60df8d34a1cf05940074a2b8cf61c824e3c46b0316271c4e28b5316ea27a45858b77145608543bc8777119a0ccc37886e50e62228c0278e06a1cb35dc10b50e391fa24f2870c5e30cb1437e1798e06a1bb221446450db839634d286ccbbd177142ce2648c6f055a06fc85950d785e60cca86acf2521a7362c35c87510f0d43468358fc6a19f1b047e850cd8aa619a2865c8ed123543264b79002a18f0b4c1c34e439cce390c10a50c580ae05c400580b69ff312b47fc50c386a6296a860ce2f01c20db285fc2d1066942f60ef8733055d42ee0f382aea17322844a050b785de0d2285ac1d9055d42ce11a828ca16301b40c150af8d2219a2856c4790a6d42ae2e286089303001c4c08b84a1531a8c2de4a0f958e23324fed05d214127b64fd8773047208dc5838b1117222a344fe8a0f13da09fc15782072129429e4b785bea14b097c14650a392de1e22850cac71bf62dcc4664b9b81020b4c51e49fb84f60ab468689fa94b314f47058e570c19281e274877314b22c1444f883313cb2e745cd49e393ca278c5c88b9d13fa281c84fc1a104fd42762b985aca1371cdc3bb50998f0e1c3484bc7530cd1425610a821703ba076c0d181a11b2137063048dc10c19424e29d85aea123228c4664b9b97362502847d08b0232044c614908d98ae066a845c19d0332054c62b5089859e00f2773cd8b0c312e3e04d80a70b6e003c08986188357085c0d5893e96331e143c48b0d8d421daa52cc7390df21dcc5838b0d17222c3c5c78b79122a244c440888311aa234c563879116322d1c52c8ee7210f115c4664fef8e723fba842cff10315420e250836ca10325fc2a28e02a0ff04e483ec737197541ee09c873720c941e636187871fea1aa42dc50778bba07b455989db96ce276a83ac2ad046a0a22839c1010df2355c7634aaf96fe2aba838cbbd200541be045810520db062c835ccb91db541a60b3800ea0cf0274186834ca0cb1bd4831c77520c332e40c3505f91020b541c687a9147e2dd4590505d86ae234c416893f1e620ea282dc5570b79416644f88cc92ff1e442c3897f1629415e54f8b011445415617b82f31b01414e27a831ea0a315b42de504f8dea1de2549cb47152541366e98e88a09716f41a48ee90aae0bba824c0d904bd25ee4bd854e9fe704e40988ff30bbd411e004800d024234d2822c0870315410e354859c9b7f22746df50418d421b1a81fc8d112252b6e56d8664a07b221448a503b8eae197281cc43708fa0fcc28950378c12172c2e48b1aa06b115c819c1dd042940c674c8914a05f14dc6dc84f11c4540b62de85c10cfa40ae35d8668a0533ef42965027837a0a2280dc537203636e2149cc55052540960948e2e9dcf3b9c25884c307dd408e4ba8f6182d619724e9cf6113a525e610a8e67042e07740ed800712f225f45bf8b83139a2d9445888c9110a220c0dd50218c1218342e485cb0a7a14fc58d501f8f4e0cd280ec5df11a6243280dc4ef1c4540665f589c293ef09441b189f7160228da80bc087030140565628a45951a2912809c389202333044e1500f85aa28f2806c2f70665402e0ce819b01ae0494004817aa013015c0bd4a3d947a0e32523cb9d148e2fce5f983a8940f281c52382ad07520eac11b83571d6d401e3c487870e1a40163aa8668a0071e243c3870d20031d443344fff8cea008c0dd4ffd8db61b4c1544ffb895e3fe61a983889fef0b446ea4a5b94b60fba7fac5b90b8601742cf4ff3931a2ae27f8ccb90ef13fbe0828d571f8d3fb66ab8fe29fd704ec39a8fe99aae06127f3c1bf1bcd3f962c585b89fc704140c54fe1827632ea7efc6a112a2)) (q (ReplayFast.packedGroup 6 0x474c8fc8eeaa3f732bc29151f988d2119c6118dbaa3ef12ec25c871aa3eb02c40ce51f38aaa32828f8c6670e4147be5f28878a3db12ec2338c1f119a233c5f9888323d62d1456c51eb8f6a20e48f4c7fd0fb6244a8f3c08d042a0ccc21782f7116147868f086e123a621f44b1895d0ef212ec5888caf1c663bfc8f151e5909a21e28f1c19d0332054c64d51e18dc2474c08d81190c2621f44b191e10e4e1cdc5f291770cb5478643e896310f221348eed1dd0ee5477e25c8c811c65477658891d9995e476a281c03f097221f44b1895d0e6e1dcc5838b1116162fac6608caf1afa09ec13f8237047238cc04c91d923b621340ac830d1c5e0f0c281849909920d441fc84770fa214741a28451059e368c1c58cd9101e00547258986a3b712e477f51d9978206840d184d31b21475e5f9808523ab0b4c19a51d392ca21f28e8cea908ea075a8e7cd8b0ea6473635c878693c727ec4f18237239708e484a51c99526368a8e3c80910dd471645d8480a38722ec79251c181163d928dfc6670cfa46f63b58782a3772adc51b4ead97ee46e460088d51d5946e64c68ab90bb946de58b857d163946d627e8c211c5d46ce79287850f121d4c33e86c8a363154c4b791af8cd21d4c3c051ad811216ba8d5c06100be11227b9c05b1ee546a62e0800f0b2619a28aac05722a9469e1df83c50f8e217a8d2c06d0b5e026a8d1c0891ec946862c58de10d4216fa3f2d19f16d6300445887f906ae233476f87e4a33f208c40e8c00a33b23b448e519b8de61b9c3325199919e231422b8f7ea32f155430b4dcf9b6603746e7519582da027c2c78b7ea327021c83651918012003408f5173a2e61dda8c7c009001a047c0ad80990335463608c8113001d462e0b6830d1c5d462643691879d1246165228b56a307215c4288798a30316e42e086111bd6373a8bfc387070a03d42568d90a2fb1dcc5888d8922f70ab41578237047207746c8517980da067289ec80505aa44f28bbc15b02aa003a8bac77522e73184438517197ee263460088dd0cc945be4b78780a2db20f458b8b42a2d71ce43ba51698ce6154289ac61d0bc644c47088e0f226a446a59bc6550cba178c7078b36a2cf19a48b2c7151739458e56c866519b227840958237030e270468682ad0552139c0f651618ff2457e40e886ea2bb062c0c480f101fa04c466c42579a6a0a3c0df825707ed456e3c491210f0d45660cc819d0c96455e0ad81550c364556017800ea2a706640ce815b02aa4546053800ea29f06640ce81551935453609b914b90e245267518188a28f1d4432386690cfa185a8a2cd850c3d450e30f8d730f5e016c1a351418c86162c896513f9002220489ec86b15ba2d3a89dc6431e9944e607d81a10302406413f51318c3a44c430e8bdd0bc625bc60c4d85869e0d343d78d84a26f003c3cc86a70f8e01aa898c6470c861fa430f8d730aaa154c2db80590f3219a43e186b4a25f44bc89891350caa162c6c5861d0c2e035c01a800ea26b44c4322896f17ae16fa898c063226144be3a88649225d44ce2a98616a26325bc2e050a7a14e163c2c5912f01ba003c4b78c48a25f362c896d0cd0c2d429e32c8611214d44ae6d980dd0cb61dec6e7512991022432531c4b111ae298a893c8a11199449656d8ad918020b6466c51238c3a196c890c7511b15447e6c5911d8cd2158430f511b9c22197432d858f0b16178c0078d8b2057155c30f4e118ea2362c682c669173b154c30f4b918aae186c30f86450e4219ec2df4b838c222e0659d85c296ff19645bac611167616fa5b3cf4d0cb12d6e2f1800f16a706f461b82330d4e43cc3348b478cfa187a59ec06106992cde3228649166e2f5c2de4b3b8d8240aa59bc0610b1e2cdc59cc5550b792cde2f087990b8216f43e78553166b1a943344b338aa61b042df4b318c3618742a98720965f071c3344b2b82da38bc034865c965304048424b2797e214b2592c5e316412c8e1e28b210fe2178c1b64b218c3a196c32c86a921e52c0673b8e1b16012c7e4f58ea1160331f410a818905421dda53fc4691c21275653f89d4943329fc50c4a3994fe28e24f0ca7f13c12b6e5808ada95ff2c0457f4ab796022ada54fcb01153d2a565808a9493772c044dd49b1960226c24efcb0113bd2ad65a38ab4953b2d1c54e4a15968e28524d7cb47135d28d65a38a3494432d1c5104b1796ce2c5a533cb6714cd0fbe5b383ee963b2d9c6824a9196ce2a42509cb671425287e5b38a1e95af2e0c56b4a6597062992003cb83000d2c3e5c18b8095e72e0c5ad4ad597062bca558cb83156127c65c189f0939f2e0c4e74a9996fe2b52546cb7f1531286e5bf8a1a886b2a3421a440f951a103a06aca8d01a9009e5468026940b2a34502469f961e1a7a534cb0f14d126a658789a880ab2c3c02a4ac3961e2b0a567cb0f159d280e5878a0295df2d4c5774ae196a62b824d0cb5313412b9e5ba8ae695bb2dd456e4a6d96ea29b24dbcb75136d26ce5ba89b2933b2dd44ce497d96ea25f258acb9116291ea65c887a88dbf2e4436f4679972219e224bcb91092d26d65c889b4934f2e444d3499197222642575cb9d15d52b965ce8ae494e32e745384a6b973a29aa52fcb9d14bd26965ce89a4932b2e744ca47e5966e1f9258acb350fc92c4e59d87e495df2ce43f24aed967a1f92575cb330fc9) (q (ReplayFast.packedGroup 6 0x6ae4f691f50356140c4f68ce722a6052464584e90e721be43b98b111b1239dc1568239046e067403680b308d64252910c4e90e721be43b98b111b120abc0ed90bd160e2fac9108107246d06ae28189ed19ce454c41b814909d21ce40ce819900da026c05980b102f611ac43e80bf01c625ac30e86e121e61dcc3488b11160a362473b8983055a33d40d54b91972245da673c5030e7227b49198ce6a47b20dc0a484e90e72476c5408d0d193a260c6db82af07520eac6e88e4f12821b7434e804f06ae10bc47381ed13c22e2a919c19d0332026c059817b2406038c544861d18fa3c12878c24f0b0e2a744fa4ce7a2a627b64f6924d19ce27b428190f101da046c08c918d185249149198edd0972136c234851d150a3b7c5418beb247a3964921523399ce3d6a534c2ad055e08ec11b823903b607744c690951d3219941038a68a1e327b4673908b08d2140c92a874724a2136c25c851d15022a14686898318e23b7c91992311dba48f43fe880f24b60ab4157823b04720774878525b8e8e136c0948145027e065c66c8bf700da486c4188c0094d31bfc534523d8e8e136c234851d15062a045428c671a1a31c491992292492199491e9259827e495e11b82aca4ab339c929c1610331494638891e3211e06740cc832322aa187a927c9e116d9339e4f68ce7249b259c43e523f8ea2362c8a351598f0a184c69b4ce78a06456441b81490e8e13a467380ed0236463425c91db007e2a0c5408a871982343464e8983055a0abc1d48dd10756393c76989410dba08dc34e8357085e48fc70281ed13b22c3c0038ad711ce150416f8bf915c3203c570523fa3b62a146388469247e48c44c088e699cf45644f68503106e05242748ce7033a01b4611846724062a045428c9d1f560cd416982d517e5339e41b81490e8e13a4234852115022a146868c9d130631c415682af075237441d58e4f1da61b740ed81dd06aa339c918909517ee0234511830699cf11a42908a811a1a0ab411a871119ce0a2c041819f1c19492e23484bd0a3a2a146388d5d1dbe48c446788cd224e220c440889f1ab620b492551598a0627b48ac80ed023604648c691db22ee2a149228edf08d2449c76e923fa3b62a0c5f584b91cb248fa925cc01152a2a7c2a88bc4a4931bb47a452478e7e1d1427484bd0a3a2a045428edf119e233445189271d823a6411c836114bd491604b819aa47f476c5428edf15062fac25c8469247e490e3fe880f141e069437f827ea483233c76088cca2b3456443c523fa3b62a146388a8318ce330425c9229245e199491ec4692462263403b8e42a46306840418216a45f0d5407a8388a453220c37f891493db48a44f68113231a48c40ac908d245e00fc08d80ed0a061ce43bb8b0716122fac9199237191548ee447855124732a545af52378df2131413d827f047648d611b8c30a467077c2b788a114d948c691789ed231a00fc08d8503106e052427487390eee2c445858b05161236245668983055a0abc31e863b128224fc11d8239046e1a742b887df114646e42ee8ab313b62c5c53383ef03da0b7c0d2888708c612fc4d9522fa45227b48c6803f0236044c08c80ed22ee42347ad922d8a06322c503c4e90e721be42628a070ee61ff44078b07160a2fac4c1827f04f606840d28237245726346fd88330f2148a64f6811b0a063e6e39c84db09723e6a913c7d507114896231921f8346085a90dc941127e37ec45188d7034a486c6d149ed93da066290dc463042d45f65798a9aa0eb32bc9014ad38012002c0bd49eda43e486c2818c8b0e7204a43bb8b111b122c2c5668b05130648940a9921718522c2476f89ed098a0674569802b20e927b639c81290eee2c446c48b0b159a2c144c19225185200440a9921716123b7c5838c6713da2b4e0a98129033a478c8aa846b0c3623342e289330c7527b673b8d890e720ab415790bd03b6077456986f9047608e48be89ed1d392b4e0ce8ad323c5489641b84e90c7a18ec49f82ad0ae215cc2e280d10db61f7c30d861d0bba46e43418ab300222c5c3cd8568a43f140c26d81290e721ddc5888caf1b1236dc11a921f1852147c25c91f70516488e01c861ea43f1ce43bb8b11195e3bfc8ed91f7051d486e90d8c8b02aa485c8bb801102c2056c0948503243e13a439c87731622362415782ad16123b7c73b90bd03ba48840ce914f15a701b4235821715a6233a910c4e90e721dcc5888d89055e07740ed90bd055a13145038239047645f44f6ce9908c6068c207837f13d9487e370921d9ae6067290dc1610a0613a40aa8739242e11a42908a8918fa1dcc370861d0c9621e290cc85510f9485e62b819ca41f336437886e515b1140e281887d12c6485c9078119231a33f476a4ed797ca1d8c76b52178a06474c907811b0232463404d887d12ba1be40cd84b9185245dc77f873719014856169838ca16f3ba485b52138ac219a2908c1bb042147be8f388cca3c30ccc6df88cc8a07478428191ef12c647f63ad8784a3df483c887850323a6046c25c86f923f9140e8e9920f0236463408980ed23de140c43e89630df22572907d1e10c3a187c0cc80e322aa0672906c589153e2daa905c55103de278454b520987ea0c7a903c4cd09a648166a98b6d1161480e26b8e82a403057c7a251e1a3a647dc8f086e123fa47fe4b1887ca3fb) (ReplayFast.packedGroup 6 0x20fc09d82db25354ab63fe898685b704ec25d806d00e601fc16d86e10ef22c446578e1b2526061c955c0f117ed0b6e09d84bb102e451430e861f089617143d7852306922a0454382f1193a352c65b83a70c72061c1bc857105b54aa61418c36a54f1fb4952cbd9123d4a8e3bc87770dc21cd45ee52a19e863e745448bdd253f31f43708778a537062494d8cbca53b062c842929b938a1b8494ccd5d252f187c94ac5390b5d4a466d18a1505c10b6e25d9295252203f40c58e5d138613442658cc107120e341ab82db05be3602948d2950976404c9488133031232f44e28cb70dca1bc46ae8a8725262b6c2bb85aca52b12ec809807300fe4a42809c12d20254a4625d8bf719b24a4c5448c7d0ef21ddc37286f125221cbc56c501381e20d548098186a52312ec0038b1d1c5a2fdc57d8b85151e4a4c5428a891aba31f43bc86e50de21d3c34a869325221692949c51f0a461084265845d14b54a462a8878d11021e9c4628b711982319c1c2890f06a623a2947c0071c5a2a6c54785890f16227c8b488c4a51b001c50e528b983e233c6009289952a45a2943c79f0aa14a160df83f6a50715bc6bf52818bca003a939c1ab24e6474c93f81ab24e6474c76d8b0b159a2c4470d873910f2205c4278bef20fe3dbc09c806d0112022c2e2818708f203b46c2861aa4ff3b6c58289831622362439c81371d1a13a47d990d100da0224045807300fe0abc11a810101e211e458e800703b227cc4ec8231186e0704362869103da0fb4451824f127a23543b652798dc2185a939c1ab24e63b6c5888caf09b649c429084b3094e114493c8da2a4e706ac93991e4a4fb1ecc5e2527b8de21ccc56d527996222c2c70d8d7d1ac2457403f8cd924ef04ac93ac0f1030d49ce8878503826e12ec77f8a87151232dc63e8fc70312140c3bc52719db6136c658526f8bc6196a936c699116149ae5208a868a071ddc37286f101e203f4039873317e906ae0d5850324c149a62f188470b1a1962913c93f244e2502933cc810a4549866dd809b014e463467e819899cf163c673525f8eaa1e1a531c4fb1c45140e5318503249947e6388861e8a0706ac8828dbb00da140c8fc925f02ba066408d918d24c212e401f8523150a31c47d58edf042a0ccc4669127085e227c931c1ef061228844ee525f8a0613640d591f9220a298c6dd806d0a4238345418a85198231c47d58edf042a497c076811b0226463425c9225034a326c01f88cd066a233c89388a3113e0b540f78e8913b22bcc56b87fd111d497e5428edf1502327428184d9035647e40cc8edd17d204a467e815f183e004441b8bf2a3eb041c84f4a63835647d46dd8a6302ba13ec0cc8113231a016c02c8e2f077e39f45f78d4d893e0db2531c1ab220a36ec281806d1a9a044c64d846b231a00fc08d8a630e6a1ddc5888b0b146239dc6be8335066648c410a82170b5e38c416a82f3034a482a531c503035644148fa8dbb00da3534076811b1bd6044c64d918d007e0174931846b19ee21043cd925f160e2c445848c7d17d633045188e771dbe0ccc9188215244a085c467912724ce0bcc0d281ef13b22bcc0038a55111e08fc1aa84df14c5497e28181ab220a47d46dd806d1a9a03b408d8deb0226326c8c6803f00ba498c67b879b1082205c2358f5524be27fc51f8ba124ce2dec5bb8a311cee35f41999231042a489410b82f3034a381c39888a10d3625042d584df23921542933c46b119a233c893887f24ca13144b58e2309e23a52932c89f114649747448ac715b60d5c3fe8b5f07060b44447525f88d631c47d58edf24bd498e2358c051e0e25ac37c84c51d7a1dcc5838b1116122fac5188e771dbe09ec1999231042a2334893843103de381c4ec823f000d35366dd910517d20664191812902be455439a88370c36187c2e286e10c7635343b751f58a0606ac88291f923ea046c8c684b9007e49840468523150a2a246388fab1dbe31f492f52618356044c64d8dbaa20b44146dd525fa44a3d5a7aac6e71ea949760d286f304fd496e5078adb06ae288c18383a4a3eb06ac8fa815d033147d60d5850323f2066477e815e9f031b947a449ed8bc633dc2aa861a835706ac92689ed1f023b548fa52559802490e4188ed2a3eb27b490c8f818a06136c4f68f810236463425c91db007e2a045428d0d193a352c4c191f50e8e052441b82af055a250476983ab0752374434e823b046e0d5c31e85871c0625fc54d8aa1110e001c4f082df2486494621781eca48711a40ee81a5136629528fad18d013604648e5d17703353e064f691f513da06ac7c08edd097a140c26d8469033a1474036809b014e2a04542800f1a1a31c405f91530e8e05248e582aca47b449419a523781c646a27c0c71122a606740cc809b1f0205ea916c8d7127d06ae4f681ab245a3b5608c918d18523b52919c87917de3062913cac70fc2489a916c9ed035648660ce8199140f029c61441ab93da06ac08d81190226463404d8a0724324234031805f16662cec8e8d1d10461486650381ab231a00fc08d80ed2459281e4f681ab231a026c01f811b023203b42818a072466486491e5233a31a026c08c9177217b163c5bf8ce7967233da503d1db151231f45408983193a343427487390336281c3b9812922ee1bcc3738db7217a20dc7278adb04720ea45c4835711cd))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6c8a281ab05b64b7c64552e5a5b645140d582db011649cc970929b205e259496f84fb1eb61cd4097877716224b0c70d92e381fa062a96fc08b253604cc09d812d25bd4b864b5902ea5bf022c87a92df16222c2c5848e1b1afa3b7c0c585ad0b5e03f429c928f0c3e1a4487952df81161de43bb86e10dca1bc4398861f0cca14e44c685af01fa2a9a96dd1450356022c93980ed031627146388fab1aba16b42d792db08d60cd4199901f042e0854169804f0cea10bc34d920aa5b70b6c93992db25bb259481752dba28a06ac04580ed031627146ae85ad0ada32dc585927325b61ddc39a816f109e3c1a96dc1ab228a022c076818b138a35742d785ad196e2c2c7d582db10fa21e44b2896b210a1ddc7f090f50de21b943988cf71e722b643cd803f15262a742a8858905a61efc19852d98b8a186a96bc88511ae234c6c04dad9b5a1de296acefb07ed4b26660838ca1df213c87752a38f2a1e4c432529d8de21b94332514585b6474c93981ab228a03b494e806d011211e496992c91622386c0c392c702520b6c23c9273035604ec951919110f20d3c1a688470066047c19080d909ee110c73e52a388f23ce40f892a3186e08c43af92cb8d021b12964c7790eee1be439387351e7205ac951529da28a06ac076818b196e2c2c3bb929d210a1b2c39389c51aba31c416d92731fc21cc443e896b21ea1bc479c8a65194e00fc0b589d9151e16bc43c8cf70f36154401192a3257b085c22b81ef041d4a8e23c809d03e24af461b529d85b649cc0d584fb221625944b5873521ea213c8c58f38a28b0b6c93981ab253a01b4044847925924b2c96a87790dc221f48a292a312c945168a28878a5ab06ac5888e1b030e04a409d847910f20d3c1a68cf70f5e0b9c172861b0c8e178c00781f106220b2c27883f6a5a725ac6e252cba59206ac94e807f00e6022416d927301e240bc4c6896512d64b2c968c7790eee1bc437292cf8e621992965c2db24e606ac044902f12d6259403f807301e22fdc0bf847900da2c1c5888b0918ce267c76f92cb10f14b3658e8ab30e6a20dc31d85dd1d5a203c7c052cb902e37441a682f107560e9c272837506f2296c44288c51252243a964c2db03564a74044847924e64b1e27d852ca53b06ac94e82db258e12064b28480a58f06ac07e80f1258e0b6c94d813319b24b243bc87770e621cac43e8ad90de225aa964d2c703564a6c0998fe101fa03c416d8b0b161235f476f85ad0b5e21f443c928f12d6205c67b85750f3603f40788b111616386c6be8189026626343c883570ffa234c57785c5252a186a963c2db24e606ac27d92c71622386c0c580f101fa4b0a963c2db221625943bb87351eb54b0e5888b0b1612386c6be8edf1ac216bc7168a8f0a5a112c46792c18f4645a2812cd7d0b590b6e16d81ab24e6409496180ed25814b165498ad8a587119c045818b210a37dc4e28cb709a2132c7d58d5d16160cd42d685af0eee0b44349866d0d962972960d2c108ce022c94e929b257e04a409d8aad17ca1d8c2d6856d0cb94b06233808b09b24b040768df6a04b0b6c23381ab011649cc95c850d109a30144ae84bb1c662a145438fab196e0ccc0c482f120494ae6233808b258203b40c592b91bee271425c84b3094e13547d58d5d1e722954199803f143a375c18452c188ce022c94e929b01e203f495f8aad16222dec2d685af0eee1a4c0268735251d4afe5188caf066a0dec29142db85b621e2958c1f10a3e148c264844b167a0b2a7c9ccaf1c364a4c0c3812d17ed0b6e95881ab05b603b47c9910f17ca12ec09d8187196e2a1c585851f0a461de43bb84d10996117437286f10e5e29727c9d2b103560b6c076927309b23e4c7c8879510fa21544c292bf00da0224039807f25823d0c29084b923ee112c79c8d85167a07c430b8c370c8e4af2960c0ed150e2a2465b8c7d030e1de43bb8129025a1c9c398898d23363ce40f882c504aa0a041fb8471186d4afe076818b1cba37dc65b84b9089611a45858f3903e202743bb8b3d186e1c9c95ec28105894ac616d927322164ac443c52bb861a05a471752b98316421472e89c5196e133c26a8d5d150e2c2c2d785230eee19b422e92b78e621cac52e52b1835603b4426884f1086215439a89850eee360c5888caf1c36062c0c3806d011201cc03f8129025e3a445fb84b90966129c79c8a5b03e239f420f92a085b706ac43c881724e621f416d884d109e210c5f788550e6a1e6c4c2877716222c2c6578e1b1afa4ac465d818b1c96030409a810101fa2fdc66c871b1802187430f85c50f564acc1c08375123e234457752b38a3e148c26784d508ba368a958c06d011201cc03f8e91097247dc8a292b1051d4a8612a83f69d23147c29184cf09aa112c22e8da320ce0d3c66c82e71d210b6e0d5887910fa49cc16d885525424acc8fb861d0c3e1fa47f08cf70bc6192c32385630abe1eac334800f123e07f447c84a3256b12741664fe18e6a3f82959c4d91e86397454281011aba1c6c94b52a1835621e443e82db10aa2614939806d01124a8425c91f70c3a187c14787e91b0a4ac612a847107ed4a860d5808900da21e443e82db10aa26149398f4325423e745448cf718fa1de43bb86e10e4e187430f91450c96157c238866907ee07d4957c2cb09360b1216dc1ab10f249cc8878be51942) (ReplayFast.packedGroup 6 0xc9622a8da311ae0d4c48883a517320c9452283828a9b3eac26282d30a9a06bc13f8a0114820e0c5adc393066115361698fab098a299c65389f3151e15344be8b5b148629045018b9504f609441f688d71d3a24ec48893a58ffa3b029a1c4c517d63304633827b04fe2d6c861ccd91a9e27d4441934304a12d6e26282d3035e0cd41c18adb08aa430a525ccf70aaa1e6c40b8b5b259a11ac4d4873909d2292c63882170352270458281810ee603b49c6c6e10c3d06a664e898317e606a46fd49a999ee15543cd881713524e3430d861f0c86191c32586e121e616e43b986a716220b2c4cf8e1b09924eb29c6ccf70f36205c0768f390302339c0b589c1196e01644c18b0b274a1dcc26486f11bf526a6966846b19ee15543cd88170e4e1cac398938d13da186c30f85c50c86192c37090f30b7a16e435382cb058a132411a8a4b1f5626a401f800105ea003c5f9832d005a292452787b118ce3a8443f818106f60dfc48a49a988d6292c6388215042e3eac9cc90df01e20d544d48a4f17e5292e52589c5275b2fcc07e8180a71b03b479c8181007e163c673816b1386271469b8059273217141628355046a269a966ccf70aaa4b3479c89ed0c3636cc9c64b5b99ee15543cd8855102e04a409b8133025a2d6c44b861b0c3e190c32386e121e616e434886a7059613249d193a927324eaa9d1c12d026604dc395939916121de244bc46b025233dc2aa879b102e3ce42c78ce70b7201649d193a509923ef49d493ab1f564e6434886c7112e397c3d853ab97422c246fd86f10ee54ea633086e5274f37ec697cd2f0ee54e9673e82cb050a191c8cb53a388d604a43cd87270e561cc416584c9273a27a44f58a2d16f24e8619a82cf0f624e7e43f88cea73b4e64525846b042e08549ce898d19b22a8433289dd0b06220c0f782f311460e94464835716ee2cb43c8539d88d606a486f8e07145a228c5bb88cca73311ac6388fab1dbe085c10a90df131a336433289dd11064a6e0f788a31191437e16981a921be0cb25adccf70aaa4b3479c89ed0c364a6c6d9852716b54b3604f8ce69fc30b6c43e885510f206ac7f0806d273204ec39a92cd2737040437c9062a59b04ec39a806d102e4e6c037807b0eee2c1c5888b0b160a319c4cf8e1b159a260c76281870c7a18ec07680f10b8a1874983898d19b243cc2728aa11b461a4426085870f1e4b329cdc479069e0d3429687c7087e219419087950012019477d82eea7330b6c43c8cf70aaa4e2c2e185bd0cf64e462c586689fc306ac7f09390a67f489492e91f51bf6336499f53978ebe37829cac0d905894e4e92e91f517e94e4616d8879271e03b467b938b0dc242140d5538f99ee15544f6861b1c1e4e3632185bca71715548cb861f227744ec9c4c5e31c1d4e1e265851ea70b04a409c8d8307894e0e63f8776a7031354290537f81f62fda9bec35107514dee79c90eca6f3133c52d537782024dd625c8e64a6e71c6c49053718a3e148c26a84cf08b2354a9b7d09d1c0d4db67028adb2186341a90fc45f243d4dae4fc8ab8a6d3360c0b183c4a6cf0b2473e936583ea33129adc4cf26b54d8e3cd8842a6c306fc144535f81524d7600781bd04654d6e22d8a5aa6b326349684cf399e617729abc35507054d566c183bea6a7001c5fb89d914b607b446b88a112794d4622884d10a414d3e282850b07ed49b6466926d0b594d369468308a6970cd49a4cfab13894d1e50c8a96a68b112c296534391ae24429a0c96518094cfe27284df1b454cf63cf85aea57b263466c866513ba069495e533b827632f299cd3330966129c6d1933788a24cd62698520a667148c28f845d08a24cc62668da2a65f12cc2538da2a65b15c42d24d959b2a0622995c4bb264e01cc03f93290ef22c446578f9325564a4a994c4bb265203c44c68bf7253a4a4c3978da4a6531b9425d813b030e3e4c65b8b11150e1ddc3979324a64f04ec65d8cbd03121b2c3978cb7150e4c92982c10109724c12992c4bb26471bc456d9292a643263c184531f86a20e0a98ec233186e1a9c101531b8612154498cca9514454c5e1858e2ea62b14b414482551b714c4e0de8d34a5e322149785307906e1cd482e93070751483e2b78573241d4c468748fbca61f022c65d530d833e0a2a985c9651c454c2623c852ca60f0dd4966499981162662982c13b030e32dc5438b0b2607148c28f87770ef2117422884cb0e5e4c066a9919aa5ff1cdc09c8f8ca5fb0b2c97dc7270eed482e217920aa5f3228c52d52f7811241144e28c711f5635746cf52f58e521dc2943c6e70b5a16bc2b7919b194e354c54792871ff1367e23585af042e0cd480f867500460b446cf4c3998720aba979c735106e3b143b78dd30dca4a7474c8d5325e3118446752ef9e2a3f1a976c357130d4bae44088c4a5d33dd430f52e783ea1d7c165529b99ee4a6c0b5864b02ca186c972c563001d4a6e94d855f0ac64b0c16482cb04a64b6e0f8800ea5871d7c334529b8c36187c32390f303ea0b2a939ce7d04aa45166dc852c96470b4c2d685af0a822b6454e85890f1e227c3df8331144e28b464e8b77074a283c462835308aa3a6216dc2db25ce2c8c4b28cd096470b6c64581ab25b6451416d808b253604a493992e709f64b944e390f501e203f496187770e4e1cd4164884f04aa2c8a973c2db23a6)) (q (ReplayFast.packedGroup 6 0x21f44b2895d17ca20fc42289471942155425d92b108d2385c291807b00de2a249948d28a56312ec958861b0bda003459d93ef0b86119c0368e16a56312ec09d80ed030e32dc5438e331dfe4fbc05a92b0a6eb1b848fb9266964f12e49c1481585b6205443e8b2712d606ac9f588790e6a205c421855526ea1ddc5858acd27f201b4a00c7350eee2c4470d8caf08d232ec2908523031604d409784d5099e12cc9ffc0fd1b214dd616d8815164e21e4421855510fa06ac4b58b8100da36cc05a846726ea187c8fb871b020239929bac0ed26ea04529fec3c500c20f029fdc00b001a02da9fcc5bd0b8615b435186350d8e171433d8616a7ef155c834c16d20d14c1e23291faa5b311940438e64a46711d40df841c964f21e49f58735164e1dda839c0dd1b652c9e16d88151086155440b907327d61cd40d58b0b159a4fcc593812902d218ec79c92d8964f0b6c40a887d10aa4fac83988430aaa06ac39a881727e64c1c27d8b111c3639dc5f78b27208a021c23580ed042a186c0ec85ed01ce39f2593c81509f60b6c421855517de48cc30d85ed11e603a407384a5164d48ce16d88151086155479c8115014248cc2de86a300ce0a429f9cb0b159a2c4470d81391ede171430d80ed27ed4c1e9838b80a0e74fac0d582db102a21f442a88790df2131439a8775160e319c9da810117d609ec13f8b0513062c2c5668b111c36205c42188490aaa4fdc094813920e647d492e81a31bf612349f9507389f61be408084c50eea2c1c5f5827b046a39f40f89072a7ef060c31e93f580da41429f9c139026a04bc66c89f51b46094445193f191aa24e29f7c0b50b8616f435d859ea0e71be408084c50eea2c1c5f5827b046a2c4470d818b20e64e6c03684fb0252170c2de82c90d42167a9f6cac7118d4fae40a8f5aa7d30b149f3c2cb093609729f2c44b11994f8e09d93e181da061a9efc4df27bb235c24b53db94622c429ecc4610656368c1c1835519b13ab641b8c9d1a96260c31e863b12fe3ab417b8355074d4f5e2748940a7ab33fc30b535389d2343464e8983055e0e8c68382f326a54f4e4c393d303d2368a9e9c9871caa368c9e8c8a312793cc65f98f311bf54ef664e93bca79f0cd419993cd85aa3ada9e5cb071622319c4cf93b51d6e39541d18379122528365068ba4a79322146c053c78df21dcc5838b0917d63b7c13f93c3110a220c9e2ccdd139a06e29e1c911278324a446253bf898a1be408087d1277e20cc9e193b518024f1403e807117ee0d549e083831ea33d4452153c1864e4f041d153c582023fa29e1c6f91ea22e5a9dfd3bf276a355c0c0807d17e64f067a88a4ea77f2e645c6899f277b260c1d4893f06a223443f9492b8e621cac39c84c50df2270c4e08beb18ce327413f827b276a4eac419892b130e24444418ad8a7770b4c1688d90a77313149da812d02664e9c9dbc833073230041c182d317ed4ece26293b527524eca9dac881101e24529d9c4c51a5e489a9d8cb070ee536fe1d58dbf12814eb609481372586197294dc4bb0a3e2a147d58c71150232745418c6708ca085410b90df131a336433289dd0cee07bc48a82f3074a0dcc1964a4b94ce06bc58e481583560b6c43e8879102e292c4b584d9102a1cd409d92a31f2203b4080871b1976187403685c50fd218ec4328ad10f8a1f1c6578e832095205626c881719ee155459f85bd00da205438d92cd2716187c2348e8301da3ce45408a85150e2a2401f898318e23eac76f8cb718fa085410b8181026e04b494d8941127e1dcc45188a10ce21b3c703529b8e561cc486f898d19b219944ee86772535205667b8555167e16f403681010972205470f8f42967f162c3218cff232d205625c8f431502260c5418cc1020233dc3cd84d9102e04a409b93af275a3b4c4a0893f11463a243ea8b17167e20529d7ccf7271e4e2c89d939719fd4eb6398812d026612e47a18a8918fa040426c84671bee01f44c68fe1a3361de2526ca4d14153c562aa8f15059205ac0b286510c96003c2de80290c353c562aa864d2586191c2dc867b232d292e43e885510f2205c0d58fe11e2a292a983cdb3022a094c14481bf044a40a278ac735027632ec038808700fa3c540c380f10eee2c1c5888b0b160a4eb4633899f159a260c2749306a75b03c466c80ed0e6a04ec9cd8b0716222c2c5828c67133e2b344c18ec51ba64c1c6d184c9098222141688461136a067c98a4a4b9fc20b6c43c81ab19ee15545258087267f01b45c04a4b85b621e467b85550f363f8443e88550356292c08086f9098a4cfc0c089c3138232dc5f58c67193a2c2c13d827f22d61be440b87732757374c6e884c50df21cac3988e99122224bc5f98003035a326299fc4c50df2040440b8137026604b49d589ff0ee62c1c5888b0517d639dc4c1933e93ff131437c872b0e624e644ff9392a75704b409981370252040440b93af26864eb43268b3b0b714d0e37c84c91f7a0fe49d493430cbe4e9a9a1c6f90ee64eac5838fab26854ebe0968133026e04a437c81010e4e1cac3988325275b14b42a682ca864b13247de83f906491536111821f0b850c96262832513fe28fc5c9827b04fe430c16981af0706299c1a989f304a10c962628fab1dbe4d0c5248b9f0a9a263466c8ab90cca176444183251192227c493879112220d5c3fe8aef1729) (q (ReplayFast.packedGroup 6 0xb3c1c183910661517e27284df026604b41cd839527760e0c51f8a431f56280c63e832d04f611847aa8c98a7571e6c26286f901da517c0c089c313822fac6338c9d04fe09ec6ab892b105a4eaaa2fc0ed0252517c30985e31b9e518659d8c18a8bf04a42aa86f9232e196c39087270cd61a143d882cf2762131437c8cc118ce0e343fe93b8a8bb1d6c8e787849397022c4e55057a0ae161aa2dc6c3016a1702a2cc7090efe3aa4118841303ad515e6c5877b0b321972a2ac13705dd514e7908a86a8a3514402f8ea8a8a319640338ea8835702240d5544f81123992a26c12f1b21512e7d58332a893154ca23c96f15c1511634b8ad90dda510e36b827aa883163ca199022a87f154c2e1435f800e0d7c52a543591a61f64489543399ee507e2aa85b8a8371b0c2a98ae0a82b162c2aa90fca3ff157ca0d4e91977a401a731cbbd2849394e4ba87849b0b330452442db995e146a01dc2db23fe00ec43e4ccd83820a2a0f0c98d03c2354a01dc03b10f1144609c84db05df33340c341ab88d2398c291403b85de06ac288941505b625a425d9435102e394c036808900e601fc01d8bef10863a445418a81150e2fac6868d4b196e50cc0768101283e05fc3888d850f5e158c30e847708e20d242e283f7061a18ec00787270e8e14caa19c187025204e47f2941b1b0a157c23b8ae11b061df411182ca9fcb1dfc7f2403b902e136409d92a31e862a045438c9d196e0eac0c382f1283e0d2401d90b69ca7205c17781ab0a22505416d8969097650d472980ed020203c407e941f0e2214e430e85c5286606244e08cb71a962a1c31c92b30ae63362a19c4bb026a336473192b29ca70b6c0d58e531cca062c72e8bef1086112c6da89c30992294c8338beb287250f40b19432a87b003c05482e7069d50cea1980dd0c3e2ef42af8ae0a867187430b80d90abe361473e822115c114462888878a6fb1b843888d8b0efe1dec13f8655033e1ac47544d87825204dc4ba865a8a23505416d8969097650d40d5881719ee213c26c8f43150232746c3806d0a22507c0bf87af07560bc41a4451185de06ac6c3808900da505416d89690976213c7a18a87196e210440b94350a22061c09b943a8a2312ec7a18a81193a2a0c5f584d90dc21c446c5877f04fe09ec479819f046a08cc7548c9708ee07d428883f7026e4df4252525b86ae1ff44698b14a2872a0c5f5943d089636d4a1c4d87a82a0b6c4b484bb109e3d0c5428d5d03560bbca199435282a0b6c4b484bb109e3d0c5418beb150a2a1c65b91431dbe31c45408c9d18ce136467b879b102e06ac0c08129026e04cc4ba943d0f062334467889f11462284441925b1ab61b2c5de8e9d042a1ff46c381eea84f0b14165849b284d0c861a4834f08720c82a1eca8518e22a0c5f586e10e22362c13d8235058a076410a81f4a287213c4208cf7282a0b6c4b484bb0356112c6da943d01da0404a0f871122863612a1ec181026e50e4a1dcbbd0eb150e637087111b161dfc13f81f5033e379aa1ac2db286a3b72a1bc6190caa1584800543585de0b6c0d594150116119c25d8e33150a35747329433a52a507aa18cd8b285f1d4c3c3542d952a1542a15c7fd2853234c4895427858a195c12e542592ce38543c487551b15508e3708711098a3a72a10cae10aa607042e19419813e36cc79c8d6ea09715b45994fe58dc21c446c5827f033e3aa40ec8eb303e93ba658e8cd507dd2b86802878285df3f940d5941505b621e443e896312d212ec57082ef108621242aa941f2096148c5438cb71dd201b49f7c96f0b853ba67748180a097112c6da906727dd3ba6094813912de170c05a8e0f08d2148c5418beb225e187c06e861685df205c26c8f4302764a8c5408a87193a352c4c18cb707560ea4178835528320604036904b1dd20d243e282ef00123124a0ec6b70b3d506617892a30276205c076810101fa507c388861d0b8a1fa443287b30f8a412c2db9119128218fc4518053251b4a341834ae1a82a0b6c43e89690976258c43c88171fca06ac7198a83150e2fac65b8ae110862fbc2aa941f28325072a0fc0ed020247e2a0ec181025204e4897941b8c3e185ca0bc0dd0bd944c60ec82c4a25f1b843888d8b0efe1dec13d85b9046a1ac41624ae1897638cc5438a851f562a0464e846709b204ec76283ab0752374c17a835527760cd40368e2700fa170c5f9853911022b82853d12f214e446a7f2c87d05b621e467b855522624e2c6c5877f1fc944c60d582db10f244c467b85551eb6505ca0cc06d1c4e170a898c0ed02021c44898541785b621f4a0a89690976258c26c8e5d0355505616d924ca8271c44a08c6c30f1147460368e27010e1e243888d8b0e1234cc35686a923a2155c2df4dfd89d21d1c09d8181138227146868c9d13063eac7588ec50756374c1d489410d3a013c1aa93bb066a11842358dfca81f34cc3aa8d8b21455036178832e9337266c0c4540b9c662a1c5448cb718fa20543bb872f28134a743bc4815a3ca2054038807d13194796078812f030d20560c5818901e203f409a898c85b7205416d91e4a80f05bc7a35405922624543b986d5110a220c34b8d8ea807076408086f903021dcc1508d78a7f305bc7a253eb825204dc7a242db85b621e258fcb1f03121d8c0948f4aa5631d3c694ca6715f90b6e0d582db102a) (ReplayFast.packedGroup 6 0x4b46c3865d0b8a184c30885e1277e50ec234808914fe147c5418a8517d63304633925b18e23b7c10a81d90d2e499479c8783058a0b2c2cd85990d9209543cc866b0cfe143c3cd87b1083e283c16781ef11aa1b2c1c189d912220d4c4428a54a4cb06940d08cd92889242e01d80ed121649941ee818d07b6046c8c684b9264a257426c8735106e3d0c2338a8315022a145448beb198232744c18fab18fa24fc4a092431146228474487d527123744a3c86f30dce2b6ca3dcb8911cd51e625c8f43151251de63e94718e6a1dca9c4c735106e24fc4a088a31d121f54450803f02824e2437986e7224a4e4e1c18393065d4c9637c84b908ce38cc5418a81150a2a245f58cc1193a31c463e93890ee609ec11a87270e6e4c9416282c906aa07640f884c907460e0c1938214a71305240a08773264b09ec11a803f0e4e1cbc39482c5272607c2932c90b01da49947c8895ca4cb242c09d80ed24ca061c65b8a8716161ddc3978729264a1de2932c90b027603b47c789649d0f0b543d44afd85221a84165490b807621d4076890b15fa257426c93891d0e06341ed811b0226463423384b90a462a0c5408a8515122fac66089831dbe31f446788cd1eaa2fe4450926528e21c9c39c947583e24fa2a38cf550ee61bcc563882d244d3a1e07690d128e23a1c0c38cb7150e2c2c7a1877709723c1c0b58f389d0f04a4099812d1e0e1ddc5888caf1c363d0c9a8818b0966129c743547380fe3362a38c0ed21a21364a398187196e2a1c5858f430a421ddc25c84690e4e3ce40f8816b0b361664a3854738ada03b4094946d0e363ce42cd859900ce51c439386410eee185c58585391afa1692a38c71b01da434432d85e10f3219a4448891f11f24ad612a92b4a8db04b409984d909723d0c7c98e5d15121bcc373807f28cb31f466c93d38eee1cc456c538995fa242c01d8875138e0f7c8968b37271237ac2e085bd0d4219f4334512d8b164efc67f912ca7132d9c9c4865899db1194676535989b212ec7a18e5d150e2a24039807f196e31f40c3812d26b142c650882e095fb242c25d803b10ea03b442a90b127a606341ed811b231a119c37c852315062a045428a8917d633046338c9d1dbe31f413d93c7276a23344678773046a1b5c34a88830e4e2b645338f4b168a261c57e806723d60bdc3a78e7f05360eaa9e9c4bb01da0f7c281876327a61974094816b030e3ce4a31ccb716162f829e9c76301da4f4c0c38cb7150e2c2c28f8be109923ce40b5945f80ce0b2a9e9c0ed025204cc7c986f91e72019c02e93d301120b2c77d934ea7a739748eec4c905953e4e842877900fe3e4c58850b19216215425d803b10ea03b44e383df28c6477459b87630eba3bfc3348a870aa632dc85885bca3bb242c42a803b10ea271ca2f858f277e3ce437c91dd1e721d8c7a28fbf27a5518e01d8875138e04dc9f58763277e2cdaa2fc90b007621d44e383df0e4e2cdc2c78f39277e196c06b93d39bd6047c2ab8c491456185a9abc095135a273c0038ec926ad4f1e1ab87fd07114efe2c78f390b16163401d8875138e184c30885e10bc61e64334811f17aa3124019933f8cfe1ec24e3c18d032246342c78b66921700ec076896b12ca0f641ee8529267e3ce4485808b24fe05ac4e381f105961c9c9d9525b905a496a9dcc79b0f314ece0458fc8a7572314850cb7312793f267e4877692174cfc79c803b07ba0f644b280ed12161ce409b90a1010e11ac80b89c1138a32dc6868c7116163ecc10b8773046a067c370828ca143163c04f902c96e313a482e8b7117e53dfe441867896e320cc9e9490ba67e3ce42c7803f00760f741ec896512d621d4076816b1e0e196432e85c50c224b0c2de866b219e01b4235890b202e27044e28cb7130631c476f8b0b042a307c3b986e516e213948938e0696e34ecc9dc490b88d604b45b884df09ca0e6c1ca93bb065a28a45178cc118fa0e0c1c3890b0ee52dc623593b316e2130425790a10ee61b9448489032756228c7bf53ab927a2dcc46450a196222c145848a3113063b7c60f83351bf60b4c4198b1a96e311ac9d586e516e23304850880f276f0b541c650a188d64eac3728b7119824edc8504b7196e22e7c60f93b9958e3de449e53b38f1a20b41ab88d30ffa37ec5778ba2a7571dcc5838b051982319c4c193b51bf620b49db533f80760f741ec852b12ca25ac07686f918724cfc04590849873131437c8739026e13a482e946703021dcc5838b1117d6362461c827ea67f25ac26286f900760f7429483d912ca03b499f808708d627fc80b89c3138a32dc5f58c71161609ec10a8773046a07643938e6e93ff021c26286f9026604b4a2f89ff0ee62c1c5f58cc118ce49749d9882d27714cfe01d83dd23220f644b2896b10ea03b4a31858d267e4eac9df946500fa51b427284df098a1be43b98b0718ce4f1aa37c35517ed51963e886f901da51940c053bfa75617849df80ed27561f44a33818128db01b42f087271f7e51ae08f946996763122a33c6f928cb24ac6ab53ab8bc21f4426286f901da04a432d8727258619ac36085530b8601b4a2f93b10df2330463393b8a67f1e642aa933f2755518e01d8875219e4b0c5eb865d1bd616f29d5c4c50df203b42aa93ab28be06044e189c5196e33046338fab1616518c3d8887f122224bc3b9546381da)))) (q (q (ReplayFast.packedGroup 6 0x387c4b484bb079e258c28383d510ea03b47198a87196e07443888f390b2a04e45a090171c4e46048de4595807621d448083d3079e0f542838e1f12c625a40e88f390e2225bc57086670aa63f442ca8ff483a312ec7198a811306343407681d102721d1c26d8eb316820ab4921804300da389c03e82370b862fdc29c905f1802234c415893e83a312ec7198a87196e2a046868a8317d603b40e881291bd6405c7f2907283a3464425d8e33150a31c45418beb08ce44bc839808710ce07442e085bd0efa155c10a811f03b24e520e8d191097638cc5418beb225e41cc433847f12de0742433c029016d07468c88c490b86047c2a9855503a2036c06c900510ce0bb420e8d8307920b343e68443063d41ce361941b0b8641cc30b4e1f8a0e00ec48083d5079e0f4c70f883b2572257270fc03b12020f541e98507079e03b470f895d0e6a397c79c912d2302477c09c920b89b6061c63bcc771d05477e04f829182d207c41485181813e1aec2c985c085232cec148512d810e500272fc467164d387e01d890107aa0f4c283883b079d0a467548291129706fc6c1483b8976502a283c03b12020f541e783d310ea03b428389691296022c41d8b418976387c719483b920203b4283803b10ea0f3c1ea894b1f323ce40b6803f01160f4c4b484bb08ce258c72f90230cba136c09587270ea238cc3348a81150a19ac4c18fab066a0ccc16982d5000e356c50e8b410f7220ec3ed93d10611397e48080ed0a0e00ec43a83cf07aa252c7cc8f39007e022c1e989690976119c4b1859900ba397c26d812b1c662a147d58edf066a271c16982d119b227440dd8e0d0cd252045de81c10c82514272fc0ed1202141c01d8875079e0f544a58f991e72019c2cc816d0e22022c1e989690976119c4ba943b0f060b2c162847f0d92360c1408e330cfe2a1420e8fab1cbd3e6601d83cf07aa022c1e989690976119c4b188751bb62a0c5428a8717d631c47d58d5d1dbe32dc19a833303020b4c16a804b0252271c893912b12ea19748a1856d1f3144ae72c812b17e93e6601d83cf07aa022c1e984672876449c10a920b0b55271e44188ce9297429c6f58029225602dc2c7945712de4602283c03b12020f541e783d310ea252c4ae92b9225a271c38d811d1e7204548c0816d0cba196435086110bc219a42de87690cfe016c5ea87b10f321f3c45f83f50a0e0db41e44bd584c20fcc76c49c7807624044a583d507a60f3c4ae92b9225a21d48c889c70cb2059c6f5905b023d271e01d890112960f541e983cf12ba4ae489686130c22178c5ea85bc929700ec48083d309760f541e7887501da38cc5438cb71332252c80b8181232a01b479c89c702ce51aa4e3c0ed007624041e983cf07aa12ec4cc88751c662a1c65b894b202e465479c86f9030201b45bf93bf0cb61c9c8ef494b938e3ce4094803b12020f4c25d83d5079e38cc5448c7d150a31c45418cc108ce215443a80ed232a163c76b80870cba19640958727129618443b985bd0de21b9402d8e4307920b4c98f49c7807624041ea83cf138e022c87a49c7807624041ea919102520f4c25d83cf1c662a147d5846710aa21d44e3806d0052047c05b85e301b649a46e7865b0c2a1c84342894b128a0f247cc82f10f320cb45b3c2cf0f61271e094803b10ea2d9c01d890107a612ec1e78e3315062fac07686f904f6215443a93bf27f20a6c8ef490b80da021c8164901807603b4485896712c625a426c84bb138e20dca4683db0322046c08c918d08ce00fc28d8a8315022a146608c9d278e24046e983ab0752374417b8355277641344078bf3130e368c44281ad1365240607684bb09b2119c28d8a8319824f1c5428fab150200fc41b814112024e4c16982d517ee3adc6008571292524060a0814901da12ec26c84670a362a0c66093c71502260c5f58a85007e20dca4893992486393c4a088a31d12203c480922b04fd4e660a081491dbe20dc39d87410c5e307c9cc808117ee3adc6009493913e2b92897c0ed0c2a44baa48c1f10d865164a47d41b0b85523625d80ed2917136409d82eea8df2ef411853898ade228431e8941159e2e92932d46f14b542d609d84bb09b20bba4e3c90b12ce25a425d896309b200ec43a80ed216a06341ed811b022646344e3846728ae146c5418a8517d6330476f93c724ca4e24a43c4d924954e265de93890eb21d4472c86690cd6520e60f8a0ea4cb1c9c32e8067248e4fa285ac90b12ce25a425d896309b200ec43a80ed07be4994a43948b29063ce404e948112ea1df43a88eff0cd22a040e08d0d216a3aa2a45c4d901da5226a298c46a90f4994485896712d212ec4b184d9007621d40768129026e04cc0968d8712ea171430986110bc21974a1d93bf08d229fc28f8a8315022a14660925b13063b7c60f922b1e72166c2cc87830f3219a4335867f1bf61ec41cc82cf070548ae0d281a1245552166fd937d90663002932c90b12ce25a425d896309b200ec43a80ed0e4e49949be91912902520e28f8a87196e06040368089214d5206388947f977a1e0a9bec72709b203b479c8c4715062a1c5f58cb7030201b4853808926fa4e22a3ec1d9054d4df607680d702e2003c01a937d28f3184ca1d537da6fa185a9c4c65b177a184c3c152658e4e242c4b389690976258c26c803b10ea03b409481370266) (ReplayFast.packedGroup 6 0x23e40fe92b499cf05dc9828ce6a2f704ec86fd463030d339e0e890bd02ee12e44d980ed09b251b417749b382ee0744076803b13663ce41ef80a110ee205c673813b030e270465b8d4b13062a1c5258ca10aaa16f42b685930c7243cc2e286169497136439a8f43127e12ec8fb88d1123926ce525919101da26cc7c881d11e3a21dc0368e0f194203742aa86170dc24cea525c0ed02ee26cc525813b030e2714638808708ca4b648428271042d292e4d9813b007605dc0768187196e2a1c0e883df0972464405a8f431e3926ce0e8817721861364525832509723d0c5408d0d15062fac076887719ee4e2c37091f504fe068c4d981370e72387e15781db22f526ce0bb832503a221dc70f89b31bd64eba70fc17703a2430c26c8a4b064a12e47a18a8317d603b443b8cf727161b8413f879b102e49745448c7d150e32dc70f84691ab63d540368e0f0e62060405f81331861430e5f28e0583a221da525c17703a2381425c80b513661be40768f4315062fac13f827b151231f45438cb7150232746338cc109b221dc40b8f550ee61ce43988a4b03020eac1d48015008a0d549ab81b12185292e099812d149627cc12883eb06a6430c01083829c0b05dc192c3df007505de076803b07b205dc19292f702ee0c94076803b07b2381409d9017196e2c2c4e28d5d1f5631c44e18cc1010e3c5a86bc7611b253c5e90f846b0b5e16b410b92310666407c2b781a50aa20bcc9438a8f0ee21ca465343259c0a0c940e890d70e36045478b90df23e621da86bc17700760f6470281d12322219c78b8f1d90ee328442285550b7a170c351859e9e2f00ec1ec817701da381409d8f17202d38160e890bd00760f640bb80ed1c0a4bdc0bb803b07b203b47029045196e2c2c19281d124561dda702c177064a00ec1ec81d101da38148c891930e36248448e8fb110ee095442088f89c0b074443389b390ee33dc2aa8b3f0b7905de192803b07b207440768f1d027605dc04581851382343443289b30e3624744768db90a6213fc39b90b29367219409d80ed0116061465b8b0b138234344e291911fca3ecc132c7371aba3eac2d687710ade15cc37086f30dce466c490887f04ca3814135c45521ad099615782a909c6123411b826504d6354c9dd846113653ece27f8fb309fe1d8467f9077a59a14c27d9c2cb0592255406c8f8f89460972765c4c90a61219639a813b261d05de19281d11f1e1c6c79c8115013e24740bb88eb28c105de1928f8f0e3607444908f39013e3c7409d80ed106e1cd443281771f8e13a44e08d0d193a352c75883ab0c7a07641788eca90cb027c0f8887710ca4a8c2a98bd9113611d461b4f8f9e3a04ec192803b07b2074407681871382343464e8d4b1f1e1cdc7d98877102e3284425863d0aaa17142b6861721fa33fa7d9c737027620dc2748fb31ede374c31e8eb1075208ec11b869b00a20d5c83b4f8f9e3a46447f281d11f1e13fc43b8ca1108a15548ef82cb0ec22cec7fa51df8a9a14c27c7cf1d027603b47c74f1d864a07448ef8f1d24fe42f2966d19d1b71417e65385771c593c760e890bd064a00ec0e892cd1e7207c40b5905f0a6236f47de8f1d10ed4b3619291df259a00ec07693b307b14b3601d83d9064a477c0e8922aa4d315b432a522b8e621cac076808b031632dc58589c51dbe35744e18cc10b5e1de429c86e10de6466c30b8ad90bc62a4c490811f10fe0044467855108c211543cf8ff91aa5477e0e890cf10ed46f63af92c319fe44ca867ccf7167e50548678668964708540ec8dc2864b2c8c01d83d901da0c948228cb716161de437c92f6a17b2f9443b4b2380760f64192808b03a22c8c83f90bca25f42cc29850bd811603b409d8185196e2c2c4e28edf1aba3eac4e08c9d1c9616b42b790bd09fe14c42258db906660cd4466848305e60b4490250df90ee185c41f85eca17b04ec979505f9b72149412a8e7c9f1b4b0c1624b23864a074443b8be524fe00ec1ec832503a221dc67b8be5102e1e6c076808b031632dc58589c51aba43d484287770b5e3ce437886e50e4e1cc401f81f102d62b641658a9309922c8c2a849018ec219a2432c5bd0c2e1f143f48864912f1cd49cd4325864a04dc44b873701da3e3244bc325026e00ec1ec81d101da225c043846b202e27044e28c711dbe085c60f88770353205c5f2873909d206a244bc89703a24b3443b42039d52325c101489780760c9409b8900864b00ec1ec80ed064a3ce401f88970276061c4e28cb718e23eac585905f010e11ac3bb8779042e085439787290de24a7470390df13aa0fa40dd505f912e04ec192905ea0e739f41408b3b1d51417e79c81d101da460443b90f31f1a1cd4650883f23fe19a244bc03b07b20c9479c816b20be021c76b803f03a221dc4d4812d112d417e04f90bc864b03b426291910df20c9409d939b030e1c9c39a89c309fe2fac13d823505923f9606b8174864b00ec8c883d9064a219c70f4f159dbe233270fc1d110ee33dc2aa85c30b7a1a8c363867b22810c96192803b12030f640e880ed10ee2f940c384c51386519c2caccc1278d0c96096813300760f640e880ed10ee205c5f28cf70f36155459d85c300da36cc06c8f1526861cac37c93430e620c920e8c0ed007624041e983cf07aa387c4b484bb13320742283ca210611074601d890107a6)) (q (ReplayFast.packedGroup 6 0x2c445828b091b7e3dfc4cf8d8913063b7c41993cb055e307c25784c116e14d4e39c84e920ba11843b98b07160a36fc7bf935310660dd49e553af91ae235452e4dbf96222c144cf8983277a36fc3cc4ead826e1ce47f44e87826e1ce4274905d106e32ec3ba807100fa2c1c58293f31d5a14e4407c881101e3a1a9d2c58b0cba195407181710c1e015c2de4717a1e61c5c393875f0d421aa409d85c100da32ea916c4df24594e4e588876e98730dc41d34a51866a0ccc17a93ba8e2f43cc38b873502763a2c4ffc6bb14a11c5e87987170dc2162c32e8655275a05940b585c50c1e003c2de90fd002201b423589ff202e03c49c9837b18720cd45858b7714521dcc46688cf24b61cac760539388d630e44f48b0b16ee2e5410a82170ee6233446794050e564e9261cca2d279e20b41ab88d30ffa2bba4ffc9c3138a32dc92d8edf16161dcc395924092571b8401d83d307ba0f64295896b02ee040461c892b13fe2cc42f0939293ff04ec44b492b898a040404389ff0302270c65b8cc116164f1c4958772a7272cc42f19101967644029a1c23909ba0ab2951c4c5278e39646bf51d7a14634cc3a98d8aa18720dc26c84b908ce278c28d878515062a0454286e117d6330463389831dbe4ed49e389c7141e1cec97950798ae23422329c89f11460c220e8c8d3121d06364c38b6882ef05dc0e88653031a1c3c43b8be5194220fc8ff8f3726853d7e03f8bf69e6f3c943c287890ea61b220c6c65303a24d0c79b90c3031a21da529c08d21290636650879b102e00ec1ed83dd08ce12ec8c68191031a0f540bb81d101da41e45418a81150a330464e8c711f564f1c9c98f5f14a6475a7afd45d0eb602343c2878725463d7a9c9c14902824e4ca2e82d3011a4f3a79bd3430ca607448618f3710ed4e662348e649e6f05dc0e880ed109a04ec79b8187196e2a1c83cc4bb1dfe148c234945c9e6f32843cd884d027600ec40b817703a203b41ec907901163ce40c28f37098a270c4e291cf198231c46ae846b278e48c410b8e4b0b5e30040d2942ca68707449a18876a72b2fdc5c48c0111d24d5e440890ea687194c861817703a2328442285551a661d4c4b78ff48ca707440bb86531fbb1c3c49087851fba1e2299dc70f2145451e3878bb9228e1e12329c1d10ca621da992cfab1dbe478298fc06d1681194e0bb81d101da00ec40b865307ba0f540c683db023612e426c8467247e146c5418a8519823b7c9e389c7183e3936a41873b1ab5278e25c84d908ce146c5418cc1278e2a044c18beb0e4e250476988a31d12203c979465393c6194c726907909764c7a83cc03b102e05dc0e880ed07b20f4c8c8808b02761c4479bc1850f0a27143938d5d1bde16bc2e28f369c9b278c0bb81d123221c44851465393c605dc0e8923f0ca61e148c8871093c7205c79c84c513c6393483c931f81da00ec4cc948b079d41e6076803b07b20f4c045813b030a270c4e089c5198232747d58edf278e3b146e990791a1215c4826880f130e368c943c2d108c20cd283cc03b07b205dc3a3873b0e82398c74c846b119d39364f18f39102e05dc0e880ed007634cc39392871c9a0f3c42488430aaa41e443385c3283a16f2726c4c5027613641ef8f4320ba2a0c5408a8717d6319c64e8983196e0eac49f89411da64bcc0c088d5114622844078045060e48a4726528782ee0744076803b07b20f4c869d40f23a237f24f1cf39098a205c0bb81d101da213c67b879b250e278c26c8f4315062a045428a8717d633044c18c71196e4f1c9798727259a434c3c252f39bf624fc4a08ed30dfe235c451879104fe06c46a952cd89b202247068469246208540c081a5288a4ad609989fd825a33624f1c177007633dc943879b109e3ce4262881703a203b486a83d9011211ac75e92b513c625d491f87850252035c3708615202e047c89c89c3138a00cc7988c671dbe1ec443f93c293c711ac262813709d227f437689e2a47f456c91f9158a56b3ce486a846b01123af43cd84c501da1c9c3c291590dc2362c30a812901ae1a4480b811f138627140198c671dbe1ec443f89b2a2b3456c3c2915925471a8c6c552879e7215549f78deb0052047c2f191971b161d446f0527f83b233b40f84c0383fa01aa0bbcc03007605dc1ee811b09720f6c2338523151231f45428edf03a247ce467877910fe3ea637089209cbf1b8448e4c03980600ec0bb83dd231a046c1ed818d07aa074407693252179300e01d817707ba046c25c83db08ce148c5418c670df24ed407683d519824f1c5448c7d150a3b7c7aa89c7141d292e60183c882ef05dc0e88a4b19cd381676f939e9497292c0bb8f3903a221dc01d83d3079e213c42192b9225a155404f8b809497292c01d817707a60f3c0e88e5f0e6a339e4268876949705dc4278e0493672444463889f1ca905de0e8803b02ee339c08e8f3907be47cc52589b30e3603b409d8187196e2c2c54389c51dbe4d4497f87770e4e1cbc394927f0966129c490891d1aa621fc20c88ed0cca19ac33481fd119e112c234809d1df63ea41a5527f8a3e148c264844b08d202740f88e6f24570a0461b49b3936605dc99591f2949705dc07691f30276061c65b8a871382260c0e88837149547ce8618ce701da26cc0bb93590e363ce40e890d11242247443b816b108233dc44892c30cd2) (q (ReplayFast.packedGroup 6 0x178c62b41a9835205dc30e85c505224e74968803b07ba12ec26c83db08ce146c5418a8524b63b7c92089c7183e4e3a9cec1770c3e24843d58baaa6b301cc96fc13303114b460d4829102ee187c30e88770bc633dc2aa8563001e00fc96f84bb26b23d0c07880fd1512263463e92d0a5bf06a40bb861f19ee4b7c2aa4f5783ea315c4f6c253058906a614881a913da00ec1ee91f709b20f6c0bb84670a362a0c5408a85151232746388fab1dbe31f446688a3273a1c6c67f93750e4e1ce4493893102be3a1c19a833305aa0b4c16882f517e63d5c1c98d2103ea315c16280bf046a125c528539d80760f6c1ee846723ee146c5428edf0522233445191271506319c37093b5138e3a743fe9483271f1cac6ad9151902e21da4f6c87702ee33dc4f685550c36190c2de90cf813645420d4c1a919fe1a4438d86e10076433c9ce938f07b14e763bc8b091dbe2c2c6be8b111c36022c2d68d61197a42142d7812d01f64a3a867c29110ee162c0bb8cf7219e155430d85b90c8e192c35382911e3e0404a138739026e1dcc65c9016835306a49c7c4d91b6d06a60d492df80760f640bb92de835306a401d829107be3c7a5b3c87f16cd3c7e0bb938f10ed06a614881a910ed26a655b8c00835300ec1ec86e102ee33dc4f6879b0aaa186c32185bd0b7201b46d9867b08d61c8433486910d4e3c7c3b98b11160a39dc10b89a9026e06a24d4c17713da00ec67b85550c36190c2de8db300da192c323879b102e0f644d482cb026604b426493a927393c7e0bb89ed007633dc2aa861b0c8616f46d9806d07b21ce49d189a89b97372c33485610abe3c7c00753d188ca3baa9e5d2c30cb52c8630d93f716414f0e007809b23514c968128b0aa42706547549181837a33f28bec0e7058944b62c9809b0b81438641b873509b204ec7cf86e10c3a171431d8ad1159a32bc5d1851f1206393a7cfc7350eea12ec5888caf1e853c2e0de8ea8964b05545924f0791aa08ec36f4dcd8d061c82598c1550bc62c865988b208e2f178c30d859b8d0619a2148c03b10ea05dc38b88550b360f3c1ea92b908ce45946e68735225a4dd430f861d0aae15547838db3001e46043bb8b11195e3a0c29184db09720a42783c73526ea038c0738669167616442e0806d26ee37646b7894b92964d9a6e6d1670b16225c45f93750c3e2f742ab85550f32003c18c816d1b9a197245fc73902de3c1a44bc16721c1166e38b803b0b36225c1ed84671df922e645c8c57032a484c67e48b9a1f6442244bc59b0e2e13640bb8ead1b6e3e7a2cdc03b02ee21d438b8855112e22e41ed8467117e187c5ee861d0bc613642cd8dcb1d062a1476f88cd113a3c2c00480390ac600bc3cc93250f9e023418d8443087230da785c03b10ea22e40bb871710aa225c1ed8467117e187c5ee861d0bc613642cd8dcb1e163a0c5448c7d0ee62a1476f88cf0cde233444f8d5d1f561a4433385390ad2003c8bb879b007e4f0c19a85ab05a216248be888ea78701b40ca5281a586057c32e459b88ce19a42b0855f0d16003c8bb87990b3619743b48e87264a2a1428d84b91a693a1e0368d20917f1b8438d8cff23ee3d0c5448c7d0ee61c9c7818f0b0e72178c32286b127d122e644b871709b2215401d887502ee36dc30e85e317ba187c26c83df117e199c6e58e872502003c01c93bd1a690c4e18988b90f9d4ef625c92e582020bba940c4d9007e3b6465d877700fe2c446578e1b0a3e4d440c384a7096603c46c84ed98e7205ac7834dcb8b2e16649728798917f19a42b0855f0d12003c3cc83150b361f3c45f83f51db136de3708779162232bc8fb851e912f1c5c26c8855007621d40bb9165112e18742e28db70e6a20dc75683db0cd21a446e5920302922a046868c9d1a96260c15682af07520eac6e8863f1c9e490c36e804f0fc2161c4738b0f1535372e8b2861d0c3e155c2aa8db71b9619a27d3c253051d372e67e8591106e1cd426c8e831502260c727894111a222747d38dcb0bda003c3cb809b03fa0c740354dcb801a179418d8dca9f4f0fc47d345918b22164c94087989ec333f40f882c49d5b20dc39a84d91f2204ec31d8ad1133e32bc1d483750a3d36de30f85550aae18748b284d917ba459c2f1858b001e4604234852115022a145438d0d18e232dc9de93bf010e3ab410b818104c636dc9618f60a77f162c8bb809b0cba1a842e053bd8aaa1e6459b83151b99225e44b87350e2e1b848fb8c8199023d0a910cc4919f9225e38b885519fe1c6c01d817722ca21d42c586e123ee3d0c5438a89196e31f444b8f0b0ee5225e2c583df1d0e040459b81810d4201b42e04717807605dc4b583d907ba0f4c96f803b02ee1c5c30e861f07a60f741ec896b10ea154c2ab85551d5a488439a8897051e039c00786691d164602910c03b10ea0f741e981770e2e187430f85530aaa3ab42ab852912d6178c007866923024eb49108d35051e07541f9825ea75b4b0c0b5935383fa0b2a756c13b1d0e17842c687988e2f00ec1e983dd07b225ac0bb92df0e2d3a1e09d93ac9b7f270c4e2925b16e33b7c920492b89be0d4c25793dc8e2f1b8401d852907a60f741ec852b12d621d40bb892b21e61a4438b81371d0e162c9d286a10b72170429c85550c1e01b45909155017e037c9fd8289033e3ab407e93530e7213a482e8773160e) (ReplayFast.packedGroup 6 0x22423488b90a46187430f8bdd150e2a242f18dcb196e2c7a281c1a9064a21dc4b2831902ee00ec25d884b079e140c3b188b90c3a187c5ee85e30152372c7a5816b001e158c2b080390f3219a445981f50f9e0cec61b48b98352259418c86e11b6e1de426584d1162232bc70d852326b211747c98da301fa03c466c484b8976022c5988e330dc24a645424325863206a40bb803b107e2f9419283dd07b612ec425808d08ca4f4429186e10df22a14544861d18e231f410b8777033e1cdc9ee484b80760c941ee84bb07b606a45f2883f194221340bb8d9f2736187430f91ff0b8a158c89888b902923bfc6b6884a917322e43b09382a80312ec9dfcda51c654e6e3708b30a70733f47ab81949b3f00ec19283dd1b3e0f6a898c7270e6e33f40ca8c5701ce19a473fc1f50589367e37c8b318976338c7194325864a06a44268be526560c6244dc4cb14b50c960d4884d17ca04ec18c803b07b2022c1928189138a31c47d58d5d011643d46cf484583e239ba192c31900760f6404581a9109a2f9409d8875102e05dc87a907f064a187430f85c50a7216bc5568aa31afa386c6a58b77030a18e442580fd01e215bc2b885730e5233645b48ad911062f1a192c4ff21e61d840fa8dc311350c660d48325109a0c644ae8876863300ec19283d3035221341ea83cf02ee20ec59085e10bc6211430f85530aae15546e58669001e1e6418c88b30f9d21160d4803b064a0f4c1ea84bb079e21347198a8918fa20ec0bb8b210bc2178c8808087150e32dc2338a8518e20854a018edf1f56183c9ba90f30e4e162c7a585b907621a943e785e5a7421e62192c1a90bca257401d8b3107b60c94422817710ee205c650883f0f362f3c2aa86e10e3633fc8fb861b0bda42a45e680e7016211a43908e7f0a322a0c5408beb193a47d45f981490ec20b12390c6b10d4e16e22f2c84500762cc41ed832502ee1c842f2861d0c3e155c898814909ae1cdc90192139502343415691f1846a0a3a898ccfd032a026c00780e7051d1796422803b16620f6c23383250bca1cdc9ba50eb906a261a2f2c72121e6211401d8b3107b6119c25d832502ee47c47198a8518e217942ab8cfd032a01b404d90eb226117965988325108a05dc30d92130bca433c854d0a90b85484e01d83db08ce05dc5e685ed032a039c0369130a3e302c459d81f5242544c69ba82150e4e1cdc8984721908a00ec59884bb07b60c940bb86f927061cdc390861f0aae3bb478e4721a70647c43905383897638cc5448c7d26531be43b94f1d99fa3c72390c4bb1c662a1463884670e4e1cdc39085530cf6186c7fa85c30f2e01b4058818f0bda085407391309e3b02c40ca4b3183523c744ae8325027605dc43b8ca10aaa2cc430f52b988d24e0a78ec1771e3a187430f85530aae155495c532788d2148a95cc845064a12ec3348591264e01b42e086bb00de01ec9948eec9e3b2114192813b035200ec3708f1d0eea2c44657939b21e612ec77f876125713c764228325035200ec39387371e3a4ae4879536183ea39bc9b0934ea74b021c65e52b98dc20f7c25d8eed016a07d435d917b05063aa28bdcbb1269e39ba78ec10122f52e464c6940896631b840d48177007621d4650883f0aaa186c2f6800d1e3a01b465e4325908a06a45f2832510ee25740d48be502ee2cc45c8861f0aa6155c33493bf001d2e4601d83db08ce2e443939374972306a401d8b9121e6162c66b8f4b0c1e063c2de4b9182ee06a45f28b3100762e447a5858f0e42003c33d80a718912e460c78b90864b06a45f2887712ba06a45f28177064a187430f8bdd0bc6154c2ab85551b9619a400787990eba22cc3e780611e950c960d48177064a1d7433485530cf628ae30d86410b710c960d48be502ee4ae41928e0f166e162c2c790f3001e28ac6244325864a211295cc5e30e2e4e947df484580760f7495c813b10894fce6ee86ab12a541f6179832e908b4ae401d83dd07b206a44b2817710ee328441f88450aaa186c2f68bcd001600340738f1d016e01b459d85b91fea1ac4354907d05894ae60d4829192ca42f20d4c03b03520f3c1ea829125720f4a148c177007606a49f9873507a60f3c148846726ea187c2aa884310ed4fee4278876a7ef03f45fb53f38352213c1488876a7bb44242f653a9828e0bd41d553a385aa0cba830c19f2211219623384bb0a362a1476f8c1f138e356a0d4c03b10ca0f6c1ee81a905224182987c1950c3e155c67e5061a0c2136439a8e831502260c72788d1123a1cd42339374a0c3119c26c88370e6a12ec28d8a81150a260c76f8e4f128223544698ec1119d3ab60948bf290cb06a409d873510ca41847c88ead1f3a3bf465d80c707f6114403f807317ee43862538a5aa0c321940d4813b0e6a00ec98783d8913736e4298486590ca06a409d873502ee226c75685c520c2187244dc865035204ec41b8735052205dc01d83d921c2021c44d538fa1ee23e244dd16520c2187c30e85550b8a18ec5688e1b030e0404874889b12414186370871b0eea040483050e1835204ec41b873502ee06246ac89c10dc2352c7d04865835200ec870932b10ca0f62870c1a9027620dc39a817721c218742e2863b1a962c143bb50e1807606a409d817721c20f6441b87350dc232ec3ba806d010e2c2c59d8acd0b8215b431e52d19a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e411b832517ee24544888b8919f50d0e78f81a91ada1c4438784bd00760d0c1e7813709ae4b921a1c343112e3c7c0d48d8b0d2235b4388870f097a119c7198a83150a2fac7d58edf0202022c19a89c716820b4c098912a912f06a444b8d8a9e3f0d0c6b681a90e221c3c25e8d8b00761d5478f90e708d2148c5438cb721ee0f3c09d81010302022469950f79ada06a43878711097a362c1a190e721af11a42918a87196e435a873c7552399435e0809044a1a71acc1664f1f868642f41a190d31e3e06a4388803b079e362c3aa8d6d0e1e12f43708f431506319c9da9151097a04047a18a8319824f1c5438cb7150a31c4540898317d6136497992cd2399434e0d48d8b0eaa0d0c869884f02de1974351915aa1a735b40d487110e1e12f47198a851dbe3eac63884671b160d0c348889701160ccc13582f521a6517410a91ef249e07ba869cd6d03521c4438784bd1c662a147d58d8b0686225c0458467066a0b3c76f89c704d62a0c63386910dc23a743d089b310fe06a46c58755112e2a146ae887719ee1ec42b185390c1e16ac2b68f999a6e36560b590e6912f06a44b7858b286621da1a1cd6d03521c4438784bd0dc2258c3bf83431cd62a0c5408a8717d6343465b88971f323acc09c81d902024c7c755489783521c444b18d6d0686136c44b81372779225e0d4877f007621d46c5871102ee3c1c2c5911b214e225c8aa85b8868735b40d4871106863e642338d95216b022c9bb4f998352258c388870f1ada00ec7c9c3cf020242d26cac34303521dec3bf8963007635b4388870f097a362c3708e3315062fac6ca810104f608d41da81fd03ea1ac439085c10aae02da1dace6f076a0b126cac7110e1e12f47198a87196e2a147d58a81193a2a0c63384671b161a4437084d9106e04ec57683a907563a74a1a8f93010e36527c9cd8b0e2207d478b806d1b293c5e3bf8711189251626cac181066a03bc07d87a11d6d0d0e0d4877b0efe258c6b687110e1e12f46c5803b1b2a3c1c26c8dbf0a3e2a0c543810117d632dc1a18089030204a48a143438e221b8413f819f0efe362c0fa943906863aa2783c1a902023e626dfc03b07be35b26cac03b10ea06a4a20858b17ae16e26b6c1a902ee00ec1ec83d31ada36fc8e180871e0e04ec30f85391e2e36542d74f178352259c8eb4f078352259c731c7570f0936fe6b681a912ce05dc6df8e630c3e1e243c291bf18b1398e6b681a912ce05dca128785168e40126dfcd6d00760f4c1ec81a912ce05dc86a939d1ca6187430f85c51b7e400c3c2867d200136fe09b846b0202405c4e18dbf1bfb1bb46dbc73f1e0d35b601d83d307b206a44b386e10e1e1c446c584c502021a446db8dfd0276475c0458185138627145f58cc11f564f1c1358d6d04f650c411c8237177a11ac5284d6d811604ec0808185138a3eac1358d5d18e2270c5f5945d08d644e46b6827b047e4f3a6fec1a91b6e259c85e4db7807606a4388810107a60f644b38db7106e3c5c0458dfd007606a4388870f098a04041e98db702760f644b38f17011606144e18cc1278e271476f8d5d0dc2398c23591390b5e392c9454f17906e1c4408090d29b6f06a43878d8b0d2200ec3888101098a1b841e983d912ce43543a8808708d636dca1286a70d463af4a1381292272405c4e189c517d633047d58edf04f64f1c9e7823f290536de0438101098a13a409b9139202e270c4e08beb1982319c64e827f276a06945f988332545367e28690d68a070ccc19a82f705aa3002192c677081a353a132c02319b506a60d4817700760c944ae826507ba0f6c43b8503194135b610b8215034a4dba5a4c1a119b1140e23385030972148c5428a891dbe31f48f94b318e521b9c3b84aed89a20bcc1d54265864a06a44ae826510ed212e2598da2907f43a46379076863323b46dc426583520c944ae90bd02ee21346508265260a140a132c1a9107e3284426803b064a257485e831902ee0f6413285038e3624843d5861e84cb022c09d81010312270c4e089c5196e33046868c711f5635745858f170b5e099429c861f0c3633fc2f68bcd03ea1d848be4325863205dc01d83250a060f741ea83db1096119c25d8e3328022cc45428caf0e5e1ca437086f11aba3b7c56d861d0c3e233c60f85c50a72241447e85af0b4a02142b8862d241e30041aa8aec909700ec1ee83db08ce0c6425d83d5035238cc5418a85198231c47d58edf119e271c60f88cd110a212c0468217042a0ccc19a84330d3a0bd417b82d311622d944e78ad7000e06ec07a93c6909700ec1ee83db08ce12ec7198a851dbe271c1ea81a902ee2d244258b2518ae06540949177002206f469a81a908ce12ec7198a851dbe271c42584d7150232745418c670dc243cc9ba86910e5a47b25a4d2d12401212e23384bb1c662a1476f88cd151231f437c87730d2a307c5408c9d1506319c6608beb09ae1cb456d8ad9169247ac42591ed0756041c17b92a2909704f40a1829b19b2041c13d45038a06212c18c803b10764cac1e7484b8a060c6419281a902ee00ec4b283d910960f4a45cc3550745212e42588b8963f03c44c648b98276022c0c489c5196e3574585808b21ea41fc3bb85af09fe1c9c29c8ddd0c3243dc3f688f6909704ec04586e11979140e18c8325035205dc01d887712ca12ec4258503079e) (ReplayFast.packedGroup 6 0x32740bb8c571a42065487b812922ee261c008883317e50d0e0d48343112e428a4f1c5910d7a1e2244bc34300760c4c1ee83db07aa06a4370870f0e221c248fb88970b22135c8ed814915062a045f58c67193a4ed44f191f522a22fca57bc0f5046e09ea534cebd279e03d495149e38dc247dc38787110e1216448ed8a8318ce4ed45408c9d0292135c8e78d33106e278c0838bf28b234014699434380760c4c1ee83db08ce0f540d4817710ea258c4b484d90976146c5418a81193a352c4c183430e22187430f85c5289214e42ab925b101e2bdc41b8ceb0e8e4ea44a092430c7e22844bf434380760c4c1ee83d50352258c26c83db08ce25a425d851b15023274541887502ee0d0c30f85390aae164457b8837101e29a403680811d5a0652534c03b06260f540d4896302ee21d41a1861f0aae2bdc41b859112d20f7426c83db08ce12ec28d85530a722a146388a811a1a2a246b687830e4e278c802810719d6345c5344d6d80760c4c1ea81a912c605dc43a83430c3e155c57b88370b220f7426c83db08ce25a425d851b150a3b7c6388a81193a16dc10b8c1f032a06847564af7a2ee446a2c8c1a902ee187c2ab85530c3a02c4361923703290d0e0d48313007635b46c5877f225a1a441ee896909760f544b184d907b6119c28d8a8318ce1b849da877b0e122a146388a81193a2fac43a81770686155c00780bf0b2220dc9d491f517e604a40a4819500da2bdc39d92bc9adb1dfc6c580b11e2e2f5e35885c08b23162c5eb43438c3642a439085b90162029c0c7858b23ea4f0c41b80e717e60524162431383520d0c6df8591062646cc7ba4313807638241e78591035235b46df831306863c9441b84d9027611a40448de31bee0dd468e4e099ada38242c881a91b7e0d0c7ba85391e4a022c23392f70b5e4afc5564e09862616440d48d6d1b7e0d0c0bb803b1c120f3c09d84b90202061c65b8a871e86450e8d9861ea0af277c0f74e099ada415c2c8c03b1ada0c4c0d48dbf0b220f3c7048343216a50448be9142a37f4f1c7fd838906aa4e528bec46909ae04ec41b87470a422a046868c9d13063acc1568dd107560ea4727924303b607741aa86dd22730c1c1278d13144538266df834302ee382401d8591020235b425c8313079e04ec0d48dbf06863d0c5438cb7030201b44bb45919ada0c4c0d48dbf0686164485a94112272450e8d88f74a273021c09c846709b61d1c7418a81150a2a1c6868c71196e0ab480b8263042d42d680387851f271af480245919b7e06a499d8d6d035216427bac34302ee187a704c1a92362187a6dfc313068635b40d481770076258c4b4861d0c3e171429c8dbf1eea0f3c25d883709b204ec7048f4305de01fc0398a8315022a14078898d24b632746a583a90c7618e41b883790e761a4c2b886650f22220c56e4f759f260c4c6df81a902ee0d0c30f853912d2258c6b684bb03563dd409c84db13953dd65de8f7515c13e4e6df81a912d2258c1898d6d00763e4c82bc467216936fe0d48177068600ec30e85c50c3e25a44b183131ada36fc1e7813b09b220dc25d94491dfe1d1c5408d0d193a352c4c18eb3075618fc9218941009e10bc183869920ad3c7e02f800e9b7f36fc0d481770686187c4b48963062635b4a2487470272136c25d92131c6536fe0d4896912c60c4c6b6803b1f2606a44b48d6d0b2305dc1a1861f0aaa155c2a9861d062604046df941b0d8604e45a0806d0b8216443344dbf820212f496c4af7897a38cc5428c7108ce487c10b81a50342356c53fcbf709aa4de2382c9dd183e085490d869703dd0c4e53f8d6d068636fc189939d007612ec0d483cf1e3e394c77f8a87196e2a146388a81193a34345418c6709ae04dc0bb861f228642f443b84690112085c7338215102e06040ed81dd075203f4078826306f233641568e9d15ee1cfc338870494ff35b41a18dbf06264e7401d84bb03520f3c78f8e531dfe2a1c65b8137020206040448f2486270d0c6df8f1f00760f3c6b681a902ee258c4b4861d0c3e136425d85c5062604dc7a18a8315022a14543925b1a1a3b7c65b93bd228636d40448a7f0302098c156873f24810c4e0d48177068600ec30e8bdd0c3e178c6e585c51ada36fc1e7896309b225a443a8f1f12ea50ec811865d1b6a022453f800f025214840cf8011223e158c5418a85150e1e6492d8c711dbe32dc3d98313042a307c0c08791020203c4131892b0516078412a83f907ed3c7e0d4817722693c1e23384bb1c662a146388fab1aba3b7c7338215042e0cd42d589c703b6008420481bb0b122a744e84dbf9b7e213c43b8d6d227236fc4278467068606a40bb896312d2187430f8bdd09b612ec71985e30a722a1478f8c711f56357476f8f0701160cd44e3912705a60b448a18e0d0376085446685ab139a076c44f8a8d0b11450e5de87830ea23dd433451399b7e213c1a181a902ee25d40b7865d0cb617842f191319b96187a87bc9c7224e37f456c4f1f9b9638444b7911b1832015c5eb47fd950a3eac76f91e10f310d0e6b681a900761c4478f834302721ff41e784d727791ff678f8343027206a46c586911ada1c4438784bd0dc238cc5418a81150e2fac6338983196e04049da90171682396413d827f00e201f411b832519f62fdc48a84db0e8e1ff492a4cfb98ce2fac72c827b04fe)) (q (ReplayFast.packedGroup 6 0x4d47fa8719167619a40fa8ea90506252a7fac4b9256609fc00a8cd89fd307d47854fb5909e00ec3708879079e3e5c38c8b3b0cd2162c45f85c11f4b01b47f64f9788ce12e4775484986be00ec1e9896b18aa3e5c44b8f5b07a621e4424859b1fe93e5e4b5835f0f5e00ec082872318aa0f4c43c8849108641ec59d84fb10ca3fd49b3855d1eeb058c87f47af87a63d6a1afc03b0dc20d7c42a84d917a61eba7a8c16513d92f4e2348ce48f5f04147c886e11fde136459d8f170e3219a4961858b03ea1ad487e8fb50b821e4c3d7806d10c611145e98df69e2f1364695c4b91a550d7e01d896b1e2e0d7a798c0d71fca00240904f178e6a1b8409d88371026041478b876e9c3b37ec7988ba700fa387278bcb0716222c2c55e8e1b159a18340c2863d0a724fd21afc03b12d61b8478b8fef06bd3c5e01d8c550dc2225c3bc8b0716222af470d8ba500753b860f8806a9d5b28b45bb4e4d80fa0b4c9a581849c131dbc7708c1e9bc7378c52d4dbf8a4e0b046f3435f9c1200ec082896b06be1b8443c852b07b214a46df8e4d0e4e4b0c59d86831d593c1e1358a509c9b1c8c59d8e4d059221140b28db326b9249e493890c9bc72a542a74dbf820a204c39186e1025204b40998b3b1c9a0b2439392c30cd61a0c34385c30b720a240368db30b1a190406d87990fe61f4446888f5090636fc44082d5121a2e645c68a3113063e5c1984dbf9b7e20cc6008bf705a6378a6dfc8130ede2c146df89832776228c49c4e4d8506094c6d982329c1300ec082896b0e460d7c37088790a5614a459d8e091c9a1c9c96185591d5b170c0368fe89c9b1e541638d6d03e205940078db30aba170a704c7950f36041439186e1025235b439392c30cd6156434287b1059e378e4098de307323d441c34de390261dbc6dfcb07160a33044c18387072a37ea6b6c2c90cb6094c2f543ad85e610d21afc03b12d61c8c370881710ea210467b879b06be1ce409b84e90eea2c44582899f1b12386c4c182ad055e24fc6fd8941245a234c46a865f113e228c58b8ad713e6276450e824f000a03cc06781ed03060eb4043830686bf3154370835f0ef22c1c5888abd1c36225c5d24d178b1e02842e04ba5902604147f1860d00da14e42e148978cf61b1a1afc89706be041438287230f361b8459d8865174a061403685c30b823e943d5865124663ef41644ba59026205c4e189c119822af464e8ff71ff618346e98d530a7216e432882c909920eac1d482f706ae1e425adc45505e6297e45189b694af204c4e189c1196e330455e8c67193a2c2c7fb8ffb0c1a374c3b78a5b0e622b6c74c8547121a24bc5f9435f8e0a205c1af889788f202d41a78b3b1f491c16961864d167615642dc435f82521c8c59d8865058a0b240ec84c90a4e3ef40df8289046608bc06e8d370ada1c14036812905923ef41fc84c9058a0764099812d020a1e6c370831306be19849d34865850a0a0c12a93151b720acc6f343138e621cac099812d0252041416282c903b213247de83f90626115417988a31fc63a8452b470591421cc434f8ba512810d7e189845505e6228c1a1c9b9145a09aa189c813062612bc52d93bb17ee2b6c2a3860d158a29145188b5b070d0c4e74e8b99148a0e347fd93ba8353119419a417781f6427a01dc3430352225c1af803b02ee450a01dc03b112e06a41af81770c3e1e143c48b190cfa401201dc35f112e06a4731834300760c4c1ed81a9112e0d7c792808d07ba119c1ea939d09b212ec28d8a851f563b7c466889f066a0b4c38287850e4e25d44328f07105a4a2a382c35f112e4e740d483131e4a0d0c01d83dd07aa521c393878486bf225c01d831307b60d0c1ee846707aa06a4370870f0e22362c8fb86910e0a345c3a98e3319d62a0c5408a85011a2fac6388fab1dbe3af490f833304d647bc8fa82f516ca2db44c68a5514ca0d7c11f84cb11b6297a68bc46709b220dc28d8a8315022a146338c9d1dbe4ed49d489c71ab61c9c3a3873b19d6023486180f525351c1644b90bd03521c4401d831307ba225c6c5875119d60d0c1ed808d0d221c3c8fb86e108ce0f5426c851b15062a045428c67130631c47d58edf276a521c199826b119a491c49882f505ee508c956870499d72ef43c3489780760c4c1ed83dd08ce0f540d4817712c625a426c84bb0a362a0c5428edf138e225c30e861f0b8a14e492d880f19d620dc7264ceb80760c4c1ea81a912d2258c1ee84bb07b6119c26c851b02ee225c30f8539150a35741a18ceb011a16ba675c1a902ee18742f189b398ae2ef43c186490329225e01d831307b60d0c0d4896907ba119c25d83d512c6136428d8a851dbe271c8938a8318ce32bc37093b51366225c41b8d5b0e762b64a1588371d82261c2b882f715d1225e0d4896900760c4c1ee84bb07b6119c1ea896309b2146c5418c670dc24ed43bd877f1b161c441a18a851dbe449c7d58a81193a33045f5887502ee225c30d865b0caa04a40c7815f22ee055435880110072372c5f98ea90fa220cc0468a68912f06a4388803b06260f6c1a183dd08ce258c4b484bb07aa136428d8a851dbe449c7d58c711506171492d8897011a492c199826b042a140c92382f520ad225e01d831307aa06a44b4896307ba12ec1ed846709b2146c54185c524b6178c63386e1276a1c445428edf1502) (ReplayFast.packedGroup 6 0x2d54178827510e60df419852a3904a2bf47b2929b80da08c294cc12902de22664128ea6876b0cfc295896107a20f2c49890ff09f6226438c8e390cd221cc0fa8b571c360ed41418de7186e1a84036924f859627ae0948184876b07d41da8e7d0d4205a40b18fc1001d226627d89eb1132493c1468031038204840b182c91cfa49ce3568668a49f09541298281024200a40198c3703ea07cc33481cf07ed22664f584fb022a3ce408e816903e20b2c73e8255050230dc117941900b61a84362867f113243e41fb841d05da1e545ea489991321f0c3cb8d4d079127ae27d89eb051d43fe27d80ed020204143b6871b13d709548768d3521d205a40f881c107ee0b2c33483170d5643e2498c08708d643fc0768101020a493c38d89611a6a067c10b89e918e227ac6498b0916f221c43bb8931119943fe2358087208a339c8428e1321fe271434b86cb085e013c7038c7124ab19c410b524f81da041438d8d35033e3aec925c87f1241491e0b782caa1870bc4673876d0a6210e48615237903e3d9290dc80510e5484e40c87f910dd483e3798778a3e725d416451ef902e20940b783c89bff10bc0278dfe9bdb08546eb842f009e37b28f6c10101163d5443888731f921de440c881f100a1cc43798d7ea1a71aac86951eb8d561acc1654c3b920230ea8f0c7270ee947361fa83f3001a058c1b293691ed20efa8dec187031601040a7807b23672c744df5143904a45ca816c46b21fd2f5e3588200839f22540e7841c8f9b01bc03d8bf6867f22f427d852d08960cfc5eb87cd205a0b2c0ec843b218643fc6dc81f1093e446e1df8f69220d43fe043818b21fb085463889c4a18703b4080810504aa1c6c1fb84131a6940b63e68bd7067e13ec296844b117a3ed415a902d01da040408282550e3645148618d35010e2c4473cc19f1cf140b639384fb1c2636e4237849f077e441c7b493b300b601a481647cd97ae0cfc27d8fb5117a0b243b687270f9a4514709c0871f911f3627d8bd7059239f4356852d087622f43b6833f1c4625847da83f308fa07c4111821f0436331496187cd0e320a323e6d2c30e4e13ec7098817220e38bc1b2831f001e1f349d9855b0b7d384e961872722ea470437b8b330c8246f25ebc4fb1c460cfc4b088bd1f6a04a40b7816902c61cd469c8825001e3a2c5aa8e1318fa0f1c12a81bd1e0a0a321e3c1011d4d0cfe27d8e2312c214b445e8fb517e20cfc094816f0e6a1ddc5888e1b030e040412a876c867f13ec7da852d08f222f42368bf121fa0cfc164820505861c9c1e386ad001201641df8777102e12845858c9310de0d2485b880b0f5a33fc48f433f88f211b45f884fb093e09541df910702020c3419f8817234608043538bd6a1fb2fc427d8e7d0596127c39391071feb205c8b948bd89f63ed40ae852d1c4625847fa8bf1117a39f412c8c9b033522f6236847917e2057427d90fd093e096412a83bf185a326c1868197001e046445e86f71a8143f60ae820500b2066a7fac4fb0a5a057487e8ff51c5e1fac6a68e7d087643fc1b69145001a081287fc43b02ba0fcc1b2847d21193fd687e84fb1c462584296815d1f6a10e47fa831f0f2e35341028e7d18ba36e410f8365032e003c08b8119117a1bdc6324d4d81ca35327fac439001a019402d8e7d032e127c1b683f704ba1fbc7fa50fd89f614b40ae83bf220e10e43e3831f00b6066a7fac4151fe943de39a9172a187388c16592fb12d9339e235808719ce0cca84fc44b1b72021c19a50579cee08527fac285123d3fbe69c873517db2fb45aa4e139c262d5c70d9145010e06227dac96d1c45384e69c89611c45291e0438469148e3ed419a9045196e3a845aa8e1306fa21ca7dac08719cf28bc750818a948f291c5178fab1d422a1480b813719ce3c6e26d8e82948f021c23483351e360b54169813709ae0f7c0c08c051382205c5234f1b810e11a46738dd927f536fe2c485ac9adb4b0c59d86830d0e170c2dc8dbf0c9e14b410f927286270d7c01d896b06260f4c6b686e10e6a1dbc5848edf16162b345888e1b160e2af440981050c1a182429e853b0b92171c56393e5258e04e40c18e4100e620c48104d6d8f5e0c4e1af803b0dc20c4c26c8779162232bc70d852126a2147c22e89fc94af02a49544865a6b2040c2548865031527f69ac81051fc6129c432c18700fe27f46d14723811616ba189c96b06be00ec3708813020a1c8c189808921091c8e39a813b106e1dbc5838b1116162af470d8acd0c1a06142d1863c862700ec4b587230dc23fbc1af8c551092219452b852b07b214a418982831bce0ac415a81f10cba35b43cb859c94af0d7c432887886270414409808b154a14f429d8313106620b4600898712961dbc5838b11198228c47fd8ff704d6368a4a5c72b0e622b6a432c03b12d61c8c3708fef18aa212440b887519ee211c432879b062611e42968fbd09ee0b945d88f1b068d0c4e082881301162a9429f83130ede2c1c5888cc1157a28c470d8ffb1fee182413581851b4603340998cd8862704147f787270e560c4c52b8184909319ec362435f8dc20d7c424894b00761de45888e1b020a41147768bd3210a0f3c25384b309aa01bc03d887914b6213c8f28bf69297212442a835f00761b840828fb50e6a1dd47f68b07162201b45f58caf1c36061c8f281290272))) (q (q (ReplayFast.packedGroup 6 0x1b4225823306520cac98a81bf038e19a40fb86ad001e1e1c0428079011622ec4b689671b0a01b4a0280d722f150164b3941d117536161e89265104e13a44048d8522fd4c56046808b08ce01b4225823306520cac03c8085280a070498a8668a80b112c11981d70cce1a1ca0494052846259c3c454238f061dac8bb941d832a066c07683d124ca209c27484c5070636166c283a4a81715bc4508a6aa80b22eca02540992da1e22a02cc6f0a614c160f981f12609096e007825b03e1500e0fa8668a80349ac1c652a9a55221ca9fdc701100e21cc30493f595862d529eecae103ea362a9e1c4db09b205729d9c2a71a1e311a9d3c38d070a244c07c84931b214e763978776a73720948ba539597d62af413f86050a7606e2658ccb10ee94e0e14793799e02045c7b0526586a6499264fcbf715b604f41aa8733193d4dbe3bc8c0d0c094da626b814905594d9e4898a4117294c560fb81f92629238e3ea88e2a6bb1ccc3bb535381822fd29a5c2792657147c5018a88a63f1ce439b8be499af25443f68cd6a62b06fc0de930587ee003c24180bf1b214bde3db83350662108c029858910520c22963c6e11c72319295ec6cb0cda1992956c95f1e6e475a951c76126a546ee3f185df23760d8a94cc6e30cc946764ae919ca4e33cb4117523792ba328449088910cd147b670d8caf0316061c999807300fe477e0958cd8a1ff136c72e50c3a8a6148a84fc95d1869412e4cc92710d8538a65a68cc10711373e09481031b3f3a944394a7989fa0f2c297447d904e20940b7443b86a2036c0748389101618621dac4fb07a214ba0e5c4fb087611f40e58f750595072e21d833f07a2072c08083b509f625b4298844b07961c9c3ad8755200a25d44128d39187e2d5c5a58e1b1462260c7148db90d7e120c275806d1d521a3449044eb830a0cd4199804b025e4eec21488a3128111f621d833f07a2072c08083b509f625b4298844b0796004423e875b200a25d44128d390cd62d5c5a58b4f1c3628c44c18edf1c5236e40e286bf09063aa40368185066a0ccc893804b025e0b549dd82fb0852228c8b8893a88fb002c21d833f07a2072c08083b509f625b41658e6f07724a647c78dc888770cfc1e881cb02020ed427d896d0a620f2c21d84eb0012002c53c8c3b08fa080422383f304ba0b241dc92991b3d30ee0fa822317b330fc3c04a79801210ec4b68755187e0804111878889d70cfc1e881cb02020ed427d896d0a62112c1e58bd90e4e1d6c4ba82b5104a34e45ab8b4b1c3628c44c18e291b7207c4241800f06ca12944688939127e228c2758a7714f2295450f82d1066a0cbc038865297b30ed427d896d0a6210ec0e5833f07960f445ec800d02c614cc1648db901ca021c10086a70f021c3c4058fe321863a841e48b55102e21b25ecc43b001e05a40f882c908fa0fcc12e41cb876a13ec4b68531067e0f2c3898c3b039610ec47cc47d082a24820e5c3b50e2613ec19f83cb07a225b42988c3b039634d40768dcf04a60954043844b17b2003c01f816905961d6c80289751a7219ac5ab8b4f1c3628c476f8185213e0ccc09782d105a623e25ecc3b50e2613ec19f83cb07a225b42988c3b039634d40768dcf04aa021c22580110f0a1d6c80289751a7219ac5ab8b4f1c3628c476f8185213e0ccc025812f05a223e616a8bf714462d7c3298f2a8397373c12a8713082611f421e843b2096072c802866905960ee46cf891d11f21e545ec8920a097248c4904dcf8e263ec44904c3b89f636e45bfc255051a24c60de821b1eea39f21dac33f07960f4449884fb076a14c46dc90ff16fe095461d828d20ee086c94c8e7c9877095438c866903ea32fc73e929918752dfe19f83cb07a224c427d83b50a6236e487f8b7f0dc21bdc83b92991fde4b9c48e84a31cfa0b2433487272766154c8ef4b7f867e0f2c1e8893109f60ed42988db916fe3fbc4768dcf0e4e45d43ba882110362c445858e1b192620547d9d21b0f21373e6ee895507720b2a5bfc33f07960f4449884fb076a14c423784751b7243fc0b792e716fe1c9c16582c90a6607c410f821b0946127c00789550cd24b448f691ef0ab64b1c18f81230f260bac01e4b7f82de0cfc1e583d1126213ec97383b50a6211bc6dc90ff276645d43ba881716222c2c70d8c93031621cc036880b22ce3ecc67f919516fe24742c684a125790ed619f83d1079624c487f84fb12c214ac1da92991fde4b9c9518e7d0592076439392c327661b0482591750eea205c40c881f160e2c445858dcf17d6386c64982330316061c90d819f00e201f4600827701922fda825d3b30dce1bdc91b88a10eee3f24582806d209629aa91bc66b15b64bdc0c58f65246e3a8440c92ad18014bde2a986c100da170a951c23525463d9443891c100da2d345a78b5517d63b7c63e92d10de64bdc13a84ad097e1ddc4a58a5b1146115446652f7833e4b9659d8232a5a334f443852a3a54607cc0f882b5253247b496392cd90161bdc65452c7902e196c32e85e10b1a353495ec31f23dd47b640f8819011647b40c58c011d424ab65aa921aa55328145ab51ed81164ecc84286f31295373e036818b196e3a845858b5510e6202c8f68cff1b9e459a951c23525320b2c951872725864ecc36082311bce01b46d9819f03163d9407289c3138a3a848f78beb1f56) (ReplayFast.packedGroup 6 0x421c8404435807651148e9944912d61bd41ee876f160a260c5888d890a5a112ca35946503ba228c2738435055e25041788129073e205c7175465807651146c291d3289225ac37a876f160e319ca32881325ad525e29d8f7ea92b18c42d6549391a61fec2e4882b15dd5196a24896b095e13046a99464a91b066c0cc809b1e01521e8a98f010136056c0cd5465a88a36148e9944912d600ec37a83dd0ede2c145838abd18ce2c2476f881313062c2ca32879111a624344419487291a13a4a48c82d1bf552360b0884f03360664717805b1e01521e2e4882b0c120dd4577546b87ba00eca228d8523a65124840896aa8cb4d1460f50818dea1dbc5828983161635f45668b07157a51b4094946b21020674845806d016220dc7159464a10304a437a80ed1e0200fc0ac8813204213a441b86090c1a08ac31e85c70b922284840546d83320444846546b82aa45dc08b9216a5af382c48992d71229519e5838b0518ce260c7c089151d8225028e9c3dd23a551965668d7d212637e2a29c677119d51161ee93418e724c7c9a04d85a88a0f74a29889f1b09514ea2283dd1b0a00eca298b0516de3a3c1ee896b27ca14daa30c6f70ee5514ea22898328a625ac982945990664f5aa29c03b0dea1dbc4c1944507ba2c2c5848d7d1dbe514ca2c894110661edc0b0819b00da16b4058545987ba13242748161109e422c1e280db2119514e4c18d4b1062250449c84e709c223544628e990af629ac14f863ca88b0f7401d944912d6259437a87390ee62c145848edf288a260c44f8879102e4f5c42754459306227c39c8831045624e427384e111aa3a7c2bd9444a8930f7443e4ee39dc61dda406c80d0ff61e42a22c1df14d55106256827aa84b09eca12827ea81303cc0c153d9826e06229cdcc55109145e62708a5a9b0b25946ce40f580da021403c808b0656119c6c280f5047a00ec4b583dd12ca1bd422a8461193e1dbc5838beb19824e6c8bc53a790264e9c2578da319b2172c07c8608a74f204c9d35179811601e4042806d22f2066c076815d1852045c73a84c504f54e6e765803aa5eb20dc9168da319b205042e5863a9d97204ca224c9f8e721cd4194c15f033508f607a8d85011a022c233832b00f20214036823d07a2423c8bc819b02c205746148737022e4bd437b939b12c108f607a8d85011a022c2338329065601e4042806d089608f44b0880908aa11844399265169a2d5c660899f288a45fc08d819502520e9c4149177037a08cc61b8d350d4e212211ecd850116119c1948079010a01b44138871169a2d5c5a58cc1133e260c11e8c9f1d96118493283a5074e137c09483ef032a29d407684c727b13b2e6c2897101e9327e21084271ba60e941159449128108f66c2882710e22d5463e8b4b13062d5c4cf8b4d19820ca4195808b00f20214046806d052611542309265074a13247aa823c852721c437c8d3c847b209c22a846124ca08f41d2917f074e13a426f87f9101604a46a9819517161e448c688e7113e07c449c8727059503d66c2808b08ce0ca403c80850896502429b83d1052603d437986e7193e209c4388ecb16aa0d54a324c9f88ce112c045808500f20cac1948d85281214dc1e8829301ea1b9c2988c6f07f213fc26486f308aa499464f823d233e3b2a98ac15f22ee056c0e1931c81eb0a4c0458467089614dc1e8940906520cac03c808508aa1184932823d01ea3b2e4388b57133e3b2c1d2423d900a4c5490d40f5903a208c932919f130e2fdc6d180f5047a12b41c18a43140609eaa02cbf7233d2d4e22585308b47202ca0242938116119c225853707a25024046832900da0a4c08d81950252168c414887116ae267c76583aa8b47046c5a991768527022c233844b0a6e0f44a048d85011a0ca41958079010a01b4405853128b2514c37a8873169a2d3c6608abd18ce5104a22841f084e0a4c07683870c1a0d541ab853d0b462fdc600919f15cd516626488291bbe2d5c4cf83ab025205240ca8fbd28af3c040f88ef8a8a7119c225808d0116502429b83d10a6213244058d85065601e4042806d28a630dc77c81bd18de3ef48bb88270e72065443980ed169a2d2c6608983071a0e1c4a083fb084e4992a29c44128a6044478081f103ee3c6487d828d0936097aa29c1951a42017c8bb81bd263951462e280ea852713244058d85011a022c2338329065601e4042844b0dea21cc5a68b5716963304633899f13065104a2284270526209c6e98941074a51260658739000e26f40a6429389fe31bc0df829321d151169328385070e12bc07c8d90a88310041fd8914a87314c48748c6ea86713fc29854318de62b6297ac6f9101213144398b4d16962d546608c67130631f41c68385122a244c07a84010fc2124c5fb8b89146e296c1b18421084e20a411592f511d150b6660942b969a21caa12c3ff1ce9508e1d58d259a4a21c2a04c08b08ce112ca0e4d8588963614a04541d87ba14daa04c08d00da51ba6c2c08d177a361298ad18522fd4c161e8901aa4e71bec5fa4d85811a01b42258233260a07146c292730f0d3616046808b08ce01b42258233260a00c40e281bd06520cac03c808512ce25b445d845508c2500c6c29178a60b0234036844b046601e4042931503ea2cbc22a846126094c5622a8461262950160868ddf230a0e3298ac08d08ce)) (q (ReplayFast.packedGroup 6 0x16f4a78865c86bf5394a7a94e1001600ec1af8b3b296201b4a7354e5807200ac2de536f82be21e443b923707b50d7ea7a936f0b7a01b443b803b29ca1bd437b835f12b94dbea7a94f30caa171401d94e929c214e42ae855b0f321fb443b8b3b0cd21a949b7835f12ca25744ad86f509922f4a1afc35f1a6953d601480350b7953cea708b3b02521c9ca70800b29e216f47458e0ea9e31a84a77c55b0cd153a6a70803b0f2e211ca7485bd0ab63c24334536f8dee040c9b754ed879e0c3c1a454e9a9c201b4053802b005253a44b754eb9bb625a2a74c03b29cf5394778c6f71de1539601d877929c72c4470d8fe2a9c3170401785b8a9bf3b7c54254dd92ba42f2a6dc21505420622a6cd2372179535e25c851ea9ab116425a851ca9a7002478081bd051553460c3818901e601c466c54cf8dde1dd2a66c7392997069ca64cda51d05531e0de800b0012315c780931d05120fd412f54c59e020652a61ccaf0a415306725926ca97f01e484e54bd8c6a18ec0268586a977223c56d87a30f3a171c30154b9807606540c881111e02163ca5854b7a2ee065291bc1a7246e2574a5ac4db263f4c7c74154b38966296aa58c5bd0b8219f436386a10bdd48de0d384bb246d48460409210a46f00ec0d38467246e148aa57c3d510f152b611c94a795b62e2447454a581da06529b6ca5b27762fdc085838ca683136c290931f951231f476d5237951231f482751d39622413a8cec4b714b542ce0798bf6a0cb01f407f818aa0c7386c822504993a23ffa819c885119d069e10494a5034d3f3e1e98c049b0b25ac8854ce9820a00ea5a2c3d319a1069e0d3820900762d14674896b020a41926acc6f51ab133a60d38c8d87a621f25a2c3d32681069e104803b020a069a38ec08727b1091e147828903821c720d3c247034e529c01d86ef12ca082498f8fc6848f529c39990630d22259401d86e10dea2474490919d246e23ac3348891112a1e6463783f7116a364c3b390bc84870f6429741a7a94e082412381a7010e12020d3cb45048e082401d8183138627044e28cb71982343464e8c71161633d43b886e315b2199451081a71aa613741a982ad055e0ea41d184870486076c3dc830707060b4c66c41a788c6085c20281a708120e0c1aa8e42968b529c6c2483988a640ca123d4a712ca474c104803b09023f1c4e189c1196e33046868c9d1616091c859872d0cca2d146a984e310712d16240896500760fe47fb8c6f1786323241cd4a7209200ec10491d312ca3f1c4e08d0d196e2c2c859872d15b22d145498737193a270c55e848105e60eac1d1835506ae33a47e78839054e18143c581e5084a30bc726854ea093474c4b2803b0dc21bd48ce883f20ee31bc0df9049051942ce3b886e10dea42cc83b424787da0fac26e94ad055a0abc123936ca95b13741a983a307521ee41f583ed00761cb439b8ad926da2d141538839090e1ffc1c44ce9819e124467454ab85aa20441c354a9a0d6061aa53d06b1f8e0822831d0630411527e66c898d13ba2ae4a4f81eca3a7474c10494a5826e04e43d751d3a3a61ce4104803b0206528e37b9062a94306e46d7917913a2477c15782ad046e08e466d81e7294145e62739178a3bf04c48ef54a18372353c4e689d10476337427382ab055a07948ef549f9ba620dc2ef549d8a7e16baa4dc0730305526620b81d6a92f25aca35c3d910f946ee06991baa8cb27544c6823704f609dc25f81b8a8c31cdc3ba54458e5a1dd2a20c23928814e565f28c04a3a7259443e8965041200ec08186f723a64c7e65b8b0b0ee21cdc85e52eb87fe353a8e9cfc707a54666081807f00e638b458e89cd1566177c9ca508187b2444278fc03b02061bdc8424d85a63e259443b448187b21202300c077212910d648c891d0d0a1c7a104c20912d65122104d44523a60824300803b0dee361421a9461160e3c7c01d8c6708ae421a78fd44523a6082430084351b0a0f74225803b28c22c1c6338b111b12420437b8f1f18461154843c813098a4b5a78fcc67157a112c0ce819b01da035c0948f1f22ee30a400784e9268620dc01f82af28ca40842128d5310194206058819d03362cec3ed4f1f801200c498e8813098a107c96b47db846608c406b80311e3d180601d86f71a5d10d6a228d8523a608241ee803b0dee51845838b091dbe307c6338beb00761f6c21a90811192228c43c8817127e37ec46b8d53098606c496b827f0c023dfa840c8831b6e37ea3edcc67007620343c888d3121a220c3ed8665114224e46dbc81710f11f6e2e68db6886b139c2708d53098622144888929119108268e99445007651244b586f50ede2c1458489831dbe10d426492eb127e23544699241210e51244b591d300760f74a2286f50ede2c144c1843509924bac49f88d70fb6228446a8e9911a62c2476f8b111b122c1c6338abd1b0a4204231919907de354c4f9880d0f224b5c2a28add1efe0dec104860b05560abc066824ea8cb319c1ff83fb1c16525c6fd52eb902e0f7443c47dba10e10d4264803b288a474ca24896b0dea1dbc5848edf160a260c6c28941127a1f6c46b92eb0f22354c86e908723a651244b5944500760f7437a876f160a260c21a84c9127a235c6c289410fb62c2476f92eb0f22354c2319080a10f512401d83dd288a474c4b586f50ede2c2476f8d851146) (q (ReplayFast.packedGroup 6 0x365442783c90a02360c7b5858f001e1634a57803b020a1c9c9618641057603ac093951d0f321fcc47a8e13045954760e685590b8619ec146551b8cba545ea8992c29f0f00342c78f86aa170e249358522908300ec42088790cb60f7c393950a974b07047964841a46e4e5c01d81051db200341af8be519ee210443a9517174a4b8426c84671d0637dc544806d18fa540c3344ba5967600ec37a951b196e2b045d2551b80762c2c8275517908233dc5f2803b020a0d7c05b9045138632dc55e8a871616540c36385c30a72545ca8cc6f510261832a8bcbe512d6136474155038ab2170c33f867b209e2f565ea87b09db348dc1af803b001e163c76c8cf710ea540c08295171a6e1c9c7098704aa2f00ec76c88410bd53b6691b835f001e3b5c2c7803b10f23b6432e92c32a26433ca8ac3df2a17542c4b555138b8219f42de551181620ca2a87cf01033154362da85b30d1d5396262810d0dea11ac3b98b0729ca2c22a85c6f51fda3a3c0438b0716222ceca84cabd1c362e92a83c00f2a0b36cc2c785c0aa07433c0cd4ed782d63b5a777c1651ddd54064ba8786a9ff11942908a87196e1c7286dc8a10d2e2502868c64d0ca253fa5c0c4650a450d7e1af858b03a62e04a7b90d11e32436c01580291a6953be23480871c2640b496c8df7129610ac870c4b321c1530e2348520a1b7074c5c094f721a20d7c01d81050016002486d81290ca205bc43c887712ba25ac26c83df030e32dc5438521089611a459d935ea1b702ac0e98b8129ee43441af858d0b163c6401d810529de170c86d8033167619a433f87b119ee1e6443c887712ba25ac234891f0fda196c3938e130eee0f3c58884d9298553fe1628441059153f62208200a1b7170c59d85c30156074c5c094f721a20d7c2c58f1921b61b1aa7dc3d925a553de00480a71e023482a74cce31d05515656c8a930a9d4346868803b020a02ac37a835f0b16002ca7c8db328aa53a2a65c2b105115156055803b0dea434408294f916754346055835f0b1a002c0048e0f28aa213c67b82e7064243441ed54558156074c00494cb28aa3c02a65c0ab170236b4a2ac87921a300ec08288130dea0f3c1ec8f1789761de45838b111982386c6578389030e0e5428f4dad87b62fa25c0c1d301560d7c0058009034e2e0439c84db2996383c6d68f0107b6065c32888789b5b02ac0d38b8109b61ce4a65803b020a43445dbc84f14492e061af858b00162edc6d994ef17012ede05581a7007642f44ae86f509763bb22aec4d728a901560ed807505ea050c02a41d381560d7c2c681d3014e2edc2ae83d51b5a0f6a5dbcbb717ca3c5c43b4bb783a6029c1af858b29de170c0558bb729f6057ca7b84b90076043436384690cd621f41ea852329b22a0c542881329cb33046338edf1f025392a7dc1d3014e057ca7b835f0b162edc05586690cd653caa7bc3dd033553ce01d885529b252be42794aea9b311a425c810d0dee3d0c5418a8515122fac6608edf18fa09ec13f87731eaa068c398894b0cca2d7c4fc94b110221ffc44793eca96348bc7fc82509e2f02ac5db81d306be162c008896517ca257423492010cd2171401d88130972043437b866b10f20f542918a8315122fac6608abd18ce31f413d8ffb245e182c70587730dae53ca5dbc1d3014e2edc690803517012ede0e98bb707b60f540558dada96253625dbc0ab03a6029c1af858d06521576004819b033a19440b08033180a48dc190420984120f7419441d38156157401d8813098a002c0e98db30246043437b835f0b1653bc5db455d815600ec37b855d10ee21e44b5895d1e2e3e5c1e7455d83a6002c6d98cf70aba2e020e9cdad001600ec09180ab021a1bdca7b8cf70aba53e470782e70b864cfc0e954f9810e4212a7bc03b0dee21dc4b58e6189723bb26d6c35f0b1600ec05586f7021a204ca7784c50016048c5db8c5380da42125dbcc53007a067c5db4c53859e36b41c64a25879e21e23d6c7ad124102ae0558cf70aba0d7c328864d109e2f942c58009007628940538ba9032a066c780803307ba1c0426288131e86314c3d84e3b90fe38ea512c00b015633dc2ae8e6106be19342c58a2529e325bca70cb410cd139866d986c30b8528961af858b144a19a20e9c7b1007a224c0e94a258076040c0558cf70aba1e6c1af864d109e2f9440b858b0022002c33586bd0b86385470784650972136428c8a831502330455e8c67193a2fcc099812d1c5a2c745478ab30a9e28944b48bd8944b12e43808813278e182c92485de81570d7c2c58011001600eca66896f29e219a42ad85c300da02ac707802b020a28944ba8b4129c221da629c87f18a52d063868782944b00ec2e1810500da19aca7a8465097653dc4b1852316822a0c54291df02622fac6338c711cce44ac56c870d1cc22892a7bd4f50076041452354f592ce21da9b5d36b0bbd53ce128854f15232a444f954f192de0d7c2c580a729d353bc2e154e78076041410b8087079e53969e39240a9c3259c6da803b097a1c04a758a83150a2a1c5f58c71196e09ec10a8181046a0a540ec812905890d7ea70835f12dd53364b48876a6df04145a0435fa9ca53d4a70803b06be33dc2ae85bd00da029c016936f299a04a47788cbca99b00ec00585eea963069c26b94cca6df1a8499f866886bf53841af80a726de) (ReplayFast.packedGroup 6 0x209c2748137041a3492a95c96d21914946402886aa29b43ec101420d86a6209c274813728460834aca9577104e13a409b914d008a2c7400389f313b221c45ab8b4b1c3636244c1818702020c0486d9250a8b307041194b6f8e2244d21bcc2f505e63adc66c8da308c20de2106d5952aee209c1ab959d041a021c2358eb706f34f3c4028fab169e21aa180c2a72afa0aba106d59d06ae0d4caca882709d204dc180806f009e0c0c1068d1306f22d5c70d8d8903020a9c15781012af90de6ace830105fe013c413952b00de00fc1a9813709d22834ac995772ae635d4435880906f21c3c0c091351382271479c8d0d18e255e4aa782a6841b5544600880510d62d5c70d8e771b1208340c04301ab3a0d5c1a988272b2a55dc5fb955106022fdc9468c01114620144358f15169d0c06ace835706a6209c3c587bd16de2024180886b19262dda5b7d5511712209c2748b6f1306516449d873f11cd2dbe5b788ccab3b209c27481372845553eac4954eab372a1c6499582841b0a9c131820cab3325bc8ad50dd949e3a840c34301aaa2300418087bd21ba296aacbc70f12da2482acac137018a209c7535593904e04dc0828ea6ab23530cac7ca872b1b324c4384d259a4a0ea2ac5c7bd119956260d281a314b9561e6eb85ad15ae2a6c2c455858bc2185aac1c82710e132161f881c719095606437957f9d4606129fac86f27ea1832abec73f049d38063c18e01200155ee80087829c0319ac35e8e011bf555e611d873f055928364508a0caaef209c7b19575826e061c00993d89aab03140678d55030d55ce41395718e7245caab7c983169555b64398803233d559e24f9566aad72b3c31e4ebb88d2022475d52a78f2a4a9aab4c0e704bd559e072825ea69b15cc2b8934caab32094aac556588b6148aab1cc472ac331e443749ab9c5a26ac04a4be78b8618742ab800f01ce03a40718be6aabf21c401d555d92de1e0aaadc4cd09a6368aaacc7471edd3abe99b8eaf2665555e3ab895f1e51555643888731002467aaa9c6ed0dfe2b6aaa8c45708c6296aaa7c20f244a076c73a554d8ae633baaa5c883258a45a2aa4c7430ade33ba506c74503be250450682aeaa8f2e8c649886eaa8b01bc66c4e71a45239c2aa1c6911d3955063fa886e8b030bc41a240558f2230044c68a9f0b020152a9fc5570c3154f65b588b08bb72c744c68ab30bb61992a9dc7f5103221aaa9ccfab1dbe0ccc32988c6aa6f1e44a9ac81f10e1176e2ed8dfcaa672b6c8bc55319ec634429dcc03b102e207c40c865b0cba30042f08597277154be0c4952d9d4621caa95c073229954a6264853108960ccaa93c89f15d154967c2852caa4700ec413882911764352a90c9e9145a0cd2a8fc4b10986296aa8ec4a9096a296aa14c7f5285154564008872aa071ddc5858c931afa4cf443954fd827204dc42e54f380e206226d4c7bf00a636a2a72cad915b62a4c66c8b6b0aa215e43d18bc6a9b30ffc29154b9938a35742d647178caa163c2c5861b0c3a155c38b800ea203178c2f09100a95f13fc27e93b790521cdc8b9536784fe09ec11d823704722b640d881af1b463adc27183aaa50720943a3863ca0c719d40118d4ea0c31fe440d886ca05720149db4f978eb61e0276cc5712505345608c902a991f02342358217191e1dda5d9c6950f6a35fa5d2c06d0b5a433a493c7390e6e21722acc5590b7d242ea0182ca90830acc78c828c8fe72ddc5ca892711890bae46b84af26ce3fea01ec00b05d6048c01e4065864201941a446419f2e19a205bc35f246e365405b86411082171401d81050fe61bd44098609157a23d658387788fe700ec082896b12ba0f7c23384d910f237dc321890a8c8319041af92371b2a02dc76c803b0fe62ecc23288f5174a043425c895d0a462a0ca6c8beb24b92ece6ca8f1d01620ca406e88750cb52e963f984bb0076204c37a923708ca148c5418beb1982319c48988f5021a09ec42a8ff9278e1b744748d15296123d6006950f1ea23bbc43a84410cba162c10047f3801a48dc01d83dd12d62594a88950f10260664a7280dd01b231749cb94fd058919061af92371b2a02dc76c800d00761c9c3b188f50c820f744b595112a1e204ca724641a46e1d8c42a92370ec602dc26c88f5258619ac393835f1b2a3b6401d84671d062a145448c7118fa190403680b10ee6536410b86e120c1190647a9237258619ac3b1872706be365405b8ed90076544c326864110f21fcca7994b88fe7544c2c684d91d062a044c18a8319822fac542866b001a365478e94c5294a1b0406d86f70972170c13d8bd10d161e6464b82331d521f443f9847b03b223441fc8b5b127e24f44198bb31d1123d691b8727016e0d7c6ca803b1082191ca8a8878816f0d7c91b8d950076213ca578105016e501c45f951b0bcf01b47e440b7a95e3d6c1e9803b109e0d7c91b858f0b16003c2f3806d016e2e947df80e701ba19a47cb88f500753e5e0e08288974b1c9c9618fed0dc21bdc5d245e786be163c007858d295e00ec082884f246e36542f3836901d21e6432d8f4520c64b0a2f3c35f0b1e003c2c68f5b07a600ec91b8d950bce0ebc18f84431cfa094c47ac6f71f2d179e1af858f001e16342c594af0076041442792371b2a3dac47a8fbf0bce1e6433490638ab2540c2e18b1120c62cea47ad23706be))))) (q (q (q (ReplayFast.packedGroup 6 0x35540828189138232744e18abd035a1c9c3a2873f040e44e44ed86050dc21e12103c1ad0e7e1d14393820d015607a40458207007604dc2748189138a35744e08c9d0b8a26442d789db8a7e14ec5f98adb26f9264601d879b0a7a33dc93485a8835b083405581e901163a344e581ad1213205ca7a41ad89d204dc05581e90116083401d81891382343415782ad040e04144e28d5d193a270c55e8d1d07560d5c17a82f7277606b489c8bf3180224244c489da835b2af436d95a10bbe26245598a5b18022c7429e81ad1321081e106803b026e13a405581e901163a346aa8747040d272e09b84e90156272c0f449db826e13a410680ab03d2022c7468d55007606244e08d4b193a34348388747106e3ac49d48f6f0c7a3b141568ce91ba6171c2b7824f03da276c4f94d559396259a527c4590a312626abc8a4f0da21d1415682af046e1a6c4c44a4faaf20014a358745217524260ef81db1aba022c07f853f048a300416c850912f9081e41b808b020a06146f78d09138627044e28e1b0b96171c2e485730ade15c46608abd193a352c6178ec51ba64eec1038811209a2ebc56f87d78dc221fc4848920840f2fcc6fc879112fa06cc6a941e9840e07a40558e51011208343eb9093149e1d1c6aa4a4f841a02ac72880890fae424c0f48a4f1aab41c425d8968949f083401d84e9026e20dc6748a4f2b26282a674c1371aaa03cc86e83a88faf07a40558e51011213a409b87d720e21d1c41b8ce9030e27046868c9d055a293c06783a899d308346744a4f815601cc03f8cd913ea277441b87470112083401d84e9026e3ac41568a4f049e198c2e381ed1ede10bc77b8ad0949f0fb424881ed075215bcab58a4e8faf083401d84e9026e259c08282ee83d302ac7288073011201fc10684e9026e04048be81871386270465b8beb157a343464e8d4b150e55e49f682ad055e08dc5fb8a230fae56bc0f447d7906e18f41d58571085e0c1a0f4c20d015604dc0808187196e2a1c8be8e51011213a4ad2820d22fa02ac728807300fe04dc01d8101030e270468684e90112270c5f58abd196e2a1cabc93ed055a08dc66c89d1055e330413f87d70cbe07a4a508ec9284a14646ea91148faf0404106803b015604dc0c389c317d609fc4e08d0d09d20ab411b9579157a01cc044807f22c638fc0d8860d0c0a1f5c8cc53ed80761d143a395a52b5e09ec11b8e3f131a18343028ab927d956be25c9092a6fb20b49be55ad8dfa069413b55ab8da2296aad4c6e11e49569e1d5882d0bbd569601d870129ae4452a35cab715b61bf429d860d0c0a4fb63eb85dea27314f440886069ca30834728917d026e062465b8a8709d244e443e94d707b144e69de8966a15b0b7420593eca127259c1ec90ac848b0914368d09315b5091612286d10db62fdc29f86049ca304dc274820d031244e465b8a8728d61ce4728546b826e13a41068189227232dc5438cbb1ca3394483894c328d5394601d89691ca2259a4d2c24513490c0615384910601568e3df85a8ab43124436d87e326d6093a89cc20d007602ac09b81891382352c64e8d0d09d21d1c41b8eb11ede18f41568d1d0756172c2e385730ae212442179138ab2b2fdc51b54ff986200544d5549f8e02204c48950878e02421a9b7c4bf071902ae9b7813709d202ac080818713823434abc8cb7150e32744e18abd22fa08348ed949ea95319cc46254a385ee3adc3c8807d250e354aa4fc9670e8e1d1401d84e91bb253d48a88cf707520eac3cd835506ae0bdc75b8c01156e2b6c2ef86fd0a8e18129b7c13709d202ac080818713823434abc8983193a270c66089c5041a45f401d82ad055e4d0c11b949f12ce4dbc6ec915107520d5c6e983ab1282013c17b93bb209a204475b8ac700fa06bc2a3897ca6df527c05581370202061c4e08d0d09d24d0cabc8983193a45f410684c5097e259c2748dd922a2374c9b7549f826e02ac0808187138234349a184e9055e55e465b8a87130632748be820d1cd60bbc2908969096a10948a8936f9aa60ea449f8b8b0fc2239a8bec101041a00ec09b8739294502ae0558207841a04dc67494a8815708341038dd9015620dc3a3813726de18f42b6917d28b54dbe41b8747041a00ec274813715a22b3470d8d89133e32bc5d18189030e0abc1d59337248603fc0798043251937664b3946a840f02ac41b8747041a00ec2748dd900da389c10389670f0e1dac878c6a90b81376609b93d91a3a27046aa8d0d193a352c15682af27520eac7b7863d09220bdc2e3869b21e1081e41b8747041a00ec27481371d06119ca7f8a811bb2343464e8d4b130601c403e82ad055e0ea47b7954f019e1f8c2e3949e81570834274957d219225a41038e83150e32dc4b7957d007604dc055810526de405c036950729cf17040069594840f083486489692afa13a409b820712de00eca7385c0840f13a4106957d2192567c6da80ab12d200ec09b858f001e02fc10394e780da3942103c58f0b1a13a4a618a851dbe31c45408d0d1506319c660820d007604dc0828813097639447fd838d00f601bc1678b1d064227cc18081dd03be081c74e86e929cd567e36180b528b656762c795958b164532ac9ccb7020a061a728c10509763942abec967219155de23c935f046208cc0fb90faaa9f22843a289409a4b228c21188cc841b) (ReplayFast.packedGroup 6 0x19640b897501160224036844b08e211e41fb8065025219446ca90c32b96067c11481bd0eb2540437095d1097a30fc4af86b50f86218aae8c52315062a1c5f58c9304fe040caaf55cb977a3aa2861c44b12ea07d4111875929c230fc6c584bd0206430a032c97501124abc111821b0aca02240458479102e25d40368ea903ea573416485052b9e0194ae555cf99d20a32032c47903ea112c25e8ddb150633043ac95011b1625cc081884710ea01941678813071957360fa844b12ea08d412a95cb097a148c5418beb0eb21b846c5810304f5572e2258c3b12be25a4ae4c4d92b8f21c4ae2cc790a4115964ba8089011601b40b795c51b0656fc97382cb059207cc0f883f70a66127c0078bbd0cd20714119844b08f2571c40b884f0c4215944388b57195e376c61f88910d1d571e1e2833b07915716044808b00da11dca37808903ea022c23b806d2b82570e5978232ab8302245de52db846608c40e192daab7f360c16582c903e64a82adec451270156eea3980fd19b151ce0c3818b008251ca959c81f103212e495987790eee1bcc4a589371802147c63c921aa567207c40c8b11161632bc64992b32436261aadcc1bf0382360cadbd2c312152c8639c80ab16222c2c70d8c93242654d490d8c01164204c483681890992136c038806f2a6f11e486e4b2196424aae07e92aaa0db362470d81310312010c1574b21964241b40c3818b03d20104095919380fa2fda836c0ab09b641b476d8b0716222c2c6608e1b195e324c0c393370a3e484c09584a70966368c6a98a3523be0d8c00b8387100a54da590c7390156464c3bb8b211622136cadaccaf2985569659b865b0b1e3ce4ad255b382722094ad8cea5238d39460d38e50ab5f1b3436d8276ab2724e444f88a10b0d55ae66c85d5130d462e098806f0305237e44f88a31142162454d8a9f000e29542a18c011032237c49f4b21aad63b6c5905083830e062c03d91de964313f40f4956b2b2620241e5877721362f8439389270ef2413c8c586e11e72568459b858d0b162c84460895b2b4a196c1e285e30bc2420aad2c1670c8a54fc0074b2189fa0f2c1858e2f0c8a2c82ad0c08922c5564e76d957f87964442ab5cb111c36061c098812b03d2062c03d898d1616324c43988090ff220143c883cb10e2207c8885525870e0e2420182e0aa0b306c1c654e79fe23f1a4d4cff30bbe15244d454a18de61b9c9f6547d8f2244be4518d52882f0d8c51c879083d3105c0f4912f0901274e17089d3037144be20b8fc71d422d5489788711792548a897c417026e07a423c81a71f8e270465b8ea11a1a2c2c5aa935d28fa4fb4396920b0eea258437086e7225d51f63bc944588f21b8437986f112c214c42648c6f037e3cbc14680a9046a51f477c53ed95b64df6439880524d3467c438520b8dca51128d0c1a712cd105e20b81a72125105e1e58479082e13f4296519997d609fa20bc3cb08f214b41e5847909ea3e148cc8809203625b439c85e720ce105a8cccf8509ea0f2c23c9067082e45f60369162882f0d3c20b931ca2c754b40c550a5837e3cbc85250dd879614b285dd0e92a4941e609c957f1a7141be4048872a09722ec84c8788a08f001c5fb8a9b1802161c44088a111893f3e07f807d03093dbe08281851fee01f4038800717ee2a6c8bc954f1282227c2c34ef7879611e45d895249d631b0c7588e812a0a4532758c6c329cd3a368a68e818b161702728c967191937563df805312fd35567508b551a7134764b3882510dd33a63868668949f3a8c4374a479bc219a24c8c1ad1322202c082952d030e3f8c8228129011621cc5a68b5517d62af463e8a4f148e2a9e045806d020a389c553860d0c1214e42e285bf2342163c101914d033e131413f4aa78dc21c043c18751200245340e09046949f3b6c5df4a478e723a3a4e5c6070c1219b42a749919016136c4c4ccc91d0506b608280ab035a48dc4b4896708ce12ec40984db0a3237dc17792d920962a0c540807d00e204ac6608c6713062c741c4838d146626249dd836311461f74469893a9313204c46b835b1226243c37086e91d821e0c393893c835b02ac4278fcf09b64c7c0828989198226440d682d510220e3425c8a4720e126464c48beb09b604141f584a71d062a1c65b818720ca41148ef907113a2510411c86fd037209d20d6ccc10359262626d8a831d051f5e29e82d510222b7c30687d7071925f60459078921302ac4848c8c85f30be44ca49098272041490546d185a614fc4be41ad8156213c7e784db263e02ac4278fcf09b6041474081ad0156213c7e784db010e41c49de807100fa02ac4278105025638b454794cd0972319c55e87011026183448a82458ce6153a0d6c105011641bc55380ab109e3f3c26d8105011602ac4278fcf031632dc54381ad025604c412284b9149e146422683ef27764db451983830ffe0d8a122c84f1f9e530c83841ad820a022c055884f1f9e062c4e28c711382343455e81ad1a0612cc25c9071048a1d1439f86d11072296a122c2ad055e07740ed81df048a296a0d6cabd08b211342328a5b131241c2055c137041a02ac0f4808b03123a344e08c9d139626440d689091ba526464848dd0840f077c10741ad841a02ac0f4808b1d1a272c09b84e9035a0d544848d1c835b083405581e901163a3401d813709d2)) (q (ReplayFast.packedGroup 6 0x147c8ed91dc9a7f0f341a4471790e216945558b548ca300ec3708cff0c9f1de44048d3e8b6716cc32787170b1e1944326918d0c3a291c30d4d2f88ca2e04636cc73042d2f3e73b8b56971f11ac636886a94571f8447447178c9e28ac8bb87172a263f4433d8b8e9457029c82d47178cd2193c69b90012c264b0c39385b3102e1a443ae86a10b7244b42aa918d0c4228ac5ee85c1016611ac3708773162228c473b85c1016601b410b900d160a260c2e080b3219e02fc0368bcf0e2d28ae3278d37145634bc37086a10b8202cc03690012c261c9c3b98b111cee11ac10b4d2fac2616cc40b864f1a6e1c9c80092c30d221d7435085b90b8201b405990cf0aaa188401d88610f6628ac5e780bf0e2e1b8480087271a5d1c5e370939309d200ec49f8a3108d61c5c65683350f4200848b84bcf8dc21dcc5888b091cee3b7c23588cf0cee085a515c64f1a6e1a848968bce8e2f13a4235886b195a2d5c5a58b4f1cee28c44c18edf042e0cd449f88cf004219dc3d291708c9f16cc2f0864b0bc6190c86785bd1832544c2ab8555226e19a22d9d6130b66193c38b8f530bc2178c51590cf0cba3064a8990409ea71c5c32786590b1e2f3e8c6861c9457163c8c6858d0bc22f3c3cc47178c9e16ccb098f530e2e5844ae68a2a98d7244c6358938ab9b1a8444b4ee785ea3adc4c688d90cc91c5e327865d0cb6162c2f085e30cd2433c33d8c188c9f45dc05381190aae16f432786450e2d0a5e5028e7704f20a5c10895cd041d16ce85380a70136433c8bb918d0bc619642c585b31dcd3d4e08c918d0c2645dc7a9561f903a208c6c05185a05646149284cad83b632b20c6c18d1161587616a8384820f041c5cd550585a6041ca8291f4a95b08eca56561b92c22482b0cc23b0dce09eab0bca6711562c5a5b9cb731281584e0588b3b2c2658562a98e810cd1584e05885c2ac23154c30786690b161962523c5530c1e291ab07c325269608e44748b8514ce222c58b41b9898a2fac63389152452244c9da88851802261c6d78b87037223a424a8278ac1b21ac5a68b5718ce267cb05d3b517e54c7661b931d08860d12b04d1830c96158c30d56078236058442e8195164a315ab01c3cd29ab308c0cb5371a6e21484a6a84a92c05581636e827aac0711346a95601a53a1dbaaffc14305ea508aafecd3f1d1d57ee0768129032957e621f831cabef1f8c1aa85dcabeb1be465453298de22b62630c86f18c24ca2af9c1490c7540561c690150c1957c60e081bf269e242a902c2f305ee4812af7c88f2bdb2b6c5af526789761bd493353b1821a4ec4954827ea7630434af683ed09a64ec428f8a83150e2fac6608abd192609ec1c683890c1a1824437823b046e1f743d391bb0bbe2adc8cf55edabda50ae55e942aabdb043430686750046332428f8523099a0ffc9e28465252250b41c653b1821a0fa4269851f15062a045438beb19822af46868c9304f60e34306860910de08dc01086750c4e18ac70f8cd519b54a4601184090f4e4a427dcc2fd1f71304637b93b10cea30429d8c27f17d64ec2af5d203034d57a637185c70c11579e2e4882f0c75577622695d989a2146245cc65b02522fcc40e8823233e1e4455b8d530bbe0bcc45c55cd80ea114c73a55c1811252e47f1559b811a148454290c318e2357410a869b0b59430686083c0aa43137452d548985a25222655c2f308a632ac41c548988be548490f517f9cee2914518883906620bd4932917e97db2fb4439495391da13cc4a950c3811a2a145438a8918e23eac6ae8c9318fa085419a83330b5a21c44398777009e1e843e9862d2b0d3c2e69f877680cb0224045806d1e16019423c8c2aa15b0ff485640659e16022403680651857574c4318bbd0cd208cc11881c503e6096c12c83f68acb1a1c39240659e1601944ba8089011611c41fb8255177a159401d95dd0f065404343872512d115960448f0b011611c41fb8bbd04aa128c24d844b0aca08d4032897500e601fc03694891856430c6e4895b1d52257c44e819f097a148c5418a85150e2fac76f8c9304f2231c4828872a91302240458f0b08e20fdc5de84a30936112c2b2806512ea01cc03f8129025a0b2c5fb95cd104e0e848cf8dc90a42257c54388011a753c2e2b289750112022c039807f29123c2cae0844b08f2579c8618129059213249a7959b0a41430e044808b218611e2ae0d5c1011201b4aec82329857136461555e79cde0b14264934f1f7a04a4615c82710e22d5c70d8caf030e147c9a880ef18553c2e0448bbd00da0224af389751e16573c10d95d8abcf25d4af4548992ea022403694892bce57a60fa86b91e170b147858d94abcf522404489752bcb2ef4a7055e3958a2b046578b950a36114496b548981120194a448bbd2bb957864b384791f7a090aaefc98d1019577601d81030aca25d4044807300fe01b475482331c2a1e0ca8081f503e2112c370896929d6430c5418129025a361c55e865d131a17142ce86090f662032a44c03b020625d4044808b2bb211e410d82291cde0b14a8084c9025252244b455db987e51faaecc089177a01b404488632bb219a2032c08900da01944318bbd0cd208ccaecc6870eb1406680c8186abaf1f1c1a555d58f8a1672ae9c86328b32ef4a2c8668aba325b46de55cb8f262182432c4b510c9218e0fa86b90461) (q (ReplayFast.packedGroup 6 0x20244358b4d16962d3c66089831dbe48bc4a484c500762024633924909d2553c9148ad915b62ad4aa885d924b649024a4c4c504720d4c9ef4851876602f43e2885710b6205c01d815f12ea195c69b85c50fca1314404886b169a2d3c633925b1dbe4924914948308d6326c8bf47e58e1e25b43c247d58e061624349869912811c0e029804d0755193626c8c46876700ec40b85b310e22d3c6ae80bd10ae45cc39887b30e562d5463e920f15b22a745e28a930f8a1c9c39c815f0cae1de45ab8e77169a33041d9942703b219340ca917f231a023401f8dbe8c9b00ec0368c9b041e0684138826f205615421d9c4b916ae32bc99340bd817a1c0c88687d50fca00ec0af88171b7606548c68113076607c425c84692b1e148a1d9c4b902be4fa4393864d0ec601ac1d98da51e851f9605e8703221a057c4ba819502264fa43ea80bd0e0644340af8195097246346dd897522b2205c2d9803b03e2019c6cd84690a462a145438c71192649fc43583cd101221844af47d58e06057c05e803b1b7606541e8918d0faa25d48ec915910c214a4a2f8d9a8fab16cc01d80bd0e0644348bf88171b7621c45aa8c7d169e35740af81950226463408c83d122e61de439386e10d961bcc3ea808d1ec207c49f347d5807616bc2d685390d26561443092b08e0716cc381803b0faa02f440b8a6902324634089811b22ee00fc8bf819b07a221c48b98b57169e2d5439387330e721cb4518899f1aba31f48c188510ef22f843cd86e10de6466c56c8adb153a25242e287e5247e04f466c808505a616b419882f70b111f965c484e309ba354c472846105a21f94976c2f7065d48fe1d583a905ee4bb2534c703007602f440b81950c9621c430e929f16a91c0e05e87d50e0645fc01d881714d20674a5b819507a204a4325861d0dc2362c3878691098a202475a960894d302f43ea870322fe00ec40b80ed023246348bb803f033629a41e8886b169a2d2c6608c671306476443084e92a9e1f4491f896d098a0e34914922f23bb0b4c2ed51d98eae22ec8ac517f87ae06748abd18f23191f563ea803b102e455c08d917310e2249c8ec8b56a2af00ec3ea80bd102e45cc438892716ae135c65791db0a42530c22594c7296d1f5638187d5102e00ec89bc4b909b644b6ac7851ea0b7445c33790418cee09fa7fac93f244e3cfe11d86cf04f534a61d583a905ee3adc4c380c526cd2d9eab08e6a929334dc6e586168fab1c0c7fa803b10ba205c14a9561076d1c0e05e811b0e220654325861c876f135c6234295901200ea05ec0bd1e7e25d41db40bd929202f404c8057012e11ac01d805d007e01b414a90411b361e643cd87030faa34a45b3803a9feb257c8a34b6787c206623eac81710ba136c2908a81150a2a1c4c18c711f56324c4a0893f10720ccc43587bd0faa2bc6184898f0f211c0e05e809700ae3cfc14a805d1b361e64820809908d600ec03688170e0606641e8886111761e14370860f0e1e1c4440484c5291221ac0838c1516ae2d9c8bf47038076205c3088a691fe90a564a480bd0132015c79f809708d600ec03688170c8e40043ab866b0e121874076811b29120a54534886b169a2d5c5a58beb1cee28c44c18e67066a0b543818dfb098a3964a994a6980762024381c96d247d0a56a44803b09b612e42908d2f15062a045428a8703422fac6608d0d130631c47d58c931c3e40ac4a0893f042a0ccc43582950f7a1f54404827b15321b3c578870292931c9c53483b7817a017402b8d9b1e7e016401d94270596046c3888199076e1e14430894894d302f402e80570e4e366c3cc90410132025c0368a690f3611ac69481990076205c1f0885d0e7e136c2908a85150e31c476f8c93042e21ac3fc9453141d34a608d861109722e045428fab1a5129a605e805d00ae1c9c6cd87992082026479f809708d600ec036881714d20664308915912da20247fac86b16ae2d3c5188d299dbe4e82534cf3f017a025c02b872700ba366c3cc879b2082171404c846b007600fc036881707a2218465588bb0f0a362c38787110d2220242628ebd291221ac0838b8f0e922d345ab926505ee1b545f58cc114622c5453447499a521d2279fc03b017a026401f800d00da205c79f8ff50e661ce43968927230621c43cd8b57169e2d545188d5d18fa46945d287790cda2b645498a9d0aa2162401282f706613fd67fa803a9ea70f440cc4f3f807616cc40b80bd1e7e017402c80571ea61c9c8b9803a9ea700ec6cd82cb09fe218427d4f3f812e026401f800d00da11948b988712b362d5c5a78b551cee357463e8215042e46945d287790d360a8c21586750d96381a05ec0bd0bc6315c007802f0bc2326c036803b0f32205c4388b57169e28c476f846b274102f68c6806d102e00ec30e86e1225a02f46118f531b161c3c3888bbd03321a448ad8f3f12e60f8442e4f3f80760f4445d8809098a264c6858f3f04d53d4e2d9803b231a187437088171ea502f6896918d0c3a01b440b80bd0b6600ec3708f5390e22d3c5aa8d5d18fa16b43b7856d0e4e34da05ed12d231a1874370806d102e16cc01d87091b161c3c38890010d2234dc35886a303321e1c05e88bb07ae0f4440484c513260bcc5c740bda31a066401d905b017a0f3440495611ea544b68c69156a0b700bc30d504180ae017469b4f538972) (ReplayFast.packedGroup 6 0x520c3ab903b0cb63cec2cc8dcb0c2619a499f87829ec316cc1d980ed007212e4017918d023245dc089914708ce148c5428edf15062fac82d87d10f2a178479d865920021d5c02e80670e123d8472c94829ec31f4425c803b08ce148c5418cc120562a1476f8beb20b631c489b9585103e19f434589871d522d74046921f10b7223c88b43b3805e04648bb8113231a47648a3885b07660f44274803b104e00e48c6803f01da13144048d0b169a2d2c6608c67130648bc9e3838d2452553c8ee43b38e1e1f944b683b3200126ee33f892090b700bc8c6811922ee044c8a391d9007649140cd805d00b6196432e85e10c26400424c88270bb225b41d9c9210cfe456a01cc03907ae0ecc8ab8a68876700e408d8a6886032da45e28bc70ce62b620dcd3250eed043e7b0865c807300bc08784b923ee046c69a8039164a326a01cc11b00760654a5b9159037a00e4a61864b1991043e087851f0a4645642348c2303ca065426c8eff231a044c08d876328e9043e087803b150a2a1c5448d5d192631f4438887324361ddc3938ee1193607944138823233e2a7c0dc83b302be4fa442d819503e246320dcc5b30236192c886853926ba2f12087c03b06021d5c7708c9b0b56079425d88090372046c88694b709ae00448b4917f0a36453c5418a85150e22046608edf1926233443587b5103a043c3c8835514320b841c2410f80762074411919f0f2226ec50c810f05c20e328bfc44b08d2531a8b4c45d110a453e28d94df119d06e618087571dc2326c0f281b9005e057c8a3918d032907960b083cd033506e618087571dc2326c2d5803b22d2311c5428edf18e22a0464e8a8318ce33045f5914f101212e42d9922f103a208c8bf812922ee00448c781e508a2117493781b906a6368c6a9898717164a5644093b524ff243c36788e88373311c5408c9d1a1a2a0c660880909720e241d1804f055e4ecc36b8269037149be932928d07450796411881d1012311c5418cc1097248bc5428edf183e2c6c411881d097220246238a8318ce48a45428edf1502343466088cf119a307c4428791130e2864170838506a6368c66a81e5176608ec9d9518f88d2307c8cf8bf700ee076c10a517f8076453c41187570b56202425c802f0b66065432d80ed231a184c72c803f0f0646fc5de8469246145a618087571dc2326c0179159032a066c8c683cd09ae451a8acc15f09ae05828a7c03b0eae16ac40484b9005e21ac4288b4d16ae13246338caf0a46112c234947f0b561b846c591cf0efe244c11888d10d66256a2d5c95f0e1e1e12180c02f00760c040768119231a044c08d9177231e12e41e6882709b2451c8ed8a8315022a1c5f58cc11306324c2d5865d0e4e400449f866b229d16ae180811b007646348c783cd005e044c08c9177228e476c5438c931502260c5418cc117d6136441384b901da1664334866b0b561c9c49f914f9e7e416692892268b570c048c685991b1615b408d918f079a00bc089811922ee451c8ed8a851dbe16cc3c18bbd08d241642d55147a04625d47b0c06727d10c067b081950602057a7b0d14f005e063c64d87bd8bc6448a180d14f005e0654a5b80110602451c890430182520f3426c803b104e16cc3248f610f062ef42348a0d29862a045428a871a1a327476f8c9307560ea446692511a4a0d541ab87bd0f224a346d485ab13f2013c1804f619ec20f32890d437224219528a3c195229e0f34322861d1ec300ec26c882710a21c3a2d5c03b079a209c2d54f3b805e3b8432d865d1e76003a770c02f02aa49ba6dfc6d5122531ee01d887310e21e74411919f152a2a7c8b48bc492932024afa485b88d24ae477685230de61b9c54287c7a5623b7c323c69511990ece8ed8a871512324c63e80bda6ba52843bc402f817a215c3d98817007631ec01786e11b161c3c3888691101213144358b4d18ce4ed4738402f876631ec01743b3817a216c42b87c5076631ec4a484e90f8e205c01d8119231a044c08d9177012e01ac92281d903ee2ef43348d8b22b619ac3c187270c8e185c345822f0a56476c5408a871a1a260c64982ab27ae21ac928823b0ff22b1a4a4c15f12ea2524a3c8d3698f70ecc05e87c50f8e31ec0af91051b7e46340c88ee09b7f0ecc63d815f0076205c05e85b310e22d3c6ae87c51a4201b462b85e30cae4b0c6df92950c3136fe341861a98f700ec40b80bd2ae2215a534c3d7229d25260af89751a42195c62b464b807638e430f43b38076205c2d983b31292192c4388b4f1dbe35745ab8a31023602f442b885b0f6655c40af910d033201b41eb85af08d60cd480f8025119e45a45478a690ff22a62534c03b10e22d3c76f846b224e2d5c5188d5d0b5e407c4678335004a45a45478673194e4a1c13585ad169a2e3c17a9587251e49942eb88dd1629192e08d864a929302f442b885b102e00ec26c95908c971c44017c0bd0f2616cc30f861d0c96191c0ca8783005e19f42b44851901212ec63d886a876702f442b885b0f66205c2d9803b0766136425c851f15022a1c64e8983192621ac40287f915ae2a6c3ea85ab8076136425c851f150e324c43587f9100a1e444c78a99151e2a1476f8d5d18e22a0464e84692462233446788a322d216ac0468077060e26341aa83a487670ecc05e885710b6205c42885d912da451a2ecc03b098a)))) (q (q (ReplayFast.packedGroup 6 0xec6c9895109f213f463788eb0636208c2cb892119fe1a4463d8bc7119e2d9407a933d15ad165e44988950f3219a42cb87ce852f03142d982ab0abe0ecc01d877916123b7c5858d7d19262c44518872d0e66004401c8ca910e21f4c2ce808d0b5e16b429c879f0f6e30043c88a9f15b6263c97b837d0cea0b4414b864a8b3b16cc01d80c510e21ce44b08733260a486c63d8823130e2da45e343b38b660314155800b00761b841d9921726260f4437986e70b3a1ccc56c94a1153a2d3c6ae85638c3e2f7429c856324fa1e622cec03b0dc21ddc30f8b0b0ac2324c334869129410ece2d980c50dc20ecc01c808d055600ec2ce85d907a21a2494b46ab8a72187a344c6911aba2d3ca5045d98556002490e459d8cd215849c643b387660aaa2afc5b3018a0aac00880390b3a1b8437c86f10dca157c5ab8b4f16aa39dc6ae8c7d262602342d785ad0eee1a4c56c8d3515262a740cf8551041e1e2c0ed85888b3b157c5aa8c7d0ef203122afd06f00750aae06285d90abe1be401d94b705561c9c4048c648abf00ec062859d0abe45dc79d86890e4e1aac3dec1cb0ed3209c8b946ab818a16cc017859d0abe45dc79d86890e4e065403681b90ada19642f085e30ed21e6400786ab00b61f3a344c75d19fe19a4b0d86890c3d176e30f86891241157e8bb81950abe14e48bb80c5005e0aac39385db001a178c6b986590d5233fa2edc00f234a35943bb455f8abe45dc2d9803b018a00e4017861b0c3e178c67f800f0b321974940875d032a025c2ed81988abf157c38a861e8b3b17648bb802f0b3a00343de8f3b0cba1e542cc8dcb164a35ec67f861e9af72f840624b258c3e2c9467f47bd818a1c9c3bb803b018a176401c91770b6600bc5888b0b195e324c6be887310e21f4c3de85e11b9a187c29c8ee10cd2157c3cc87b31af63a1c2d74d7b8ed2480c6bd8eae9dc3199c3af875d0ad2136c40f879b26e21e426e6c0c5164a33fc3af8f9b0eb92c9601d89a196161ff6649906e8f7b196430d861d0d52373467f459da2ee16cc017800f0bc63b8432c86a90b3a1e4c30d85690d061872307c08d037117961788069066619747d18a2e8bb300bc59294b7055645dc0cc85b30076031401c8c570bb2176c3af92c321e64ba22edd57307a2119426d959a8bb31c9c3ae90f31a6a067c64742aba2ee00bc770800f00ba1972062c0c50e220aac8bb811b0767488c69a42ab818a1c4408d802f032a0aac770865d1a6a0174015800e8557031408d82698e224ba480040c5805e0aac0628269032a1ef462b4269805e03143fe85d9097a16cc01c8465011a2e045428fab1dbe09a43848d8b2002196c32e85e10c1e165c2f242698b66176401c8465011a00ec3fe84bd17022a146388a531f560ccc19a8a8719262a046868a8317d609a41d989a109b654ec7b08e592af20074060804b0bb53d863fe803b0bb212f401c8b81150e324c4d0953b08ca31d65b88a8494a7069410b49a1805e0314155875720763b8432d85e122610ece3fe85d9097a00e45c08a8518e216cc0468465018a25d47708cc727d109a606287fd0bb212f4155803904d225d474381951dc2315c9f484671702076463a42698bb21a446c580c50ffa12f415580390b663d840efc465011a2e040ef8c74818b1ff42ec84bd00760aac2d980390252057c8bb816122b20edc0088a8315022a1c5f58cc118ce343464e8c9313660314413882314a6198c4d083b3047208dc134898d17161e44474880112250ece1d993b284d308dc134898d20561e424d0c07905ea079c2bb89a094a700ec0b0803905561ff42ec84bd0252057c8bb9159076e2a0c5f58a81193a2a1c64980c51046209c4d98d0d18ce294c37686ff2aa61d245c48c01268623a45a3c80126ad294e01d8161007216cc15587fd0bb212f4094815f22ee45641db8a8317d62a0464e8a8719260314411882713662a146388c6700222d1c4048237047608e425e89151226583c2328a52968f058401d803905561ff42ec84bd0252057c8bb9159076e2a0c5f58a81193a2a1c64980c5104e343463382ad26962d1c48a89130cee1b543a44b47807620243fe40c5807626cc008886b07520eac40082f71d6e447c6008237018a1a44aa9827a93672074aa045d98ffa0aac01d8039005e2d1c094815f22ee05540b08011098a20242ec90d52a4622ec274960d0dc226ca2ecc5d9223e22ec8ad8fdf0d46178489045d98bb200ea5a3c7fd007600e4155802f0332065489184c510120f442f085e318ae11ac5a3865d00ba372c6b9800f0dc2362c0168c150b2e21fc7684b4780761d5c4ba85d9904e17623fec2ab0e1e1ff43f2896d20022d1c8ad49b3936618723fec0390e1e0aac2d9802f08ce2f7430e861f0bc6372c4d9808d20b6197481d900112ea136c741855f0ff9416e01c8467005e057c8bb81610ac61ff49014f61832a025c6b943b38d2e0ab2155c3b3005e463408c91770226451c25c8039007600fc07685b308ce148c5418a81150a2fac6608d0d13063eac76f905b20563d8488684db224e44dc413881f103230043c889df15b6263c39f823b1e7e0aac49e843303da194c0468332a21b1d5c2d54f619ec200ec1d980ed007212e4017918d023245dc089914708ce148c5428edf15062fac82d8a87192633044048e5910d60e241c687dd059e) (ReplayFast.packedGroup 6 0x27044e28cc1157a319c64e8fab1dbe0e24304924901a63ee46d98163106e40348264fb98c1a449c6178fb906654ec610f8530a75b56541b1424392ce090a307c669177a183a9d2c3f704b202a461553a1827620a426484ff1f7a34e41fc942316ae2d3c70d899f1dbe06141d48d2500fe01cc932539383e24dea9b5c4c517d6330455e827d278e48bc304936b29614e3601293898bbe0b845098ab28877204c0f890050eb60ad415f81c703821a2c0e295e1098a048c380800f104a21bc5a68cc1157a10eca288608a70b1a1c3344a91952209429b8cedf119d4dbe44a8fbca6cf25b4802870b26c3248433f8788a6af1de45858c93162228c4043846b274a21c41cf83329947072c405882719454d2e45b8c5ea67f39bc16580df04b926a6080944104fe26a44e18cc1071a031416993c493532bdc080827f28823f8c0c39065011601c49e294652776031454b90151486153c561878b0f1a26a4304533da88209ec13f823b2b1140961468f2f20494c9630283810c054c561088217008607ba97bc37106e61832979c35309960ea2976cadb2bde2dac16892ed11614ba60fa81f11e323c0487652ad8dc241da94bc7ff0b9218224cac57300f22652944cdf90e861cf456d4459897e1164291926b01894a0664b83f6a4fb33a48028780824f20dc11541238246002c093526f897a4bca4edc53d13b5488e404960c8faf2b143eb512b820244aa4fec4b313f926a609c89a88ca319446c5521d8e824e22789cf1307ed485e7e794d0a0ef258483b4b3d80ae2cf28d4cc49235135ee0048d7a8da302143684d1d9a3a22ea903c7a32a9547fea758966907f258441f51fd8ec24d828f7c3f1262947a64398966a3c71314a4f51dd82724a0a642c66719093c263518f08a3b30414a524d478206351a8e7c74128152d6e2728b5a917f1cd445f51cd8e1e4ab245ec3d11179469641391eea31f1e548ff517f82764faa6c3c13b1b0d45a609d9384a2bf136c9035157897638ca8a7d1cf1e493f4e39b8fd29d8f0404763514782de56e24a9c96112a544de0d394f48fb737ac3ed51318a024732891c8bb23f9448633393ac9b3b22ec6ce511f90ba4fe288ec85d280d43be1e990eea0d30f348f1505b834e376201bc03729314096251825e990f12dc6434fa390e621c44038829005d3e6e3939175104e20a43b14f6183e6094c73e4599904e16627a3c2cb078a0efc0f98f689e77575469b4ee199fa39f2757cf6907893a1e26d8e47904a571a6e6d5c510e535ee33381f703ae3aa26b9c8d10946127462e893e98371fdc8af4bd589ae14825a4c987170d2c963fa91e910dd224641088708f9f135c0a482ae8ee3201c0174689904a3db2307c1c7046517660e18c368b9f1bdc2d9c807195116764018e468b33205c41290690785165e39c855f904e551c9eb44f99e32246a1d9cff9183651021d6c80b0dee12e49d84297aa0a40ac2a7423d897e068c13f410f89c6114c0ee83ac818b0b449b740399aa6368c33295af0b9e2d22017c02f0e4e16cc062810f07660a5c08d80390076463401f811922ee044c4a48bed22e61ddc3fc880516222c2c5848e771462324c6be8edf0abe25843ae86690cd6158c982919f10462a5454f898716ba13e411e8085119a233c2a88c7b0d32169227cd2870b5a223c27c85888ac702342358e672b0e0cca2afc9492ae6207c1e889870f2242345ae898f011a52242358a53111e54e2017c0c507660a5c08d8039007604648bb918d005e3cec32d865d0f2a184430985990cd225244488bd51122586a1d9c03908ce0a5c08d84b9007600e4062810f01da148c5418a85150e2a245f58cc11dbe324c63e9619205621cc43887790eee1fe43798bb31199043e14b811b0766031401d811922ee044c8c6802f021e1c9c3b192b322e50ece01d80c5005e0a5c8c68113023604648bb810f0ec61c9c01c85b3076644143b483d089f31a6446243b3811a2fb42af82ab9012072a14bc5b30076031401c802f0556002414b815f1d0e13e41d98199032a0f4401d855f0e4e19742b685ad1aba2c243bc86e11ae5157e0dc91730ada209c7a344f9814634821d9c4652b360ecc27c81b90eee15b458894071cee28c46578217042a0ccc5c084050d36013c73644f988ca1c9c32e856d0b5a2ab473b8a31195e085c10a83331702101434b84851bfd0ece23284d909961d8c32e856d0c1e16b45568e77146232bc10b821506662e04202831b8d2e37fa14bc039052e119c15582970b660314004803b06360ecc051873309f2157c5428a8715123b7c6498c7d10e621c43bc87d30dc2158c46688cf15361ed43ce8ad68abf148429191590972531227cc31b0e4e00bc06282ab052e002c5568d5d195e2c24290877922b21b8432e861f17ba372a1d9c0c50e661c9c01d80390b6600bc0468465218614848ac82a30cba08542b6902513d10c6e2d980c5052e00ec01c8bed22e61ddc3e98b11161639dc5188d7d06360234232860f0b5e0854199879f0d36076cac3431b818a0a5c01c94b50eee2c4465784672406148c25c9606852f00ec062855f07660a5c18d957302c23d4a18dc2ab06361d7467f911c863716cc0178961007200ec062877116123b7c5858d7d192600445f691750636227401d88cd118a11ac07a879d0b5e4c14944919e86371f4c4b080110012)) (q (ReplayFast.packedGroup 6 0xc4c225852b02de0f8c6ca81d912322f944aa8d9311e22f6c3e48bca9233004424187af07c6520a3d7c343293e52da189c52d0a620f8c18989648f5711e4696935e8c830cfc278822f1cde07d416481d30f5611e429683cb1e6219023d5c33f09e208bc4228e6f0592074c3d581bd04360874007852d0a621f6c0b183e312ca0c4c14747ab867e13c41178e6f03ea074c1468d2d03a60cfc14484f1045e0b244228fe5025215ac14a87db08961eac62a81050e6a1bd414a876f160e2c2455e8edf252e57a492047ab820a367a117c56b03a60cfc2788727048e1eac87d828d18b619a434187af1aae33147988e7d03e208bc6ac8478845f14c411789451231356609d86f5052a04146ac806d00e201f40458233089616fc2b6859f0f6635b42e485cb17ee38246004d6d8c1251d431b4d59827635626abc7af09e20cfc0e9856b0f5643ec334866b051a316c39386f509061d8c6518d570896502c6b6808b29a21dbc9ed826a9adb35b481754d1852a0414a5b8a29144e28bca4f8cc1157a260c75082d31f9e18341c38399072a15246fd54b7820a52daa05c4f103a615ac37a8727067e091c3d590fb051a316c3d787631946355c29583e328160484a418feca96f0ccc9438a51066a04b416a818520aa270c2e8925aa93f04145148a2f19823a847fb818529334ad46d1434385e6228c2728342a907022c1af547f952641544c3854f113e20cc3068ac30f81502e06d84a511e61f9c43b52dd957a319c306890d1102153a7d2d0550665355e7d28232994711e4296853112e20f623d7c727194615ac3d784f1067e074c3d590fb258e0a32651c1d3067e13c42b587ab21f60a343938cc5258e31561e992dc9233036c25247ab848e07d4350875f18aa39f41468f3112621f6a2b5c1d3020a0cfc27894370e4e502ca7d92e112d60f4c2988ca3290607040de8229044a4b0ca3f828f0dc23c643488a8b0d52355c0c28071011616fc2b5879b0f5624644689499160a1dbaa4cc8371a96260caf3863d1272227c4bf5483a90650daa05c4f1067e074ca1b81cb2816520e144828d1e3207d43af8f311cf9502e40594370e4e0704961882910de2d5463e940b28ff3cc4a018e7ca86f0b2473781f51e320a3414781bd01ae0482651c12902760b2497392c31e321a360e0828c83a7041419f84f10dee074c34681cb1fe23c8c0c3812905921c9c6518762981f23448f1468d83a6041419f84f1181e518c0c3812905921c9c6088f230ec6209c3464c1188f210d627890dc83a71bdc08284f1086a30440e950ab82de213c88341d3867e4b84278896b0a62112c1e983d900160024a2981d31e4605d465b82c91616478221ac6f7020a0cfc2788483286e4b844b583d907a614c42258435215620443ff947f025236540c387351aad51fe37b82c91cfa1c9c0ec81f10eea3fb40078b11161201c403e80bf14622d6c75b93bb065d10d6a1b88ed086942ae278943702461bdc082833f28fe061c09490ab094210d2a3fc6f71fe150de2788c11982211e41ec852ca1570b2473e872703e21dd40078b0701d62af48554c11867e13c4607d43728c613140828295071a0b5416983890dee062c0c38071011604a406582c9131a1c9c54b87771822153c6075437a86e290aa3cc79511e551d66a58abaa8cb171c2e58bf4a8bf040c4038d9ea86f31f45f0540b9e0a0a3a9c9c0ed0206459a954cf631b553f0e5ab887092f707d487993928d1b201cafe4559902e209c6ee433f87e6095412c940b102611e419f85590df21bdca03803a8ab30954080823504b2502c19f83f3102611e42ac9407098a0a54954827a8ab3095408083f304b2502c409833f0a5611e459d8db3094608d427883d30ab219a40fa8ea9033e09dc5008cb7030e3c8c09492e68ab300ec0808b3b1b6608d4335855904b6003c754803f033e1a1c34682771236280450184c5052a32dc5608b971c16404c832897b0c191566333803b001207142ad803d0f2615642cf81d290272cec6d992e51f8608c433481c504b510d601d896b08690a564098294867f13c412a8e230a5a11e4080823527a60cfc262827b17d623d219fd11312d60cfc41392d0a7a71be437986e7222625ac19f88271eca21c403e8b5716aa386c63e8187256a4f4aa05c25509e2502c2968e2308f2022ca1b8b28a8a7022c3bc8b0b1afa16b45848edf119a1a645888a31210a32f419980ef01f604ec6d454378df2444c4b5833f104e04048e0540b84aa128c11a84f1286e502c1ec83cb0202514c37c86f30dce25844138f6510e245cc03f8b570e62386c56c92b5030d514e0808779160e2c445f58e1b04ee09ec791818726b2062c25f8129025a01fc66d8da7a5ce369aa05c2550116502c78f54378a6211e40459437165151461cf8870a86f1b8437c891c9f3702a46d9825b0176015c16547698e4e3e6c37c876912c1502e87a940787c6072a972cdb325c94fe602b81749f87199c0fa8fc2a7d7209c4388b4f1dbe2d5c70d8b4d157a112c09d81850116474440386090b8e172492053e78d7e1c2c3c053df92da40145de870b0f114dbe490936f0a614ece9d9896d03960f8c29b53b3904a20249d8c86f1cb7396c5ab4fb992ce4ec44b390e7007601b47378e7d200a1d6c5de81290cd61e2480386e1187e1a1c40984c51bce112c23c81851386) (q (ReplayFast.packedGroup 6 0x74c2788483045e00ec1ee86f725c214b4711844b08f2259410487350ede2c1c5828b0918ce382455e8edf138e4f9489388cf25e2227c4518de51caa354c74c8a71101a3e0413395e8841313c40e9822f07ba14b4104868d04b2057c846457d852a00ec08684c507120d444b286f70e6a1dbc5838b0b160a2af46338acd1306183429c85d4845f1f24117857d0aff13c4413882912c223b43b185588afb074c36a83d7045e1f242788871169e2d5476f8c7d0afa2584476853108962334467889d10fe317c48d87271e0915f64388b4d1982120c2be82f322e61cd40af802f0afe043440580c514b515f64388b5518fa2d3c76f8b57133e28c4241894508c2115452d857d074e04a43bb857f8e6a369c4a5457d890621c45ab8a31133e2d3c76f8b5518fa251422a84611aa62e2c52d8a9f13be2d2c4c18b4d157a0d5c1aa8bdb101230442bf857d27760cc407a8c55233651c42c14c558cc61cc447389388afb15f46a44c1183d615f402183309013228449a88088aff31f44628ae50f22221c4a5876f0d3e466a2becb611dbe0b543c8889f15ce23142be857f111e2f8c017867325ed2f6e1aa8351089621c45a78d5d1696260c5ab8a3109060fcc6b99423094a363440980f5066216b402693ba928b23344678333065e228c00b891908161e945f983a50082499236ac22f0f9213c40e98483222614b4413844b08f221c45a68b5716962d3c5aa8cc1157a28c44cf8d4b1306357476f8c7d0daa233c466887f113e228c4a28333065e005c48c840b2846296c065804117ed25161a884f10f92074c8898827072235cc6c68c57128a057c017951125ce065c37b866901da1dbc335859d12960d5c6004945a2261cd43b786e1123d1b5636a83a5065e139448cc8cf119a102c45089351aa620268cd876e8dab0bd417b82f30daa296c6a98a9f119a22848cd876f0e6a252c01795110a762f1236ac6d5119e101c205833500da065c07683828dab04a467e815f00221cd431e863b0ede233c46686e70de6222434c956b15b108be3e484f103a6120c117812919fa057c008867d0a5a112c23c8fa316aa31f45a78edf169a319c00888090da922f660f90548dab20a437c84c524462454489876f119a1b54397842d1d3119f641486f907ae471c2628295169a2d5c5aa8cc118ce267c63e922f276a244c914876f0e6a1b543978ee715b60e9c5c4835711d108be37c87c909e2074c7d18b5518fa08bc24f91e1059108be37c84f103a622f414a84c50f920f5c7d18b4d18ce244c4688915110a48a49da8b5518fa2d5c5188cc117d62d3c24184a51b1a315c117853112e21dbc39386d5059607d412d8669038a08cc33e88f106ae41544748b8514ce2c5c1f788a90d26208c57348f187120e140769088845f074c2788d8d18ae12943e483d70906112c295822f294a0e22117d22f1e0e08d41ab9055065e0dc4169822f04fa010c03c819f278a2cec5ad8ea9056a255245ec6f90f9213c40e984830a5a388c225847912e23e8c5a68b5717d6330455e8c67146222f440484c5276a48bc4788915122648a47838357110a23440369055094a065c197823501da09f41178ec9007e01e44e6918d2a222df4af488e891e3131491783891e0e03b40368196917b0d4424f868d032e03b4262829507111f2627881d302ba0f4445e852d1c4611e44b8913118ae064c07687c906a2131414a8845a85a0e223e4c4f107ea441c1df89471ed21eae0f882ca8d1b028c10f8ee08bab21fc4b2803b021a0f7414a838d059e0cfc0ae91070f62210a19fc10d052a0e249149249106e489c27283951d32421c2bd863c845f0e34062827d05a6336a0e9c33f020208bc0e9803b1292072c21ac13b10523a9a19fc435045e074c01d833f09e21754320897112f639f401d8531205e0f8c0b489311e720a22320ca8b21e61a3433445d589e225ec73e81291cde1c9c01d84830396501c38d876d105214b4889828d051e112c69c81151e7239345a68b57169600fc6608e1b133e352c4c181851ba618f431d808b0c82129446889392b26227c54d8a55000e0b441aa85d5070e201456b464189421eaa21ac1d3067e13c423c843512f639bc73e856b0382190438d828f18b21f6a3d5c36b0f2a4a92320c435067e11e40e9897b09e239f42b581c11cde190462c82308c8311e429880a901c2129465189448ad70a246f58c36886b040423c822f086a3c8c6084435996e518c5858dbd17762582117c1d300760cfc278822f020215ac23c84350c8236f44b088270f5621c23d7c2330b8631242a981d68f572d5c5aa8e1b18fa061c09492fb0591190637c8d3d052a040443788270ec60b2409490de8ad713c419f81d3045e00ec32082c90e4e1d8c961856b039643d4036808b0c93154c36085c28ad7074c01d810109e20f8c2b58b5518fa1dd49e98e228c8313c419f81d3045e040401d812902de061c1f18ea116aa15aca3191128ad7074cac1803a845f25ec7378e7d0ebe4b0c324816b1b2a43cc2b08f390c31074e19f84f10906074c2b5822f059239bc42281d903ea19040b78eef1b2a00440de8289051a37ac01a87ab0626112c11187c9205e24644b288f10f5d24660948295020a21cc5ab8e1b030a23c604585c28f9315ac27881d3067e08bc164864102de36540de828d108a39bc0fa8eef0f56) (ReplayFast.packedGroup 6 0xfcc615806d2765096e11784c5038a099c0808295067e074c01e8967043e34e45a68cc107120d44633852b09e20fcc25293b311a201b404591e30f5d087e0e2803d0a56074c4b3833f04ce091c11784f107ea0fcc1e593a50202131414a882723e60b2473e813b0e4e2ef43bd8d1d169a2d5c5a58cc118ce386c6a5922f071a4f1c92481850c7a18ec0368017008e08cc21d91b8807b0cfc0e28267048e08bc0e984f1090614c4225847906861c9c4ba8bbd007a39f411a821f07a6040426288251a722d345ab8b4b17d6386c518898309d601b40458ea9281e067c380827c843f13c4123803d1cfa08d413381d3068625d4802866b0e4e14c423c844b067e08bc241813b106e087c01d81030e02131412d8b991c362814522899f1f9e09f47fb8dd32789096e14a84c50e02040c41b813b23c64ed448a88d31c3a22142728da3275e421c4be857b1c9a51fa10fc1d3068625d419f8267027613c4298847904b608ba01ec26703a60d0c4ba872709e214c423c844b067e091c11781d903e2087c10d82b5007a127a12dcd3916ae386c12d8dab281d096e23c81030e024faa01ec837027613c42418101098a0a5415c825b0e02182494b85cb007a0d441c48a3b147e290464e8fab16b62e541d38e0b294500f61f984a528f200f224fc26703a60d0c4ba872709e214c423c844b067e0714117848307a604042628295104a34e45a68b57169633046338e1b1462260c1c484eb06a2022c2528c0f281d0d0e2788531048e074c2c182ca867f091c0e984f10eb622ec16582c9094625520e2c1d31b3a13c40e28e22857320dc09d803b281e022c4be8343231100f614a87010079096e0808ac5157e386c5228b5b030a0e349178071277500f609181010c1218342e2853901d600f400741c589e24c242b281f103b20ae40e9896704ce091c11784f109060fcc0e2897523e6096424f8c2b04b63d1c2258011104e21c45a68b57169e33045188b5b0202131414a8389245e0314783807124c907162b282b903a6259c1338247045e13c40808d3916ae386c0f881f507e607141648259093e30ac12d86691e8e04ec0c2808b0ab615320e2cd391696352c5ab8e1b169a2af44128727200a2ef43bd81c5030a0cfc045853928361c04403860c838b34e45a78edf169a2af409d81352262003c0e2823308964dc443f868f0ab615848938701100e37022b2c2b903a6259c1338247045e13c41658e7d12ea2ef411a8ea9033e34e45a68beb0202131413a433f8c7a06142b6808b0b7d0ae60e9896704ce091c11784f100da0ae41658e7d0e4e25d43bd8259093e2094054852d1a72112c5ab8b4b1c3628c46a5833305e20efc09d863b030a171407681030c390ae6278821f0a59099e123822f03a613c424182670eb625d415c833f12ce1594846819b0332441405f8259184603b43808807098a39f48f491310daa07642d18b4f028e2d6c9dd456583a6099c4ba875b067e259c41282b9200a19ac5de8247045e13c424183d70a560f44262829510d62d345ab8b4b169e2fac6608c67146249242b2806d0162315c135928704b2354c73e866503b2473a2b2c4c5052a48bc1188233032a07640f8819f01da46345ad80c50e02326413e433f89e2388c13382b903a62ef43aa89750eb61c9c1178483052a13141e88d0b169a2d2c6608c671a96260c3c486e11b1624549da833e8573074c9ef826783a62ef43c384f1048e0b240e983f304b2315c615852b2119091e11781d30252091c15c82b1177a15940ae8cfd02be099c7e0866908f21a4470a8829128a1e1c4b684c5052a23cc75a494591761e1a479c6e10f0515960e98247177a0ac415c8259046a04a411784f111e6259c45d896d08fa251423c8101098a0a542b2886b169a2fac6608c67018a0e34924922905a61e0c3708d8b04fa1a446a749459f823e6c1184565900e040c5de886f16ae386c0c2806d1d5215943c148f3848e074c5de82b90f0d1a366c58782848f04a40e984f1048e40143ad8975177a0afc133868d1d5201b447981851aaa3ee2479c101045d1a360e98247200a2ef434686870f111a360e9824712ea40145de82bf04ce1d6c393822f09e2259c4b6877b08fa1a340e2868b128a003c06b80e301c2186425287010206201c7b688d111e62d345a587d1157a319c4c18609121a24e42e38ec0928b04a402b806302d208c42df8479011635d45ab8b4b1c36352c0c2863b01da040c3e4c5c50c311a360948ea900da34e45ab8e1b0bab04040c2426782a233f462b81c51d51091e12381d30f06074c5de4247848e13c473781f5045e074c6c5868d02061f242ea8d8b187e04a44b388bb04ce201c23e806d2b011f260e984f11cde07d46c5822f048e1a340818c3f0dc204a42968e2308f2259c45d880708fa21c45a68b57157a386c30681850a72022c2a6468d83a607d46c58c3f0dc204a411784f1090605740a8815f18ae1a342968e2308f222ec69180ed12ce1b562628807105221bc5a68b4b1982319c6a589831d6a461448a8741067d1a3613385d58a62160e111878684cf14ac3bf8232848f13c473781f5270a074c2788e6f043a1e0a117c1d309e209541048dc3059207d467495cf051e086c10e87da841340143aa81c12b9d074e27881d3041209541178ee103e24ba4780824712f508be08b90268413))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d2c4c18b57133e2d3455e8cc1048e00f40f992e907ee043437b83f91ff218242d185290daa1c7c3478b85170e0fbc55a88a3045624ec3b4c7df0bbd1a3e36a85d90d1e4be449d471f819a2ff236ac72b0db224fa347c5d9127e1cd4398946b2a2117663ef88e68b470adc12392e9021a074c117896b03962584413880b10de2d3455e86f70c1a18246608ff9007a07cc1fb83f903ea07642c1833f16aa31f45a78db90a5a0f5c5ad8a5b0b46570c05f86f70ede1cd4395873128d62cea2d1c3f903b2209c405886f169e2d6c6d18a5b0b8a07c45aa8c7d1dbe2d5c4cf800f00221dbc3938c5d0e6a1cac4a582b10a7652a42a288b9113e34dc4c3858d0fa221822c1c1d3045e25ac4b081cb048e0adc413880b10de2d5463e8b4f1dbe2d3455e8cc1007a36e426484df09ca15ac296858307ad15ae0e9822f12d625840e58247056e0cfc01e8db90ad5160e974810d0dee03143068a5b1aa620243b794a9129515ae61b82310d0219a435082cb267e46022b0c2531dc115360fa81f30a9a0fda1e3c03d22890cfe413880b10de2d5463e8b4f1aba2d5c4cf8a31169601b40588c5718464a1c13580bf0b5e16b4715853f0a760cfc26f8a5b1aa62fdc4a5857725321dba19fc70317e62c7493289bf074a05346eb8eb70ade18948b88aea85771cd48ba42b7845e25840e98247005e1cd43de896a848f00f415b81f503e60fdc59782b7067e091c0f9803d07ee07c40fa822f12d6072c4b088271b7219a444a841d057608cc036802d06823d9405d81030aa633fc34742bb807a0adc0f983f71b7207d43348895083a074c19f822f048e14a44b581cb12c2209c15d8b3b0ed245cc16487350252365495482e2867f07cc01e83f703e207d40df8f190cd23cb48768895001e0c4e0199232848f0adc0f9803d07ee36e42968313037e091a189c22f12d6072c4b0882703a60c4c70d833f025a0f1c5aa8c7d0ac21de48b98f550de61cc456c947301f64ad22b0c2b70626386c0fa856100da4e4c0c54561856e07cc01e8db907ee07d42a6cb3b2b850f1e117896b0396560c4b04313845e25ac0e58961104e3f0a15bc22f12d6072c4b08827056e15341898129078d0cfe70d8101030d0c4e15b822f12d6072c4b08827007a36e41628313046201b419f431383a60adc117896b0396258401e82bb904e097459d80bf10e245cc5ab8b550e561cc470d8c7d26b21de4379919b15b2263407d9472856f0c4c7de83f9045e13244b581cb12c2209c0e9803d1b7206fc77c8de700da2cec4388b5716962d3c70d8a31133e352c4c18d5d1dbe16b42d78703043e0adc15d82530152158438d931101da06149d0812d0ad6237c4a0456b8e061cac398928f05a615041988a6505ee2a6c3ea45618ada209c29f853b0bde1cd409d8e370c750ade1628c5b0519087e15b821e862708bc4b581cb03a600f46dc854d059639bc06f85610ad236540de8c371bd602a41898d348ad305d49fc8ef9186e08c41fb81c1166a46aa2b2cd9502d6047487645618a9a0b2c73780df007a09722adcde704623f040e081bf001e19a41fb91eb1ee51536393822f12d6072c4b0882722e6074a117c03d1b7208bc298449f9bce08c40cf806d199d099e37b880b1a8108be7de803d1b72099c0df82471bce08bc59d424783ea2102117c03d1b72074c7de902f04ce0d0c03681bf09f613fc264822f048e15343708f190e361a44351849f104e21c45ab8b4f16aa386c4cf8d5d18fa16bc2d6876f0a7e14ec381872b15b230bc95a9408893f3c64348871b0dc213fc0368fbd07f213ec26483d9020a05f40148289056e127c09981851382271465b8c9d1aba2c2c391876f0e56276a24fc6e1093e2ab45888b7b0e4616b4715876f0a761cd43958ad92bde2a74462889f0b11127e082849e805300a4090454d83a600f46dc902f1f7a099c1a181bf045e34d479680290152501c090803a893f386c2f7843b827606121a1c1bf1df208cc0fa82b316762124146426789f613fc817822f03a6099c59d8343011601fc1ec8101104e45cc438872b0e622d5c5aa8e1b18fa061c3bc92b528610d0e78f84ff09f6209c19fc1011ec9099e8178fbd007a36e41338669038e2254119841d005a0d0427b84ff05da1e54789426783a640bc1178fbd007a36e40fa8de70462106c03689210dc22ca2123c6a118b64dbc334422f807a36e429883d7007a36e427f8fbd045e071c44a936f083a19ec11980a305da1e5474a422f807a36e41da83dd09fe074c7de8247045e19a212dc2bd0bb233f2117c6e1104e07d41178c5710e22d5463e9471005e1d7c38f8f50848f00f46dc83b507ba13fc41381d31f7a13241eb86690d2207d4490841b1126379c61b86a10d761a8c0518c57031e06447ab8871058a15a40738b4d16ae186469b8abd133e1bdc405810d27523702117c6e1104e19a40fa8ef90e3e21c4017947716a9074e4b6803d1b72074c802870b26dd087e0df856a83a725b49f390e70cd100f627881d3048e00f44b695d127be30ec16541c58e02201c30485cb19b22fdc6d1951f207900f610f81c5007a074c4b3833f04ce091c11784f109060404262829507c6096c97391e9169a330455e8c67071249248dd82b90e02182215ccd8b2875096e0e982b9177a096a15cc21f04ce08bc08081c5067e074c01e89670a56) (ReplayFast.packedGroup 6 0x14b2113c03d1b72089c27f89650a61089e12d822721250f1e099949a85ff04143808a59052a330455e8c67245e0e349e3860d0c1248a4924802505c228445578a991c5a329c2ef883302664872113c0e50076041409282950dea089c26294632026061c0998265160e413a132cbeb157a319c13f860d245224542068264844f00ec092825b05fe0f1c11380a9016a094c9cd828c878f096c1ec803d1b720f1c77c9028878f0f6401e8db903e60fdc1a1852c844308847a880a885ff096c1ec80e50076049408282950dea0bac01e8db90ad601b405480b5017e3fac1e384c91f7a0fe42a682ff0a762a9217fc7310e56252c5338a5b156615f409982ff030a270c4e08abd193a569c304457d985e2a922a6c6f5020a0a543b78b0716222c1455e8e1b1306183472481850a7e14ec0998bf70a5f5244a4243b58a9a08c2160c18720ca4ad212dc12501ca00ec29782c104b60ed48278b072a122c422b5c233046206fc2b0c1f307ed0b061da89670f0e259ca80803b01ca041401e8db9200a1e243438de704660b0415a8fb88a5f0ed401d81250dea1c044b39006876b00ec09283b50dea2ef21dac0e5024a2ef401d8b3b04b7041414a82eb01162a9429f825b138628a40c2826b250e526212dc105052a022c552853f0a7a0bac6608abd1fee182412d852f16221dbc39583b48a5f386c518818504d652621dac53b01161cc44a58c2f14b604cc13593490309096e082812d06aa17440c29055138232dc64e8b0b07460e9c49b876e838f418c30641c38d264ac2072c1c70386039409286f50b6508be31785ac83a730dc0e081bd0cd233f43b0890a838f074c01e8db90a5a071c0e1812501ca201c01e8db907ae0f4411788bb1a16209c5a68b5716962d3c5f58cc118ce267c4c195d30e020434262922f1ff248a4062838d24920b4c12d8b5b09ca374c86d804917e9096e64c93c504f908be01e8db903a614c20e3c1c3024a0394403806d0162025c61181c703ea088412d83d1032221cc5a68b57169e319c518826b076a1e1ca8090070eb620a411743b5824a201c4398b4d18ce2d3c45d8827045e0cfe67490ec84b7071c0f981d9038602c40518cfd1846025c62b812501ca201c0e9803d1b72348ca36852f01b603642628701117647a488d91f3169a2d2c5a78b5b18ce473c74e41c7807a028c67e81d3059640146dc8bbd1bce071c1fb841f184602c44ba81c301ca04943ad8689169a319c5a7882518ae3b8406c825b1a4608bc1e840e583a600f46dc80e5220a0cfc0518c570322063c1da8ee10596039c8028bbd0e12379c3458618876b070c072910507ae049401783d110520a544358b5714620cfc036826b250e02c45a58983169a319c0ec81f512f608846c584c524521a348e192490e4e473c9168a5c867f070c072910507ae049401783d110520a544358b57133e2d346338b4b03a600f46dc88631b16470cae982b7098a48a40ca9249025237446e9946f03b207cc15f83f70f060fe43618a5b239e2b6a072c02f03a600f46dc80e512f6096c61b8231038206f467e866912162bf43b0425b8146158462b40e5805e074c09281c3007a36e437c82b704b601b405180b118ae33f405f80e503ea07cc1fb83f920de2d345a78b5517d6357476f8c7d0b5e16b43b7856f0e4e1cd439482c920c608d4334866b29ca007c262827c81cb39f416580e50e4e1dbc5858c931aea0f441da910712e2251a15bc113231a07c40ab8f7c84b7096c0e983c684b7049437c802f03860f5c1e88295098a20a44348b4d16ae319c4cf8913276a06540948cfd002219f42478bf2848f436c5ad41d3807a36e47de81d304b6091c0cd425b84b600f46dc8fbd03a60fe427d81c309fe209c264812507ae471c5a58b55130631f415b802f0e6a08ac91688a11146354cb0042b7904e471c5a78edf1696260c5a68c67157a330414a86f5067e06548ec86090daa515c2629229230a4f1c1c68dfb24820b4c39a873125d64daa12dc03d1b723ef412d88630c1d096e27d81c309fe209c092806d0162308c4388b4d16ae2d3c6338a3104d6091c29490e71e4a33a46c5822f898a0a54380822f210d091e0e18c2300da13ec27f8827024a02c44388b57146209ac5a68c67169e00f46dc8fbd03a64414a368807210e1c04262822f9d3a227c17b857515cd074e0a88c5704b5070e0e984ff09f6070c01e8db912ce50720e9c03d1b720f7429640378d0200da0e1c125052a0f7401d812503860f1c2648fbd07f2074c0af946c83a71bd439a88370ede2c1c5888b0b160a2af4633899f159a260c916822b127e074c450889f1146234c3068da3275e15144c341d3821620dc39a86f5045622844518e9d09820dd497a83a900960e920e1c12500761bd41ee8db7205e00f40e181f307ee0fe40f881f503a61c9c64f87350162315c0af8d2301ba3cec78141d3824a25c408682eb098a1dbc5838b0519822af46338983071a18349149249276a24546fd80250afa13949e2936a838700f46dc852d021a049426284c9024a070c3b78b070b2a519a0e1c727193e1cd462b815f058a03646914125807a36e40e9822f12d625840e58827048e0adc405886f16aa31f419f8583186e15ac7de852904b63be40e181970dee049406c876f0e4e0b122c1c58303a608bc4b581cb12c2209c15b880b10de)) (q (ReplayFast.packedGroup 6 0x22c08081831d422d5445d8d75001604e404581010306270c55e8cc117d6386c4e0803b0e021f5c14a84c528824a5c7fb860d2026396413f90550a7e14ec66d817d03ce265202bcbbd1176015c092d42f187d015e370800b0272022c08081831d422d544e18abd17d6049402b84e31aea00ec14a84c50c1a396429d89a880af002c09c808b0202060c7508b55138234344e18abd19822fac02b82ad04ee1d0c39e8d7502f9015e0058139011604040c189c51f5608e411b805708963c1a0bec03b052a3fdc0e34125801604e4045810103063a845aa84f318de36e46428d750e4a00ea072cbbd117602ee3ab8786807b201c439400b807a36e41da800b09fe015e45d853080170ed41a0803d1b72002c036858280170ed417f83410016039401e8db90b4607d443187551f82049405d817d00ae4fa2092c125007a0ed42d18db910c60b1c11380e51b6616cc094813b0bc64e5a2d9c8272295049600582c7044e04942d980e48b47089c1638125076a03941a0800b0b461a342d9c103104e201c9d8441d859e1072163c3b5068200f46dc858300da0b1a2c1c23110c607cc30783f6858f03940058101024a0a542c18b571c3606140928295058e160e4398226858f13ec2d18129059208d401e85831b720d0416381f307ee0ed4072800b020204942628295169a2fac6608c67071a0b3c2d9458389f6089c09283b501ca0bfc1a0800b007a36e4045858307ee0a54262810110e62d345ab8beb1982319c70d838d030a0b3c09485a3059208d42d9c8f3122a09f443f8e848b4703940058101076a0bfc113803d1b724ecc4ba458385fe0d04072803d1b7207cc2c1817d0461160e01e8db9068215a400584f703e63f0400780571ef915a611892db0ac10ed600580e5024a1be417f8341007a36e43bc8b111c3615a40c5806d01160ed22b4c0e50202002a17fc341007a36e417f8231046607d40f98b2f07ed0bfe07280b5015202fc0058227024a01b487a8101098a0a542c1834110e62d345ab8b4b169e33046338e1b1306357476f838d07124f1c0c283c707320e54094813b12ea0bfc27f88bb05964354607895485ff25d4262829518ce48a492490ad0ad20bfc57d87830dc2362c9da86910e9637ea2c1c03d1b7215f627d90dc8ad3096c0034219800e26345fb89bd0f22467c410814e81f71be45f08ca9210a2c4458588010fea03bc07d8e1b192635f46b08871043216b21dcc69315b10d061138125001625245de4313a52a0b8212dc07f004a16ba10ecbf724ca285c45182e10f4a231210cc7b7163500b6077937e8017089c092803d1b7200b410c800b12e214c2005cbbd001508660058b3b005a00f46dc812501ca089c005821904b607cc10e8bbd07ee07c40fa939b0d8a43b4796867f0626048212dc105052a2ef437a8b3b10e62d345ab8b55157a386c63e86090c1a0d043b7853b0e4e1b4c2be924e843300b4072800b044e049414a803d1b7225ec5de821910e62d5463e852d0a62096c372876f0e4e1ca41658e6f1dde35e42b283e314ad096e5de829510e62d5c70d834116aa31f45a78edf169a319c12d866b0cbe1bc444189c70cd21dbc48a890d118a0fec54587610d4a12bc468842704a60b2c4ad8a5b07722bfc2b4874e84b72cec4398b4f1dbe35745ab8e1b169a33042be85af0b06096c2d645838022009407e8387030a0d440948e7d0596094c3508763128e003c334813b1ed61a0402d8c368afb2cec036807f00e630dc4c68681215e19921a0cb3b017e03c41a0818500da022c77d8c3707ee06f4340800f0afa19a21a0c12d025e35e210fc025043d0bb633682bf9106245215ec6e51b7e1dba12dd4e520be1a6454792c11189087e07e838c843300b40058227024a00f46dc825b0a6100b611380e5007a36e427f8fbd09f606fc10c802d12f63be415e80a907c640ba016c00b177a049414a822709fe13ec413886f16aa31f437a876f0e6a03940828125052a089c27f84fb104e21bc5aa8c7d16ae267c5a68abd1982324c7de84c90dea1dbc304860d0e561cc438f802c8433002c0928295044e13fc27d882710de2d5463e8b4b13062d3455e8cc1192600f46dc8fbd043e06fc264800d017e094c79782890dc2316c0768f390c120b1430681f52b9e1dbc36a87350e6200b63f9887f0ce648cc53382cf15663f141c3400b81ca089c0928295007a36e42b5806d0016132427f8fbd09f6209c0df8de703ea25ec1598105051a0a24ae7886f0dc200a45a68b57169602fc6608abd18ce386c51889830c1a18240c286d5027604cc01682cf004a48cc4c6887f15724072016c06d070e0d5c1c985df15662c7429f83310169002e01e8db90ad6089c07285a303ea07cc0f8897b04320fdc29685310cd200b400582531e5e16cc1448685057e036c919834107c605f417687950f260c7c1e4894710be1c12016c0e50052003c876802d0b0516ce129828901ae0b222d1c03d1b7215ac6f38fc1037e0fdc2ad800f1ec2035c2d1455b8ad600342ad45a3807a36e429681bf07ee070411380e521da003c1418f610cd2058c65f83e3067a43e22cacde7059639bc3ed8057050643b219fc1f503e20cfa2c1c6852465156e02b855a8afb22dc8d592a28a9b2a742c442bd807a36e46f38227024a096e4b88bbc843f0af410f4227807a36e411384fb07a6) (ReplayFast.packedGroup 6 0x149602b911307ba002c1e8827705f113e637b880b18c90be617c818f80ae444c1ee800b07a2063c13b8bbc831f063c62d81e689c7409448d418f80ae444c1ee800b07a225840c788eb11da36e45de82770a6231bc4a681bf204a3c6438d92c70d461cdc5e54277a59a4edc017418f80ae444c1ee84e3031e15dc5de418f89c6168c02b91130a4a31bc27983dd001625840df827709f21a9c3518c3718ae063c0c88f2f05124b1cab487371a6d13e627c867f0d89168e02b911307ba258436186bb0aee3c6448e457780ae52bc27ad2cd005d138e4b08c5f1bba1a943e188c108de14c220ecdeb0b7d0c663f6865484af0d5c40e83a883d333045f5827f071a067c20e417d830e062c03e91de80af002c02b81a702fa04040f48257063213d40c3818b026204ac03e898d0aee1b848cd935d1642138a2bbc00b00ae069c0be810109ea061c3bc8b0b192621cc0948ec70632095c59084fd12c2217440589590e2a41da27ac00b00ae41ac02b8cb716161de412b831909fa4ab21b7c13102562fda18cc00b00ae069c4d0805717c205f212bc00b00ae05f412b81a702023f1c7508b55196e2c2c4e28edf01562f843bc86e10dce1bcc9ae892115b621fc5b58b5084af02ac08089610df2539a0fccc6f0a59079e4b085a3001505fe44e895282fb002c02b81a702fe0dbc22a817d17da0a54889907707c613f20bec17f06de002c02b81a70e4e1cb40be911312c20f8c27e89270a620c646ee417f8016015c0d3836f03d203b407880fd03ce07e459d845509ea32a45f688730e5a1ccc5ab8b4f1c3636246ae8d61131a199495e85af02fe51120f3c00b03d203b402b81a706de02a422a90e904ae31bc27a81e7025204dca7e83cb262d13d614a883e83f3002c0f480ed08f2015c0d382332aee08c40e0866903f2095c22ac6e11c7232a21b7c0570016069c1a0cb211db50cae5338af485ff01c458f41e780da54ba0bec29510e62fb46548b570e661bc470d866515b2457403e807123be49d44c640bba04a13e202bc00b00ae11e40f480ed020202ec05588bb020a1c44a1c40bb8016015c0f4810101da11e41e5876501761dfc85d40bb8016015c0f4810101da3bdc05480bb09ea095c0828710817754dc02bc0570d8605f445d80bb02fa015c45d91d7001604e40f3810105fe1c04a2f8e51052a13147e391c313862fac6608abd0e4a09fc1c6860d0cd63b2416982d51b32153a17fc17d00ae1b0c17cc8bb024a470a163c753187d079e02b817d0d86412a0bec057001602ac728817d12da079c09c88250e8e34e45a68b571696330470d8d4b130606240c3955923ba01f403880c7000e2a6cac988d30db23dbc8dc41e78016015c36181e71d62027c6d989910e223ce42f1957b044f154c30c41e780ae002c055817d12da0a5472881010d86458c439806d00fa01c45a68b5716962d3c5f58cc118ce386c4c1818702562fdc2e0858b0b1e13140628203071a48a48959179033e0cac9b887451142438c13f417d8016015c0558e5102fa04040f3880b044e2efc43991631b9e2d345f58abd154d089e0058d551d8d079e005817d0202015c0558e5123a241e4acc417d80ae504c0058057015639448648139020a226202bc00b00ae02ac0be91a1068106b6405810522c505f60058057035a05f409c8990835b002c0be812b026204e402b808b21aa25b414a916310e603f45a68b57169e38b45fb8c671462357476f8a8f250e06b422a8a5b095e235c48792c10b5d06b68938333066a271c6d482d5044d05f60be800b00ae02ac0458dab138a3a847d58b55035a03b40f3871121d23e14163829506fe25b45a98334858f21b48f4882521a9079e6d581c7901654b20d6cdab1d422d5404581ad038e43544b6829523d1071e0058057011641e20bec00b00ae02ac045810102fa25b480d83d3038e41e486a41c78202022c0d6c80b22c505f60be808b02020a548b1417d8016015c01d91a1121206b202bc08b00160bfc05f836f0202071c02b803b0e0213140c58295138627045f58cc1157a510472c827f1fee18340be80230cea336c0f393c5026215dc17c4057838e0dbc08088bb0116062c7508b5500ae00f486a40578116002c1b7810103163a845aa89c51aba270c6608beb038e015c2628295071a0e2481582d3058d071e1b781c701c90dbe45d836f001509de389827685ff22ec00582ff06df0dbc38985a3923a41dc4909025083631ba271c4fd20ed0dbe00580e5027222ec1b78dab076b3a845aa906e86df002c09c808b007604140c58295138627044e28e1b19822af47d587d71fee0d047fd83b509c60dbc1ab90550661138e14a8ffb1fee32741c384e305ee0bcc17a905520424eec41785d112062baa271d52907450ed6082808b0016062c4e18cc1052a3fec7fb89c51f56270464e8139071a0b4c9e3901320aa4f3c1da84c917e620d47448791084a26544c643b596a64f3a1a0c3d320350bfe00580e50272022c0808183138627147508beb198235745aa805709fa071c14a84c5071a0e2416982d506a20b1c42683d3078a4ff40b942c7898a396414a906110da208454c8b17151e28cc163944115ee0d8a163c7010dfe3b64113c5510b51071e5de88bb0f0e1d4c02b84fd187e41da02bc8bb00ae071c11342779176089e48e9077129e3ca20e3c00b0272))) (q (q (ReplayFast.packedGroup 6 0x3a6446792f101ea56aa244c7431b8d11e606b82950122015c23c8489005e126e37a8ca88913024423c80d7052a002c02b882902921cdc4378b4b1a9618ec2e28829052a21bc5aa8c7d0ede4b1c37a811b0c3911e682591c30d7233a223ac159033511be39b8c6088c31e5c18f440f91522332143c9151226221444089871b4608e424782ac81c32004434409181222094005874701ae0a5414384e9029221bc2af905d169a2d5c5a588a1113e228c660899f1a96260c1d483ab1ba218f431d893f0e061b6474d840f01c20be47fb84c10bf23ad2207c2f106aa035c02b847907ae308c1a28307251a0b3c50e8ab115ae57dc2a4913e850f024406b800b00ae0f440f3908b01da0de414384791846066c0ac8c29006600c498e437980ae0f44845946d02b23c02143c825052a21a45a68cc11fee2d2c4c18c67157a1d1c2628701249248a48c2838d0c1a489c14382d30a9e2a548bc4287904a21a45a58983169a319c3a382871282553c6fd88a306f10a1e4128869169a319c3a384e109ce0a1c32f83798df63a72143c82510d22d3c76f8b4b13062d3463382870dd20de449c890f11423a621bcc8fd27810a1e4128869169e3b7c6ae8b4d18ce244ca148e9d11aa3b6489380f50b59024602b80911846079402b809118460f5c23c80d7005e201c00584e9104e21bc5ab899f14d2066c0949177075600cc2c040918016015c06b802f100e21cc5a68b5716962d3c6608abd18ce267c4c18d5d050e13a4413954f2bfe02441bc86fb0dd22b6412f923f027a30bc66c80850b5d097e29e880e812300bc40388731696260c41384e92a9e2d5463e8b57133e2d3466080b10122097c8ec8739299e165c7fb893f11464eba1bcc4e9104e57fc40388731696260caa78b57133e2d3455e8c9306f21cfc3f9888111062b6491f813d185e3364085860c86f313a441395ff100e21cc5a589832a9e2d3c6ae8b4d18ce4f5c916893f113e228c74e84c105f2368c9d7813d153a33642a08bc4850f015c0b083d1005e035c845946d01da478c262870111ae23541c491bb0c1102460178807016213a4413886b169a2d5c5a58cc11462267c4c1825f032a47647fb8ffb05f2050c09e8091074a0e1c17993ba812300bc6608ff701620e4c143800724ca26b4048826a850f330436182d306620cbc1c68019089613144078233050e380217cc807104e21ac5ab899f169a0ea41d58dd304ae0bd482a92650a92203a12fc827025245dc1d483ab04ae3744008835505ea0de400389ad012106ce412829510d62d345ab8b4b169e352c4c18edf0365079e02b83d1211d06ce4cf874709d205249d493d7245a553c49f905d0752374c44f88d51d360d54070863f1c0625fc823854b101d03861aa93bb2bee46e455983ef14ce130423081b3081d035e005805701c2079c12f80d707ba0be41b5c1490e8e209c27495ff10e2508c5ab8b4b05ee267c6a589830752095c6e8863b2a9e24fc1aa86d904c10be612f800b00ae035c1ee81e701c2209c274802f222a202c39c886f0abe57fc5a68b5716962d54450889f1982267c4c18c7d127e0be4a678ad906d604f45fe436b90160dac66c87e10216431a1b5c80b04c20d4c2448389074a0e1408593cc85f3015c06b81e701c20f74413800b222a00bc405886f16aa31f439c86e30edd09864738b85163a2c5c53388870a9644f206bc1e701ae03840058537234255cc4b6425f84be015c1eb80d712da14da12fc0e10016079cab981a683cf015c982896d0016035c1e8852d1f0a46847bb80e10e72097c00592c72149035e02b8db908f211bc06b80a318ae025c0f383d109de30a41b28eaf077d079e02b80d718ae02fc23c806d1b72120c22580e103ce209c4388b5714623c1a112ca391715063e39c914281af063c070800b00ae035c0f382250e72097e27c9143005d08964b68f2483cf002c02b817ba342512206bc18f08ea015c00581e72342069c1ee9305187e44540cd819d0d7235ec06b817a83cf1b846dc848308f20384005805703ce25b461f870f260a1a44086880b09d2209c4358b4d16ae2d2c6608abd133e352c062911502924a0c9d482250e8e157a112c89f1146296c54f8baf0b0d079e39c917509f22094017418f81c2002c0c78713034e1ce4963418f8016079c8d0818f2ace015c0708db9093614ac61684a3089621c45a78edf273e247a0f3cdb9031e128c48e418f9b72063c293849d1239063e02b8db9051e3c0408d828d04520704a6980e10016063c0f38e23260a0f74274882710161e24aa38d7283cf36e425088ef11a211e423a826101c2002c02b91a112da14ac48b880b0e7230b44398b4b130624fc2748c2927fa469ca4386210ace1ec20c7c0571b720a3c08d80ed090611e422580e10016247425291a106a2202c4398b4d169e330476f838707120b442638a7521220fba070c057222614941e8896103ce3c640c781bf050631bc2988db9044a23b425293f30fd60dac00680e12989063e02b911307ba0f5c29281e71c7221cc5ab8a31031e0f4412f8ea91bce01b462b844b1b7202fc2418f0684bf14940f38f1912c2015c35686b303ee3c04144825f1786317a12fc52500ae079c78c86b10d5a444c1ee800b05f238e44398b5518fa1b84279825f2ad2037ca308d3683cf14940f3457780ae0f74005827707a1) (ReplayFast.packedGroup 6 0x1694348800b158e00ec2fc85cb154635f48e78b7703b214ac4b48bbd24fa0704893844b1bcd14ae6be8b771546473c4c18aad1c361d04295862b106230040c2854180e63d7a295d0db1ef6133c26a852988ba149ea398da28a4b473c70c45138c6a2b245658abd0c0e29b461744ef8b92234c277856f114229b45d0893889df234c14a84bb185e181c55d8ac113062bac5ca8dfb06b6243c26a8e98852f34246f785c91db105ee380827f25221832087c00902f6002c14d802f021a1c0414a84c5021e13bc5a68beb19822af46338e5928822bdc1c4922923c646ec3f0860b06c60a5c54a8a3689df05841e88295001221ac40b91530336433c04d80dd01b619641e183c50b1a414a087c29500120a6c262800b005e1c040bd9505021a0ecc0878a3f148633045208fab14062d345ca8af708d6382c783886b00ea5012087c009052a0a6c262922f001600bc3809505021e2fdc004800b08d632b2087c17b05360024017800b098a043414a838d05aa4f1c600870107663fdc52d8b89233e043414a8701076613144358b4d16ae2fac633810f1cb2478c45688e88943042c07c8bf6882713fc17cc7631ddd0a6e017948707ba202c1e88009001611ac20990c92a5622ec4138d0b169a2d5c5a58b4f1462267c4c18edf094213a414d84ef0252374497882f889df13a441384ee853713a4413806d219e0cd4199826b23aa02fc16a82f527762fcc916829b125513be4b781951d023c04674858f1c0216fc16a8539227d1286a4390c90a5200bc0af897529ee3bbc007858f0bdd104e004948707a20f740178413001611ac4058873169e3b7c46688cf16aa31f45ab8e77169a33045f684551952413c36586950dde329c56d866525622d644f088a3262a067c2068d3517be296c07683532955104e005846b101621cc5a78edf119e21fc5aa8c7d2ae61154827961a801302cc1eb800923950de60d095ae801300240198a688013002405983d722a6079401a83210b1a16f21b5c58f0401089612a8fb12195079e97683e92bdd075608d8fa7219d06ce5668c930c7621bc2e28e390c39038e3bb8f0b161638e45668fa0814f18ec048cacf16a9015e08d819c807b00f40d388290e6e45cc0d3403d82f600f40058057014e0644048837903ce1c4411284ee812300f40538057012220a40368149001606cc5ab8a31133e1282053c057007a002c1b590cf014e523408880df051e0a2438681d507e60fc4209852d0a6e144c45d4057807a002c1eb8099238a326c0598f0100ad024601e8525016602448e280991e02326c00580578332038c02b87110c391496048803d06d6433ca46811101be1494388828e8a4b024401e836b219e02fc414806d0292002c2938b571462267c263852486d700f40058323201206640f3811a812300f41eb819101222d5c0d9837903ce377c388829506d613ba0d9c3d70a4e13e40d9896d2675149e4058dde812300f40c883d7105201b40a4800b1462267c2638091219e02fc292c46b1e0d13e645d91d6812320a4036814900160de40f387110f0a1c9c677857109de13a404882571bbe20143c844ef8f123bcc79b41e783ce002a250c4c708be12842298d52898f13745ff44a1866a0ccc16a82d305e62fcc26e8d5288bf117c85f44798b8e1cf431d41e79016377c5a78d5d1696352c5ab899f14620234414814908d64a1c135900d23aa38ac25085ae80af1d1c414814900ae01dcaa640d783aa0a2201ec03d03ce03b408d847902f605244058ddf169a330406b896d11763fec7fb84e905f1129616a905488f33c0401f811b01da11e40bd44a18a762fcc944952088f3002c04681491052202c1bc95491bbe2d345a58b4f157a352c6ae8dc10b5e1b842f887850e4e18ea0f3c03d001611ac0a4819d07ba20a40f3808d2a920de4112847916ae2d3c518899f1aba3b7c943826b23aa0ccca5f92650752137490288cc88f320a46ef91c7101638e42ed91cc86f3002c45d8225812235d20f3c03d033a0f7441481490016035c4b688bb052a06cc3a384e91a1641745ab8b4b169e157caff8a31133e352c76f889f1ba20ea431e82f906aa411c040928681af428c67486b721e21e1a048c4e9011a20a40a48b57169e28c44cf8d5d1ba2374c9d483ab0752095c1aa8a5108be415493285430b5d00f61eb819d1e0200fc08d91c50016015c8d0803c80af13a441b87470292202c437855f28462d5c5a58b4f113e228c183899f1a96260c76f8a1d1ba2095c31d893f161e2b5c52a85c70bb2118c60f403d87ae21f2005c00b00ae05ec06b800b01220a541bc84c5007a079c414846f1176453c380810d1eda2d345a78cc1157a319c917838d1ff24f1c304860d23c6382c48a80250b8e22144748b8514262c7458b91b707de0b8417a88a715cd07e66338abd1982131414a8701021a07e20f3c03d01ae0de426282950122079c380810d10e62d346608abd18ce07e61c48609252e478c06984930b8e23a4072c22506c500f606b8379098a0a540488057005e043401e83d109fa21740b083c506a2211201ec379012200f42bb80e4807b015c06b8379005e02440fc819b211a066403680b101ba173c01e8757169e34dc6ae8ecc83f3002c02b8379012207e46dc84f31c4609dc45d41f980ae45dc051809123de07e21bcc47906f11276169832e81eb)) (q (ReplayFast.packedGroup 6 0x111c25184f50ab2021c08081370302271476f8fab18e2270468689c317d6208c40e846b1d7a399c1998335073a0bd42b186ed1cb212c426188bc8ac71d2492b912482e3002c40b8829104e111c25184f50ab2021c0808137030227146ae8fab18e21d5c3b8870f0f0225bc4148087104e1d5c40e88170b5e16b42b686552076178c0b8803f08d6407c2b147718946205c4148827088e13d42ac8101001620743b88447094613d440b8829104e1564005896f1052209c3ab881717b2162c74090c520751dc60438137030227146ae8c7108d6399c6738e2b195a561a2acc757005e1e1c3c28559187e3c2435288eb12a1156633d8725005d13d641484f50016128c38e8cb71616021c4e28edf026e040441188271976483c396873314ca2b6c5b2919f22c61e745e344a3888e002c41384ff0825111e0058827105222ec4b086f926ae1dc46544413904e20a43b188170ab2364c1cf8447001a05ac7c782c8873f39bc251933e80275454438919f104e20a400580871836104c27f876318aa04a41cf8c110596076462c821513d232dc5168013181d3166235800a98ab467c209800b15fe209c4148087031232ec65e89c50dea1b2c6ae80670e9e313634985ac8827002c043813727b232e49058cbb24f632f2033c829233e2bfc413800b010e13fc27c841300ce062465d8cbd138a1b2c638874f0d2e11ac10a4067904e20a43b1881702523044165865d0022019c00744b1896230ae11c827a983720a44138757117621cc40387110f0930468cf881d06de04b409982188f7b54543de91610f21303e0c3818b025a04cc8c94bff8a2e135426783350806368a5fecb0b1afa2c446578a311cee1194acd808d042e2e041998405090a0e746f64bdb88ca566c04690c30b5a2e0455684851cee28c410b8215066610146ff4bd1950a2a1c5448d5d192631f42d688710c5a1dda1dcc29522c621cc6548bed01e22d5c5a786f11c3635746b085ad2b760ee25e1c46517022f0c33190c2978702342328d2f17022a146388fab1aba08540d485af0b5a008433a85510d364b125dfcbeb198209d41c681a105c12eae25a81a308b60844639851893df0a54086870117d63304633827f04f60e348f189150dba19dca5889ef1d912dfe14a8ff924d62c7a5a9c96921ce30fc7924b358922033c64c412789b2049a36ac03b0daa1de45888caf020a062c0c3812d0a8211444fe92928dab1b5401d810503163c8c3bc8b11195e2cd4227845b0b9e368c26584a70a3d2cd60368b3b16691b5601d8105030e04b40c580411e462cbc4ae877908d2119c228845d09b22c1c5888b05157a32bc4c18f4313fa129c4d58da300322ad430686050ffe20444c385df10661b5259ac5c10b862f445d54b2f8076041414a86f51e2d2ca608282950dea29b40058b2912ca1de422b82eb1622368c70d85da9653002c43e846b07b12c866ca95f0963f12ac9c34927a6b2249c58dc187031604b42a04b0f99c63bfa57ac7472be52b9e614960294af0a540828a5694db11745364aaf8e0209fa553c09d03e208c253fd5bf14e305a45384a75803226aa538c16326bd29b6231800a94af0e348088186948305bc4ba95be947714f43d44a398a3e148c26789bd88ba354a198c03b020a06144e28fab1382352c4e18abd0b8e37bc31c86cb0e761b5c4de85730ae24a5c30489630a7e1e444c7898d134e0dcc6b483350662113418449db86aa269a4dec5c70d9618124d4c3330f220c2429e8c4c9343360c5bf46d182161b424cacbeb157a09ec30286db04a1264649f87b5127925fe226852092fb0a5425d8105030e474c4bdc041148a32bc1c683890a46147c1fe8017019629fa36fc129030e05822ebc08329390926330888f16b22a647168cdd11ba175c12486de92b300ec8b98825005e1ddc5848edf161635f45888e1b011216b465d8d61235a062c060801f251d253e09d91491ae9253626c822a928f136466f8f22928b046c0ca48098e2a4384404492b87aa5232493c0ff2165245e40d95409213116c2278d5291fb20a41d448f391de55946a948ef889e4cd246fca5514ee13b245cd30716ad22b64008c949133217c0c5818700f604bc5fb4893895612dc6a9401380260074196485f80de357a422c8211036261a420c4ab233920fe473893a90131c5428f935b0a451fce403881d183623642e68ec28fd71c9c39c8f988faf0ccc3dc88708f7b208c43847af97d6330455e827b23ea0e3430686090f4e153c36d92c48e2b113c9c047058216485237fca83150e2af465b860d0c0e061c37180cd17e91b3626c88272ac214821bcca9515b60de42a746bb801a0544102468f8dee3292345c6e11fda1c6a15dc82505751a16437867d9042206c600463f904a04e48a4886e8be304542f190f30c31176e2e780f101fa4ad466c806f0311173e0c5818700f64ad22d9cfc722ba55d407895448b471cd47474597abd2515430644a588be0cd425283328b0304bc6e086e9185d159e005871d1ca1152e80390b50d6e33a22a4c8310d9a2b1c2b88adb14ce2e2455985dd0bf217c42a485a9155a2a8c6be8e1b1462260c5728b770a9610ec2b38577826a06122b3cadb1446519418284671f9e0cd4463862905ae57bc74d89388a971b341f684d508a224ec46388fd0bb11526039807f28c914ae01d85f11db2) (q (ReplayFast.packedGroup 6 0x4c4b6870f1242456c3c286a10cfe1b220dcc3e30076002c2358013011a41fc4ac885d09fa258451688cd113a364c39381b922e62fb43db87f9100a1422516cb7b16022de246cce0512410f8e009803b03960f8c0178829001611ac0468f411aea2d5c5a78a311aba3b7c2d788cf203e009451643e3802600ec0e588d912da293427f83e31c45293601d800b08d6004c04688271e8221c45ab8b4f1462357476f91ad04b6233c80f8a2d8816286e339923a91f348e444748d9802600ec0e5800b26ae1b8400f88171052209c3b184ff12c214c46c9843d11f120f69a18a4d098d174e2b88986803f02348b98871255247045a78b55026604b46ae8c7d0b5e16b43bc801f0d26263495e4509a0fe300458b8b43107a1ce465d8fc906c303f41b740138016023401d8a1b08d6004c0178fa310522d345ab8b4f1e8228c46ae8edf0e4240342d78e3125e2233c012920725824a2c46c85d3151e1fd458a836119b9004e01d8a1b0016142438e8c1b1d422d540094509801611ac01d8a1b011a14240098b57169e386c5188d5d1dbe40348ea85d5235a16b460f88cd138e154434c8a8f151a38b450085888a13002c235803b143602340b88a2d1ece4aa44388f4113d22ddc077801d02662d3c10b8215119e26346ae8509152e4b022bcc5790b59306e01d846b02023b3cad08f6719ce27143fa88010f7231c46ae8edf180248c48d688cf152a4b0250dc00b08d600ec046829510e62d5c5a78a311aba3b7c19991d50b5e16b460f88cd138e375c2a8805308622a3c50d8308972f0e7c62f4a2d88d6023465b8c93145a35f47678dab1ac221cc4389515066a096c07787f50431280e4ba9246940303c4097818493e3386c73b94da92b31ce44ac88a11dc51c861798fd487730a541dc86e5195114ce23592f10caa085a23ec8bb0ec9116e14a95a0883747b45ab8872863f040425e84690a462a0c5438beb196e462c4f841ff902e209423e865a835f20945278ec6814f1c2438787111b161b840539005035e00ec0ff831f0252002c262841b01120ed40c4441b82d2058c00781ff09f6155c080872118950c7e00581ff09f61314348803b059208d414a810104f628045018cb719262e5c76784f9276a39c440f886a83ff05747a941af8dc2362c388870f098a029c3849005035e106c01d831f08b6306c3538c5503fd116e3708d8b0e221c3c26280a70e1240140d790d708350c7e0808691025205bc18f8533277a061c29184211386116c3f441ff9b1607fc0fe86e10e221c3c384900508360404102823504f62fac541932698ab362c37087110e1e1c24802841b00761a44264850d0a3e14cc4b9915a9837106c08086911896132428f8a870a6632dc0b794271d9e162a20dc101052a2ef40fa8c1b0836312e73782cb046a04a480c827a883713246c1851f08ee2a0c6f3841b03d1306e0fa8bbd00760c7ca8089731af1244660f8550893f1c3c6c587110dc2127a3f4c29517d63304633827b0712244c36e8b34893f040401d8691063e127c993853382020a545418a8717d6319c65b827b04fe244c8f2885f03163b3c36e94fe893f2ef487381f5093e112c23b852312e6360c5418e6915150c7e080829525b22ef40fa849f0896148c7328a83150e01b4038807d17d633046338cb719263aac8158b2523ca086443741af80761c3c38480a7200a1c442628d8b005e05748348195052a06bc29987e90a1a0b248f582cb01ce07d40ff861b06460fdc2aa8c21063d1fa64129561188e2e040fa8c4a835f315c6648b80814f1c3c6c581af122200bc01d83d103320674094815322aa186c2e28bcd0fd21fb414a8c1b0e8e20940538872983713f445d93f292231c4438784c512221c3c5e3c03b0ffb38cc3fe8a8693cb433c2ab8c29032d24460d79068853311a466541b19cd6136c3a3882513ca2a020d7c7110e1e13140d78a01196e2fac54181b1001604046c58ecf12de04040c58ec700da31520d8c71102021c3c735818703163b1c09594fd00da429ca399332835f1c44080870f098a362c34886e1096209ec13f8e59178e06bc56c8adb03620a648ef80151cb906c60c382ef196e134c54394d914b506be388870f0dc2040413d8c1b18ce00ec72c827f0962362c34881b1034a19dc0d7891512221fd462c8cfb11d204c45c283ef09a60bba62cc70f0dc21c44080827b04fe06945de82370e12362c7358511150e400465b8c93031600ec0368c550a8221c436f93b898ab162c85385bf0aaa188260dc10113862a0c6238299030d2f1e262810104f608dc72c827f0962002c4f881a5026201bc56c8adb146a2e240c089c31982319c14a838912260d8ca1a8a2a93e309ec13f8e59246923de90995351f6522f64388f6516ae2d3c0788e1b1aba3584add48ad9032207c4c341f783ee0274035431f87e20fcc4ad88f70fde1e5c1e4805b063d100636b8c988187108437c84bd17d6030c246827881871be425e8beb18ce09fc13c80c308011dc6064818688031dc42008c9914ee1b5c36e8775122622b45888b0b0fea261c6578c9310e254d428f882309d910064fa84011b451dc64f88a550803094420086dd12211d2610c88708ddb10240108d8e8cab3ffc33a8cd28bab0bd403a83328ac7021c2ea44c388ca566a251d21f088f20e46a9417182e2002c40b8829104e) (ReplayFast.packedGroup 6 0x18c401782730e1e1e744af8f25011a2e0414c8a85150e31c47d58d5d192620e419a833310e21e846ba8c6e8f3b136c64f8d388c63030400984670076022c4cc8523150a2a1c7d58c93066a0dfc43940c1803e004c233803b018200bc74380c10076004c233801f005e18c45e3871d92be1c3c9b091cc8c631cdc3bb8ce117da45cc58484d3099a1f4c4108edf119e101c3ce8d808183007c00984670076022c4cd8b5710e221cc3e98381031637dc4e284d3099a3eac19a87d708061e846c0401f8026119c01d801f005e03046ba8b57195e148c01d801f005e004c0608d75169e3b7c6ae8829178e119c318808d1e82233c2d784030f4a009450d46318076007c009871d0181142641495c722e64d443bc939d09961ca43378a5c8183007c0178bc70026119c01d80c10a12023413986308a13030400f815d005e2f1c00984670076246428485ab1a722d5c5a78a31195e357428d84c9149a2ef44ac4a4d805e004c233806d18e525660ca918d056e07c41f983f508f608c248cc01f018200bc009846704e600ea3cfc8d9169d19d692588ce84e7148c5428a8715123b7c6498c7d119e233443888730eee1de43ce866f10361ca45d940c1803e00bc5e3801308ce00ec060808d04e618c62d58d39104a2d5c5a78f411462357476f83331c9652fc2d788cf1a4a0c24012931925810c5e4128467062e133cae345ab8eb616aa18bc08d1a7220945ab8b4f1e8239dc5188d5d08062c02139c08d08ce566c6518fef149a12142768777273a2562060c15d097247dc08d92e91a6a0a3c87681c1037e095404b86692b7e0fdc354831700d5007e00984670076030400f82728acb16b446788cd0ade102c902427381161594291401f8076004c060808b178e119c3188273003e1594a6184d9221918c6045894e84e72f1c65280c10116004c233803b04e615965428a871f5632dc649833328a236aa139c0c101162f1c009846700763a0c9a884c909b206aca29951d04e6303c7b289c5073a512a0d5c7630e36159416595f103e23ce469a40c1802600ec060867525b206ac0768b8105321e7c3188bc302de25d45ed46758182022c5e3801308ce00ec48c8a770e1e08bc01d801308ce022c06089191a722d5c5a78e1b146232bc6ae8a010ce929de5e88522923303040458bc70026119c65289990a462a145438a891f56357465b8c7d066a0ccc2d68c551b55030601d8919018218c60458a85150e357465b8c930b5a36ac31888708183246400980c10116119c01d94c3090a328c2598da314aa22f453b882509d9246648c80130182022c233897502de2b546fb80ed17b52b560b78919178e1c3c00980c10116119c26484b915a92f6e5e3870f0076187430f8bdd0bc614e46e591ad0cba357440b8b4f10e12b564ba8759059607643538669042a1a044f48d35196e03b4822491980260304045846700762934acd8777090a328c48c8fef273a13b44accbdb14ee18b452a84031e81246600980c1007629343bc808b08ce256448c827118d92566009803b018229343bb87790d96119c045959b194612145e38bfd09da29dc53e8ad515fe1c1c32f874e81832f1c01d89590e1e32940608a87192634e4117cbbd1975030601d8013178e2564652870f08ce030462e80ed1e72129c0b4822f0eb6257c28684eba7ce242a117c08b1a7220945ab8b4b169e386c51889831aba13ac11781848183022c23384a9096a14846518a5514ee13b469c8b571c3628c40458335104a14847b28d631b562ffc00e80c119b132ee4af8f96994b1c3ca1d49598116004c233803b12b23fbc5e88e83090a328c2768a7714aa100c20383351d5a445a4acc08b0026119c4ac8a85150e2a247d58d5d196e31f419a83330b5a36ac0c58c558eee096c34980c11b512566045801300763a0c48c8c5501da3ce47b28fc903e224dc6bc491988ce022c7418ca3090a12d452a8a7709da25645ab8b4f16aa28c476f8c7d12320cd2651c429085a0ccc75688cc92b321c4741808b126e56f44ac4c9f85b62d5a647d1fb16ad321648a89130db23a62639cc57017e19d633a85ac8f571eac8c6450982ba2ef42844c618e6e4efa5e3c01318c22f1a637c7b90076206c84e8af098cb1c44a1d4c618976004a62ecd3521da07040df816918b34014adf4c5582de451c69a86e121e653a4625c4c925cd309623285209837136c412912c9337386c657897f0966129c8ae8da292ff134c4bf44c3904e572200fc08d08ca130c00f83a1073a266a5fec01300761194526959b0eee24dc8e0837b1e812d0e5e78870960337b41994a4d96162ff4ac649599b46540c456471d87c2441233ac3350666146c169842926991426388894515c2315c0e0910887c7031c31d81b9819603041c440c7818e034c1c44013802606e44b6870f0f0a002c3c486a10d9219fcacb41b9837200bc1f1800b08d6004c04687370eee323c5858b091afa3b7c2d788cf004619d43d1840d247506e61f1800b08d6023401d81b9195a1c7465589c1138a32746388fab1aba085c19a91ad04b6102480f86750aa22a3c54a8e2d19ba467c61241b987c6002c235808d037204e40c489c518e23eac6ae8839042e0cd419991ad1c9652fc12d901f0cea4c6a0dcc1b90a12004c886450987c600ec005846b011a142483c88250c7e0dfc7a045098016))))) (q (q (q (ReplayFast.packedGroup 6 0x6c57c401f8eb611c40f9850b177a1654ae9401b807601240e6801b0e0e007c044894f0a12443200dc0490e0e007c044803b257211a42b4894f0a46399400d8a85150e31c46ae8edf19260854467869718f5007e383803b039a1c6c024801326f602740f88efb003e03b4284934f086a06aa00fc0130e364dec0f8809d1df6012401d8a771a6a11c418881c1003e19a43528509269e1122383c03b039a1c6c02480130a86022414c8469100a1fe42918e65150a2a1c07e80f10dcb357465b8c931ac21d240c44543a6f60c340b4809d03e201ac77d8a4d2b7e095435486310ad619a43408c36839b00ec0248295053200ec2a183e5039a1c4414a804900263194147937b027620a4076809d03e2471c5a68b571982267c657838d059e1b9426c8bbd0eb608848bd46e58756146c178844b0689150e0e682950076012400982990e224dec04e81f11df61e820e6c03b0092150c0e646bb991e21ba2a1c2952026150c1dc8541252515f655382311e7243b40fa90f2839b0a5401d804900260a641dc8bed08aa01b4393937b02d207c477d95be839307340e486692242003a2b4c46918da148a147c28f04a602a44ac4543950a2a1c5448edf192631f4438887313661de43bb8801120a1b943788bb31189142626c882722590126009803b009200bc28483d71b8a150c0e5896d222220a487b4543898a0124284801307ae046c5f44531801613ec2be8d3117e211b464d82550d751426024802f002600ec28484bb0966129c25c91f70b56046c1478d3500b211a44128d3920d2094c0cf8b57169e136464d8e77133e3b7c4a29127119a04a467e88a3284623f40088dff24ca01dc1094509897200ec024802f0026046c25991f7051e094c64d8d31105221c45ab8b4f16aa32bc76f8c7d00b211a428488ce80b3046c14782531936095469a937b14ee0704318856902ae0c4433486a303ed012601d804900b214c42a181cb0e1e25b408084351ca5150e26280588a6301240058059011200ec29881cb097e12b408087072b42468c84289e9100a09c4060821708ae354a298c03b0092002c02c808901f501660248013117a01641c9c71109fe22ec3ad85430a6101660248af9007622f4388800b0112004c413887116ae2d3c70d899f1aba16b402c896d1ca604ec56a8a011c9615cc0c284e501fa0dd494683a680b300ec024800b01122be44138871169e35742d68b57117a1c44009839312ea01642a1c05f17e10e4e26084af1c3604ec56a8a010ae6061427293fe80b3012457c803b117a0a5426084af001602244138871169e35742d6856d235a14e45a5898316ae267c70d8b4d1982004c4ba84f10a8603b408e8f39030a36548118d9b059621840ec80590f66575c1678387072a0e4c3ea8a9b153e2954aa88a5e8a8722f48fc44f192ea15b429c803b104e002c04484c90e0647e4076811d1e7206146ca9023025a34dc6cd88610b8a1ecc92d87d51536001c2a18ad680bf13c412a8dc3051e0b2402f8f38917b00ec0248af90016022400983b90e0e27a458587790eee1c9c33684ff12c214c42258b2317e119b63658089104e1cc445e887115b22d3c3368d5d23592be6005803b0112004c0e587650afa112c5f8847304aa25c414a83b91a3a1c445ab828f051a39dc79c819f149a0764109497189f6072c0b791f3059225c43b14ad58276386c4cf818506ea23f248cd3290ef1012625c803b15aa02240248469080e253c57c8b01150e27a4a618215090a2462580ccb7192635f40c4949510e12be623480891a7220945ab8b4f2b8e386c73b8d5d1ac608547188e6c80932b54024803b080e11a404484bb0e0e44345438b772b7a129ca6188cd1b4624cc45e4ad580921c4401d801318ca4dec04e81f11df61e846ba8b571c364f8c4acca7708e2574a3d0c1f118ba29345de822185023aa2024c4b900761e841108089080e01247f78959129e2f44290848511bd012601d8221080e02243d0804915aa129c3838a8713d22c2c9a882150ef21ddc6a986970d962c0c3a74407880a101c75d4ad580920884044803b0f4212cc2538707150e27a42908215123310ac46f4707996e324c0c5838110e5012625d82210f4201242598706844300ec3d0822109762b544148d752b8e2d3c24284d11dbe246420388ce95ab12ec38d803b0f4208847f780130a1a12cc2538919083e29dc79c809d03e205a477d92a11cf929de1478d3504aa4a12318c47108ee0fda110c013097618c40d5822108ee4d3a318c4bb0e3600ec00984c3228e29dc25984a71e5a0a3479c8631015209540f8841f25a929de0b791471a6a1b848798c4b19c929366c181691cf92566044895917a21484215821513d232dc6498189143718cc438495999c21ddc2158c908093022426a87151bee33846728a85150e1cac3988c71196e085410b92550312012400d93528f4312ec01d87a108a20fec25389199fde354c6d18b6116da20744e28cb71d423b7c5858b55273a1de490d8bdf16a120766b191e52b751e86228846907f6112c25d87a1097208821a1cdf10b4908863b18013003e06ac1108343269d1e8625c8707894e18c601d8d5315422be447b8b4f16aa357476f8c7d0ef21ddc36587070e6219b43378bc5113e2312060c81d10461e4200fc71b154e4dea009c03b0026119c5e3801f0182) (ReplayFast.packedGroup 6 0x85414f94c281cb135c09b84bb0a3e330c54380e519265552077c51f04e62a1c40287f9192603bc15fd535180109ce26d8cc90a3d03be07290ff06c2330a072c07f0a820dbc07882ee813b23cc02cc4cd0a3d01263f080e4806f4a7415f86648037004c00d8037008b0f5c04e403780360124009803b01de00dc04e85ab079a1364413887116ae32bc28d844b08d2016401b801300360274024803b01de0f342d584d9104e21c45ab8caf0a3611a4611845d043a2d3c6ae899f005e06540948cfd07520eac008804524c901668c68bbd154d01162b980450b5900de00d802f009200ec15c803b01de006c0178049006e20a44388b5716aa32bc63e93030026006c38d8058806f00ec009801b184600bc02483cd1ae2463408d830d03e209cc2258c51154e00dc1a240ef803600bc0248013007602741e682951f462d345ab8b4f198232bc6ae8edf043a03bc23481c3045e146c60f84d90996368c6a98a1516da0f1c04194c0878f0b84932838481df012401d8013003603bc04e83cd1f462d5c657821d169e3b7c6ae899f169a319c660802f10520a5461181c912e61d6c1179481245248bc1c98da314b62a4c1e3851b183e1324224801119fa1eac0ca444997ee15442b985a4878f006c07780130076308c0e489730eb6112c4318bbd0d190e4e14a92f32bf63fea188c8291b46296c4d78adb0ade16b438b8019011e2fdc02283aa81df00ec00d802f009203bc15cc46904e5070e03b909c81df00ec00d802f0092004c0778d711f462d345ab8b5518ce32bc63e8295057a070a117c88508ba233a10ec4512bb1023e0208019011d070e9ce93230ef103be01d8949023502766dd8be90132463200dc03b043a027400d88711aea41bc413910c803703bc00581c300350876077800b0076072c00d906f03872d5c70d81011d9d03be04e801b009200ec07785090386257c10e945c8357386c65781ab2525070e0e18a87163e4d44291929308ba06ac6a98ea116aa1ef2077c01b01de0876044846926ed03be04e80ef0e1e00ec00d8049194a087411740ef8076006c02482b901120a64234856910021fd42918e6503422a1454380ef0dc90ae601d809d00920c4415c8393052a21cc5a68b571982386c6578389103a147c291848b14f611442764393813a0c4415c803b003601241e38393169a2d5c5a78c671c3632bc6ae8d630312147c291802d08a229f4276848f09162d1c33e85ad0ae2189460087f516290e4e01d8393005a358c2b994b8878f006c077809d06220ae401d804900da150453e839316ae32bc28f8523089611442768483177a160a1c9c87110e6245c410880118010ae6286816f25ce0ae2188c03b013a087e4b981c8843b34e45ab8e1b195e358c28f85232b7a133c22e8da314b600b40c3812f28e507268738d8b1e49070e65b8c932aaa06ae9ac802d1635030e4568da2815f030c437409d803600ec04e800b011202bc0808ecf210a271465b8ea10dce1bcc6ae8b0b16aa16b43bb869327d903ee096898c815f02740058089003600ec07d81ca813b006c024809d011211a42b485231cca09bc671409d8076006c024810103560274842818b22c61b9c37989c5196e20143fc8d5d161616b43bb8ed90385027600d810100760124009807300fe0274057887122e63a9c5aa872f0c5e04bc63e8717131a4af43bc40af84e611742288101015e1de43bb8b31273a1bcc313863315b219949de818719b2354c4e1848d0916269a04ec07f0076012400d81ab020202740e4887122e62d345ab8b4f16aa33046578edf18fa148c3bc845d0dce1bcc95886950d26231410e8716839301fc039803b0092006c0d58101013a004c05787790eee1b9c37992b10d2a1a4c0e48b4d16ae2d3c6608caf1aba3b7c29185a5118a117410ecbf92475072600d803b00260124039807f015e1de43798101013a486c43987f9039a386c0c38219019603240e441cd955a2dec2d288cd118a154422e88f8839328145228275070610244e940af82022c1c5888b0b17d6330470d8caf1926061c291921b10e611743fc8219015e032c06486f30706274c13a41aba56621c48b98b5716aa1cc46578c7d0a3e148cade8779099e1174980411d819e27da061c05f16ad02be3bc8b0716222fac70d877104f5027601d801b00921be45f082e9195203ec5838b11161620043fa807300fe2fac70d8caf1926311c291887108ba030c057818704f6032410c405f9c3625ec0c3401b802600ec00d800b011206ac388805f039625b41c98e53104e04ec4388b57169e386c4cf8d5d1dbe28040c28ec50b5a03f42b98bf7124255449cf405f8356006c009839300760274413801b001602240248871052a2d345ab8b4f1982319c70d899f1aba3b7c8d685ad043e0bb402f8a011d8a15cc5fb8e2d2aa22a3c488405f8076027400d81ab052a209c4388b4d198201240058b4f1aba46b410f80890b5a3b7c5a5898316ae267c70d8711002625d4278805f1dde07241fb81cd023a3ce46ca81fb0595073601d801b001606ac388809d104e21c45a78d5d0d5646b20e4c3f9039203b41e38185071a0e24096821c8393072469a41ab8036002c0448013007606ac0e581cd12c250cc5f8857f04aa1db47b241cd8076006c0d581cb0016209c8b988710cda34f20d5c01b001602241dc803a813b)) (q (ReplayFast.packedGroup 6 0x16699b88930fea224c02c8d529197324c6ba48bd9926557a048c09100751f6654e89870b0e1f6402380530312346c1d34857abe234d2411c4c91c8e1432048c829027602423fac45d0a45190e0098b7484df00ec017881710e22d5463e8b57146239dc00987710bc6190c3fa85c1167645cc3bc808708d63d9c3958731042e0cd413786710dd91fd601d887116aa31f45a78edf16ae28c473b801300da36cc7b2846b22e61de410b8335119e449c395866f04de1bb23f2c1292a5d1f4e57883328f7b004c2c7802f166e1964393876325de05b23d5c5530c351e860098f4c862b1a9c0078799062a01aa3b8c013005e187430d85530aae155431080ab25863654523476d80262cdca89875d0d8d089e3ae90f3044e19a23afd0a921e6187a383c0130e0d1d263af8b368e0f17842f18e0f18311be600991008dcf01ec03791b88b670a544378f0b16ae2d5439687331c3631f42d98918812335d404886388dcb040425e855c8d57004c2c68857166d1a3600981d583aa2512336c56d0c4f352c31b4625807632dc9f081b28bbb28cc1b14595802600bc01d81970252054c94189e520a1015e1e88013291a281c02b4583898212bc52d457f91ae0d8a2b4d1951e71154600987830a4f2e74802450b80261c44a1045098b3e2cca279c8250e6a3c2a23ac29523ca217c278898d08ea32a2278c07b25c511d694e872f17d911be603877888c72eec5888e1b195e479442f880927ee22621e3d1e5030e04d44d5430197d6330413f827507061b9c24889f6840f004c058811b02ba06520bfc01324c105e6009803b03fe197416482cb0bc2162c2c78d4d0402110c8d240e5a72e459a00dc013016a2e0c2e185532795004e01d801300360394005817902fe0c0410383c707ae44421e3c829029202249ec9549138227147508c9d18e2357476f8b55098e392c6ef9061100a1e4456b8b65206a354c4588463042e10344654207860205e4103910c8603081c0bf817901ca006c055802f06022c343f2430181ca05e4103896d0e1e1e22103c03b02fe006c9db803b040e0394005801b02fe00bc04481372a5e452c7ed93d9100a1fe4411872d0e6627148cf89871aba3b7c54f8300840f006c01d957302ff039400983cb078e05e40bf80e5002609ca0bfc0e50016022400d907f00760394005808902f2006c009834112c2217453c844b17e228b40bf88cc82f3039400d801300760a54103802f07ae11d401e882908de13c445d8e2311760f5c279817889e3081c017801b08ea052401d8829238e2d2c6a5848901ca00f414a84c5169a319c9148cc1245e2d5c4cf84e924922bd412b8cf288eb0394009820707ae0f1e834918d013211d21dccbf70cf9081e14a80e50016006c01d8089040e04dca974207840e00ec072801307960ee48e242078076006c07283b90016022414a863f01565684a97887301da040407e80f102622d5c5a780a71cee357476f8d35235a16b40cf8207251d0ee60058089077109ce4b6876481cb006c009803b01ca00bc13983610e1e0f1c077882910e22d5c6578eff01ca00bc01d801300360d84139870f078e03bc414814910e22d5c4cf84c709ae23f45a589831a9612cc1bb871d0e8e157c49f8af511461b64afb8ab714b50f1e1b084b91836257c79284690a46236454243618e6e1ddc5f69173162220146578845267109ce01d80e5002612ec14a8273079a0a64847427380760a544398b4b1a962d5c657899f169a330425d80e5005e006c009814909ae20a4a118257098e087428d845d1b46288455a82730ae215cc18342bfaac2476a139c01b0c7a18e439e80c70bb907360a28bf681df046c83440e5803600ec07780e5039a32bc2478efe839b00ec00d820d155a2c445ab8b7b243645846ba8871233e44344118a9f26ba1ddc4c3872d060103be01d801b078e03bc044846904e62ab45ab8b7b235a16b490d887110e6233c3db87d30ce62a645478b590aa2223c07e84b31cc903be00d82bf01de2d5c70d8caf23da4ccc07e80f106c103be15f803b0036486c43888730fa603bc09c88210cfa261c9998a87196e47942a0818881df00ec43988710fa6486c00d82bf01de0f1c8b687b70f6a13c45428a87151232bc6ae8edf196e31f4284818b00fe1694a5481cc8a1300ec00d82bf01de0f1c07e910d039a1de433788c489e300ec438921b10e61f4c00d82bf01de45b43da87b7078e4cdc999851f0a46133422e8d5314b62d8428491ed16222dec278870f2aad142600d80f10a8252e48ae40ef89b603ba15fc3c70076006c25984a7091e2ab45888b5716f6486c43888730fa60e0415f8509027220840c38987196e368c54393368a13006c8b687b70f6a44349ae87770b4a13c439694a92bd913c63bc8bdf1189123e25384b31c3632bc99b8da314b6457493b8540857f129c259803b00360e0440287f9057e2d5c70d8caf030e4cdc0958526857f136c25384b311ee0afc6a9933708a22a1c6fb8cb700fe11261b78186880f022423491a3031609cc7328df7138a2ab45bd840718e216b44668e670f6e457a1e3c03b003612ec14a841b10e603f40788b571c3632bc999836199b201cc8ae429f811211a41398aad16ae2dec8d685ad10e221cc46788cd183e1a643db87f5120e08bc48289870ad20c7c824427388d2386c73b8caf0312) (q (ReplayFast.packedGroup 6 0xec1498b111616386c64984f1030e062c47b804101f50a4e3bb920f1eaa1cc4320425d8122040401d801b04ba0454048816f023e0a4c88f411f8026006c2f085e322761844383811f1c1e546c85486c70066163433f8ed0852705bc0098091020200ec00d939705261c9c96187770aa62c1c5888b0b1982386c64984f1237a061c47b921b01962864a92829527a90a4e0b780130076196c69b81ff0c4205a61498b3e822b0244080801b022a05a40ebc57d1e461cbc3948cb70c822c2c9074169822a0244080801303ae0b343b1861d0dc21bcc842918300da15540b485c2859b075c08a803b104e0b320ebc01303ad0b3600987710c3a19442c58748822b0244080803b0036045412ec57d0e5e1ca412e81cb08d212e49bb852300f601bc5418a8717d632dc92e91e517e9097601d946308e907ee12e90d2822b02440808013022a1c9c96185e70aa605a400985c2822b004c08a81d78bc61c1c7078168822b05bc08a911e82d3004c00d83150c3e42a444b41158ee2196a056c5e1188a196a048c03b012203b479c8115086a004c050858f02d602b208ac01301223ce40508115003600ec1868169059a118c2be8fef0e4e14341c082cb03f6164c2db86c70cfe075c9b9891f11da250c1b68f6a83af17c40eb881707963e0a2dbc0131831164e286879710a623047b587ef12b50e0605085930b6d0b360b480130142163c056c7a12a2e34da048c03b003602b42318381012215f4393872f0e520b3441485f10c3a190433586c70d4e193c2f68bcd13d9193e9538d348c8300ec56c93ed1d46176a166c01b015a15f43938463059a18722bec03b0eee2c445858e1b192613c48f2885f24362fdc33e9172859b00ec00d80ad055614341c0809108c615f432086c70d4e0b32320c6811ade17b22bec50d003615f43528ef30d8d075e0eb803a870300ec056806d129e004c707825300da006c01d80ad08c6190414a81cb08d20e049868216870327a46388cb7150a062c1c085228c83004c70781630076006c155850d04a60b243938bec8be300ec14a91c71e162d5c5aa872f1c3631f427891e510be2e422dbc30d02d2300a0ebc46903ad024600980910aa6118c5f3800d235102462318013012216fa231c455007502462b680ad08c61f240484463807602b400d86190556143423187610d621abc2be82cd8bda2f34166457d90a61fb44ad446388c613cc2be87c50b3e00342f6457d8a1a3102279c30d061e167a231c79710a61fc42cf830d02d23daa155c463055613ca166c2530599075e23a84bb196502b600981d70afa02b470785b71b2a178c9cb85f08afb039418ac0130036154c2ab85550b624b0c3638d951b36195c18a41d780261c1c0eb80ad1b2a4e5c180d0f30c39075e00996150b850396009875e8037004c00d80e5060204648c68b3b03e2004c05a8aa71d5211dca1f81d686030c0401d801b005e20a400980b51e3a155c3d5832180263452072c013003602d408d94691e39006e180803b00360394076857d0c9e006c072857d0602004c05a86f90ec60c8430a86f3102e1eaa190c6f901ca006c2be919100760c0400583e5002602d4190938b23050c863b186ab1e8a365401983208afb004c05a8f3903e23bec9a78b3b1d520a0432040e5860200ec072857d0202193e7918cb71d422c2c5aa87770ef21cbca50457d860200ec07288290afa1b84327871a8afb004c59d8013016a29dc238857c81cb006c1808013016a1be43b180e50c3a1bcc40b91830aaa1eae85486508de704040098b3722fe162c0c3946319fd03963b186f90026039430e9183282a43ca072c013166e196c2c58d9521e654fa00dc3010076002c00984d9104e21443d586f901ca03b437984b929ae4ef472e8a890252010409689ab18fa4e5c00d80110eee33fc8a087ea8de700ec00583010f5603940098b3b0de51eae7c88f9d070213ca379c0131a2e3ce2072c03b0602209c00584d910a2004c37c86f3277a04a407246f38df200ec18088270016136442885438e361872180c9f70a86002c00980b50f56274c18080ed140a24443bb877916621cbc3798ad90e5e00ec48c8a87196e324c50d8186878f00541e349198076004c291851f08a2117446f848d0916281c42288711eca3a9c5a6812f026a2fac48c4a078076486c4028e28940b14340098f3903e205a48394301860227da488c9f70202274c3d585430016004c5838b1117d6386c657818b078e148c28f801508a2117448888de93ef004c1e6926093a700ec7f787aa8a87002c25c91f70a852566ade8a38920f133c6a943018f5600ec0058013060221c45a68b5717d6386c65791e51fde45cc393872f0e52241c25c81010a46147c0c3818b08a2117446f8135091a2466a7f82749223123413a43018f5600ec41283010e4e1cbc3948633120e04040c38cb71d422c2c5aa877924361bcc4228ad8920f143401d8013016a115447c8b3b120b2ec453f48f98c620954498828a86031eac01d881b0016004c3bb8b071622386c8f288f9097204040c583c7002a005c18048f9807611542a148f3802e0e3246cc2b51d511eae01d8013016a1be40b787ab11b2006c31085550b7a163c59f82931e71006e009801a91b3004c40b801b9676006a324c013223e00ec0ff864925851eae009911f02de1dc432d87ab2585) (ReplayFast.packedGroup 6 0x6549898c288123019c022873701222c443bb404580ce00ec00d802f008a11ac0438a2d119e02f45888b57013e4d743bc921b29122f8a05ec0871c3628c44f89045066a0dfc5f6409f8076006c022846b00ce00bc0438a2d119e2c445ab877726ba1de4439872d0cde0a541954045805e019c01d801b0016119c0488b5716f6486c43888730ff2027c022916d0f6a233204fc03b003602445ab88712436019c90180c1150e32dc7e3957505fe4f62048c01b08ce019c70d8caf12fe3a0c29184cd0966266c52d8da300fa01c45fb80f102f9019e01d801b012211ac0338949013e00bc7f780bd039620a48b988710e5e1ca45ab8b4f16aa28c476f8c7d119e23349078adb03ce2dac3c582d520fa22c205ec09f005e019c00d809108d600ec08a84b90e522e045428a8715123b7c6498c7d119a486c4389061241e2eca04fc03b00360244033894908d604040438f6726ee13d40e5406780360244235803b08aa019c04f882922e621c4397872916ae2d3c5aa8e77133e3b7c63e88cf119a1de4337864106562b645328ca70d1a4bc460f89d9139a04a467e923f002210b40dd9314813f00ec22a8013013e05740ea409f80ce024401d801b010e027c0e580bd052a1f9204fc57d0e521cbc00d846b023e20ec5888b7b0ef2445c337832a80cf006c048846b007600bc043809f26ae019c5ab8e1b1cee28c427885db042e117c4e886710375019e048802f013e044c01d801b0026486c0338870822700ec00d935708d6044c365811f16ae2dec90d916110e2445c466866f1765047e0438e1b257e4112089c01b08d600ec8b98e8b0742338204fc01b012200bc043803b02de02f41f3809f01da384c96c902d19ce12cc253831a817b006c048846b0076072c27d829510e62fb45ab87271cee331c165409f82de004c048801b013e14343b1911f223a217471783c5015a2cac2f1858d24120db204fc01b005e021c009803b08aa11ac137861d0bc2178c24c82f10bca0ccc0078fab0aae2d3c3258872812300ec00d800b08ce02f404884b90a462a1c65b8c93243621c48cf8829005e040460740918036002c01d80bd07c2119c0099261012220a46ba894f086a571c5ab807d00e203c426884cb195e2fdca598522812300ec005801b08ce02f426180130ec6024479c858f02d6027c3218d368123004c005803b003602446ca8557037a192c69a88730e3603ee5ab8caf22ad024601d800b0036119c05e84c30ec6024442b40bd8036002c233803b002602f441180fb0972148c5438cb71926486c44890610f222054058815d032a0464089918d056e07c41f983f51dc211ec40940fb817a002c00d8013040e20ec38d811f283234d407d8a04823f02f40de81bf03823dd4adf890101f73fbc01d40bd8036002c233803b002600bc05e84b926ee148c0368a87192621c48808648817b05bc00991470122506469a8f3903e246542c7806b07762cccadb4091801600ec00d90f31c724b9c26489888037006c01d8091005e4edc05e40e3805e00ec41480e323b622f454340e3805e00ec41481490e6e046c07140bd803602440178737002602cc1e680bd01f6045408f81530232044c8c68c29061a3e0c8da88530aaa30648548897231e1b1a0a9c01301220f3400d80b3032a054c4f28129005e1cdc84d8b0b159a186c2e290510c6d047e00d8091005e426c5858acd023e046400980b3079a3a4a08fc3cd0036004c0598594822b12e495c40fb807600bc84d8b0b19262c4465787370236015c0cb92b9266e04a490d84b3094e368c42281b2817b02441e6908e8123006c0488137017a1cdc2be800b09ae4ef408f40e59ad618ea05ec091003600ec08a80e502023f1c65b8ea116162d5405e40e58026006c05580fb02d2178c70781d701ca16f20ebc0130bc6383c38385550b62460c3b641698e36004c11340fb803602ac009803b0b66205c0eb801b015605a400980ab01f62cdc2c58300822b006c04881370156004c00586f909ae4ef408a871b044f150c0768f390f7a465c8c14115807612ec77f8a871512324c63e935d24161de437893ec8123006c04881150e6e15f208ac03b003602441a081150202089cabf824f88d212e429192b915062a1c399872d17d632dc92e908315b1089e4a4803a822b2174009811503af178c3838e0f0eda16c4072c0e50b1e3ce208ac85d0026045407d816981da1ef479c4091803602440b4810125fd05a600d80910e6e047e3bb801b02721cdc005803b00262c445858e1b1b122b3464991e5030e062490d80fd1356011c021906d0c7a18dc15484cd0cfa3ff4689824e8123002c00d8091020212e4022811f02521b7c9de8cb709a613345438b0b0a464d7422e8d531fc1047e42e86f9002602d432d875d167650fc33440918df2004c048885d022a15a407d4115ab4a2cdc2c590f281f7004c1134091803601161a0803a8037006c01d8091005e03ec0228469022a12e495c85230e5e1ca45438a89192631f490793ec822b006c048804508d200bc01d80fb1052004c059811b128a33f42ab864b10de2d5c657852323ee0c8207dc9f70123006c048810104ba075c00d809104ba03ec08a80130ec605a489d811f0c8a2cda0b4c013020205a40948d95030e155c65b8b0b24f21de20b4c763002600ec7a28d37102e05a48c140fb8202)))) (q (q (ReplayFast.packedGroup 6 0x8e40ed8007135a024c84a416b822600bc02b8747003600b4387803b104a0114009800b0162136c84783cd29ae119c0718a81150a20143fc8d0d13063eac68a92591da625046148c01114606548c6803f15e212745fb4113805e015c01d8825008a3d8c7634057803600b4387801300ae05fc0898783200a45940c8801300361e0ca1f900480af00b401d81cb005e011402b846909724ddc291807b00de2a1c65b8c9323ca263447b4057805a006c38780130d862b84a0d805682cb21bc0a9c0af1cb5015e333801b0e1e00bc022801322ca185c8c8941701ba1e5c6d98508805b004c0168057015a03861e88ed500264862056c02f0076209426d885080af00b402284c5052a00bc01d882502fe0f341e895611c6500b602284c5052a00bc01d88250202471c0d78b4d16ae2d2c02b8cc118ce386c4c1802d10be3d9c1c49249245247942788187113213ec1e5835119b204a451b8ad9234e1d0445087d10afe24e2053c8d511a6490204fc89f28f900b6022802f0076209425e84690a462a1c65b8c9310be245ca9a80e1180200b444c4057803600ec10f800a805f004c00d8057014e00bc4b6940f040e02b2017c03b013e015c022802f0016029c0b8808702020a542628b8f10d60bcc17b9186814f029c00d870f0026015c4b690a2815b006c387805712da054a053c0570016027c01780450026006c056885d014e464443390a6814f006c02b88bb0eae029c0a9c1130f0102b602b800b005e027c043846b008a00ec75e8101052a13145cd8a3d05aa02b408d806715b2477c4568a4f202d02b614a802f0076015c005809f010e11ac00d84fb14060764056881710d6415c5ab40ad803625d40b780ad0076015c009940f12e2353427d800b005e027c043817907920bc45c7411f903254ec4698ec28237399c68c9126813f004c00d896f013d045614a8cc118ce0e24487888524c9027e009801b0e0e027c6c587510b16378459b81150ee2507c8c141158026185420e409f8e0e004c00d809f2266400207ec8c7124a243a078c239046e4eb2033ce591812492202bc02f008a019c078919101fa219c00d805701fa004c80085530ea2362c6d985e30c2d03f600d8057002640042a993ee81e3004c00d8e1100af006c009896f00ce011401780570202004c00d809f0dc2362c38786910b1612f4719831f0b822a1c0368db3196e0604094865680cf006c009896f00cd02f645288cc80cf004c00d870700ce1d448008d8b2265019e03387070026006c04f8d8b0c2a162c20e8de0813f006c3c1406780ae00bc0228013003604543708d8b0e1e1a442c5831f28b5015e00d801312de004c00d805700ce362c309858b272e37ac2e04057803600bc022801300ae119c0338d8b0e1e162c25e85c11c6601b45418a8519823eac053900d04d6040414a8e8880cf006c3ac40578036004c38381151b164e5c0b28d951c1e3122022c013003600ec033805701da046c79c803f013e0114005846b010e13e44128d3920f22d5c5a58b4f0a96386c51889831dbe25b40c28a0123aa0ccc893813b131a2fdc51195390ca6220c332873b27e10116009801b01e2152c022877d017903c603384670076015c08d809f01da04e475381871036208465b8ea1150e2d5499b8e830a46486c26684b31b01011601d80570236027c076806700361c4402287830eb620947b3409f8026006c4b7805700263ce42c7801b03aa3f44800405780361c4400980bd013e03c407e8057007a152c3be855081fb027c00d801309f200ec07888250016019c04395310036004c05e87110a4d027e04f80f100ce119c01d8e87017a006c388801303ad027e05e801b002600ec04f854a81e302f400d826881df00540dd40e38076136c41295611d050286009955c80cf006c009803b01c6054c27c806701da046c79c80ab01421d944b695b3044e05b2033c03b02a6006c00984f901c6019c08f8747104a05ac0778765027225b48e395b3052a189431f8b4b01fa03c45d1806f1a9626348ee95591542564c46a88d30dcd05ae055803c82a7038c033801b0e22004c05e815301da046c79c80a1044e04e40b58187196e2a1ca6184db12be25da113c013003640042c7896f0aa616fa0a9c0bd0e4e019c071801b0e22054c26b94c31502343410391f126d1081e00d802f01561d5a0a9c0bd0e4e019c071801b0e22004c0778115027205ac0a9895f0ea646c44b786690b86186403685c503123f4433689c083af1d4c682416d802602842c7816d0f4234da0eac01b0e221e0a0d9c16b12be45ba0b5c03b08d205a625d8523150e32dc64984f110be479490d83b9238d054e03380e300761d1c26d882503662a1ca61411f8036004c5b741158036004c89a40e380361c44009854b017a1df4802855301c6006c2a841138026006c4b740e39e7202842e140bd8026006c388955c813f1d6c802897322c902464b7875880cf004c05a801b0d861c443c1945b0b861aa486640458026006c361850a803700ec00d8067008a1cdc048846b213645cc2be8ee3031e2fb458888171052206c410889d052a20146c48a31195e261c6008b69013e0f4402b84fd12a625846c98c350ece430434882f111620ccc2168075010249645fb409fa57225fc997409180ce011439b801b0016119c9ba809101c62c9c00980b10236) (ReplayFast.packedGroup 6 0x114225863109062d4c43c884d109e1cd4670877709aa2c4470d8caf103a212c03040eb92620a22049c013015a3a845aa8bc9008a02b465b8b0b150e024c426884f17de11a40568cb7161602249bb8bbb12d21c4c9c7891c8127004c602896912ba1de43bb88090dde252a022c045012502e60638362808b004c25d8295020a02e440b886f169a2d5c6608e1b195e0e341678061008a0d3a05cc013020e12ec14a810501d6040408c834f059e02e41c6411980da02a40b18118820f0a54a9680ac8203004c25d8105020e14041e28bc902523a92075c01309760a540828351071202e66608b4d1791024e00984bb052a0414049810106160c3405c82cf066e0e345218ea1015a21e4421884f17de0ef4172943d01d60fda05cc013020a12ec0498101061a0c2c43c884d1086213c5f783bd0f3605ac1a7806d02f20fdc1fc80b9015202fc00988430f36213c25d8295020a39947f18e5d0842270c28a8da319822af451a8a1507120e341b182e10b9214fc30340b9802601b425d81050172145472e41798026120c05c80a901d709642f480ea8173004c03684bb052a041405c80ad289e397400889c314da10846608cdd21620e320b5c013020a12ec225810709060a542918e6515062a1c03f8cc118ce32dc1c4838d23ca150450b8a3705c20d8c44281d0823339ec1e241078896513c31841018202041c42182e705ca3dd49aa410787820f0c6c182e31ee904061a38349089601b47324093802612ec14a810506a20e245218cc11d422a0c049830b061a0c3c05681010c620fdc083834f05ca0b8c3cc8369001d041e022801282030d9c1b2879900c250f2056c01301123f8a049c013052a041425d83510712290c7508cc115060184022834c80c3112c291404580da3f8a01dc0130b92234c575402f802614f460f8df10b5d00b64b38764803b32dc0c1401b899e24cc4968d53110a232476f8b93121d004e00e801b002625b47ee4013803a002c017803b005a20a4022801b0026018423584f9052a13144358107169a2d5c5a78cc118ce28c476f922f24524924031c5d5224e2fd2030c01d0026024c05983d7033a066c8c6811900c6018459c90b6812700ec016802f1052011409d81012b61015eaa8893511990076017803b005a20a4009801b003a024c23380570e1e257c4f194110292135c9018a81150a2a1c64e8fab19262bb447e92f324a20d54528808117e5015e01d809300ae00b40178829052a0f84435817f20ea2d5a049c01d0126004c02b80b302d5024e049803b005a00bc41480a189ae2142049c01300ae02cc00e801b23ae024c6c5877f0b7648840ca4093803600743ad80a0803b00b401d802f1052011426c8093003a02b43a3814924062a046868c9d130655e492c9343275223f4aa78e4f1da61f8413040ad8126015c016803b07c205fa00ec09308ce00ec01684d9005e20a4022801b002612f44b9851b15062a045438beb1a1a32744c18c9310d626cc40080ad0dc2362c38486910b221d1c0a481b12af20ab4916926f1a523b0404f801d04c626d2049c02d09b200ec0178829008a006c049870f02f212e428d8a81150e343464e8983192649440d98747029255e42638e4f1da6095c0e4cb4911cd06ce00d80930e1e004caae81b301da0114049802d0076136400d870f02f212e428d8a8719262a044c18a8319822fac01788290e4e4014727866b20b21b3cb0241b380ae024c00d870f002602cc98741798026015c059801b089611a436182310f060764393948f005a00bc02287cf1a1e476a049c01300ae02cc01684d9007600bc4148045003612f44b980930a362a0c5408c671a1a32744c180ad0dc21c24a1485910e8e05240d887cf1da60eac451804f060e0a1c50e880115ad02b601d801312e6006c05689e28127004c00d844b08d21b0ca08878704621ab46c5405780ae06cc233817880af006c02b80930b5506ce022802f005a00ec25e81af8a46232c54341798036015c049875b0026112c23486c3016a08cc11887830d0e4f720b6c4670985015e022802f005a04ec26c93bc805b006c009802d09f2006c02b8013005a257c8eb416b8036257c387801312de46c42e140578076011425e87fd00ad044e764827481c70bc41e440e1908a556a02bc045097a015c016802f0026006c05983cd052a038442c8c210aaa170c85485bd0d86167c034846902b20d242918197059e2a0c07692c881c30a5402b83cd008a12f407080ed231a05641869245078611a41a8950a81c341a402bc02d0026006c02b84f90127006c017804502023b1c4e18beb18ce32dc5438ea116aa1c7401d802f008a12f472c8059188e245c9998b8b099a23a45a3884510e1015e016801b0026015c45d940e80af006c016875b005e011400980570972127c0d94057808a006c016875b005e004c36181c912be1e0c25e849e805b004c08980e1008a015c0b5802f0e8e00ec41284db08d2535c5408a85150e34344c18fab192649647699251005a038c3fc8c01012601d40408bf6812701140179259250e47540e68e1e805b00ec017882500ae136c3a3804529ae2a044c1893f11a2044c00d802d0e1e004c05983cd0126065c8c68119061a34fc20c891e8127011401780570e8e05ac26d94d71502343492c8a8518e211a40898013025230a461382af0022)) (q (ReplayFast.packedGroup 6 0xb94039807f05ce107c9a88a77253e2a22173c013094e12cc4fe8a551b4649944e08a1d256a32745fd42e58026024c1438df7210a112c22886e10dc61bbc52d90ed1a6a2b6c553869125950416082801282ff024c022817f038f004c26584d1044e2ab458887790eee1b8c3778105038e0b943ff88110bee0b9c4e18cb7150e4a4c6898541049a04b44ed42e780262c443bc86ef0dc61ddc26c89271e46061c60092b107360e842ba88a515d10b96009807f00e604141138b7b202615044c6929314b61994541845d0d2a3304464825d88160e320e3c013020a399422e8a5b0367313456d41ab88d2513a0bfc0130552024c022822702ea2c4403f87790eee1b8437186ef0e4e04141778129256a2b64398885682eb004c0828e5c81bf004c4e08d4b13862af43c885c92bce181c30486390d264af2049c01304ba011406f817509a2132c049817f096a0b9a0bfc013020606ac5ab887310e2200c0608d5307f211740328e648127004c12e81b3012605fa0d9c013008a05d426584d104ba201c4398b571c3606cc25b892714b506ce12e804502ea13642648299036618c40e34227802632bc70d8927252505d6009825d008a05d411384b509520b9422882e790ca354c7508b5510e621c440180c085cb004c29095c7150e32dc64989272ad9089e0098103035639741778b5700fe21cc4388803182105d612e81750e260a3c009808908d20a1ca618d47150a067c4cb41758026201c172887281bf097402282ff05ce132426c875b01be02244a740df844e0b2c7378bbd01be09540ba86310ab50bfe009810308690b9e173804504ba35d45ab8caf298605fa173c25d008a35d45ab8caf188e011412e8d7505cb2d5c65794c3051e33a48738973038e47f4171c2550c61071e00f833f038e0a3c9a78ce9037e31a2166d21d03a9098e6a98da3130e2ae42ef913884bb09744b4804504c625d414984b916a60aa426c82b797ca5332154c0ad08d23402149c7130f09098e009825d12d20114082829309723c8c4e18cb717d62a1c7a1875b0552132426884cb04c63ca43708c3f04f608d4545426388d2098a154c13b27790a4e12e871302fe02240568469138a31c4872428781123912131c013138a31c44e08d4b13862fac081813b0112489452982151aa629544ec82630cca07bc2e386eb0ae6510c31b4263938a3574718425d81d609744b18263177a5402131c01301d612ec082804504c627bc4e18f2284c703ac02282630992088c134826f80da574a134c0130996134409d84bb052a041421d89c3138227146608c671a9635741c48397072209a413786630ade392c2d3853f237d09be0098295020a33041c68abd0276370410f86e90df60b7c3a6829684d3004c2b9899d1a1218e434b86d3190a1bec3a642238eb618c412a8a8b1cde33a41118f9684c7004c0758105008a0984036807300fe02f4225886319d22ef47cb40bd89760a5428d8a83150a3304633821f1dbe198c05e91be84c3004c25d8295020a10ec4e189c5196e33046338d5d150e3fec9e3838d0a3608745368d5319ba2e2c508929505c21e4429f85710b51097600980eb0976041402284d903a209744f78a830c9909764ba82270152112c31884770a364abc0328a87196e27aa113c1f52bc9074600984d90976041409d8837243a0744039807f043e292454183a90a3608745369264843f004c14a8cc1157a0e246e083550dd249ca0e8c4d90876074465b8a870439081e009853d0a7635fa0ebcc750a350746009813b106e487421d89c31382271465b8c67193a352c4c18d5d150e0eac28d8a6d03a207540eb85712b4617cc31c41d780260c1c4c7880c83ab004c74e86fb275e24ec461890e83a3004c41b921d0ae618e40e88e9d0be616a20e8cf890025073600985f90bf63a72054c9751ea202a4ae941c783660fdc19f8bbd1fcd06ce12a833f029f08247374045808a004c016804d9016002c08295a0805b0f2c9698013052a002c0448105005a1bd48278e3d160e2c445858abd1c3635f4a8c81830a7e053c02685ac829f004c30480cd163a26fc0a78e4b206d04066008a9913be2d640f783e908663caa075c01308d2041425d944e808b01141e78101036603aa0dcc7271e32316c34581f5253506ce009880b020a2f240d88b5708aa2fb470d8727030e04a4adf83f114ed03ae0758045079e04040bf81b1802612e4405810517922d345ab8cc11c3632bc0c3851f0a460e240dc848b084214a20bfc713051d03ae0098045079e202c24d801301d6143426484bb008a0f3c080880b17922d345ab8beb1982319c657817f0a360a3c22886e12a8633a20bcc97502de0b22075c013008a0f3c08080eb17922d345f58cc118ce05e40bfc0130976202c082870128be2abc91481ad008206e400a8c8719b505e608c828e82c745f4ae941198e1a40144858bbd14e104060098045079e024e0e380ac808b024c08080eb008a004c83392cd08aa43b2022c093020203ac8338045002603ac4058105023245f43ad895f10c64f9c61f8f368233004c4058105179245f45ab81ad10c6017c61f84b921d903ae00986310a022f245ab8caf00c212e412a80ea8203004c0228985012604140808b5310f2213442787350bce1ddc1a68b110616386c65783f7103a56f42418da3020f12cc3fa41018126) (q (ReplayFast.packedGroup 6 0x11400d8969029e11a40768287035602b424284d50966271452d8c711aba36bc10a821705ca3ffc6cb8e6c829f1c4c05ecf2900cb1c4c8028bbd038208241719270804f004c2e3873b1bdd006e02280ed0036009c4b1814f00ca01b4044807300fe02f426481d18446574a05ec0bd036f112cae9414f81d641c2032c26904c1009e00d804501da1364143802700da053c032816b977a2ec20a7c1d1003504661b28451063d024e5de8ea90502053a013c04501da006c26c828709760a540e88027012604640948bbd12ea1d64a7082851cfd046600984d9030a270c4e089c5196e319c64e8d5d150e0eac10e8dd725ad024e07684d90125009e00981d1052a12ec26c804501da205c4168833023205ac30485c51b0e06144e1802718ce3d2208cc04501da024e14386e12875009e00982950976270c65b8cc1157a2a1c7fd83890a3608741aa8a6d04c5007e9578630803b004c37486fb12061994897893a803701141e7801b109a14344b1875b1b2603ac00f822302320a5c3c08f751bd61ae401994ed1181006e075801b1b0611dc013826f0039009e6c181bf08ee02a40fa82b32b9d0076009801b1b060fe42648295097603ac02280ed0126009c52c801d0cbe22843a0838118d6356c09a812f11ae11441668a5a803b00742288365041e15da00ec51b063e2a1c09a801c804f004c01388a10ade1d044a08ba1174635745668f8a804f004c37d86e9052a12ec075804501da199456d898f13aa27e40db82070a3611449d78d53041e06145008135049626346178305004e0b741ad949314c1009e14a888105be009c56f42dd98022b1c76c893b165a2e8a107c9c31382319c4c181d4840f004c37486fb0cca0a5425d8a83150e330455e8cb7071a061450081350b02263430382df0b92083a049c0130036360c1fc84c9052a12ec02280ed106220ac0498a590f2228640b59021000204d417089c9030905aeaf18012812720ac41880eb0036360c1fc84c9008a03b40b588a10ade1d040498451040e04d409782cd1802296c44088d727550b36009856f13be2fdc0f5853f0a49081e0098185138227146a58d5d1f1218da049c01b099220ac049416b80261bec374882b10620a5425d80ed040e2b6c6008881012611449d7890f17322e5470d8ac1030a18ac303409380261ba4166401b81d6024c03695d30026024c25d80eb008a03b4225863108ee120c12a8a4112620d1c00d82dd14b205aa18fc0131b820d9456284d505b50b7600980eb14820f3c37486fb05ba22842b78741063e18f431a91690b924d8c295431f95962b3476f8ba31ef50b7600986fb0dd201fc03982950976011407694650cca263c4fc898d049a04bc195851b09aa0c1474c8d53063e14f489c82dd15862b8a18fc0130df61ba414a8337121e2e645ca80d5159a0c7a19bc0130df61ba44698929125e395476c863b159e1f02195c01315062a0455e89a71a9644e418fc35d1db218e200dc01301d611dc520844b00e60a5425d804501da20c400d9021158a2b046578b950a36135496b401b802603ac23b8a41105620c4225807f00e60a5425d804501da03f42b7831f09aa006c3c8853d0686307a18fc0130dd2112c166c4bb03ad03f600986fb0dd220ac4189465040e2b6c3038c01157e2b044408edf172a03f2049c0eb079e011404982cd02de213c14b42cd879e03ac0498337052a12ec02280ed20ce0da44e189c1196e33046338983150e0e341c48351059a04a409a812f052e0efc42182f10f3650f406c82c91cfa1c9c80281d90cd6473c18f8366859b0a5425d82cd09aa0e041958e9c870315bc3a08d08859b146c536845105990cae00986fb0dd212ec26784d506550da600983cf012603ac833833702320a5425d804501da06145008129026a0a5c421879b287a036c06c83bf059239f41788727200a2ef40ec866b03820c7c1b38663239e22842b78525171a262c2894367802637041b28ac108a2135445189b8863f004c14a80eb008a03b4374831e866f011440b8297177a1f6a198c8311056473c1034297a5760f1406d8bbd26bd024e0098295097603ac1e7804501da112c3188477090609545208931066e29641a3809306ce061419889c3196e2af46338a870c1a244c28d853b052d0d9e0098a41025204d4adf8e7d0e4e40140ec866b1ab613541b291cf15462aec725902086cb004c74e8e571b810d1e009825501b600a40908bbd1fd2573a19bc0eb08ee18c437089a08657004c14a86651d32354c48782dd052f24bc14b431f89de2b1c76c85130a56083e2a48de48127205c418882b22d206144e18cb718ce2a1c28d84d5125a243c44093c8809b068ca5882e1142627ca022c0130126002c0448045009a0cac0bf89e916161de43bb86e30dde3bc40cf831f041e109434b8e0700a252e49ac432b8126002c044804d002653eca71904e835b06b4009404d8026024c026832187b2259c6e2431f8112085a0bfc013196e324c69d8927100649a2049c013012605fc37b8045063e1de45888e1b195e4d44432431f8026024c0bf86f7008a0c6e1138f32862b085c10a82e51ffe07bc02885a685cb085c10a8fff0d36169a0bfc01302fe024c02282e509a2132c28b84b313fa296c4e28cb71dbe2c2c3bc87770dc61bbc180c64715b50b96049817f008a041414384b3094e) (ReplayFast.packedGroup 6 0x4b409986d126a213445418bd3157a26ac00c82dc8da354745fb801928560b7235ac10306d2539a355c45119c90bfe00590850ef201ec0378b111616386c6498187025a05964c686aa82a702bc1b4816505fe1ad408184b90656054c3438a83150e2af465b8c9304de061c315886e8d6b0bfc0b280af06d2040c25c832b0b421a1c5418a8917d6330455e8c7d04f60e2413787750dae12448dd4687897219b428f852308a2237c246848b183a09ea2d0c4b9065616845f58cc1157a09ec1c4826f09221b6c8dd45a195062d344ac88f685ff05941d680ae82cb02bc0e583cb06824442057c1030d0e02bc0b282ff0b42205c19e895f076211a435a958f0d734d4433685210996368a35acf630bb50cf62d0881709b23cd419e8a87196e324c0c5818722c254d4437812d02660d946008bf700f61b0c3ac945b0b1630fa336c45d096a148a2d0c9750b42257c0fd83b10992530c5438cb7030e04a435a865c8b4325d441384d91e6a0cf45438cb71926062c0c391612a6a21bc094812d02660d9432e8c010b162fdc61f807b087b1b0c3ac43b18d86540219ed4c30a421b0c3ac844b10c630fa0fdc95f0cd905960b28687020612e419581fb102e21bc5a68b571982386c657838d0316061c8f28523002e04d423489aa83f7040c34384b9069602bc0b281530a1a257c3ad832b1b26372447688eb067a07ec368434b80da4e6405a433d91d623b43ad833d07ee0d2c3c986b8869723ac4af87990b42248445988950cd10cf64af843d116e22d41a58c3f0f5a1e620fdc4b902060cf41d8830b061e0cec1fb88c10f320fe443190d303f61e6c2348235017e4ddc291806f00f62a0c5fb8a17177d1b46860830b061e1ae646086b3073d054e1958d39104a054a0b2c68702ca217435c416586561a1c25c81030da2205c0b246d1815e25d40b7865d0b1630fc04840af8d0e040c0578fc70aba32dc75084b509522a1c5aa93370d97354c355c87110e60d9406040af815e19c476340af8d0e040c25c80af0d561ae64af87570cda13249de812920761ad62c5896f17b119b63ab866c8d570cac25c810309b643fc02f93bd29ae2d5c098812b150623dc66088f3131902be195881710ba02bc87f468782061a1c0e5832b0d1e1aa64148a4f1e451a3e4b689751a651a363f183628d17162c35a46878d0e09ca344c3f521291a1e0818fc70ce33a845aa82608cdb255c4b782970b162f62009ca570025195e4f780128ca31fcc009464f8dfe004a326d3f50025192e55780128c9325f400946459652004a250c4a1002505ee0bd80128c87265400946418f5e004a312d5190025187e49380128c3b1b44009461b9476004a30cc68f0025185e4d4801281eb03d40094615a99e004a12fc25f0025168e2d1801283f307e400945978b2e004a23cc4790025184e80580128baf175c00946118e0a004a2c0c5810025183697b801284cf099c009460ba59a004a304ce2b002516762ce80128c0f1a2400940298052004a160c2c10025181699280128c074b7400945ffa8ca004a2fed289002500e601c801284cb099400945fba52e004a0e2c1c50025048e09180128bf3517c00945f7a86e004a1d6c3ad002517d6a5580128be757a400945f1ab5a004a2f7d5e7002517b67a780128bd7272c00945e9a02a004a2f3d1e30025179693380128bc7570400945e19f0e004a2e8cf0900251736a5d80128b974db400945c9a0ca004a2e3d04f002516f68ec80128b77392400945b7a42e004a2d9d2d7002516c697a80128b57203400945a7a7f6004a2cfd3a70025165676580128b27373c00945919e62004a2bfc9fd002515f67eb80128ad33fdc009455b9fc6004a2abcdc10025155681b80128aa739040094551a042004a2a4cfed0025151e55280128a8b29640094543a0f6004a29fc5eb002514f674b80128a773d74009452b8e4a004a294cbaf0025048609080128a4f38fc00945258bde004a28acde50025144e6fc80128a17268c00945098bea004a081c103002514062fe801289f317e400944f58bfe004a277c6fd0025127e37d8012893b14ec009449b8dde004a23ac5f30025118e2e3801288ab1bac00944258dd2004a20ec6e3002503e607c801281ef03dc00943f58b96004a079c0f300250f9e2a28012879314f400943c18b9a004a1dec5d100250eee2e480128217042c00941098212004a07fc0ff00250ee629f80128737151c009410d821a004a1cbc6f500250da637b801286cf204400943659006004a1a3c7fb00250d0e3ff8012866f1fdc009432b9016004a192c60b00250c7e3018012860b181400942e58c0e004a16ec60d00250b363808012852f2f2c009426f8c12004a131cc2f002509865e48012847f201c009422385920b2c61d81f32749006e00980450246006a107c9631ad102f6009807f00e602f425e870114b214745418a81150a2fac55e8c6713063b7c557827b041e48746e087fb24de1cec1928f58841f20c44158791131a08fc92041ab9306436c8e74177906215c4a9340bd802612f4380808908d214745418a85150e2fac55e8d5d196e05dc7258183026a04bcaef90208037006c4b480bd029f1d6c14940bd80361c4c4b4804501da053c26c82870179053e00d8969008a0f3c4c28d83029e083c04481aa841f05bc4278a0312ea2ea4358865c8357)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53ca2e7c5cf015e1b7c08286b88dbf257c38982c08d73173c4af80af0e2603243688187196e3a8435c8a8716aa1b0c05a933721921e043a99459089618c429184830bb51b4609c8e628d73032423485cf196e3a845438b55298623bc29184c9099a07ec2edc32b243612cc371886e8b9f04142e7439daa6a0e722e7c0af0e26173c2ed86c3016a10f45d88d831a722d5c70d8187025256fc3aa806511f251622edc5cf015e1c4c2ed8685104a226435c8a87192654d41a0886e8d73202406446858e2602422edcea116aa34e404845cf815e1c4c06484db1e6a173c36185db030e04e4abd86671a2e45322edc6c309b6270465b8d0d150e14842258233046207040ec8eb32af5173e26d8469298637dc543807b196e324c0c3953506de0e76439834186ca0cdc60042c18eb645ba064c0af01920b041ce81a700160d04043846b0b9e13fc082904529f2384c81689c50dc2107424d87270d2e076463892b10596085c2c88d768b9f041405780c9073a002c1a0808708d653e40c5841d0936271465b8c711f562c2c10b87770e6210063768334873b25ac38990a2819303241a0c2c1073a0d0420085cf12c250cc5f8810511da397c17f45cf85820e741a08105104e002c17f841d0936176c2e78ad90e6245ca2edc827196e3a845858b550eee4584a9a886f12960d946004401820a1002224c49b15b1100609b818705fe32dc750841d09362c2c5aa935d27d90e7616080af2a563764082843485830b04057839d0802069c4b585488803002c043846b039628b483f88cf119a21fc44e840112c213f442e8d930eba3c644904401801611ac0438a2d119a3b6c39c9571113e228c4998b1117da20648368a3106ca1f4a1cec00b0582021c23580af2a561c4c4b685db039634444e189c51d422af46388fab16aa399c19a8d39020a0cac8ea82d50d0a21b454a88210bd614544b7866b235d0b0613982c10683069ca7d42c1aafe09cc1a081ca856f119c0818e1b195e0b0435c40af815e0adc36d8103015e0adc1b486d0856f1124057810312be100415b84670dbe0e745a980870dce04ec79189c1138a32747d5900d0dd6205c6508aed0f36385c0818f231382352c09d84b50952368c6a9898701be0eec2f786390d261f62375c103015e11244af8401056e1b7c1ce88768dcf1d6c4af86e6873b119c21a83b1010e339c7b3839d1bed1b7e05782b70802040c26b8c771f8d0ade2008449015e1b7c15b86e98eb6131e4b78e14856f02bc20086df0016021c2358449020604dc80b89c1138a3a8464e8d4b18e23eac733900d056e44dc40b8ca1098e11e43cd8a5315b614545c48c0111ca0d0c1ab8b128dcf2ea435b8bb88dbf002c043810302e23d92344c27b15ee17ec9dd80f1070510062248401109a5332200c6890892257c05786df0dce1d6c28684010d8632ec61f81f513fe0e7c99f934b07e611ea200c4670206021c6738f6725b237dc8b187b9103612d4254842908011b9e7638cb71d422a1c5aa8e830cda4cdc90d8871099a1b8e4228da28dbf1a2405784670892257c081875703f613246fb806d1c4e3a045ec4689889202bc081800b0bb613f423580870396062c4e28ea118e23eac5aa8e67066a07ec344845509de2b6c342c32b05aa1a12344c449020602bc00585db010e072c0c589c317d62af44e28c7109fa07ec235832b28821a2413741fb90ba07ea224c0af0206112436f836929f2002c26c94e88dbf02bc22486df09b23a0c5438c932b060f7c76e46df889202ac057800b12da1a3c36b86e113c51b5e043846b02063c8c4e28fab138232744e18abd0bf63b142524449815e112436b86db8972119c1b48eea8daf02bc224836902061b46a7c800a889302bc22485db08ce1b445a9808726ed1b4622485db015e136c7418a87196e3b1c22486b5909e5332355c9911801176e4b48c8c8a930f4c5314449815e040c0648467078e11242a48d39104a2d5cae38f651c3632bc26784d500fa01c40c3866d2899152636180af08ce040c0b7843d187e3a0471292e68893040c96c84b50952119c0438f671bee458c40f881909aa10061b28d80878f119c26d89891d0637dcae38365066e2a1c03e881f196e112460040c98016021c0d640af820602bc064840106d20f1ca6e8ff11e450f1e06483c7080213641b4810309723204a6b93bd1cba1cac3988a83025a04cca7f9198880302bc06483c70206100425c82b71e46157465b8b53150e4c9a200c0c9078e040c05780ab16a611a44a394cd19ee1e6c40b84b909b2530c5438cb7150a3b7c5408983150633041778e5d0bb613c409681330f9a27d45ae8e2d142e2a3c200845509de489c56c88a10d2e23245d58bde880333045f5827f03460694170854f07060d4c32143c7815e525a064c0af02a60da40648103080225741e38bb6880302bc6b480af079e21ec0a983690192040c1e3c7350eea2c1c5f584b904fe1dd45888e1b0a924ae41e3415392d2442a064cd85015f02bc1b481530d56338c36883650d6a040c1b482ff26a219b428f84cb1aa603044389175169a2d5c5f58e1b04f6061c06484008da3040c1b482ff1fe2062c0c3812d02663324949851f17ee0e8400c864c8d57040c1b482ff0da20d9436b84d10d551b5e081836905fe12a425a8d5301824b42368c10306d20bfc7f8818b030e) (ReplayFast.packedGroup 6 0xe241c18367002e0b8496c84050d8208b40e09280808300041ca8a87196e2a2463e8a851dbe2a0c55e8cc10006032426784d500822eec5db40418ab604140c380410192119c2e486eb09660b441c683830686032c9d646eb9b462a4c66c80cb019a17d42f58343013e23321cac10502ca13240008003019202bc08383950032257442686d10a46121446f841f0dd6156c0c3806d02521be45d684050d8208b40e0847b04651be60828003208a19e2375c0c900020e5400c810702ca000c3688523090a237c2168f1513891b46426895d08ce19e61e78c048033041c08284cf09aa368c6a98a5b146a1b9c5838b111982386c2ad818723ca01045fb80150032005c33c851712f60e0c1a183628cf31b9c5848edf160a260c58381070a462af41d08b8b0e6a161c24d86790bf61814443809f11ce18ac49c4587a24e19921d0c41d08c618121cac00329ba05940b784c90002000c06480af176e0e1c8a392e71e323cbc6d98b3b25ca19a464b822d08f50e1e08294ef093653e20b2c0010192133426984db000604140fd8a87196e05920fdc105000603240838a5b0df62c4470d8165830e04e4a6e409588ce129c9dd83348003000c0a980af0e2625a4a0880870192119c00081051bed00060018153015e1c4c4b49411010e032485a84670992136c26984cd03f61b44688896f196a04144e189c1138a1e042598abd1a9631c47d58727212e368c52d8e671f6e19ac5498a9d15b611e423186370f6e161c4c38001068617aa001c0c902ca000c04a8b4d16ae330455e8e1b195e4d441c385210a3e1174375438781920594001809516ae32bc9a88e1b169a2af466081050656061c1ca838909661baa04ac00302ca0324057937d07421be437e8a83150e330465b937d13620414195855b030e21bc4c48041012a0e6400b83868dfb032400183a126a2148428f845d0ddd1bee9ae86e38eee1de439686e28ddf0cac253921b0ddd1be66d7846929862f4c6708a85083a126c6388edf15b61a5c34a8211042a232403d86f7881a06ea1d0c0030192041419586f710de2a1c1d08f208def132c268832b24361bc44378523137a030237ac1f51d511bce3b181bd16411bc626584d10656486c25986efac3e21ba375c1050656129c2ad8f23030e296c6d1812d156e4ad400c801705ba0b941c3841d1f890b0616094c28cfb2a1c5448c9318fa1b9c43983650cfa21c2373c7770ef21ca439786e389362b6a36fc42d11991a160b795be85832a1c5448c9318fa0e7415ac7770ef2126c4a5400380060aae54382a399260982001c32b020a0a8c06480af0556530c4c485210a3e114422e84a71b46354c4d782b516ae386c0c3818b0082000c04a42b5894e23dc2ed850d0d090aae08282a3019202bc26482ab0ce2061c0c5812900da0b0420286c10e3208b40e08ea92b7e0ad414644059202242a160c041065656f42678405169a2d5c6608abd12f612cc6d18a5b135e2a4c001809517ee032c06685f50bd5000e00182c08d73122c1c4468d97be2322342c76302de1126485822d2b7d1016ade84cf11ee25642598d5285570cac08282a302ca032405784690a4612cc2538405030e13c415588df085a10ac22480cd237a18a43158f0a889311a4195864f093609845a68b4f157a3b7c17288c90f46153c54984488c9f1de4606826e88932d744e8849b17be06ec4648d1904210aae2788105208a061c2348523094e12cc19582ab2b7a46f46a98cdd0196033447b8a11169a330455e83872a4a1e9c17244058656271465b8ea118e23b7c5858b550eee1de490d886f126e126c46f842d085623241088215111e00546d88b5e867b4d7422442a3820a0a8c0b280c90ce2061c0c5833d080911263bc841d0891173e30a841d15b510160958131065626244d58019002e101425394010a3d10161958139080a10d45418cc1157a0e1c17282dd083a46ea21ad33710964cca19ec0c902ca19c40c3818b054a1334202833d151231f49ae87750c2a107456c44058256477c160c019002e0b0219ed55b09664cca160c32b146a09845a68cc1157a0e1c34682e48547059406481050546061c095818b00f6462c4c6908308d20cac1608ce519c2530c24d8733257a193a160c4d3099a0a946d184b325710a8e23489c5196e31c45438b0b298623bc291877726ba1de4266872d0546126c56d8211080a296a147c4b324c906d60e0940282cb06d405787130192059416086c3087a32ec21a80ed02da0a3a160c0af02ca06d438980c9058203cc4b78cbb09b2530c5438cb719260e7495587cd25bd0b060578165036a03241608a87196e3c8c0c590c9010e0cf44af42c1819202bc0b281b50e26530c26c895f058105960da80af0e260324106895f0d0a135ca618a87196e324c7e393d92aea03cc0378164878f401410481c111b106d605787130192173c0da895f0dbe1b441e386858d861e0484b81c1204a24721e3c467010e0624a978cb5138a32dc7508365066e3eac5438b550fae06a474188ef130e100c99841b58b9e032423380af0e260f1c0da843d104a34e4ae38b57099e135470d8caf0b92148c62e80ed0316061c038812f19b2212a0dac0af0192173c1e384670e261a1404388251a723d945ab8e7903690f1e23384db078e3a0c4c495c701fe2a1c1b28337103e32dc60092ab06de)) (q (ReplayFast.packedGroup 6 0xd2c233832700020a5425d810502f603248ab8a83150a2fac6608abd18ce3eac1c6861107120b5408e800d059a09ec57b9441286a105c078807105fa0cca006c0c9000205ec08284bb052a0c9c233834b22ae2a0c5f58abd18ce2a146388cc10712047426d838d05aa18442b48a87196e2a044c180e70d860032073c105010e405c8ef836f042a0a840ee8da311ae0d6c355400d819200040bd810509760a54193846706960d7c8ab8a8317d62af46338a8519820e2408e8611150e32dc42790712a0e00340b38e8d00da0604098836f0692196432e80dd01ce40043bd8ccc8693288c036858b19d219a40e0950d10fe54e208ec349059a09ec9249435092204721a5c467064e000414a84bb020a05ec06480ab09b208b428d8a83157a0d261af8d95064b25bc4ba878329c21b842c593970b72171429c8324864f000425d810502f6032419384ed079e14441a4844b08d202d4a2d886309e60d321a4c0010976148c541896f00020a5425d8105069617042e1853919822af41c682dd059e1b841a487830eaa13ca276c4bb020a522a224c4bb099e13541764395820a28f40c28a01026a4eea176c29518ce0e5417683de864f032400084bb02f6041496c86c3064d0f7e14a8cc1072a0e342b486110f4e378a1ccc637126e18e21cac29519822af42b4838905ca0fbc06383bb0bb90c9e2338001052a12ec08285231cca2a0c5438caf00da01f40388cc1157a32dc2e085c3071a0e248f281870ada14e416a832717ee18341728425093e0eec3158c01158e2ba2152c9750b82162ca704283878e53843c181f510c63aa40df828308f610dc737417b8192000400186490ab5045631d80df88c60eec92040c98002037c064800b022a1ba482d8e51010e11ac14a84c5059a040c09b8563138627145f58cc118ce31c413d93c70bce48a473394ac822b037c064800b00020b3408181a70b8e2c1c5f58abd18ce131414a91f50c4a179c9da827b24ba193c2a784950dba034454840c981be040c00084bd0192258c0bd8115109a012454191570cf1012614a82cd17d633046338e5915ee12c41c485e7009228aa08ac295097a0b340818eff07662a0c5438beb1982319c65b827f1cb20e241c685e7245204545158fcb1d9105ee00082950192258c06f82cd020605ec426850d0d0e372454188d118ce179a0bdc0c912c6037c000822d217a040c5bf8295097a3c8c09d89c300260bbc5f58abd09a205ea116c295097a0b34081915715062a1c5f58cc118ce195c65b827b0c22179c80b92b50dba27d4a5841fb8206061c17789c3196e2fac543827b0cda148c246845111bd037e00081fb00162594116957d0a9604e42408e510ace021c4e18cc1020a0a547fd856901be205c89b40df88d627147d5900d18e23edc22380de845b002c1cb8481020a53e20fdc0010192258c2a581eb08d212ec2918a83150e32dc08a884d0cf2041482281ea822b041414a8cc1071a0e246338137278e3fec1aa8181202e1f34037807b1712285c94a82e107d2221408a89150d9e28aa0f5c6c321325042064c001165e21340648a25020a000c0c38467045a0a942f240c9820a000414a8003030e04a4597884d072e143405b87630cb6171432740b7820a12ec14a8003030e04a41cb883b079e0f141a8838914862b0c63e826f0c521dd2001ccb7000502be25b955a80832cec64b40039616171a000c003016e25740648001015e041402084d703d63c8c2ae8cb7094e2a1c9a881fb29861c4ca0841eb800602dca6e4041820a02dc0648001000602bc02094dd1e4632dc5438b0b26a21b9c0b2d0e1252502de0578003000202ac02080c903d605941ef80b710f907ae08284d902763c8c4a382ef196e11448708b0b0dcd05960648001015e000c055804102ca114422e81eb070e126c19e8cb90da90e1e398872b020a13644a58ad921c2296c7a1817505de0d4c54192b51982005c1c141eb819211442348105015e000c00080ab008213643bb8b11160a386c6578983030e1b547a18133083a126c87089df153e2b6c0f588a114d62504419858482cb000c05780010156010406484d9020a14846fb8a8315022a145438a891982260c65b8c7d030e0cf4096813302ca26ac00b8ce112960e541c6838306ce0e641c343959dbe4244870438789b21cac4a58b89070e12cc87088a30e623b7caf788c6870f0e341c1834306a62b1c41f433d89361de20b2c07b17a61ddc4c6841d09364b3a020c71312d242d2000c0410002000c06480af020a059419e850d0da214846fb8a87196e061c0948bad010e11243938ce0867b000c0b2895d020a010400080c9221608b67418a87151232dc63e817d067905960208001019208b439a94c9000208b439a8165020a010400180c9015e3cd41e789851b4a06d20dcc6310ad506d66c181050a42530c083851f2b7a112c253834d14b60c2c37383f71622095470d85f7030e06e4094828d036a39f2116c165020a01040008003019202bc4278bb708ce0e1c6fb914700da13b43608719045a0e544d0823289db05bc96193910cb90e56360822d25010596082800100060324a5a92ff176d01060b28001000603240578105072a2a0c5428a871512330476f8cb718fa156c0c3812900821b44a6e86e7142e29f42e486df09d9172603681050992120c1f584a70916) (q (ReplayFast.packedGroup 6 0x8fc3f19524815f0414057806f023a021c006800101be22ec3ab80c9176a061c7e3812929fa13f461e865b078a1fb4074853e819300041da800c815f0414043800d00de000411f83b5210633242348523015e530a037c105010e032400082cd023a01f4006823f031206dc0ff8187031607ec094807b00de25d410c886f0c9a2d345a78beb157a319c76f826f0b8a033432d93971a6e46f43e6898d02ce163454b823510c217c43e8860311aa04c210cc975102e209c32e83cb09f6280c2c5858f1c5e0c2c10041ff847e270c65b8ea1157a2c2c5aa826f0b8e21bc2e2897503fd06de000800d010e03240c482cd023a08fc3b181b703f622ec69941fb830e0bfc32780cd237906de27f82cd047e270c65b8ea1157a2c2c5aa826f0b8e21bc2e288bb0826447a0c4c2cd047e11a425e85231cca2a0c543807b00de2fac55e8c67196e324c13d826f276a061c4378b2501a20862064c00101920e5c08e89750dc25572064c11d0002003411f8873169a2d5c5aa8abd1c3631f413781870b8e171409480c882d31d1c44f857b036e24e2098c98d19b22a5c0c083e70a76062456c411d823a021c03e8001001a08fc098813902d218fc412874700f601bc8e38b5716962d3c70d8d4b13063b7c0c391dd2ab211e407983bb131a2a848239593113e15ec0dbc8d71d3e139c4a04169820a08fc354854308f904c608e800102d2127c212800d026220948e38b4f1dbe2d5c70d808700fa08fc082885f0d52061c8b184fb025e01ec86e898d0896161a0c4d51f08ae449a0c0cc010a9e227ca544169820a00340008131104a471c08e8b4d157a05a45a78edf00fa08fc354826f09f6118c86e844b248105a611f83bb020a09ba098c11d00fa0004006823f10e62d5463e823f0b8e22ec08286a90ec904760438469001a05a40004087801a0004005811d0dc20e5c16686c3010e0c9486440878002047403e849f084a021c006800b047e04e41da81810312061c07980ff09f226ac02386370e8619944398c7900b10476043800d001601f4000823f023a0c9cacf8103097a06dc26d8e6b05de2a0c098812b04c906de0438001001a002c03e811d064e567c3728103047e1d5c42e85a70b26171432d411d810e0034005807d000208fc09c83b50302061c0c480f301fe26ac023804325060adc4398b4d16ae2d3c55e8c671b1232bc76f805917162a5c17e811d1102220c2a7866502f7118c18f411d919e24544868517095623a439e82ae810f0034005807d016a00040bd86e1072e0b34361843d03f6471c5a68cc1010e04720bdc00d001601f405a800102f60c9c36183b1087a25cc0db821b8b861a0c29541b792ea1bcc37a94e082f7003403e8001047e21cc5a68abd02f6040c2fc916305ba04bc09a8a74823b02d436181b904aa002c11f875b0a0a0474545917b059233a408284bb0b220f941c6828b059e086c1a7417b80fa02d419381b702f507ee4148825023905ee006800b000205ec8e38b57195e12ec291417b864e0034005807d000208fc4148825023a040c25e852303f62a0c097817a823b143436180b50372440c08e4327801a000411f8ca8864b1e0c4b9875685fb2e2c15b9283047e198c3a1863d055e2084266879111d244a215bc81b077618e20c0c23f1a962d2c439417d872e51820bdc13504c9047667480b503722ec43ad89a11209021e4b983c70f0101f6000800d047e01f4043810522c503264ba939729e101f608e800d000208fc4398b4f1dbe002c233807d01da03fc081817b119a227406486c312ea0cfc34594e082f708fc4398b57195e386c4c48e33096e556c8ef85b680fb002c233811d001a000411f8873169e3b7c5ab8a31169a319c55e80df02fa10f41d886e112e60b74137807d0b8a447c88b8c1f119a220c2a78a8f152e2a4c0c0817b15b1060636c83c112262a64453889282fb08fc4398b57195e386c0be8989015e38ca0bdc691056e33a208ec105023904ce2ff82fd0a29047608e8001001a037c11f887316ae386c00580871a2211ac5a78edf146201c40c2812f02661b84212849f02f6449c3ad88bb22dd05ee005846b0cca47544c64133823a002c043800d000208fc4398b571c3606140978071146211ac1998b4f1dbe2d3455e82dd04de01f480f83bb131a562c3c8411d8002003411f811581f621ca078c9730a9501c6038857680fb01f4012833481bf08fc064c39719510036064800d0302037c0bd800d01be03c41ec8f5b01be0324006818106be3654082800b00020e5c14a864f0b8a4e5c2e38b07157a189429c8b111c3613c40c38c53025a04cc2e1898d0d8e2a5c55c866b0c06234c46a85de81bf003407883d9249a03240068181022a13ec07883d9268a032400081050b462c2476f8295072e037c3274115800203242d18b091dbe2c2c5668735001a191441b813b022903c6064800d0302000408e80f0830302ac72840f181e205ee4ba84c682cf196c1628d3721a20daa08ec00d0016032400080f112ce323400080ab0a960b3436b40f1820a002c1cb94f8809b118c920400d864e00345db8327001a0d7c0bd80c901563654026844b08d21b0c05a843d0b86218c2cd404d89b202ac00082950976041428d8a8317d6330455e8c67071a03c4166865723ea09fc13d9249276a0132078c0ab0649039e361959c801b) (ReplayFast.packedGroup 6 0x119c4e28fab066a100c7db84a70272001c4ae8001031632dc54389c51dbe002c6fb93371aa62d845de87810e4e425c335888f0a1637cc46387b522bd04ae065800b00260004045818b196e2a1c8ab4013800e004c5d6812b01960594005412b8196002c000812b1db6123c588412b8026001c0a940138026171c5888e1b195e032c0058187031604ac000807f03f5004e065800b000e02f40c0818912c641c409c82ef0002032c00380bd0312258c83881390026060c65b8a871382352c4e18abd198221340c0800b079e132426684d3052a10d41c48107146a0d4452d93fd078a05cc05f83630f1e1e342fd87dd093e17f2009c0cb000e02f40c4896320e204e40c0800b000201fc14a801323da061c5cc89c3196e3304543838903f60d740d6848b05dd06b602c8b8b020e0a5421a8a1506250626065800b0302059628881648303032c25d800a817b000405e80cb00160da43bc8b1123da032c25c800a819b215488540bd8196002c0038001017a022c233818b1386271465b8beb19822af47d58d5d150e0cd471a8f1b019a12e494382d30a32133426994bf001612e43448e7509de4f1413a416ba69a16b2066d1ff0016213c3ab84b90a3213244ab8d93177a0a5c3c086af187d02f60038153000e083c06581650016136c00082cd097a151409c874713f608e405e8a6d08a205ac0c189c313822af44c19243019902f625e8001017a38820b5c00b08a2136c16684bd000201cc03f932b2849032e08280cb08d60004044816b0316339c4e28c711f56357441c8217042a0cd43918dd703b610241848fff139e28720b5c0cb08d60004044816b0316339c4e28cb718e2357454392251bda12e4619416b819611ac0008089000e0f4c8d0887b0272060c4e089c51c3634346a58c7119a200049188089244a04e43a3818109c2387a065c007079e05ac065910f02d6001c0d384692681032e0c48007034e11a42e38b11161232bc0bf80ca8313001c12781a682d7001c0b5896904e635a400084db050d0606000813901121d1c67a922514b6294c9188e67212a2b6c70f823707ea115423c892d14e505fe26684ab0a3905ae003820f00020224003813108d200bc26d816502721d1c0c189c31382271465b8abd1a1a260c6388a87055a490c7338cf50a3a121c44984b70f220334415801c82cb001c5db40cb800202246388edf042a233c0ee888519ba27340654131a342442a066cda31aa6261c2d580a9877609ba003c105000d025623380952776133c28d400d801a0b5c2058bf7144654e2006cda31aa6288466c8b612a720b644474007801a001c2338001011626648b1818b1bee0d9419b89c51d4212147d58b550fae0ccc19a87910852100c6a94065803e02a2003c671001a001c000817f150e4d4430f8164800f06b409880cd000e0984000808900da01145ab8b551c3631f40c3812900ca1ddc3bc87270dc256fc0df84771df63cbc0f881f5001e19a401981ce80cb01940b595be82c71d6c4af93e71b92364c1cf86b30cd103fe4af875b0596088c0fa8c3b0c1d033607f832b19522fb4439849b083a1ccc5ab8ad91c36033207fc1ad01fe19c40c340ff800e04c438980ff0272555c000807f06de00341ce8b57091e47b2098c0010362003207fc00d080e0002079c369210901ee4b68dc4801b04c40004007820a000411f80f310e62d5c6578e1b000e089c30f8b1f26a24672003c0f3000208fc4398b571c36061c09491630116060403d8007001a037c3ad95bf08ee058a079c1050002116c005407b847e0624005887316ae32bc99b807b01e603fc0fd952f06de477c0db41fba66e0004039854119b206de420933280f706240058001047e21cc5ab8caf266e386c20d80cd00f50626082818188b600020b3c8851b450036000800d12e604c600580890359047621285df05c9032e000808918e2357476f82170bae271c0dd400d8196002c06f811d001a3a4208ec001047e21cc5ab8caf1c36136c08e93370a3e29b42558da314b6033407980ff0a82477ca9740cd8002061c0959472819708fc00080cb02620332065c46b019504c6000829f041a1d92066c04501da5682065c001011200bc11f8873169a2d5c5a58b4f157a386c5188d5d1dbe0ccc8d685d70b5a449c4e392f11a4a014c6eb8105275e06140658c1110322bc2065c001011216b42eb823f0666014c08281850b02561c6d480cb019a2baa006c103047e0034439411d89b63732064cabd0c860fd418240b584fe4a4416e40af856a2022043c5c504dd01f625d838c80f712ac25b8da280df02d4acf82a4800f12f411f82cd169a2d5c5f58abd18ce32bc325827b04de244c6238523190e034424a86dd000d003625e823f059a2d345ab8beb157a319c657864b04f609bc92489131bb6311c64380d1092a001e2108c9880030414057806f023a021c000800d047e03248c59083030e062c095807b0f9a001c58e8e2d073a2a6c5598a8f169a2d5455e807d0f161e342c281310bbe09bc24f8ad91ce622843a2869e8263198421288d50c0501f600680af00de03240c58087030e04ac3e6839d169a2af4660918b00f638b45478a1700fa000411f85eb026201bc00680870192462c0c5807b030e04ac7168a8f015e1f341ce8b4d157a000411f85eb169e3b7c6008ff30302109440f864c8263)))) (q (q (ReplayFast.packedGroup 6 0x178c6738c71042a076434d8dff09064cfa055c01b08d60004013800d020a022c0098007052a02ac0d6813b030a270c4e28cc11f56357476f8ffb036102ae0098001004e006c082808b0ab6131416689c32912339c17987e8804f001c006896300261d6c00d81050002022c426850d1b26009c23380f501561c4c65d8bbd0d4a02b409b86c90bc6339c4e2866b0f7e014c6388fab1aba0c2410b845f0bae28744e781ba815703d400d8007002600340138467020a000404580ab0ab612e409b89c3138a522415485e319ce237c5f58c71091a014c529821504f61a6c22a8e0681eb006c0038013001a009c2338963020a000404580eb09764ddc07a81810d7e1c347cb40f58036001c009800d004e119c42689630a1a1d6c6c9889d1e29009e4b18b44801b006c08280010116001c006802708ce13649bb828700e225a4838813b106e10ec72689c1138a32747d58fb717e501c614a84bb147a403c28d82d115062a146608fab278e3fec7d240278026001c005896700e203d4013801b001611ac00681050002022c14a8b9b025604ec41b81850702270c4e2821f1f561752095c013052a002c038800712ce0034082897502561e1437082ea804f002c0388013000e259c01380f5a6ce0a4a013c00b00e20004006801b020a022c14a84af025604ec41b81850702009c4e089c5193a357476f8dd301e904ae00d800b08d6004c0038967020a000404589751ca638543708ce90d461a9c7a88525025206144e189c5157a3eac137809584d629441de84a480e3006c2358001001a041404580130ab6271465b94890bc6339c638805305e6294c918821524ca1a6c7038dff11c2137c256824114c1003600d81050002022c0b2846702de04ac0068a3f150a271428d807114021354267839527760d0c1b3833507060d8c20b8a2f146615c45558b1d077216a2006c12b0272006c0b284670002022c9bb8713002605bc0038969020a3eac6ae83351f6e4a1c199818905a605cc0bb87810e4e40143358133041a04d40978095001a2fdc54084cf1446260c921830882ef0004a27808b03f606dc1fa934c82e7006c000808b02ca119c7d583331dbe3492095c13900360594233800101164ddc3898013000e25a408284b302562ef40ff878082df0594003813912d2006c082801312ea2d4c14992d9096a04aa0b2c007027225a400985488273006c082800101160a540bb816f02e6119c25d8a3d02722a144e2851b00e2280426a84cf277504e600d8001011605cc2338105052a12ec51e82d105a6403c0bb816f1f56357476f8139066606244e38133040e06140b2820d138215cc027873b1a9616a41988638840f006c0bb816f1aba06240b984bb020a04e47d580010116119c14a8a3d026a04bc08c820701290836000818502ca27042b9862683ff40140e083c718ba3cbc01441b78002022c0fd94bf269a04bc0b241738026001c4b3854882df004c14a801b020a00040458007109e05bc4ba865d0cb615b42e281b708ce03ac25d81fb0eb22d04370817304de132416d8ac483f7000435f85ad1aba06020dbc84f12ea05bc32d83d309f642ac8f987f11a9905de14a801b020a000404584c5059a15142ad89c3138a386c6608abd18ce3574308838904de48a492485e7286a034c46b8417237605dc0c4813283630cd42b28332835b258c3ad8be5200e1e1467486a50d46335c7ef41898002022c71841838e2619d20c0ca85138a146c0c284c9025205ce802890a82cb00040c289c1196e352c543851b099e0e646d185710a0d04e600084671dbe271c893808b1f560ccc45184d505f6231c28d888115022a1c72a8983196e24f449d8633030904de00084670116339c0c5842f21f904ae00084670116339c0c58287138a133c6388d5d1bd9032e38a88a31e2a2a12055c84d0a1a058a00dc013000e000400d8013000e0c82009c0070002004c065808b27b232dc54395eb0002032c045801327b227147d589c1193a04dc0558007020a4a1c09c800b0256135c23380bd1a0639341998fb7094e2fcc417905482730004065808b00264f644e28fab250e04141358d5d18e2270c6608beb138204dc23585d70baa178c73382170b5e4034932849d02ca39d409c827b0a023a220b2c1bb0caa27345468e2d0b120fd44d24139820a12b401c8eb9212904ae06580130002022c9ec89c51f56119c19982f5066a04dc26b8d03080609ac6ae89c11a1a54744ef812b04b639d2095c4d7026e37d46a182a68197032c00981051f8e32dc5438eff002602ac0038480819704140098137000e032c0d38187196e2a1c58593510df64382065c013026e02ac00389630256002c0c389c11a1a032c25d87131e52002c05587270ea6425c6fa81c1046a573a095c013026e02ac00380010112060c4e28c711aba120423484d7042a07740ed85d705cd032e25c84c5210102f64b1907080270414065800b0002004c04584670316271465b8fab1aba3b7c5438b0b06663c6c05e86fb26ba23346eb93372a7902f6065800b00260004045818b196e2a1c78d80070256257423389c51f560ccc6ae89c11a9602f438990710272059468184cd09a62ef43c08727212e19ac7db92870a16556c6a987b91442185c18483bb189d0596065800b00260004045818b196e2a1c78d80070256257405e90710e26) (ReplayFast.packedGroup 6 0x68c9c44137851a0024005830502620794036857d0132029406e80db026e132418782cd021a0a542a28547093a21a41848b4d169e1d145f58edf01124cf2187c15d036a002440b85990cb2196c187904286130a54434956f1bf504de14681e50afa036c036815d059a04340da8009060a0a5409b83bf078a0ce4310854710d214e45a68e3b0f610c1625d84c5060306d41468111036606240ad81348193319c5f5839724ba09fc0d081a31aa6296c54b8d13019214ec2a7408f816604b2000c001011d0bfe0008d3085fb00041c942ef800214c2173c00129a90b66000831085af00042ac410f8002043a004c00100110a6e000829a859f000457342b7800224aa01ec00100790aa6000861283cb00040f24277800209da153c0011dc1074e00081d2854b0004974429f8002580a14bc00122b10a360008a68850f00046d642758002543a134c0012919096e0009486849f0004867424b80025312124c001298d09060009510845b0004194422780022e92111c0012705087e00093c2843300049bc420f800245da106c00120d1082e0009200840f000492241ff8002422a0fdc0011551026e000809a82b700040ad4159800205620e7c0011a41057e000815e82af00040ab41c7800233f204bc001012d045e0008116836f000462b41b580020f5a04cc001013102c600080b0816700040594191800206420d9c0011e0106c60008c88833b0004621419b80022fa20ccc0011ae1065e0008d22832b000478641938002302a0c5c001184506260008c9a830f00041e6418580020f6a0c0c001032905de000819882eb00046144155800205520b9c00107a905be00083dc82cb000460b416180020f420aec00102c10546000815c829f00040c9414d800231420a5c001029904ee00081508223000408841398002052a09bc0011859028e00080a2814b000405241358002066a097c001032d04b6000819c825712742d74123810601dc5fb4121800202c46904105847e13644139562820711a464140f58a3a356c5428edf138d03ce26d84690a3a2a0c5428edf18ce2fac16691270112233c4668e9d110a227c1a385ab1aa6490425881cd1bf903ae25e82cd09b611a428e8a8318ce4ed45428edf1502260c3a39243224e39c41a39241018f118c6fe40b994da40ca05bd1cf1c62082c89340ad9ce216cc0f191ce81572c2446988d508d62dc2045c23f059a20944348b4d16962d3c6338d5d1dbe4ed448a89132852492491488d724823b0476c84571d3e16b410591ce8113115c848407f8002494a03ec001243100e65a68b5717d62af473b826f107200e2039d1a11c45017e633903e809f1ac4aea4045852a01f2016c4bb170100a624f84250cc9009e1c4826f0bf602e2009c5fb11d1003616684b10169001e1ab95248007111c3c84001800e013c2338013000e00b40278469089600340008105004e000c842841d0dc2062c65b8b0b067a1ddc543810726a2171c022838700be05d487086e715b61bcc3488f2f051a49c4014812104aa1b1461b8033039e158202fc04f000e00b4001800d0026000428b81c6809f00340008105004e000c0039085083a062c65b8b0b067a1ddc5439351138a357473281b321c1001e0068001004e000c082818b196e2c2c2e389c51dbe35747d589c3157a004c005800708d640343048723205a1c842f185d5093a1a6c70381ef020210744ee85fb0a99001e0068027020a062c65b8b0b0b8e004c00394fa805b0034013810301e5009e001800d00260004044808b001601140918027196e2a1c01681c70a3d00b60008089001600b4228807f00e6022c001851705cd009e00180010112002c016845100fe01cc22e9265004e004c0458045024603b400680070daa187c0c3857f093610745c48a5b025a4ad40e38227252627d456c8b111506092c3bb8cc1092e1cc44718388805b000c00080890016003401689c5196e3b7c5438b0b26a2148c3bc8777067a438420e8300805b004c00080890116011409180ed0006002c006807f030e4ad402781c7044e0c6c6708b7b093600b2027c00100fe000c009808b008a03b400680890016061c95a857f26a213445428a8919c23b7c63e8779067a00b620e864715b1009e00680010112002c001839709760c6a00cc1f1154e30dc14086811f19000e000800d0026009c0828003011626640c584671f92129c25989c51bee3b7c65188cd126a237a001c003004e041400680010026001c02283cf024626140278019031632dc5438b0b015e00b43bb4019809e001c01383cf000626140098001008a048c006806d011200b43bb8b11195e017c42780190369017e0038a24809f001c1e78003221d00b639387350d09000e0138105001a00040098007072e171c14a84bb210a2c1c588800300be193c039807f1982061c426850d018e02dc6d040278002004c003800b011204140169045138a178c8168ce71aba1a6c0278dd7085e498a00dc72b049100360568013003600340038963029d006e00d80ab08ce009c08280010116156c25c89c3138a32dc6608fab150e3edc135900d250e0ccc28c8e8909960d0c82a40ad803602ac2338027001a0414000808b0026001c075822d00e209a405e40ab800e00344b180130eb6002c05582930016006c2358001001a004c27f875b020a022c2ad89c52912)) (q (ReplayFast.packedGroup 6 0x2a3c54a8ca722f228320e6c00315924144941414b836a002c0018295098a12bc260803d0262209404a8869169a2d2c5a78abd1aba3b7c0e180b7011204762c18d53094200a42ab409580fa09a408b817480e72c744df814a80ab119c28d404f82de4932001c095009e01541cb84bb000601cc9e880f1023a04120c8c4bb052a146c5418cc10c222a147d5807101f24f3a09bc06d00f216f41c482dd06aa098a08ec4d909760e5c14a84670a3630545418a851102319c09b410582e607fc1168111036d03c639c84db196102560398055072e000c02782950016069c14d816f02be02340bb815b04ea03b408b805b00ba151c877849d05d602541378ac5157a29142b480f0812b11ac2e287eb0ede2c44518809481e328a4583826b256e1dba039c04f00aa01cc14a8873169e3b7c25d8b4d18ce3e041cb942908ce4902055c15f04b60f848a380b10496163c0f88ea900d61b041d795b680ab000c02780550156043c07884bb09b2119c28d8a8315022a1463389831dbe04144e3912704be04dc2128a6515b62bec3a5852e820b25d40af854b04b621d41af865d023e162c2da94e081e325d40af800b053605bc0ad82750646017429240ab80aa000c03980ab12e63a42055c04f00e6119425d805512ea057c001829501e221cc0468b57169e32bc6ae851b09923bbc766852480e7013c001829500160a6c0558873011a209c5a68b57169e28c46ae8edf08be1c842358b8f04be449c8ea85d52b0e16bc932925b0ca20ef413140558006013c03984bb09b60414087805508ce146c5418a851982319c76f811d04be449c09b8425119a490445193c7039a496a09bcedf138e0a5448988d311aa283a08ec0b11d610156001810500e6136c25d804f052a11945c08a8315022a145448cc1193a31c47d58d5d1dbe184408e842500aa02340ef85330b5d015608790c904b621d41af811f00da093c8068e671f6e02fc0148055131a0d5c0a18d06823f083c0c081b30b1e17843ca85ec823b01cc25d804f17022a0c6338312821f05cc0ae884f02b601fc08881b300b601741e184990fe21962082c07309b6013c14a898881a70e2413780d3082d01ce027810502de259c43d896702de002c03990390a6d0416005804f021e023414a8873169a2d5c5a58cc1157a319c518899f1306117c05584e9104e1c84aff81050c2249942ca8389074a0b5407c8eb724b613e4a144105904e13a414a84af0b06354c06e890300521d1449f40dd894209bc326871f07722fda055c04f052a21cc5a78edf1aba2d5c5188b4d00160234001816100fe056c08881b308d6475412f9127044e00fc19995871b520d741de811e8007131416680030156047400182cd032223d2055c003059a1314027829500161de4055846e80070b34262810d009e0a54001810502be25d409b80dd09b20bac233851b15062a045428cc1157a319c4c18569245e4f1c1379249245217142ef8fcd0cb62acc40b824707dd03760b9884f00fe04d432d80dd0af904de4ba815f001605bc70a8177026a15f406e83230b6a34da082c003059a13140868295020a39ac26d8a831502019c5f58cc1157a319c0c8898315ee09fc9e382dd04de245429d86770bbe3f3455b87450a5d041616684c5021a013c14a800b021e05bc4b3808d10f611ac0338c151956046c1d98e988007000c08281370005064616684c5021a0a546608abd18ce0e2413792490bce235c8dd40038006013c16684c5021a0a54005819105d6209c4378b4d169e330455e8c670c2215a491793c704de49242ef8ab315720fbc0f08b5a8323057c27d816123e605dc09a80d90af9000e14a800316ce209c09b4003809e0b34262810d052a002c087808d10e6019ca828b4d16ae2d545f58cc1157a319c73b827f15ee51042b4902b04de2454a1486771ce63f340018745115615d434f41558cf614aa068c35f030a083c09a404f81a2055402780d7830a0c42027c0df009d006600c81b281a3013c1cb80d1060a035c08ecce31e85035e1468bb6809f0344182829502aa25d4027830f09b20c4405281851a3e209c5a68b5719822af44cf8caf023a146a052c191031602640c480a504a63bbc7a884410a1e08041f9866701ad0476536844b02be0a540c082fd01da06cc02293c7071200fc00c8355089e24249328ab9004a0474326431182be056c04c8274809f05540af8975062206140cd81350afa026405980d901ba3efc162804f1a6d0c46166810d01a20c1414a828d09b2347c4138b4d16ae19346608abd18ce32bc29d922f008a4f1c13792490a360ff49c6428d826e03420aac28d062206140ad8099031206cc0aa817682b704b409a815b03650c4e23484db052a244c46988d503ad0c46068828d061e136c4138850861f061c03f81e5061302640d9428d81a20c1414a810d059a019c1468f4315062fac6608abd18ce09fc57b8045278e09bc48a8c870f4a00849c4428d81a20c14079818b03c904de166810d0b410346180800b060a0a5408682cd026e11bc3bc864f11a6235446b8b0716122fac76f827b04fe03440d185df156602241f74137836a002c146813712ea057c09a857d0132036406e91f3058a34dc27b8bd6826f06d409b924d00160434182829500ce0b34004882710de19345a683b907922fac6608abd04fe2bdc9e3838d04de) (q (ReplayFast.packedGroup 6 0x5cc01681ff005e06cc1668010805f05641034011806a00440068467006205cc01681ff01da000c25d8295009e00bc0a88207026a06cc03681b7147a036406d82d30066132428d8a83150a2af46338fab1dbe09bc9148333224e04ca019c151078a0efc73e84431ed100be001800d09760a5426d87470a362a0c5408a85157a260c76f826f2486271c8938514805b00440168035011a0034232803102e6000c25d8295005e05440bb827501da00fc51e8b9b05a200cc08c8425005203f44c680990a36075c540835d0075026626a8906806738c46f89126805f0234001800d08ca00bc25d829509b61d1c61280f501962a0c415883118ce075c21285b28063004414a811500190046001800d09760a540c38063021a0b3404c818b03fe04d40948151043e05d40ac8747002200c401989fb263a08e411b844b0a3a2a0c5408beb18ce0994686827f2452335464393c48133003403182cd021a061c001803509760a5423480f30a8a05440cd813500da02640c480d901b602dc264851d15062a045428c671aba392c05640b782a2061c102830b077d024e0c58199036607c477d8d830125018e0c3820d022206cc0c48159026900d600684bb006a0e5c05b93d101e202c40a8806302e604d205bc00d006a0334031c003017200d2026cc63238d00d6026806302e6025401680b10d8607fc09a815102ea0564018803504063aa435885be805b0b34086800d0976000c14a802d2a0a11645418caf17d63304633827b04fe01141c49249122a1244067867705aa50d41b18a33236e0fbc53396170e82078c537409ba36604e2031c003104a003402691c716ae32bc5a684bb08ce25cc28d879d089204342a5404d801a000c0c3801d012a03ac05981870d8607fc04585c3006a05d200ec18702a2022a006c09b00c6000c0268735072e002c3b78b05130620dc916800d003a05bc0d38b0717d62c2414a80c7021a131492e80c90c82114c17984e503c622bc4db4063803a018c04dc003009a1cd41cb800b0ede2c2476f8b0b1afa2c1c6338abd160a003414a80b701124bc40e1811d1d39018e0b08003009a1cd41cb800b0ede2c1c6338abd17d60a540d3815109f6031c26292490bce245446b81e0809f0f2416a85e8809b013c00ec295001a000c41291c7169a330404d801d014e18445a78edf16ae28c4005804d093e10942358062809b007402640a781f20d541c4404d8006209400691c7169e3b7c005846b169a319c14a80a712250076001809b098212bc412800d238e2d3c76f8b4b13062d5c5188b4d18ce2af4660800b08d6449c026801d005213946a9404d8016003423585d50982000c026837b02160cbc179859e809b002c006846b00060a5413785fb0099031e134813b038e093c08b812c813704c404d800b001a02340018825238e2d3c6ae8e311dbe0a5404489931c962e3c0e193210051026e06384fb02a204c40b08003104a00348e38b4d18ce2af4005829500fa025409a80ed059a179c127809b05ba245446b80d90ce6081420f83de818f00340018825238e2d346608295026218445a58d4b0e8e0f8c063800b001a02340018825238e2d3c76f8d5d052a02240b58b8e818f04c40b08003104a00348e38b4f1dbe2d2c4c18b4d18ce2af46608beb052a01f404a80ed059a031c25892290bf640ac06982ed158e05a417d8ae4826305840018825238e2d3c76f8d5d169a2af45a5800b098a130404a81c3016e022408e400d800606d400683970e6a1dbc5838b0b160a2af46338acd130604c40d381cd03be08b414a83971226234c48a8f81000620dc39a93b5110a089c441810b1db237ec100863c845b077c00181b5001a1cd41cb876f16162b3409881a7039a2c144c18b07157a0a54260822706f608b4440861a845b000c41b82950e6a0e5c3b78b05160e2af45858acd130613041138375007648b45848edf013e24e447f88c4844f000c41b8735072e0a5431285bb077212746fd8553040313940a385b083bf000c0da800d0e6a0e5c005876f16162b3409881a7039a35f45838c67157a2fac5848b05052a054427d81df1f02244c48a88d703c2080407682ee84033b7c0018295038602dc2ab41e1821a47d413f827b04de103411a83f51932094420f89f319f208120efc151036a13141778111031204d20e6c0b3033604d40948151038e20dc01a90510c7904c6001800d01731cd41cb876f1616324c303400d801a0c840018131106e003400591c7169a330463380b9036a0a54047808b01da071c0088117098a0b341c693b50c9a2454914840b02970b849a3854e826300340da800b02a213ec04580b912ce090c09a853517e202640c48259040902e60018295104a21a45a68b4b169e330455e8c671aba3b7c0e180b70bae022405c811d1d3a127c01493af143226346a98b4701f20d64170838a823b0a54257811c811702cc09a400d836a002c00182950e8e052c006803d026202544128869169a2d2c5a78c671a96357476f81c3016e175c0448e9d093e00a42ff898d00cf04fc31d400d8296019c82d8003029213a441b810d0e8e0a548e38d270abe2d342188beb19822af4006838c80cf04c40a5800b0006022c0018825021a052c14a800b00ce0b340da80b300fa04d40948175002200d40e68beb157a319c13f82dd245224549da840d0a9e) (ReplayFast.packedGroup 6 0x2c1c5888b0517d6330455e8caf1306510457b851d0972043413f83ff0bf6490c2288d531b461e4451a836706c602d41c540d3834e4b4a067cbb7017302e403140cd84c202be5ab8b55195e31f405740c983b60842061cd530b0d02e600680b9104a1cd430c40b9801a0da40868003017216840e540b9801a0da4086832b075a45ac0058009160e2c2c5848beb157a324c76f94410b3a02dc4348089018502de086823c8137118c2ec400d800600340a9408b821a4cf422a84ef215a297203fc003128224fc249808a801b000c139807f1a722d5c657800d0136147a045cda3011628543c687e1071202b61c2810b05c1026e001827300fe34e45a78edf1aba2d2c4c18d4b169a2af4412832b001a061c25c80950356023c3a3873b012611a44678089119a070c870889f094215443378ada811f129c2598003128224fc45190e101160eec46e863515b615cc24e84a105c9022e4518d531716027c47383c90d9e05ea033c3f500cd01fe0018273061e12e400682ab0a3d015652d83ef15b62e1424e84ef0bb20c7a027c89f14b6027c54f83c9178900ee1fa9259027e039201ac123212a27a46be81c30bae2fda018cb73119900ae1e48bde803b357476f85a5093a161a006c00302a6000c0c384c91f6a136c0088d39169a2af46608beb0656003426784d5003a11742348da314b606640498a351b5e03b4013838d071211542778b3502250076001818709923ed426d801d002234e45a78edf1aba2d2c6a58b4d157a3304412832b001a133c10f9127006a0e341c4803106a21b841e283bf234e1f9c18687d10076024c0d98d35123e0bfc01589228077115427790ad0132199201ac18701da03e4085853d053e01b42d788cd0386142449a809b0c7500c601382dd04de28cc24e846314cd00460c3807f02f2079406c8188801b000c0c384c91f6a12e403140038062003400183971f3e0042019c1290a7900c60198031084a127c006801109b2000c41b84bb052a013c6608611014e00d45408c9d13064ea466c805515b100d605b80338062109424f800d00221364001883709760a54019803515062a045428a871982319c6a589831dbe324c68f81ab011600ec442890f11a642b402280ed09f22bd4143403b8052260c212849f001a004426c8003106e12ec14a93af1aa6243c49d835300763b02045c00d00221364001883708a2228c7bc893a806b032400684bb0022136428d844b006600c4166829508d2062c01a8d1f030a04b409a8b3d036500d6536800d00221364001883709760a545a68b4b18ce260c0d581d4806700c41668425093e003400884d9000620dc25d8295006a33040198a81150e352c4c18c931a3e061404780c701da06cc3a38af52a9e0e3401f922705be17fa019c033006a33040598031001a004426c8003106e12ec14a851b011629b44378b571696267c4c182fd1aa600a402ac741217100ce01882cd0006004441b829501922a0454389831926347c0c280c711461d1c9eb4031801a004426c8003106e12ec14a8031006602b46608c670c22029c489891511a6235c02a8a81150a32747d593a90b964eec536888d1d6e0cba02ac00d0976004401884d900a902b60278030806700c40018033001a004426c883709760a5422695dd15062a045428cc1157a319c64e8fab0c22029c48993a91ba6234c46a8bf70252140c0d581368063000c006801109b212ec14a803118ce033405c8a81130602b205cc0330062330455e8295001a12ec63389151226235405c810b019a235c00880a70006136428d8a6d1b4633640a38003001a004426c883709760a5490e8e9c8173003425d8295071a102c05c40cd852a003425d803118ce244c46a8915157a330400180330022136441b83e9017203b40648a81150e260c6498d1f050e4ed444187471bf5032600680110976087205cc295001a12ec00880a70006136441b838d0b760b741dc849d05c228446538e2d028e4872018c0030066003400884d909760a545418b4d173e00c428d8d1f14da0614056846917322e540c58a45158204b4076800d002212ec14a82eb19ba28442a2838d05ba0ee417040b7801a004426c84bb00a902b674e85b30e82490a045c011030a21f4059800d09b212ec28d844b1b6a022c09686c30fb500ce006801109b212ec14a8033009e319c489891511ae02b402a8295001a12ec008804f1982029c26c8003106e2a0464e93a9110a172a051c2950c2215a48e480a2815b0a5400684bb0066013c6338915002233040538611157a13640018837089a57741798a81150a32747d593a91ba60e947168129151e028c0768371030201b419640a385ba2fe4122404f801a004426c84bb15060152019c00d00221364001883709760a540598033006a330455e8c671226245446988d7004a03b40858181011e04a40c28d2710de2d5c5a5899f195e352c47e851b06e229b42ca8d530e060c0c3c8863d11161d049d7402584ba009201ac0b3001a004426c8003106e12ec14a8a4915062d3428d8d1f08960614045834d02523cf2019c0b3001a004426c8003106e12ec14a83e90062330455e8c67122a0094076808f03020614094886f1a4e2d5c21182da804b0e3416e87a50ce600940a54031801a004425d8a83043900be0db80a304a60a9c9b282c8805b04cc19940118062))))) (q (q (q (ReplayFast.packedGroup 6 0x2e445188a114b60374582898301b503762e7876e81b7000c0038009003a061496984b3094e02e404f88a1018e003c06b8735001a20dc26c8b0716162af4566808e813f0d0c1b3809e8173001c004818500064b4c007801d001a035c02582a5018e02bc39a883709b200c2057c18b0896053411881bd2596071c35082e70502086203fc185050e01ee09a81570365012e2348efc803b003c00680030012061400392d309b20da4695400f800603cc004c009001a209c195886f169a2d5c5a58b4f16aa330455e899f195e352c4c18d5d18fa007426c800f0e6a02bc4a68ed30c2a228c450807b011e1dbc053851b083a117416c8a6500fe374450e804a80f7253445088a30e6a185426c8ed30172146c22e876f083a29943328a9b1aa652f41a984f90711003e003800f00061c4c03d818b01b611c43188a7704aa082410c40db854a51ba03dc003001e1c4c006801d09b2209c004832b10de2d2c4c18d4b16ae32bc234851b00f602e4068c96f223102e625384b309b2000c7698e4f1282228c45080a5a1c2354c54f8b8b013652f203dc827065621bc5ab8caf09b211a428d84a709662d3c76f8d5d1696260c6a5899f169a2af40d588cf0112070c04790e11aa6037439d866f0b0d0076007800d104e0024195886f16aa31f45a5898316ae267c0038003036a01ec39a86150ede1b8420e801d09923ef411583f91146227c4508adb1446296c02bc3531ba2012e1d28147060d00760da800b0a5a2fc4239846d04aa3f643338cc50361003e0068827065621bc5ab8caf000e000c00784d929ad003e0da8dc504ce25b2004c00702be003441380030012002c0c584d9065600744378b57195e535c152801f009608c461b81c1037a4b2c961890b0d464abc7a8850f001e10fc0fb404b800e0024005800d09b2209c195886f16ae32bca6b8003054a007c5a78edf089618c428d9127119a120c259889f01b5007e0c5815f0482048400c81b30676163c035401d800e00240af800312ea007461f943a803b062c0fa801f10c50026006800909b20b04004804b08d2003426c832b000e057c4138975062202940c081b3022200fc02b82610a4a2d345ab8b4f0ada32bc6ae8edf0b5a146c2eb9127119a022425984a721c20a3c027801d024601ce1de8b1480af057c07581808097003426c832b104e5584a6b4009801a209c0048003000e06d46e2896d04ce0cac4378b4f1dbe02246ae85d716aa31f45ab899f1cee2d346609173056a0cf4398872b1446285c33289e113aa015c05c955106a637441d2804b00e60c1c07c878b2a4902e646786f72629015e26f8056800f001c00680b9030a13a400180f50316034407e88370e8e052490e82a902261ddc5838b1116162c1455e899f195e2b344c183a91e860ddc047411392d23c9a07ec0f5031602e40c28007001a000c43e89691db62c4465791db02b5034607a818b000e003405c81850006034415480f304d204b40d98b3d08963bf2068c0b90316034207ac00701ea003427487390eee56d458840f5800602e4079c1851db9013e28d88cd0966013a06dc8a3001a209c195886f169e35745a5898316ae267c52d804f13622a7c12b87d5178a000600085ac803b228c6a98d5d009e237400e40b9801a209c1958007017255cc079886f169e3b7c6ae8b57195e267c5a68abd01b6062c27486cd1e86112c253824901ea1d1c3a2873f041e4d4421a824b21c22a7401f8adb01ba12743378717178a1eec46240f5800e0034413832b2ae603cc4378b57195e3d0c25386cd07f62d3c6ae8b4b1306352c5a68abd09d2157c49f842721c22a7caa78ed3011e2f14027849d11ba2b6a079c32b01b602e4006882709d2000c38986c30f061c9cacf81491a72157c6938b4d16ae2d2c44f88a31142267c6a5825700ce4a0c23c87031baa380c94682df110e0e6c3d440eb8366045c2c7811f0bda1e54ae540db801a209c00380d386560afa02ac33711ba0152067c13d24ad02e60038469001a130c003c003036a001c645403b829233bc2b9803b0172282c5048acd1afa31c423c85d714a6390a05cc2ad2686149c84a85af1afa27a2003c00d000e00f41804007801a209c00387390c31022e0028600800f0034195800b104e13a400180070e8e0524437855f107a349c5ab8b4b113e228c6c4899f13060abcabc8257127e076c4738307143e2e12003c10d001a0cac005882709d221bc5a68b4b169e2fac66089831aba3b7c7fc954f0112001c1c6838906ae022a003c00b000625b400480890bae00340868ff9036a12fc29b8da308962854466804f0f1a001a006c003030e003405c80cf01a6261406d81511b0603ac0c5814f01e60a9473e8afd044103ce05c818701b60544075818b0006003406989850a7a360c067873506d212e43ba8b0717d609ec11a80f281d703ac03140f3859239f43568cc481e3360c0a8830b07ee095416140eb801a000c0c380b901a6033c1b484b917821cd43bb8b0717d60da405b809916c213542678a5b157a04342fd84b924ba2c2476f800308d2161c33185f30b9a0d9c04f88c881b7003405c80db01d6000c0c380d3268203be22581870492419c0d982ce81d7033c006909b162232bc00181870172034c26d94c281cb0854077821081b7000c0c3800d0172034c26d80cf0e6a0da408684b90eea) (ReplayFast.packedGroup 6 0x53a028c00700661b6c007401b800e01cc0198035001e119c046801b0196014439a92b90eee12cc8708b111616277c6d78e771afa0c52028c073003600d4019800f011205cc0a8800708ce213c09a827500b601740ca88bf19c1006e019800f000e0234233800306d21de47728b0716222c2c58488a3113e228473b8d7d1dbe48c410a8a53244a18242d688cf2bde014400d4089800e01cc019800f08ce0cac4398b57169e2d546578d5d1dbe31f446691271146227c044851b21c22a7c06e894b093a1cd45e24089806601cc003800f08ce0cac4398b4f1dbe2334451912716aa31f45ab8a31099e24d406e8a2314b60b44943832f00f2194a039c03502a201cc0b98089016204d2048c2d52bdd0226019803500e605cc0638369001e001c25c93d080e700d4007800701120244195887316ae2d2c5a78b55195e352c76f8c7d015600cc39a8615104a001c0078467222e23343b788a3113e228420e8a6500a62a6c28d94bd00e6222428a40918066033400740898066003c01a83690576036c09080ed0b41014e003800f08ce12cc25380c2806b00cc00784db263e001a019c003006a1c4c019805312d20a4c80389bb2009014e003800f08ce130c0298033000600d43898151012202241528bbd013207040df8c5881333aa479681b68113001c044800e812300cc0a88053000e003c00180350e26119c4ba82610f062d5c5a78a311aba3b7c8938bbd011a175c2d683330ada36a405f852480a700cc01a800f000e031c1f08033006a003c00380530d8602c41414053800e003c01a80030e2600cc0488d39169e3b7c5a589831a962d5c657882508ce449c04c851b01a2003c25384b30006014a04cc007001e00d400187130066024469c8b4f1dbe119c8938b4b1a962d5c5188b4d198220941958151017625bc57091190cd601cc168845f071a01b42de4073801e026455080728177003c26a800708ce449c0198003006a1c4c25990e101322a7ca23866b0d7a4464039c66508c601cc3c594bc80e72d84003800f08ce000c332888f08c6231c44f94bc8067000c01a8713006625a43c487850d421dac00180350e2600cc4b487890f0a1a8480086810cfe02ea019c073104e00ca052c003158e2b6ca3d893a80e7000c01a871300e625a458c810e80ab127488b866f05b9014e9218941127e228c0524035800e003c233800300a600d40758b53011a015426c8e831c1a032c54281a5034631c47d58edf042a17540d49127119e07bc3d289d680ab2d4c0a8817300a903ae003803500a6003c23380030222480c5418a85195e2fac6608edf021a12e407980f501d6044c41b874701f9044e4b490d881d7001c007810d24062a0c6608caf097203d42338a851dbe2fac079912700060234075933d2912233c22a95ee8223003c00380350006014c4b4846702e6043425c8f1b15062a146578beb19823b7c35a874701e603d478780fd801e001c78d8a8113062a0c6608beb0972043426d8ff481eb0d9c16a8bf907922b7a079c4ef2082233a01ac00300a625a407980350d6e497a079c00300a625a4062800f000e136c78d8a83150233046868c9d1306043425c80f3106e1d1c0a48ed3107a24fc1d49579209a1f844738367169103ce029800312d20072075c1dd16b503160b9887c80a7001c0078467000601cc06d8053021a12e41958261169a2d5c5a78cc1157a32bc76f80c50a36449c04c84c909aa133c6d18a3501d6009c22a84ef0cc903ae0a8897525ce576a06dc00f017312e4054c32b053102262338d39062e323a039c007001e136c195898880af0cdc0544053800e05b40074033800e003c26d84672b8d003e007816f0006322a007c00b0066001c2358003065621cc5a68b57169e28c46ae8edf224e233c04488cd113e015c04685ad0bae182422f83330b5e014c0074057801600cc003860b08d60cac4398b4f1dbe23348938b5518fa2d2c6a58b571462000c14d8825031e1cd40e5861501ba1dbc2ea841d1c0618d41dd85ff0102140a02ac177026a0c8c2be4035987e2ea47c98788806700cc0b7800312da21f2019c00312da001c005846b065600cc0e5882710d62d3c76f8183000e002c235832b000600cc0e5882710d62d3c76f912716ae28c42ea8d5d169a2af4660810d1ff2031401a808d0bae3c1c252872124ca015403940358656000c01981cb104e21ac347810d000e002c2358b4f1dbe449c5a68abd0656233c4668035113e0b7413786730f461452019c32b000e000c4b6800b08d600cc389879f10e5012e01e8161012900ce1958007001611ac0868033011a21cca44811b169a2d5c01a8beb1cee5104529808b007100ce003800b08d60cac4398b4f1dbe449c0868b4d1982031455e8beb000625b44678089003a00d44128032806b001c0058b4f1dbe022423588cf224e0cac0868b4d19820314001845509de57bc06184ad205500ce086832b288219341378a5b0f4619cc1bc401d92de2ee2007c49d2bde107400d400d806a296a004d0a11199001e00680030012061400392d309b2003c00e80d7106e1cd4025818b054a031c05780b90a362a0c5408a89198232746a58983035631f409392431c9e1dbc30a80dd114610745118b8900ae239c3c685ef0066489a02bc83700ad02e600780070012061400e80d70e6a000c96984b3094e)) (q (ReplayFast.packedGroup 6 0x3b414f8129091211e474c4085899a134caad8d531716015c076810901ee0a7c9e28cd9025209e42b9829d0c79015e0018f3f00ae23a2006c23f097a0b3448a888508d214740bf808b0bae134c00680f70389012e0258073010a21f2044c0030976119c26b851b150633040538611150232746338beb059a04342f393b507663cfc9e38bf311d2050c4c040858006007426b91c716ae32bc1db8c2503d501ce001801d012a12f47198a8300930434024404b809621f4050801c80a30edc027ca871926471a025c04b0077018c059803b03c9012e0018cd08077000c8e3803983f22d3200ec01d0096000c27f875b1176448c1498787187e1a9c3528b96803b000c45d804f0006002c00e8085007a012c028806b02920234aa4846b117600e4370845509de1e143328adb0e4e33bc01d857109ba0d042518bcf1bbd00e6042804b00d60144005801d007a11ac6568149011a5524086832b29120ecc2a380391bbd01ae00181b52221014600188bb00a21c2c4b790970f0d012e025800309fe1d6c45d91230f0e19ec29586690d4e1a946e188fa8097000c45d804f047e0074005804b10d22d345a58b4f157a352c6ae85d70386021401e8149059a11e4244855701ee263461882631efe1992033c00300e5012e00e804b047e0074035886916ae2d2c73b8a311a9602144b78003003a052423c800b08d6175402888bb0f0e1c9c84b80670bde18f433586830ada16fc0368e67201a48f2042c003117601ce27e81611c4501ae00188bb036a02cc154876480a7000c62d86b718be37743e188c080a3000c45d90a2803b000c45d87570f0a1e1c0298713187e1a9c02882d7003a2f92028c00309fe057c957933e803b000c45d8053003a1d5c3c38785187e1a8c0ce80510d22002c046871308d61b84656832b021a52244368547076600e624e803880a7000c45d87570f0a1e1c028867b0016014c36486910d460674035816f272901ae001808d08d608fc4388b8f169e0bd417b82f31aba3b7c936920d0b59014e00188bb0eae34ca028c0030cf60c040da852b222100d623284b9021a14645418a81150a33046868fab0066002401a404f82de21f201ac08d019e4f3a019c1a10c3900c66b28e30805f0e141c1834306ce1284600401b93be36bc18a400f88aa118c137400986ae0d0c1c44007895230aa001c007001e119c019801b09b2002439a8837000600c4451889f11420344467802f0a362a0c5408a851512330464e8d4b1f5631f49d486150ede10740448ad9250e2224042851302823362017c0330006003c00d84d900121cd441b800708ce00c445088a30966129c870809f01ba2c1c5858b05157a2b344c1808e8007006c004883700661cd400784d9000e119c001802f006a03444678031009e146c5418a811512330464e8d4b130631f49d48e4f0c2a1dbc06e841d1712022470183eb013618d2027c00f0036136401980090e6a20dc00384670062227c017803501a2233c25984a721c2013c6a980dd110e1e8c2c38b07157a0e82027c4b3094e43846a98a9f01ba1e4458583bb159a52f201ac02f0012003c00d84d9000e00cc233865f0cc622840938ba7174232bc76f80530a3500be00d8009106e00cc39a800f09b2001c23388a30061002601a80510036003c001815f005e01ac15280090e4e3d4416592af058a06dc28781cf086e48aa004c035000e00cc0af800f00361364233807300120344467804f0a362a0c5428a8919823eac63e86150ede107404482d1250e22240368a0f0b7a0d0c1c6404f806600bc003800f08ce006c26c807300120344466889f119e000c25984a721c2354c54f80dd16c22c445858caf1afa013c5e2878d093a223a004c073000e003c00d84d908ce000c33188a1224e00c40048b7b105a32bc28d84b3094e3dc2039c0070066003c00d84d908ce000c1f682f311462334018800916f62de44168833146231f4197876f05aa10740e4406b800e00cc028800f00361364233808d17a638347418ce10936107454287311f561002017c02f006a057c028801b000e000c03980b102420a94125858f00d60294afc831d1cfa10e491540a58f2e211c2f04089801e001c00d84670006030caf7835306ce5872039c033006a0144044872b0e62003c003801b09b23a0c5448c7d150a31c45408983150633040af846717a60cf4370807314ca276405d9315033e1bb4796824f030203b40d9838d070607ec1a1836706a6205c05240bb801e001c23380ca8113003c019800700361364a6440738066107424d800f000e006c26c8e83150a3b7c23380cb00a500be007800708ce130c00dc0350066001c0078467000601cc04481730036014415281050e6a00bc2648d8307f206fc05d80cd01a2233c466889f01b62c1c5888b0b157a32bc6be851b297e129c870809f094214a42f9849b00a5036e30a876f01ba1b8420e90e11a6a57bc28d80ed150633045fc40d196f62de46578c7d0a36037487040cd801e02240b98033000e119c02880350036041439a8003054a00bc2648d830d22228478c8669001222544f340bb806600d404481730036014400182a5020a00bc2648735000e01cc007846707da228c466803100122ddc5bc882b106235f463e86150ede10744738b8514ce2c5c02ec56f00b70f242d2402f82a239f457e802f0442) (q (ReplayFast.packedGroup 6 0x52405e808d201a25e2028c08b002d009e32d802700da06dc19980e901c5009e12585bd00d2292a010c0270096061a006c003001a257c0018d33058e428a006c003003a003401086c3016201443ad8783050602c410d405180060074000800d0042009c0f5808512c5011600180b101ce0672013ce35150e324c8e38173052a0222010c003003a00340008027008a152c4b183e10041013e001815f05f2093c0c0402180061d6c286815100420b24129824e808b000c013800d003a00048ab8a8315022a1c6608c67193a324c8e3896302e6432485182950976184426b81490dc2582a013c003003a003423f8001097a0b347198a83150e2fac6338c93238e258c0b98295021a02dc2f38089122a1fa4468875b10fe107c851878703d24d3c029400d800600740008185030e12ec00680270d860114318804f0a0a09543ad8a8b29c1013e022844b003a135c027851a808b000c36180b3046208cc0e090970f0633a4358945a804f00040c2804f002e0074234800d000212ec0c2823f030e087428d84cb238e2d3455e8c6700061d6c059896f29c21e0c2e186910dc214e4642831e8043000c3ad8181059625bc0d981fd29c1005e00e8001030a02840c34011802e008410b400d800600040c28187003a012c3ad800d0d861e0c059821a801b12ec11f84690d750006001801d004e257c4b1823f10d22d5c657915700060034000802712c6257c00e8011008a0c44028807302ae06cc0cd4073831604d2028c23f10d22d3c76f8d5d16ae32bc5a68cc108d212ec053821d0a36132c04940458006009c4b1801d0022257c11f886916ae32bc5a68c6719822fac00084bd0077087402240118006009c4b1895f00020042006c0030002009c4af8963047e007406384bd059a0434006803b238e2d345ab8cc1157a319c6578ff9122a0874051403b818e043400e82cd097a08fc8e38b4d19822af4633802512290036001875b0a1a054403e82c9026a036412740018006007401389630002135c428895e8003000c013895f12c608fc00e886916ae32bc8ab8003001a0254013896312be000400e400d8006009c4b1895f003a0144001801d004e257c1668963047e00ec4348b4d16ae2d3c55e8caf1aba38d4006875702ba067442e865b0ada17142d6826f00da03b40c9403b8006009c4af89630076000c013807312bd009e013887c811f000c5cb40278006009c04f801d011e1c4c65d80b51779023e0018027003a027c3ad8d33011e03440018871169e3b7c5ab8caf1cee2d3455e8469119e2334ae393510cda148c44e84c90996317c6a9839f16c2076410881a504e209b42ce888e811f000c00e809f0eb6009c286815105920b2c04781d901aa11a4069871304a6095465d86a70cd219ac06d808d1e8221c45ab8b4f1cee357476f82130b5e182488b84091ffe359c44740db80060544286818905fe06cc18692bb077e214c1b640d38006009c04f80d50a1a1d6c0a8808f0596076400e80d3168633b206ac0030eb614340a884ea81a7000c0a8850d0172062c07f40358e263cdc3c486810cfe138a019c10d097200d428c8a8315022a146578cc1193a31c401980f5042a0a845f940d180063c94385909719d5027e04f887c819f000c7dd90c0819b0cac02a8467065e0b5442d409f804e027c052cf27003a1c4c05a409f803a0294233809e8197000c36181252821030e1fa80d48177098425c88b8814b000c0138165004e007405284d710e22d5c5a78caf1dbe530c05d90710292508c001818b0e260bc483880cb025e34d456981c10186425c11487808197000c178818b022e030c2258631273e432a061c3450832248205dc0d3003902960528062816b21c45a78edf08d219d2052c01d10e22d5c6579337169a2af46608beb014a0caca6b810d097213341c695a90169029600e84691e21027e19584b90d75009e013808b10f9026e001875b1cde095447d40278006009c3ad809b0f0e1e140cd867b0a560c2403f409b804e007411f84bb0022023c1308b4d16ae2d3c5f58cc118ce32bc6ae8edf014e0874022809b0a36112c234818b2ba5026e00183110992132c049818b03a1024e2eb81c3045e3642022c4bb047e0b3408685e70c9a24542d38ff90712011494888850db22cd413e408f80061d6c69940118006007425d823f0eb614340a880110592471c5a68b57169e33040fc8caf1dbe024c12984690312146c11788cd0a7a10b435c88de804f21f4013808b803a021611f80fb10d100a6a5f8028804f009c43e4059922a244c44194a68097000c25d8295059a476c0868a8307662fac6608c6704fe39649e380450bce4ed4643802105c223a45be8a10804f007401384d7047e21bc5ab8caf076e530c8388149003a08fc4378b57133e0eac178818b195e12ec7d7851a804f009c885402980ae2332013c04b003a08fc4348b4d0092000618784bb047e21a45a78d5d1696352c5ab8caf169a319c55e8cc110a2041c14c8059266e4ccc2668a5b146a26bc0008029122a009c74c84a1028a11e2000c56f0912000438b4049800612ec02440578aa222942ab400d847e00744348b4f1aba2d2c6a58b57195e362473b8b4d18ce2af45f584bd059a48a448a8913110a0034042851d08a2015c11c800711b609e408480f71a9e1d0c6a84057910a0b346a98b8b00ae) (ReplayFast.packedGroup 6 0x4c37385c70ef225744c286e121c2107c01a40338026004423480011052571c43884d116aa438463e86e6802b12e4009c00300020044234800f002600cc06b92b90a462a145438a8918e23b7c6498c7d26fa1de419e8daf15fe10743a786970d2a085410888c9002a1bda009c00100060044234800f035e061495c85230e521cbc5418a851512004c6608c711dbe31f437385c70ef20cf45af895d130a1b8433289e113aa00d420f88cf262a10345ef8bf9021606ea01ac003001e08941fb403380660002010c63d0bde174a008c003001e14340a88187004212e425d80110e4e1d8c01a884d130a03c4717403580021ddc5848edf1616324c5888caf094e11a4a6186df0bb500ce1b48eed00010086000800f1dda4ae41b487270021004e000810d06d21de45838b1117d632bc05b925d0a46147c56d844f11350046001818702a21434164825304aa036a007c001001e004491b80130041009e0008295006e1844053898c8043000c85e40138002003c0089237034e11a439b8ce109ae0312008c00300020044399872d001e069c0b284bb052a0e5c3bc8bc1160e13342698c67206100460018001001e069c009816509760a541cb8be5030a11a43b98103160e2c4426484cd09a6135c14b8cc118ce39dc1e293b5122a0d4444288832ab6296c50a802700220e2a009c001001e069c234909b162232bc0098bd50041004e0008003001e069c84d8b11195e39dc5838c67157a11a41cb8295097611bc48a817f1782221444184d307de296c5c280270be6004a013c001001e069c234810d006900860018bad001f0004001832b001e0084013803d053632a44398bed072e126c20e8b57169e1ccc0358e7714623b7c56d846b119a2dac8f3402784ee0002010c0010006003c1958ca9072e2584033401d80020e5c25d93d0801f0004195826119522fb45ab8b55093610743998caf18fa1b8c33288ef21c20272000c003001e00044b19150802f02048ea400f8002003c0058017004220a40af801d004e0f841038274804f000c00e801700020084414815f0eb6003c0c5806503e2092a00ec003001e008400b80011052007440b820b0b8a04342d340218006005c0078001102e143401381630006009c08680170002205c010820b0b8a169a010c0030041009e001800f002e1d6c2868151059607c40fa8ce9036643b2010c03904c1005e007800b002e135c00e84bb0042119c155851a8043003c000801710520074005804b00421b0c0374021801e000400b801d001612ec11f84d704c22d345ab8b4f1982319c6578d5d1dbe029c28d821d08ba00841e493b51102109424f861b05be23142d785a5008e1a645fa4021847e030450c8d5306a602b47fd401d800600ca00bc003001e0cac01d801712be032c3898261169e018c00e82d50792492c56e401d8006003c00580010076005c4af80cb00c6119c1308b4f1dbe2d5c6578a31169a2af466090711042206c19588450f222d7400e84a7096600846a980ed00aa223c0668431118d007628d84cd2ab60b441c280530719005e007800b00760cac00084bb002e119c013804510e62d345ab8c67195e146c26684d3003a0bb49da84f5101d009e0018017001e002c23384bb00760cac000881704c22d345ab8cc118ce097c5188caf0a36132400e875702ba009c0ce401d9036211400e4017801e002c25d803b00020c3c1308b57169e32bc76f80ef002e146a029c0f9082d01262508bf706b20e2201dc003001e002c1308b4d009200ce4af80d0801f000c0008817001e00cc45d806710521d5c801878519d21a9435185d106322542008c01105c100d66d7810b094206ec064403380662d3c1304033800602a400784691dbe233c43f84bb12be1c4c490401d800613345c3955b110a49fc48a4017983e08bc070400f800600040078017117605c403340178176003e0018001102e003c05c88bb05ad003e0018001105202e423e400d847611540078ebf04f50006001801d0002003400b895f0076119c019875b00a605cc5a98ba905261e1c04686910d4e1a9425c810d011e132428c8a83150a32bc6608c711f563b7c07a800919da294c2ea900d020100ce001800d00760074233801712be0004029817301a200d404684d70065014e001803b003a21c45ab8caf08ce005c4af8f11014900ee001801712be00ec3ad8293000600040c2832b003a005c4af84b90532034201dc00300020614195886d16ae32bc00e8187002e257c26b94c301a10086001895f0e2634d40e090971e51005e001800d0002007400b875b004200ec233805312c605cc0d690070f0a3a4414a84bb0dc233a460a808d0d221a9c35288811106026c264851b00e206445408a8701f2042c1dd835715de327477383a480a7022c01d4051836629da01dc021002e00740068001030a061c11f84bb10d62d345ab8b4f198232bc6ae8edf014e00ec0c580612ba500ee001821d08d2175c28d822f0996354c6d18a5b16da3364091857924d9008600180170eb600844b1878702aa1e12010c01d0002005c010823f238e2d341f08003157a0b340fc810d010e447a010c4bd030a061c11f886b169a2d5c5f58cc118ce32bc01d40178006007400680010042005c233805102e60a5425d84d70a362a0c5408a851982097c64e8c711f563b7c30880a717e6)))) (q (q (ReplayFast.packedGroup 6 0x12e40b2804b0cad00360058001000e12e45418b07009d001e00580030972004c0038021150607e44ae80c4800f000400780030016004c08684b906d20594008829502fa1cdc0068b0716222fac55e8c671b1209fc57b80070bf618942f38c8704ca008c47481451dd22e12010ce330015006e005800f08ba11446d18a5b13be00541e485af0b4a010c2b781ec802b17bc87580208027003c0008013016200541cb8369007a00ea00ac00f002602c402280530076002c0208829065621bc5ab8caf133e28c45a68c67157a330400984bb122a029c10e8885002a119c28d84cb0b96028c17a814718720cba00ac00b00020cac25d8041105221bc5a68c67122a004c6608abd004a042c5aa8c7d00361cbc00a4053801600040208829065621bc5aa8c7d16ae32bc25c804f8dce4a4a020c003001e002c0228013016214340a8804f002e101402086c104663aa40f881b3053e11ec2088d3505121a0c1298c12809f002c0018001008a0cac086867d0d0d01161958c95005900ee59d80368027003c0058001007600f4022801700261b841cb8f2d036e01241f0807b032d012600780171e5a06dc1528c371f2a18c2009c0010006003c195803b007a005c022882910e22d5463e8b4f1aba2d346338abd19821dbc00e87270e5e004c0c583b900920a9477d8c37269e013631882551cdd012600584bb0029005e00781c1002d011e001818c808b000c0078001007600f40a8832b10e62d5463e850d007e0e5c15292fc807f1de4000403d80020d84005403b8c16000201cc2a3161500de00782a50062005c754403587760d5c18f853911e100ce07681b3007e155a018c00f0382199c1528f19013100b6a308000803b0004a5f876f0e521cbc009855701f2098a00bc00f000606f448081c72be1004e2d28623063d0046007818b02a2061c09a400b8016003e0018013003a0a440008003002211ac007801d0ec6004c27f815f05960764195860b10e60a6c5ab8b4f011a39dc5188d5d1dbe084c00b845f066604ac2d688cd037610c43df8699139a2d8c458401d8006003c00984ff003a000c008846b00260cac4398b4f1dbe233c43f802d12c23ea40018001002211ac195887316ae28c4009800f005a072c2ea8961169e3b7c466889d119e005c5aa8c7d169a2af466084ff0ede1c9c394872f1fa6317c475838f0f6600c44c6835501f217d42aa40318cca19cc443831f07761e42016c00100620044235832b10e62d3c76f88cf16ae28c400b8b5518fa2d3455e8397183e220c3b787290e5e199456c8597152603e42a7898d063e01d4016403180060044235832b10e62d3c76f88cf119a2d5c51880171aba2d34660808d1c62392c0e1812b1f6e0ccc22f843111622d945b58af314aa223c2578048803b05bc985401b809a0002009c0030062004400e94dd0002000c009841d093600440188465001e0cac1308bed0f8e2d3a009c00100060044007803102be1d8c0098bd327a2132424284b305f2006c02785250b1e06ca018c001002600442328033096600c401a84d126a22f4ca648a85093610743978c711dbe199446689d5006d00d600080310066129c0098011001e438468986e7162200d420e824d0072020403a828f09422fdc0a080c28073000401a841d0066438424d8adb0dce2c2476f8b11146239dc25384b31aa62d8400884bb08ca08547db869d0d1900d6000803321c21b9c588899f160e2af466084b3094e368c0188011006a020403a828f09422fdc2fd85f5028241544c38835074d00d6000803321c21b9c5888a311cee2c1c55e8daf094e12cc6a980310022004c23282171f6e40347ff879107761812018c0030062004401984b3094e003c009846502a20adc195826113122d3c46f842d1e2900c60008011006612cc253808d0036126c20e80350062296c9a88fad04d500c600086e700622b6a01ac003006612cc25384bb001e14340a88039109a05cc4ae80351c5e47ac22287cb1181006e0008011011a119400d40398002000c008808d08ca003c130959b16ae237c73b8cf080371de45888b0b1cee32bc6be8215003610ac29040338002004c008846525724f4429187290e5e126c542866518e23b7c4ea803307d2233401bc43324220852019c0030002004400e803312ba4ae4394872f27a2126c062866513f227544f084650a462a147d58c7115b22a0c009800f262a00dc0408075037617fc66c83eb06aa050407c824d134d00de009800f0022119433289e1262a1bb410a832d05ea381a017c391005d006e008808d00261194007801b14b500d6001800f0a1a05444268173078a38bc61a8d4d1cfa110c161403385720002009c00106d23982008c003001e00440da80130002004406f806a802b00040018397122a4ed448982bd110a220c56d8b89142e0b841c283531455004e4b28dc48023003c23480110026005425c80d700662c445858caf19261bc42904033800600040088015001e004c25c80d70eee1de419e841d25621a5c01982ab26a100ce259846921c21bbc6d78b571cee039200ac00100260044234800f002a00cc0c280c7006a2c1c5888b0b16122af473b8caf1afa3b7c25d84a709664d448708d531a26277c6d78b61062a01dc0918083094249940a083f5134e09343318661083a173446740358002000c0198185002a) (ReplayFast.packedGroup 6 0x132c005402f899a002a016c4b9001500a6233800a804f0e5c000401d86d2000200dc51b0015005628f800a8027445c00540118eea0002006c0050cb5002625d800a800f000c002832b25621d3c24e8afb156209845a68cc1157a319c053831f0ed2244a002c0030002002c0098005072e25740b28009018a119c39b84d719c10016001800b002600445888caf000a12ec4ae81650012480c06240058016003c0088b11195e00140038eff16760052003c013000a001c0b98063001a031a008c00b005a002425d8010802b003c00280b1000e005c75481f10366532c1254011801e0004005802d00120a5400980050162001c03f8467018e05cc3b78c150e521cbc44188810022132c28d8a8315022a146608c9d1dbe0bf4466882f17650046007800b00120a540098007000a031c0b980b100fe3a64268821d15062a046608c67193a00d40138357028e341a004c00f000a02c4003803a800b002c000800908ce004400284a70966007400a834306ce0df41bb9055065e289c5178c9d18fa1dbc00d83a30c660e9200ec01d150a2c24014401d8016000420e849b000a12cc25d80110012119c7d58edf119a233c00e82f311520244197401d8002002c00484671dbe233c6ae841d0936001425984a7097643846a9801d15b500a6005800908ce006c290401d96c215bc02d8bde8037002c00080050022134437390e0802b002c00280110012119c01f8b0716222c2c5848abd146235f476f94bf00520dec250832f05e64382002c0150002001420e849b00120d0c1b385011db216945568caf004100560058001000a107424d80110012119c00a8a83150a33046ae8edf0c22029ca5f88cd19b22b642b788a51152169427a8e88802b008400440058016000400180110012119c00283ed0996146c5428a89195e3eac6ae8edf18fa007446688cf0ede0a541a183670e521cbc0f38047093a4cb2002c001001e00f400380150e4e1cbc0178b11003632bc1528005006100be000800f0006002c00a872f0e521c9c01e80110012119c0038033054a010c1a18367000a2a045428c9d1f56357476f88cd119e079c24e85a50ae218b43178aed008d00160058367068600f4008800908ce087428d84c9059639bc0948235000a2ab45688b7b119a011c41a85710c7211d42d24005801600440048467146200bc0028040805f002c5188a4500220024233802f06fe0dcc06193ba808700746578030803b00245568ac5003900c6005800908ce146c008821d148a28c40538031008301e478340338002002c00a872f0e5200440048467052a305474c821d15062a1455e8d5d00390056000800b00220024233876f160e2c445858cc1146232bc5668d7d043a146ca5f803106ce00bc16893bb1b46050400a402f865e0bdc0174031814e4eec1c28391065d006e0058009161635f4a5f8011162232bc10e8b091dbe2c1c660829525e2029c2e5401180160004001800f0012001c0098033094e00f428681510036101439380110ede1b841cb895d137600c2008c00b001e000c01984a7007a1434009884d02e6054471782f1078a0d440048467000e2c240088edf052a2334152889d1cfa427c6a640338002002c0048467006612ec25980430e6e01043bb8ce1093610745858b0909a635f476f90e11aa6233c56d8b6100ba223a021c00b001e000c00984bb12ba001c2868151080a00c438c89ba808300040058003002612ec4ae884d02e600242338737005a33845838b1116162c2426484d3157a28c46be8edf21c252fc46684a1113a015c84f80cf06fa5032019c001001e000c009884d02e6001c0198397007a14340a882a5078a39f46a687951de900f6000800b18c20022019c0010016000c009884d02e60024233800d0a1a054471782f100361c9c3b78b11161228c46578edf065e146c46682d1085a237a00dc003001e0544009884d02e6143471783c5000e56fc16482cb07e235340f8846080232c1c5888cc114620e24199806d0a790036005846718fe00b2004c00b0002003400484a7006600040078009090618c40c58007002e06e461b81f503e207cc424805080130004005800d0022004c0c28007001212ec4c280250e6e135c3bb8ce116222c2c6c48acd1afa006c3e7400980160004006800700121b841cb804900671cdc6d28efe80130004005800d0022004c0c2800700120a544c28b0f004b000c007818b0065002600080090e5e0092008c003001e004c0c2818b000e04a40a482e7002e06cc08b81f11df630dc9a7863104aa0a9a004c0010016000c0078013030a062c00380250e4e1cdc0048985054a4d3c02681d28013003c000800b004a1ca439b800d002606140c58009006a2e645ca8b93195e2b0476f821d00223a64467800b001e0004009818505ce04ec0038017015e37a40fa82b110920a2a01ac00300b100260038017105e0d5c01e8e99122a2e645ca8a451582002401a81c70a7900f600584d11a8a0872012c0010016000c007800d002606140c580070ede2c446578eff004a2614019c049054a4d3c78c81d305c62a2a012c00b00021dbc5888caf043a2c2c5668b0718ce4ed448a801502cd008e001800b0cc62454489888511d22e141f78451081d00460038032801b018c003c00b00020da425c800719c60082003c0030016003c00680070026)) (q (ReplayFast.packedGroup 5 0x6c01a8b4f1dbe23340098d5d07f222a434c8d530b4a2d840154003800e002c03c8059001a246c020853e8003004400780030072000404e86650556024c05680af1aa600bc00a40038016000a008c03d0009003e01d80048017009c0024009803a0012003c6e1000b007c035800500ee019c0348007016a0cac04f8873001201345a6805f00c9001e00f800500c201ac03382c9046a00b4086827b17d62c1c01f4005803e01840028021001e001401c826100222d5c5a78a311aba001c036804b00b616bc2d68029017e0ee434980910665001e002801f04c22d3c76f8b4d157a00e4008832b00c2001c0148057119a14f434a800b04de1b4c04c4007803e0084035806100460024003808b003209540544023813e01bc0124007800a007c0108261169e3b7c5a68c6700720044195801700d6013448980a111a2001c3488695119a112c021805300ea023c159828a801f0144055824b00e2003a010c005007e2c445858caf192602cc04486cb006200cc00a4005807e007c0308b0716162c2455e8d7d1dbe008400280510106092a002c01f000a00a4035806100f200342e2804f0ada233c2d6887f00da018c2de808b04de0a1414a8059124100865888caf160e00b401080a7008d007e00f8039007d007e02a801f004600fa00fc173008a04d400f807c80472c1c6338beb00aa05cc016810d2882025c13f807b052a179c051829516123b7c5838c67157a029413780950fbe008a02ac03f16222c2c6578c9300fe02b40408089001202c4023401f80ba06ca005c0550015001600280d6801f0014007801e816b003c00281048157002c0078005015502ce336800a81631bbc005400380060014a6e4019801e001400c40afa1c2002a056c1070015000637d80008153003c31840a7801e195a052c6250001028e643800a81430af4000409f801e0a9204ed35d0001026e00192048133001400192b0812f58640004095801e418a049d337001502460028da8811f2124000408d801e088a045c00f043102269a8800a810f000c9a74085801e2cea041c00500063b5a040ceff001501fe901800a80fb003c0ff407b8006443a03cc00500062f9203bc003000a217203ac00f00062552039c00f186d01c600781f080df003c77d406b800600143b14069800a000c6bc406780061432032c0031bb9018e00281ce80c300140af405d801e025a02dc00f036d0166001895c80af0f840054053801e08ca028c00f0161013e00280031e95013600582e90001012e007818a808f000c0b24045800a0572021c14d0015010600188ea807b126c000403b883a000201ac4a7001500ce254800a8063) (q (ReplayFast.packedGroup 2 0x94c04640038016003c0088009000e0004030806b011a005c04f804904a6010c165806900e61324043841507f2000c1308b57169e28c46578edf0036004c4668035000a57bc04d93a2800b001c004800b000a000404f806b00c20b2c26480170086012401b8085011a094c0398087082a000c1308b57195e) (ReplayFast.packedGroup 0 0x70012000c02d800100d6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700462 : (runProg 6 (evenMask 217) (s700462,get4 s700462 0) p700462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  intro h16 h22 h24 h40 h44 h52 h60 h64 h80 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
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
  have good : Claims4 f s700462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2745,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z562 u73 73),Z3455,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1292 25),Z1943⟩,⟨⟨Z155,(R u60 Z2957 60),Z155,Z155⟩,⟨Z702,Z3614,Z702,Z702⟩,(R Z1446 u124 124),(R u105 Z2147 105)⟩,⟨⟨(R u22 Z261 22),Z3166,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z954,Z3756,Z954,Z954⟩,Z1593,Z2349⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3321,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u22 Z1115 22),Z3867,(R u22 Z1115 22),(R u22 Z1115 22)⟩,(R Z1786 u33 33),(R Z2482 u104 104)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z600,Z3503,Z600,Z600⟩,(R u25 Z1342 25),Z1977⟩,⟨⟨Z177,(R u60 Z3005 60),Z177,Z177⟩,⟨Z742,Z3651,Z742,Z742⟩,(R u89 Z1491 89),(R u105 Z2197 105)⟩,⟨⟨(R Z296 u86 86),(R (R Z3210 u94 94) u118 118),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z988 u81 81),Z3778,(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z2378 u109 109)⟩,⟨⟨Z470,Z3340,Z470,Z470⟩,⟨Z1168,Z3883,Z1168,Z1168⟩,Z1818,(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z628,Z3531,Z628,Z628⟩,(R u89 Z1379 89),Z2014⟩,⟨⟨(R u1 Z195 1),(R (R Z3049 u121 121) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z769,Z3675,Z769,Z769⟩,(R u22 Z1518 22),Z2264⟩,⟨⟨Z316,(R Z3236 u64 64),Z316,Z316⟩,⟨Z1027,Z3820,Z1027,Z1027⟩,Z1727,Z2399⟩,⟨⟨Z498,Z3392,Z498,Z498⟩,⟨Z1196,Z3915,Z1196,Z1196⟩,(R (R Z1869 u104 104) u116 116),(R Z2600 u52 52)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2835,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z671,Z3566,Z671,Z671⟩,(R u60 Z1409 60),(R u41 Z2086 41)⟩,⟨⟨(R u65 Z232 65),Z3121,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z907 u17 17),Z3713,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1569,Z2329⟩,⟨⟨Z336,Z3294,Z336,Z336⟩,⟨Z1057,Z3849,Z1057,Z1057⟩,Z1756,Z2427⟩,⟨⟨Z520,Z3430,Z520,Z520⟩,(R Z1249 u86 86),Z1900,(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u22 Z2749 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z568,Z3463,Z568,Z568⟩,(R u25 Z1296 25),(R Z1948 u40 40)⟩,⟨⟨Z159,(R u60 Z2961 60),Z159,Z159⟩,⟨(R (R Z718 u80 80) u94 94),Z3618,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u25 Z1454 25),(R u105 Z2151 105)⟩,⟨⟨Z265,Z3177,Z265,Z265⟩,⟨(R Z962 u17 17),Z3760,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1597,Z2366⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3325,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R u22 Z1119 22) u24 24),Z3871,(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,(R Z1791 u33 33),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2797,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z607,Z3509,Z607,Z607⟩,(R u25 Z1352 25),Z1992⟩,⟨⟨Z181,(R u60 Z3009 60),Z181,Z181⟩,⟨(R Z746 u16 16),Z3656,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1503,(R u105 Z2207 105)⟩,⟨⟨Z300,Z3224,Z300,Z300⟩,⟨Z997,Z3784,Z997,Z997⟩,Z1641,Z2384⟩,⟨⟨Z474,Z3347,Z474,Z474⟩,⟨(R Z1172 u24 24),Z3893,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R Z1841 u40 40) u52 52),(R Z2548 u52 52)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2820,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z638,Z3538,Z638,Z638⟩,Z1392,Z2018⟩,⟨⟨(R u1 Z205 1),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z774 u80 80),Z3682,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1553,(R Z2273 u124 124)⟩,⟨⟨Z320,Z3246,Z320,Z320⟩,⟨(R Z1038 u116 116),Z3824,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1731,Z2403⟩,⟨⟨Z502,Z3397,Z502,Z502⟩,Z1200,Z1874,(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z2861 u40 40) u52 52) u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z680,Z3578,Z680,Z680⟩,(R u60 Z1413 60),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨(R u65 Z239 65),(R Z3131 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z930 u81 81) u86 86),Z3724,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,Z1573,Z2337⟩,⟨⟨Z343,Z3304,Z343,Z343⟩,⟨Z1084,Z3855,Z1084,Z1084⟩,(R Z1762 u97 97),(R Z2431 u109 109)⟩,⟨⟨Z531,Z3436,Z531,Z531⟩,(R u25 Z1256 25),(R (R Z1918 u97 97) u109 109),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u22 Z2753 22),Z35,Z35⟩,⟨(R (R Z588 u16 16) u44 44),Z3488,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u89 Z1316 89),Z1957⟩,⟨⟨Z163,Z2989,Z163,Z163⟩,⟨(R (R Z723 u80 80) u94 94),Z3635,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u25 Z1464 25),Z2170⟩,⟨⟨Z275,(R Z3181 u64 64),Z275,Z275⟩,⟨Z970,Z3764,Z970,Z970⟩,Z1604,Z2370⟩,⟨⟨Z391,Z3330,Z391,Z391⟩,⟨Z1159,Z3875,Z1159,Z1159⟩,Z1799,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2804,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z616 u80 80),Z3515,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1356 25),Z1996⟩,⟨⟨Z185,(R Z3025 u57 57),Z185,Z185⟩,⟨Z761,Z3663,Z761,Z761⟩,Z1510,(R u105 Z2211 105)⟩,⟨⟨Z305,Z3228,Z305,Z305⟩,⟨(R (R Z1012 u24 24) u52 52),Z3792,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,(R (R Z1655 u80 80) u94 94),Z2388⟩,⟨⟨Z478,Z3357,Z478,Z478⟩,⟨Z1180,Z3901,Z1180,Z1180⟩,Z1846,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2827,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z644 u9 9),Z3543,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u60 Z1401 60),Z2022⟩,⟨⟨(R u1 Z212 1),Z3105,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u22 Z894 22),Z3688,(R u22 Z894 22),(R u22 Z894 22)⟩,Z1558,(R u41 Z2283 41)⟩,⟨⟨Z328,Z3258,Z328,Z328⟩,⟨Z1042,Z3829,Z1042,Z1042⟩,(R Z1737 u33 33),Z2413⟩,⟨⟨(R Z507 u73 73),Z3417,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1235,Z1881,Z2681⟩⟩,⟨⟨⟨Z147,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z147,Z147⟩,⟨Z690,Z3594,Z690,Z690⟩,Z1428,(R u41 Z2124 41)⟩,⟨⟨(R u22 Z250 22),Z3146,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z936,Z3742,Z936,Z936⟩,Z1582,Z2341⟩,⟨⟨Z347,(R Z3311 u124 124),Z347,Z347⟩,⟨(R u22 Z1101 22),Z3859,(R u22 Z1101 22),(R u22 Z1101 22)⟩,Z1771,(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨Z543,Z3443,Z543,Z543⟩,(R u89 Z1272 89),Z1929,(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z593,Z3496,Z593,Z593⟩,(R u89 Z1323 89),(R Z1972 u104 104)⟩,⟨⟨Z173,(R (R Z2993 u121 121) u124 124),Z173,Z173⟩,⟨Z738,Z3642,Z738,Z738⟩,(R u89 Z1484 89),(R u41 Z2184 41)⟩,⟨⟨Z286,(R (R Z3206 u94 94) u118 118),Z286,Z286⟩,⟨Z981,Z3771,Z981,Z981⟩,(R (R Z1627 u16 16) u24 24),Z2374⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3335,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1164,Z3879,Z1164,Z1164⟩,Z1809,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2808,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z621,Z3525,Z621,Z621⟩,(R u89 Z1369 89),(R Z2000 u40 40)⟩,⟨⟨Z189,Z3045,Z189,Z189⟩,⟨Z765,Z3670,Z765,Z765⟩,(R u22 Z1514 22),Z2256⟩,⟨⟨Z309,(R Z3232 u64 64),Z309,Z309⟩,⟨Z1018,Z3806,Z1018,Z1018⟩,Z1712,Z2392⟩,⟨⟨(R Z483 u9 9),Z3370,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1184,Z3908,Z1184,Z1184⟩,(R (R Z1865 u104 104) u116 116),(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2831,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z658,Z3559,Z658,Z658⟩,Z1405,(R Z2026 u104 104)⟩,⟨⟨(R u65 Z225 65),Z3113,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z899,Z3703,Z899,Z899⟩,Z1562,(R u41 Z2293 41)⟩,⟨⟨Z332,Z3262,Z332,Z332⟩,⟨(R u22 Z1050 22),Z3842,(R u22 Z1050 22),(R u22 Z1050 22)⟩,Z1752,Z2417⟩,⟨⟨Z512,Z3424,Z512,Z512⟩,Z1245,(R Z1893 u33 33),(R u49 Z2688 49)⟩⟩,⟨⟨⟨Z151,(R (R (R Z2889 u104 104) u116 116) u118 118),Z151,Z151⟩,⟨(R Z694 u16 16),Z3609,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1437,(R Z2143 u44 44)⟩,⟨⟨(R u22 Z257 22),(R (R Z3157 u109 109) u121 121),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨Z944,Z3749,Z944,Z944⟩,Z1586,Z2345⟩,⟨⟨Z351,Z3317,Z351,Z351⟩,⟨(R u22 Z1105 22),Z3863,(R u22 Z1105 22),(R u22 Z1105 22)⟩,Z1775,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z548,Z3449,Z548,Z548⟩,Z1288,Z1933,(R u22 Z2738 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2746,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z564 u73 73),Z3456,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1293 25),(R Z1945 u40 40)⟩,⟨⟨Z156,(R u60 Z2958 60),Z156,Z156⟩,⟨Z704,Z3615,Z704,Z704⟩,Z1447,(R u105 Z2148 105)⟩,⟨⟨Z262,Z3168,Z262,Z262⟩,⟨Z955,Z3757,Z955,Z955⟩,Z1594,Z2350⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3322,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R u22 Z1116 22) u24 24),Z3868,(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,(R Z1787 u33 33),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z601,Z3505,Z601,Z601⟩,(R u25 Z1343 25),Z1988⟩,⟨⟨Z178,(R u60 Z3006 60),Z178,Z178⟩,⟨Z743,Z3652,Z743,Z743⟩,(R u89 Z1492 89),(R u105 Z2198 105)⟩,⟨⟨(R Z297 u86 86),Z3211,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z989,Z3780,Z989,Z989⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z2379 u109 109)⟩,⟨⟨Z471,Z3341,Z471,Z471⟩,⟨(R Z1169 u24 24),Z3884,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1822,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2817,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z632,Z3533,Z632,Z632⟩,(R u89 Z1381 89),Z2015⟩,⟨⟨(R u1 Z199 1),(R u60 Z3056 60),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z771 u80 80),Z3677,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1519,Z2267⟩,⟨⟨Z317,Z3239,Z317,Z317⟩,⟨Z1032,Z3821,Z1032,Z1032⟩,Z1728,Z2400⟩,⟨⟨Z499,Z3393,Z499,Z499⟩,⟨Z1197,Z3916,Z1197,Z1197⟩,(R (R Z1870 u104 104) u116 116),(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2836,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z676,Z3570,Z676,Z676⟩,(R u60 Z1410 60),(R u41 Z2090 41)⟩,⟨⟨(R u65 Z233 65),(R Z3126 u57 57),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z923,Z3716,Z923,Z923⟩,Z1570,Z2331⟩,⟨⟨Z340,Z3298,Z340,Z340⟩,⟨(R Z1068 u17 17),Z3850,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1757,Z2428⟩,⟨⟨Z522,Z3432,Z522,Z522⟩,(R Z1250 u86 86),Z1901,(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u22 Z2750 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z573,Z3464,Z573,Z573⟩,(R u25 Z1297 25),Z1949⟩,⟨⟨Z160,Z2963,Z160,Z160⟩,⟨(R Z719 u80 80),Z3619,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u25 Z1458 25),(R u105 Z2152 105)⟩,⟨⟨(R u22 Z266 22),Z3178,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z967,Z3761,Z967,Z967⟩,Z1598,Z2367⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3326,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u22 Z1120 22),Z3872,(R u22 Z1120 22),(R u22 Z1120 22)⟩,Z1796,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2801,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z612 u80 80),Z3510,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1353 25),Z1993⟩,⟨⟨Z182,Z3016,Z182,Z182⟩,⟨(R Z747 u16 16),Z3658,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1504,(R u105 Z2208 105)⟩,⟨⟨Z302,Z3225,Z302,Z302⟩,⟨Z1003,Z3787,Z1003,Z1003⟩,Z1650,Z2385⟩,⟨⟨Z475,Z3351,Z475,Z475⟩,⟨(R Z1173 u24 24),Z3896,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (R Z1842 u44 44) u52 52),(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z640 u9 9),Z3539,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1394,Z2019⟩,⟨⟨(R u1 Z206 1),(R u60 (R (R Z3076 u44 44) u52 52) 60),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z775 u80 80),Z3683,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1555,(R u41 Z2277 41)⟩,⟨⟨Z321,Z3247,Z321,Z321⟩,⟨(R Z1039 u116 116),Z3826,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1732,Z2404⟩,⟨⟨Z503,Z3399,Z503,Z503⟩,Z1232,Z1875,(R u113 Z2616 113)⟩⟩,⟨⟨⟨Z139,(R (R (R Z2862 u24 24) u52 52) u64 64),Z139,Z139⟩,⟨Z681,Z3579,Z681,Z681⟩,(R u60 Z1414 60),Z2117⟩,⟨⟨Z244,Z3133,Z244,Z244⟩,⟨(R (R Z931 u81 81) u86 86),Z3733,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,Z1574,Z2338⟩,⟨⟨Z344,Z3305,Z344,Z344⟩,⟨(R (R Z1091 u81 81) u86 86),Z3856,(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,(R Z1763 u97 97),(R Z2434 u109 109)⟩,⟨⟨(R Z533 u9 9),Z3437,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u25 Z1257 25),(R (R Z1922 u97 97) u109 109),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u22 Z2754 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z589 u44 44),Z3491,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u89 Z1317 89),Z1959⟩,⟨⟨Z164,Z2990,Z164,Z164⟩,⟨Z724,Z3637,Z724,Z724⟩,(R u25 Z1465 25),(R u41 Z2181 41)⟩,⟨⟨Z277,(R Z3182 u64 64),Z277,Z277⟩,⟨Z971,Z3765,Z971,Z971⟩,Z1605,Z2371⟩,⟨⟨(R Z400 u80 80),Z3331,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1160,Z3876,Z1160,Z1160⟩,Z1800,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2805,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z617 u80 80),Z3521,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u25 Z1357 25),Z1997⟩,⟨⟨Z186,Z3042,Z186,Z186⟩,⟨Z762,Z3665,Z762,Z762⟩,(R u22 Z1511 22),(R u105 Z2212 105)⟩,⟨⟨Z306,Z3229,Z306,Z306⟩,⟨(R (R Z1014 u24 24) u52 52),Z3801,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R (R Z1656 u80 80) u94 94),Z2389⟩,⟨⟨Z479,Z3361,Z479,Z479⟩,⟨Z1181,Z3903,Z1181,Z1181⟩,Z1848,Z2575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2828,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z646,Z3553,Z646,Z646⟩,Z1402,Z2023⟩,⟨⟨(R u1 Z213 1),Z3107,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z895 22),Z3697,(R u22 Z895 22),(R u22 Z895 22)⟩,Z1559,(R u41 Z2287 41)⟩,⟨⟨Z329,Z3259,Z329,Z329⟩,⟨(R u22 Z1044 22),Z3830,(R u22 Z1044 22),(R u22 Z1044 22)⟩,Z1749,Z2414⟩,⟨⟨(R Z508 u73 73),Z3418,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1236,Z1885,(R u49 Z2682 49)⟩⟩,⟨⟨⟨Z148,(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),Z148,Z148⟩,⟨Z691,Z3595,Z691,Z691⟩,Z1431,(R u41 Z2125 41)⟩,⟨⟨Z251,(R (R Z3152 u109 109) u121 121),Z251,Z251⟩,⟨Z941,Z3743,Z941,Z941⟩,Z1583,Z2342⟩,⟨⟨Z348,(R Z3312 u124 124),Z348,Z348⟩,⟨(R u22 Z1102 22),Z3860,(R u22 Z1102 22),(R u22 Z1102 22)⟩,Z1772,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z544,Z3445,Z544,Z544⟩,(R u89 Z1273 89),Z1930,(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2790,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z594,Z3498,Z594,Z594⟩,(R u89 Z1324 89),(R (R Z1973 u104 104) u118 118)⟩,⟨⟨Z174,(R (R Z2996 u121 121) u124 124),Z174,Z174⟩,⟨Z739,Z3644,Z739,Z739⟩,(R u89 Z1485 89),(R u41 Z2185 41)⟩,⟨⟨Z288,(R Z3207 u94 94),Z288,Z288⟩,⟨(R Z983 u81 81),Z3773,(R Z983 u81 81),(R Z983 u81 81)⟩,(R (R Z1628 u24 24) u64 64),Z2375⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3337,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1165,Z3880,Z1165,Z1165⟩,Z1810,Z2522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2810,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z622,Z3527,Z622,Z622⟩,(R u89 Z1370 89),(R Z2001 u40 40)⟩,⟨⟨Z190,(R (R Z3046 u121 121) u124 124),Z190,Z190⟩,⟨Z766,Z3671,Z766,Z766⟩,(R u22 Z1515 22),Z2258⟩,⟨⟨Z310,(R Z3233 u64 64),Z310,Z310⟩,⟨Z1020,Z3808,Z1020,Z1020⟩,Z1723,Z2396⟩,⟨⟨(R Z484 u9 9),Z3378,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1192,Z3909,Z1192,Z1192⟩,(R Z1866 u104 104),(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2832,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z666 u73 73) u109 109),Z3560,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,Z1406,(R Z2027 u104 104)⟩,⟨⟨(R u65 Z226 65),Z3115,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z900 22),Z3704,(R u22 Z900 22),(R u22 Z900 22)⟩,Z1563,(R u41 Z2294 41)⟩,⟨⟨Z333,Z3263,Z333,Z333⟩,⟨(R u22 Z1051 22),Z3843,(R u22 Z1051 22),(R u22 Z1051 22)⟩,Z1753,Z2418⟩,⟨⟨Z517,Z3425,Z517,Z517⟩,Z1246,(R Z1894 u33 33),(R u49 Z2692 49)⟩⟩,⟨⟨⟨Z152,(R (R Z2890 u104 104) u118 118),Z152,Z152⟩,⟨(R Z695 u16 16),Z3610,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1442 u124 124),(R u105 Z2144 105)⟩,⟨⟨Z258,Z3158,Z258,Z258⟩,⟨Z945,Z3752,Z945,Z945⟩,Z1587,Z2346⟩,⟨⟨Z352,Z3318,Z352,Z352⟩,⟨(R u22 Z1112 22),Z3864,(R u22 Z1112 22),(R u22 Z1112 22)⟩,Z1782,Z2464⟩,⟨⟨Z555,Z3451,Z555,Z555⟩,(R u25 Z1289 25),Z1934,Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u22 Z2747 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z565,Z3458,Z565,Z565⟩,(R u25 Z1294 25),(R Z1946 u40 40)⟩,⟨⟨Z157,(R u60 Z2959 60),Z157,Z157⟩,⟨Z706,Z3616,Z706,Z706⟩,(R u25 Z1448 25),(R u105 Z2149 105)⟩,⟨⟨(R u22 Z263 22),Z3175,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z957 u17 17),Z3758,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1595,Z2351⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3323,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R u22 Z1117 22) u24 24),Z3869,(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,(R Z1788 u33 33),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z605,Z3506,Z605,Z605⟩,(R u25 Z1344 25),Z1990⟩,⟨⟨Z179,(R u60 Z3007 60),Z179,Z179⟩,⟨Z744,Z3653,Z744,Z744⟩,(R Z1497 u94 94),(R u105 Z2199 105)⟩,⟨⟨(R Z298 u86 86),Z3222,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z991,Z3782,Z991,Z991⟩,Z1637,(R Z2380 u109 109)⟩,⟨⟨Z472,Z3343,Z472,Z472⟩,⟨(R Z1170 u24 24),Z3885,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R (R Z1839 u40 40) u44 44) u52 52),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z633,Z3534,Z633,Z633⟩,(R u89 Z1382 89),Z2016⟩,⟨⟨(R u1 Z200 1),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z772 u80 80),Z3679,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u22 Z1520 22),(R Z2270 u124 124)⟩,⟨⟨Z318,Z3240,Z318,Z318⟩,⟨Z1036,Z3822,Z1036,Z1036⟩,Z1729,Z2401⟩,⟨⟨Z500,Z3394,Z500,Z500⟩,Z1198,Z1871,(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2839,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z678,Z3575,Z678,Z678⟩,Z1411,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u65 Z237 65),(R Z3128 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z924,Z3719,Z924,Z924⟩,Z1571,Z2332⟩,⟨⟨Z341,Z3299,Z341,Z341⟩,⟨Z1082,Z3852,Z1082,Z1082⟩,Z1758,(R Z2429 u109 109)⟩,⟨⟨Z529,Z3433,Z529,Z529⟩,(R Z1251 u86 86),Z1907,Z2705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2751,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z586 u16 16),Z3465,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1298 25),(R Z1950 u40 40)⟩,⟨⟨Z161,Z2964,Z161,Z161⟩,⟨(R (R Z720 u80 80) u94 94),Z3620,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u25 Z1459 25),(R u105 Z2153 105)⟩,⟨⟨(R u22 Z267 22),(R Z3179 u64 64),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z968,Z3762,Z968,Z968⟩,Z1599,Z2368⟩,⟨⟨Z382,Z3327,Z382,Z382⟩,⟨(R (R u22 Z1121 22) u24 24),Z3873,(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,Z1797,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2802,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z613 u80 80),Z3512,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u25 Z1354 25),Z1994⟩,⟨⟨Z183,Z3017,Z183,Z183⟩,⟨(R Z748 u16 16),Z3660,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u22 Z1508 22),(R u105 Z2209 105)⟩,⟨⟨Z303,Z3226,Z303,Z303⟩,⟨(R Z1010 u24 24),Z3789,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R (R Z1653 u80 80) u94 94),Z2386⟩,⟨⟨Z476,Z3352,Z476,Z476⟩,⟨Z1174,Z3897,Z1174,Z1174⟩,(R (R (R Z1843 u40 40) u44 44) u52 52),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2822,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z641 u9 9),Z3540,(R Z641 u9 9),(R Z641 u9 9)⟩,Z1399,Z2020⟩,⟨⟨(R u1 Z207 1),(R (R u60 (R (R Z3077 u44 44) u52 52) 60) u64 64),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z776,Z3684,Z776,Z776⟩,Z1556,(R u41 Z2281 41)⟩,⟨⟨Z322,Z3252,Z322,Z322⟩,⟨(R Z1040 u116 116),Z3827,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z1733 u33 33),Z2405⟩,⟨⟨Z504,Z3412,Z504,Z504⟩,Z1233,Z1879,(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z141,(R (R (R Z2863 u24 24) u40 40) u52 52),Z141,Z141⟩,⟨Z688,Z3589,Z688,Z688⟩,Z1425,(R u41 Z2122 41)⟩,⟨⟨Z247,Z3135,Z247,Z247⟩,⟨(R (R Z932 u81 81) u86 86),Z3735,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,Z1579,Z2339⟩,⟨⟨Z345,Z3306,Z345,Z345⟩,⟨(R (R Z1093 u81 81) u86 86),Z3857,(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,Z1765,Z2435⟩,⟨⟨(R Z536 u9 9),Z3439,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1261 25),(R (R Z1923 u97 97) u109 109),(R u113 Z2724 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2755,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z590 u16 16) u44 44),Z3493,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u89 Z1318 89),Z1968⟩,⟨⟨Z165,Z2991,Z165,Z165⟩,⟨Z735,Z3639,Z735,Z735⟩,(R u25 Z1466 25),(R u41 Z2182 41)⟩,⟨⟨Z282,(R Z3184 u64 64),Z282,Z282⟩,⟨Z972,Z3767,Z972,Z972⟩,Z1606,Z2372⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3332,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1162,Z3877,Z1162,Z1162⟩,Z1801,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z618,Z3522,Z618,Z618⟩,Z1366,(R Z1998 u40 40)⟩,⟨⟨Z187,Z3043,Z187,Z187⟩,⟨Z763,Z3666,Z763,Z763⟩,Z1512,Z2221⟩,⟨⟨Z307,Z3230,Z307,Z307⟩,⟨(R (R Z1015 u24 24) u52 52),Z3803,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,(R Z1657 u80 80),Z2390⟩,⟨⟨(R Z480 u9 9),Z3363,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1182,Z3904,Z1182,Z1182⟩,Z1853,(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z113,Z2829,Z113,Z113⟩,⟨Z647,Z3555,Z647,Z647⟩,(R u60 Z1403 60),(R Z2024 u104 104)⟩,⟨⟨Z218,Z3108,Z218,Z218⟩,⟨(R u22 Z896 22),Z3699,(R u22 Z896 22),(R u22 Z896 22)⟩,Z1560,(R u41 Z2288 41)⟩,⟨⟨Z330,Z3260,Z330,Z330⟩,⟨(R u22 Z1045 22),Z3831,(R u22 Z1045 22),(R u22 Z1045 22)⟩,Z1750,Z2415⟩,⟨⟨(R Z509 u73 73),Z3420,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1237,Z1887,(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z149,Z2875,Z149,Z149⟩,⟨(R Z692 u16 16),Z3601,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1432,(R u41 Z2126 41)⟩,⟨⟨(R u22 Z255 22),(R (R Z3154 u109 109) u121 121),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z942,Z3745,Z942,Z942⟩,Z1584,Z2343⟩,⟨⟨Z349,(R Z3313 u124 124),Z349,Z349⟩,⟨(R u22 Z1103 22),Z3861,(R u22 Z1103 22),(R u22 Z1103 22)⟩,Z1773,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z545,Z3446,Z545,Z545⟩,(R u89 Z1277 89),Z1931,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2791,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z595,Z3500,Z595,Z595⟩,(R Z1340 u94 94),(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z175,Z2999,Z175,Z175⟩,⟨Z740,Z3647,Z740,Z740⟩,(R u89 Z1486 89),(R u41 Z2186 41)⟩,⟨⟨Z291,(R (R Z3208 u94 94) u118 118),Z291,Z291⟩,⟨(R Z984 u81 81),Z3774,(R Z984 u81 81),(R Z984 u81 81)⟩,(R (R Z1629 u16 16) u64 64),(R Z2376 u109 109)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3338,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1166,Z3881,Z1166,Z1166⟩,(R Z1815 u97 97),(R u49 Z2527 49)⟩⟩,⟨⟨⟨Z87,Z2813,Z87,Z87⟩,⟨Z626,Z3528,Z626,Z626⟩,(R u89 Z1371 89),(R Z2002 u40 40)⟩,⟨⟨Z191,(R (R Z3047 u121 121) u124 124),Z191,Z191⟩,⟨Z767,Z3672,Z767,Z767⟩,Z1516,Z2260⟩,⟨⟨Z314,(R Z3234 u64 64),Z314,Z314⟩,⟨Z1021,Z3809,Z1021,Z1021⟩,Z1724,Z2397⟩,⟨⟨Z496,Z3384,Z496,Z496⟩,⟨Z1193,Z3910,Z1193,Z1193⟩,(R (R Z1867 u104 104) u116 116),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3561,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u60 Z1407 60),(R Z2028 u104 104)⟩,⟨⟨(R u65 Z227 65),Z3119,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z901 22),Z3706,(R u22 Z901 22),(R u22 Z901 22)⟩,Z1567,(R u41 Z2295 41)⟩,⟨⟨Z334,Z3292,Z334,Z334⟩,⟨(R u22 Z1052 22),Z3847,(R u22 Z1052 22),(R u22 Z1052 22)⟩,Z1754,Z2425⟩,⟨⟨Z518,Z3427,Z518,Z518⟩,Z1247,(R Z1896 u33 33),(R u49 Z2694 49)⟩⟩,⟨⟨⟨Z153,(R (R (R Z2892 u104 104) u116 116) u118 118),Z153,Z153⟩,⟨Z696,Z3611,Z696,Z696⟩,(R Z1444 u124 124),(R u105 Z2145 105)⟩,⟨⟨(R u22 Z259 22),Z3164,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z946,Z3753,Z946,Z946⟩,Z1588,Z2347⟩,⟨⟨Z353,Z3319,Z353,Z353⟩,⟨(R u22 Z1113 22),Z3865,(R u22 Z1113 22),(R u22 Z1113 22)⟩,Z1784,Z2467⟩,⟨⟨Z556,Z3452,Z556,Z556⟩,(R u25 Z1290 25),Z1941,(R u22 Z2743 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2748,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z567,Z3460,Z567,Z567⟩,(R u25 Z1295 25),(R Z1947 u40 40)⟩,⟨⟨Z158,(R u60 Z2960 60),Z158,Z158⟩,⟨Z715,Z3617,Z715,Z715⟩,(R u25 Z1453 25),(R u105 Z2150 105)⟩,⟨⟨(R u22 Z264 22),Z3176,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z960 u17 17),Z3759,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1596,Z2354⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3324,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R (R u22 Z1118 22) u24 24),Z3870,(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,(R Z1789 u33 33),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨⟨Z61,Z2796,Z61,Z61⟩,⟨Z606,Z3508,Z606,Z606⟩,(R u25 Z1345 25),Z1991⟩,⟨⟨Z180,(R u60 Z3008 60),Z180,Z180⟩,⟨(R Z745 u16 16),Z3654,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u22 Z1502 22),(R u105 Z2200 105)⟩,⟨⟨(R Z299 u86 86),Z3223,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z992,Z3783,Z992,Z992⟩,Z1639,Z2382⟩,⟨⟨Z473,Z3345,Z473,Z473⟩,⟨(R Z1171 u24 24),Z3886,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R Z1840 u40 40) u44 44),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2819,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z634,Z3536,Z634,Z634⟩,(R u89 Z1383 89),Z2017⟩,⟨⟨(R u1 Z201 1),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z773 u80 80),Z3680,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1523,(R Z2272 u124 124)⟩,⟨⟨Z319,Z3245,Z319,Z319⟩,⟨(R Z1037 u116 116),Z3823,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1730,Z2402⟩,⟨⟨Z501,Z3395,Z501,Z501⟩,Z1199,Z1873,(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2840,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z679,Z3577,Z679,Z679⟩,(R u60 Z1412 60),(R u105 Z2101 105)⟩,⟨⟨(R u65 Z238 65),(R Z3130 u57 57),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z925,Z3722,Z925,Z925⟩,Z1572,Z2333⟩,⟨⟨Z342,Z3300,Z342,Z342⟩,⟨Z1083,Z3854,Z1083,Z1083⟩,(R Z1760 u97 97),(R Z2430 u109 109)⟩,⟨⟨Z530,Z3434,Z530,Z530⟩,(R Z1253 u86 86),Z1913,(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u22 Z2752 22),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R Z587 u16 16) u44 44),Z3467,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1314,Z1955⟩,⟨⟨Z162,(R Z2971 u57 57),Z162,Z162⟩,⟨(R (R Z721 u80 80) u94 94),Z3632,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u25 Z1460 25),Z2169⟩,⟨⟨Z269,(R Z3180 u64 64),Z269,Z269⟩,⟨Z969,Z3763,Z969,Z969⟩,Z1601,Z2369⟩,⟨⟨Z385,Z3328,Z385,Z385⟩,⟨Z1148,Z3874,Z1148,Z1148⟩,Z1798,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2803,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z614 u80 80),Z3514,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u25 Z1355 25),Z1995⟩,⟨⟨Z184,Z3018,Z184,Z184⟩,⟨(R Z749 u16 16),Z3661,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u22 Z1509 22),(R u105 Z2210 105)⟩,⟨⟨Z304,Z3227,Z304,Z304⟩,⟨(R (R Z1011 u24 24) u52 52),Z3791,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R Z1654 u94 94),Z2387⟩,⟨⟨Z477,Z3355,Z477,Z477⟩,⟨Z1179,Z3898,Z1179,Z1179⟩,(R (R (R Z1844 u40 40) u44 44) u52 52),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z643 u9 9),Z3542,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1400,Z2021⟩,⟨⟨(R u1 Z211 1),(R (R u60 (R (R Z3078 u44 44) u52 52) 60) u64 64),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z883,Z3686,Z883,Z883⟩,Z1557,(R u41 Z2282 41)⟩,⟨⟨Z326,Z3253,Z326,Z326⟩,⟨(R Z1041 u116 116),Z3828,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R Z1736 u33 33),Z2408⟩,⟨⟨Z505,Z3413,Z505,Z505⟩,Z1234,Z1880,(R Z2626 u116 116)⟩⟩,⟨⟨⟨Z146,(R (R (R Z2864 u24 24) u40 40) u64 64),Z146,Z146⟩,⟨Z689,Z3591,Z689,Z689⟩,Z1426,(R u41 Z2123 41)⟩,⟨⟨Z249,Z3140,Z249,Z249⟩,⟨(R (R Z934 u81 81) u86 86),Z3741,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,Z1581,Z2340⟩,⟨⟨Z346,Z3310,Z346,Z346⟩,⟨(R u22 Z1100 22),Z3858,(R u22 Z1100 22),(R u22 Z1100 22)⟩,Z1770,(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨(R Z538 u9 9),Z3441,(R Z538 u9 9),(R Z538 u9 9)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1924,(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2787,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z591 u16 16) u44 44),Z3495,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u89 Z1322 89),(R (R Z1971 u104 104) u118 118)⟩,⟨⟨Z172,Z2992,Z172,Z172⟩,⟨Z737,Z3641,Z737,Z737⟩,Z1471,(R u41 Z2183 41)⟩,⟨⟨Z284,Z3185,Z284,Z284⟩,⟨Z979,Z3769,Z979,Z979⟩,Z1607,Z2373⟩,⟨⟨(R Z402 u104 104),Z3333,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1163,Z3878,Z1163,Z1163⟩,Z1808,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2807,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z620,Z3524,Z620,Z620⟩,(R u89 Z1368 89),(R Z1999 u40 40)⟩,⟨⟨Z188,Z3044,Z188,Z188⟩,⟨Z764,Z3668,Z764,Z764⟩,Z1513,Z2254⟩,⟨⟨Z308,Z3231,Z308,Z308⟩,⟨Z1017,Z3805,Z1017,Z1017⟩,(R (R Z1658 u80 80) u94 94),Z2391⟩,⟨⟨(R Z482 u9 9),Z3368,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1183,Z3907,Z1183,Z1183⟩,Z1859,(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z652,Z3557,Z652,Z652⟩,(R u60 Z1404 60),(R Z2025 u104 104)⟩,⟨⟨(R u65 Z221 65),Z3109,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z897,Z3701,Z897,Z897⟩,Z1561,(R u41 Z2289 41)⟩,⟨⟨Z331,Z3261,Z331,Z331⟩,⟨(R u22 Z1046 22),Z3832,(R u22 Z1046 22),(R u22 Z1046 22)⟩,Z1751,Z2416⟩,⟨⟨(R Z510 u73 73),Z3422,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1244,Z1891,(R u49 Z2687 49)⟩⟩,⟨⟨⟨Z150,(R (R (R Z2887 u104 104) u116 116) u118 118),Z150,Z150⟩,⟨(R Z693 u16 16),Z3608,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1434,(R u41 Z2127 41)⟩,⟨⟨Z256,(R (R Z3156 u109 109) u121 121),Z256,Z256⟩,⟨Z943,Z3746,Z943,Z943⟩,Z1585,Z2344⟩,⟨⟨Z350,(R Z3316 u124 124),Z350,Z350⟩,⟨(R u22 Z1104 22),Z3862,(R u22 Z1104 22),(R u22 Z1104 22)⟩,Z1774,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z547,Z3447,Z547,Z547⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1932,Z2737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2792,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z599,Z3501,Z599,Z599⟩,Z1341,(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z176,(R u60 Z3004 60),Z176,Z176⟩,⟨Z741,Z3649,Z741,Z741⟩,(R u89 Z1490 89),(R Z2195 u44 44)⟩,⟨⟨(R Z294 u86 86),(R (R Z3209 u94 94) u118 118),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z986 u81 81),Z3776,(R Z986 u81 81),(R Z986 u81 81)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z2377 u109 109)⟩,⟨⟨Z459,Z3339,Z459,Z459⟩,⟨Z1167,Z3882,Z1167,Z1167⟩,(R Z1817 u97 97),(R u49 Z2528 49)⟩⟩,⟨⟨⟨Z88,Z2815,Z88,Z88⟩,⟨Z627,Z3530,Z627,Z627⟩,(R u89 Z1378 89),Z2003⟩,⟨⟨Z194,(R (R Z3048 u121 121) u124 124),Z194,Z194⟩,⟨Z768,Z3674,Z768,Z768⟩,(R u22 Z1517 22),Z2262⟩,⟨⟨Z315,(R Z3235 u64 64),Z315,Z315⟩,⟨Z1023,Z3813,Z1023,Z1023⟩,Z1725,Z2398⟩,⟨⟨Z497,Z3385,Z497,Z497⟩,⟨Z1195,Z3911,Z1195,Z1195⟩,(R Z1868 u116 116),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2834,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3564,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,Z1408,(R u41 Z2085 41)⟩,⟨⟨(R u65 Z231 65),Z3120,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z902 22),Z3708,(R u22 Z902 22),(R u22 Z902 22)⟩,Z1568,Z2300⟩,⟨⟨Z335,Z3293,Z335,Z335⟩,⟨Z1056,Z3848,Z1056,Z1056⟩,Z1755,Z2426⟩,⟨⟨Z519,Z3428,Z519,Z519⟩,(R Z1248 u86 86),(R Z1897 u33 33),(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z154,Z2946,Z154,Z154⟩,⟨(R Z697 u16 16),Z3613,(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1445 u124 124),(R u105 Z2146 105)⟩,⟨⟨Z260,Z3165,Z260,Z260⟩,⟨Z953,Z3755,Z953,Z953⟩,Z1589,Z2348⟩,⟨⟨Z354,Z3320,Z354,Z354⟩,⟨(R u22 Z1114 22),Z3866,(R u22 Z1114 22),(R u22 Z1114 22)⟩,Z1785,Z2473⟩,⟨⟨Z557,Z3454,Z557,Z557⟩,(R u25 Z1291 25),Z1942,(R u22 Z2744 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700462 ok700462)
