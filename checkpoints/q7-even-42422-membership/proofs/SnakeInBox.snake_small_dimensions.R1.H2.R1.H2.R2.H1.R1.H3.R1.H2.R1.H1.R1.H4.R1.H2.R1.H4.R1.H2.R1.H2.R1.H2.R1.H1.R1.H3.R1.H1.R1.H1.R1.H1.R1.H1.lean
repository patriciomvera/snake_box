import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s700557 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66527500738601) (lf 57349) (lf 57349)) (node (lf 119307280507017) (lf 3293443) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318524493969) (lf 1179664) (lf 97318524493969) (lf 97318524493969)) (lf 7969930299079227113608)) (node (node (lf 22541666164741) (lf 17114718443) (lf 22541666164741) (lf 22541666164741)) (node (lf 105014031999119) (lf 3309861) (lf 105014031999119) (lf 105014031999119)) (lf 12819292327) (lf 14027432137)) (node (node (lf 9887797121270329483268) (lf 66528440295513) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127005338443943) (lf 3293509) (lf 127005338443943) (lf 127005338443943)) (lf 16845856939) (lf 136904298930329)) (node (node (lf 114909770817673) (lf 69827243729007) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538124898341) (lf 3539301) (lf 33538124898341) (lf 33538124898341)) (lf 106115288670369) (lf 141302345474257))) (node (node (node (lf 2483200005) (lf 7449960491) (lf 2483200005) (lf 2483200005)) (node (lf 1269787) (lf 3178761) (lf 1269787) (lf 1269787)) (lf 8855301943827497320616) (lf 15772246155)) (node (node (lf 84122371432581) (lf 141303419363537) (lf 84122371432581) (lf 84122371432581)) (node (lf 106113677910161) (lf 3326251) (lf 106113677910161) (lf 106113677910161)) (lf 66524816023605) (lf 123709085524113)) (node (node (lf 13758734477) (lf 141303956283609) (lf 13758734477) (lf 13758734477)) (node (lf 57727112241161) (lf 3293515) (lf 57727112241161) (lf 57727112241161)) (lf 69823350956091) (lf 1126021967398912154)) (node (node (lf 10268876933) (lf 141304358953183) (lf 10268876933) (lf 10268876933)) (node (lf 97318390292621) (lf 3342703) (lf 97318390292621) (lf 97318390292621)) (lf 55530236715013) (lf 1925349))) (node (node (node (lf 1006706695) (lf 68726792478765) (lf 1006706695) (lf 1006706695)) (node (lf 14832378011) (lf 3457297) (lf 14832378011) (lf 14832378011)) (lf 3825639445) (lf 121509793849541)) (node (node (lf 1812045835) (lf 68727329300565) (lf 1812045835) (lf 1812045835)) (node (lf 24741763391493) (lf 3309875) (lf 24741763391493) (lf 24741763391493)) (lf 136901614297257) (lf 102762974726248130400518164)) (node (node (lf 87420906365063) (lf 1702429936633856058) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318121808009) (lf 3539287) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405471) (lf 16980353229)) (node (node (lf 10256777044238889312262) (lf 141304359002337) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11142112669538808283150) (lf 3228023) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 47833655336967) (lf 16443547813))) (node (node (node (lf 11208351879) (lf 69826572574823) (lf 11208351879) (lf 11208351879)) (node (lf 34636696838159) (lf 3424537) (lf 34636696838159) (lf 34636696838159)) (lf 1499191) (lf 14027382927)) (node (node (lf 13624270987) (lf 69827109511223) (lf 13624270987) (lf 13624270987)) (node (lf 125905692565637) (lf 3277117) (lf 125905692565637) (lf 125905692565637)) (lf 1531963) (lf 66526426882121)) (node (node (lf 1224988445433233416) (lf 68727329366109) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994736881380184383498) (lf 3408225) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 9371810785588751548590) (lf 1826975)) (node (node (lf 48929945329673) (lf 141303956119745) (lf 48929945329673) (lf 48929945329673)) (node (lf 131403384971431) (lf 3277179) (lf 131403384971431) (lf 131403384971431)) (lf 48933166948361) (lf 16040911047)))) (node (node (node (node (lf 1106053) (lf 62129453998121) (lf 1106053) (lf 1106053)) (node (lf 119307817394325) (lf 3391749) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030849681) (lf 1409068) (lf 132503030849681) (lf 132503030849681)) (lf 972891882211803272)) (node (node (lf 40133852274697) (lf 140203773452463) (lf 40133852274697) (lf 40133852274697)) (node (lf 8191075032088930599054) (lf 3227943) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 16577388711) (lf 15101206729)) (node (node (lf 11610988683) (lf 66528306077753) (lf 11610988683) (lf 11610988683)) (node (lf 100617059360903) (lf 3227975) (lf 100617059360903) (lf 100617059360903)) (lf 68723839311931) (lf 136354476007576)) (node (node (lf 7674638247921714299016) (lf 69827243663423) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 59927477723179) (lf 3211625) (lf 59927477723179) (lf 59927477723179)) (lf 869299194036617376) (lf 141302345375905))) (node (node (node (lf 9463472261) (lf 109412288176133265261412394) (lf 9463472261) (lf 9463472261)) (node (lf 155035032076315) (lf 3391755) (lf 155035032076315) (lf 155035032076315)) (lf 8855301943827363070096) (lf 51132458688525)) (node (node (lf 110511187370117) (lf 140753663541424) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953329817) (lf 3506477) (lf 12953329817) (lf 12953329817)) (lf 35737953443865) (lf 712789)) (node (node (lf 25839664226315) (lf 1153058410315284696) (lf 25839664226315) (lf 25839664226315)) (node (lf 57728185999369) (lf 3490125) (lf 57728185999369) (lf 57728185999369)) (lf 35738356146207) (lf 68725987057741)) (node (node (lf 98966248267908) (lf 140204578889919) (lf 98966248267908) (lf 98966248267908)) (node (lf 792728653582860428) (lf 3457393) (lf 792728653582860428) (lf 792728653582860428)) (lf 55531042021381) (lf 7315726437))) (node (node (node (lf 1543626759) (lf 62129722662957) (lf 1543626759) (lf 1543626759)) (node (lf 10805747853) (lf 3195157) (lf 10805747853) (lf 10805747853)) (lf 7852236853) (lf 990906280989769924)) (node (node (lf 2885804043) (lf 13724936101521842143284) (lf 2885804043) (lf 2885804043)) (node (lf 55528357404677) (lf 3359031) (lf 55528357404677) (lf 55528357404677)) (lf 136902151184565) (lf 5973401623)) (node (node (lf 10671497359) (lf 16980599019) (lf 10671497359) (lf 10671497359)) (node (lf 792726454291169416) (lf 3195229) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200686117047) (lf 69825498701855)) (node (node (lf 100615582834823) (lf 141304358969537) (lf 100615582834823) (lf 100615582834823)) (node (lf 11142328850567594819598) (lf 3342711) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 12027736550504451858438) (lf 7449944167))) (node (node (node (lf 13356032135) (lf 69826438291503) (lf 13356032135) (lf 13356032135)) (node (lf 10551816850382935736334) (lf 3162395) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 7986421815) (lf 13624729743)) (node (node (lf 7453250302387237781643) (lf 13798732086666477748310) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1368103) (lf 3309887) (lf 1368103) (lf 1368103)) (lf 8254890043) (lf 66526963769429)) (node (node (lf 149534722342920) (lf 14020088513050675347548) (lf 149534722342920) (lf 149534722342920)) (node (lf 129204361732267) (lf 3514795) (lf 129204361732267) (lf 129204361732267)) (lf 35738356260921) (lf 53332690051161)) (node (node (lf 10330573011789929414664) (lf 9482770506747171569856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 131403384938639) (lf 3416479) (lf 131403384938639) (lf 131403384938639)) (lf 12101460469257547055112) (lf 15503777959)))) (node (node (node (node (lf 1089541) (lf 108807751456828358694338600) (lf 1089541) (lf 1089541)) (node (lf 101715631349897) (lf 3457285) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751766673) (lf 1671244) (lf 106114751766673) (lf 106114751766673)) (lf 181424519471114)) (node (node (lf 79791760533807327459983364) (lf 1974385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8191210140077751713934) (lf 3408169) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35737953558569) (lf 15101206673)) (node (node (lf 95117487743109) (lf 13872496543863466164280) (lf 95117487743109) (lf 95117487743109)) (node (lf 1035927981128999046) (lf 3408201) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 68723839311917) (lf 2056413)) (node (node (lf 1220629) (lf 69826975096895) (lf 1220629) (lf 1220629)) (node (lf 59927477723149) (lf 3391851) (lf 59927477723149) (lf 59927477723149)) (lf 9445602264933327044768) (lf 9445746397716005126304))) (node (node (node (lf 10000375941) (lf 16846250187) (lf 10000375941) (lf 10000375941)) (node (lf 1302683) (lf 3211535) (lf 1302683) (lf 1302683)) (lf 168229171806260) (lf 59928551661581)) (node (node (lf 110512261177481) (lf 140753663295664) (lf 110512261177481) (lf 110512261177481)) (node (lf 15101075617) (lf 3440943) (lf 15101075617) (lf 15101075617)) (lf 94298575369917379513745432) (lf 7852466261)) (node (node (lf 25840603750411) (lf 1153058410315055288) (lf 25840603750411) (lf 25840603750411)) (node (lf 10920940896786378440712) (lf 3227987) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 69823216705583) (lf 15101305037)) (node (node (lf 47830836387863) (lf 9445881521099734106334) (lf 47830836387863) (lf 47830836387863)) (node (lf 1433647) (lf 3178869) (lf 1433647) (lf 1433647)) (lf 112713432342661) (lf 7852630117))) (node (node (node (lf 4764917767) (lf 68726792429645) (lf 4764917767) (lf 4764917767)) (node (lf 990879889287708812) (lf 3326229) (lf 990879889287708812) (lf 990879889287708812)) (lf 93091568025198314593222676) (lf 990904631520952460)) (node (node (lf 5033517067) (lf 139104664461493) (lf 5033517067) (lf 5033517067)) (node (lf 99517413531813) (lf 3522871) (lf 99517413531813) (lf 99517413531813)) (lf 106115288604825) (lf 7986667591)) (node (node (lf 11745222795) (lf 1144052860663447738) (lf 11745222795) (lf 11745222795)) (node (lf 1400875) (lf 3342685) (lf 1400875) (lf 1400875)) (lf 105015911243935) (lf 1576329145188270110)) (node (node (lf 1253401) (lf 141304224751857) (lf 1253401) (lf 1253401)) (node (lf 97318524510351) (lf 3449251) (lf 97318524510351) (lf 97318524510351)) (lf 127007083520135) (lf 7986864231))) (node (node (node (lf 22541129293831) (lf 16175194347) (lf 22541129293831) (lf 22541129293831)) (node (lf 10551960982613777367054) (lf 3326235) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 3691307031) (lf 14966907023)) (node (node (lf 42334217674763) (lf 140204444672183) (lf 42334217674763) (lf 42334217674763)) (node (lf 30239321546759) (lf 3408193) (lf 30239321546759) (lf 30239321546759)) (lf 3959775259) (lf 66526426865689)) (node (node (lf 114908697059465) (lf 14020088509751603462204) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816082649227) (lf 3228003) (lf 102816082649227) (lf 102816082649227)) (lf 175926223028284) (lf 193520556818524)) (node (node (lf 10330573028832560971784) (lf 3162371) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8781505959783715651726) (lf 3539325) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12101532535098123517960) (lf 62129454243881)))) (node (node (node (node (lf 4630585349) (lf 7315742795) (lf 4630585349) (lf 4630585349)) (node (lf 7969822190145161576596) (lf 3358983) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132504104607913) (lf 2064508) (lf 132504104607913) (lf 132504104607913)) (lf 13758980235)) (node (node (lf 110510650499207) (lf 1657386792662171752) (lf 110510650499207) (lf 110510650499207)) (node (lf 15100813471) (lf 3522857) (lf 15100813471) (lf 15100813471)) (lf 66524279136297) (lf 132506252353741)) (node (node (lf 112711552868493) (lf 13872496542763149099064) (lf 112711552868493) (lf 112711552868493)) (node (lf 22542605918217) (lf 3539273) (lf 22542605918217) (lf 22542605918217)) (lf 11658900734477227950124) (lf 1826971)) (node (node (lf 1243022086067363844) (lf 14093884496544902398014) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 11068532865973856059404) (lf 3244399) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 55530505183301) (lf 876645))) (node (node (node (lf 13221666949) (lf 68727060930667) (lf 13221666949) (lf 13221666949)) (node (lf 102815008776331) (lf 3326223) (lf 102815008776331) (lf 102815008776331)) (lf 12483739828) (lf 12249124496039062568972)) (node (node (lf 7379454313395251101828) (lf 68727597867061) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 123708011454609) (lf 3162419) (lf 123708011454609) (lf 123708011454609)) (lf 106115288719529) (lf 6241820693)) (node (node (lf 9961448981879698046982) (lf 69827377979451) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 92919941079177) (lf 3391829) (lf 92919941079177) (lf 92919941079177)) (lf 69823216672799) (lf 2072797)) (node (node (lf 47830836371463) (lf 9445881518900173848766) (lf 47830836371463) (lf 47830836371463)) (node (lf 34637770711055) (lf 3309941) (lf 34637770711055) (lf 34637770711055)) (lf 125357748953220) (lf 7852564517))) (node (node (node (lf 10134560903) (lf 110016824868412175078228012) (lf 10134560903) (lf 10134560903)) (node (lf 120957017686156) (lf 3293463) (lf 120957017686156) (lf 120957017686156)) (lf 12148056213) (lf 16040730827)) (node (node (lf 11476770955) (lf 138554908639412) (lf 11476770955) (lf 11476770955)) (node (lf 125906229469349) (lf 3326265) (lf 125906229469349) (lf 125906229469349)) (lf 7084382990303170461848) (lf 1777753)) (node (node (lf 11745353871) (lf 68727732084797) (lf 11745353871) (lf 11745353871)) (node (lf 58827831877675) (lf 3293535) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833775) (lf 17114603743)) (node (node (lf 31337759301641) (lf 141304224686273) (lf 31337759301641) (lf 31337759301641)) (node (lf 131404458762415) (lf 3162491) (lf 131404458762415) (lf 131404458762415)) (lf 40136939708425) (lf 7986798631))) (node (node (node (lf 40134925950983) (lf 132507192058031) (lf 40134925950983) (lf 40134925950983)) (node (lf 87421577519247) (lf 3490079) (lf 87421577519247) (lf 87421577519247)) (lf 12819308727) (lf 1071971074081079438)) (node (node (lf 42334217674757) (lf 139654621749430) (lf 42334217674757) (lf 42334217674757)) (node (lf 10847144912192706764806) (lf 3522881) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12819325099) (lf 66526426767385)) (node (node (lf 114908697043081) (lf 140754468946140) (lf 114908697043081) (lf 114908697043081)) (node (lf 1053937981860438154) (lf 3375461) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 141300197744825) (lf 141302345490641)) (node (node (lf 119307280507029) (lf 3227907) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783085) (lf 3441023) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614601) (lf 66528037642341))))) (node (node (node (node (node (lf 90117) (lf 57731139051561) (lf 90117) (lf 90117)) (node (lf 119309428007063) (lf 3318163) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849705) (lf 1245208) (lf 132503030849705) (lf 132503030849705)) (lf 936859236700815496)) (node (node (lf 40133852209157) (lf 140203773485231) (lf 40133852209157) (lf 40133852209157)) (node (lf 122606218043535) (lf 3326245) (lf 122606218043535) (lf 122606218043535)) (lf 12819292311) (lf 15101206733)) (node (node (lf 9731940491) (lf 66528440295481) (lf 9731940491) (lf 9731940491)) (node (lf 100616656707719) (lf 3342661) (lf 100616656707719) (lf 100616656707719)) (lf 16845856923) (lf 136903761928345)) (node (node (lf 114910844559497) (lf 69827243728991) (lf 114910844559497) (lf 114910844559497)) (node (lf 24741897609229) (lf 3424615) (lf 24741897609229) (lf 24741897609229)) (lf 141300197695665) (lf 141302345441489))) (node (node (node (lf 4630683653) (lf 8255266891) (lf 4630683653) (lf 4630683653)) (node (lf 32437673615371) (lf 3211529) (lf 32437673615371) (lf 32437673615371)) (lf 8855234388183685070992) (lf 1679437)) (node (node (lf 92918464454789) (lf 141303419363505) (lf 92918464454789) (lf 92918464454789)) (node (lf 123705863954577) (lf 3391789) (lf 123705863954577) (lf 123705863954577)) (lf 31339638497305) (lf 132505178546321)) (node (node (lf 7527046280383705464964) (lf 141303956283577) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31338833158153) (lf 3342667) (lf 31338833158153) (lf 31338833158153)) (lf 35738356211759) (lf 1810525)) (node (node (lf 12147957909) (lf 141304358953151) (lf 12147957909) (lf 12147957909)) (node (lf 95119232770189) (lf 3375473) (lf 95119232770189) (lf 95119232770189)) (lf 55531042086981) (lf 1925351))) (node (node (node (lf 1543577607) (lf 59930564993069) (lf 1543577607) (lf 1543577607)) (node (lf 10403094669) (lf 3490065) (lf 10403094669) (lf 10403094669)) (lf 7852204085) (lf 112713566560397)) (node (node (lf 2885787659) (lf 68727329169461) (lf 2885787659) (lf 2885787659)) (node (lf 55528357437477) (lf 3326259) (lf 55528357437477) (lf 55528357437477)) (lf 136901614297241) (lf 6376071255)) (node (node (lf 96216999387271) (lf 140204713140459) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716705222793) (lf 3211609) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117051) (lf 1826911)) (node (node (lf 10256777044239291965446) (lf 141304359002305) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11142328850567594852390) (lf 3252619) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 56629748359175) (lf 15369543845))) (node (node (node (lf 13355835527) (lf 62129856897071) (lf 13355835527) (lf 13355835527)) (node (lf 52228882882575) (lf 3473689) (lf 52228882882575) (lf 52228882882575)) (lf 4228325431) (lf 16040845521)) (node (node (lf 11476885643) (lf 66528440279127) (lf 11476885643) (lf 11476885643)) (node (lf 125906229436549) (lf 3309885) (lf 125906229436549) (lf 125906229436549)) (lf 4228358203) (lf 48934106505241)) (node (node (lf 1224988445433233416) (lf 68727329366077) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994736881380318601226) (lf 3440993) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 9371810785588751548574) (lf 17114587295)) (node (node (lf 48932092846101) (lf 141303419248833) (lf 48932092846101) (lf 48932092846101)) (node (lf 131404458746027) (lf 3309947) (lf 131404458746027) (lf 131404458746027)) (lf 57729259970569) (lf 16040911015)))) (node (node (node (node (lf 1138821) (lf 66527500509225) (lf 1138821) (lf 1138821)) (node (lf 101715094446217) (lf 3416479) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751766697) (lf 1425454) (lf 106114751766697) (lf 106114751766697)) (lf 1663051)) (node (node (lf 40134926016521) (lf 16040911023) (lf 40134926016521) (lf 40134926016521)) (node (lf 8191210140627843104918) (lf 3260711) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16577388695) (lf 16174948553)) (node (node (lf 13758472331) (lf 66528305946681) (lf 13758472331) (lf 13758472331)) (node (lf 127005875364007) (lf 3260743) (lf 127005875364007) (lf 127005875364007)) (lf 68723570860077) (lf 136354006106264)) (node (node (lf 7674638256168252850316) (lf 69827243532351) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 59926403964941) (lf 3309929) (lf 59926403964941) (lf 59926403964941)) (lf 1153027620231119024) (lf 9445746397716005191888))) (node (node (node (lf 10000343173) (lf 16846282987) (lf 10000343173) (lf 10000343173)) (node (lf 155035032051722) (lf 3178765) (lf 155035032051722) (lf 155035032051722)) (lf 450613) (lf 59928551710733)) (node (node (lf 110512261111941) (lf 132507124760752) (lf 110512261111941) (lf 110512261111941)) (node (lf 15100813465) (lf 3522861) (lf 15100813465) (lf 15100813465)) (lf 66524816023593) (lf 22683500628)) (node (node (lf 17043571204103) (lf 1153058410315284664) (lf 17043571204103) (lf 17043571204103)) (node (lf 10920724715757726105608) (lf 3539277) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823350956079) (lf 68725718556749)) (node (node (lf 1237015) (lf 140204578824383) (lf 1237015) (lf 1237015)) (node (lf 96768634470540) (lf 3482023) (lf 96768634470540) (lf 96768634470540)) (lf 11953940565910847266820) (lf 7852597349))) (node (node (node (lf 2617368583) (lf 68727060930637) (lf 2617368583) (lf 2617368583)) (node (lf 14832377997) (lf 3227925) (lf 14832377997) (lf 14832377997)) (lf 3557072917) (lf 8117504253868195217548)) (node (node (lf 5033287691) (lf 139104933028069) (lf 5033287691) (lf 5033287691)) (node (lf 10773132750418941878276) (lf 3424567) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 101716973658265) (lf 6376054855)) (node (node (lf 11745239183) (lf 16980598971) (lf 11745239183) (lf 11745239183)) (node (lf 828755251310133384) (lf 3244381) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115691307167) (lf 69825364418591)) (node (node (lf 100615985488007) (lf 141304358904033) (lf 100615985488007) (lf 100615985488007)) (node (lf 91277957943849737030778894) (lf 3375481) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1468229559387742214) (lf 7986815079))) (node (node (node (lf 7305658333200028598407) (lf 13503584177088541573222) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10551960965571011592206) (lf 3244315) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 4228309031) (lf 16040845515)) (node (node (lf 1155085) (lf 13798705064517816729654) (lf 1155085) (lf 1155085)) (node (lf 30239724216359) (lf 3326271) (lf 30239724216359) (lf 30239724216359)) (lf 4228341803) (lf 53332287332377)) (node (node (lf 149534722326536) (lf 14020088513050675347516) (lf 149534722326536) (lf 149534722326536)) (node (lf 102815948431499) (lf 3539297) (lf 102815948431499) (lf 102815948431499)) (lf 1441187619047702584) (lf 1585320401457348696)) (node (node (lf 10330573028832560988180) (lf 9482770506746634698944) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7010555477762724118670) (lf 3441021) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12101532526851584983048) (lf 1108016365720617126)))) (node (node (node (node (lf 872488965) (lf 1925227) (lf 872488965) (lf 872488965)) (node (lf 119309428072601) (lf 3482023) (lf 119309428072601) (lf 119309428072601)) (node (lf 132504104607917) (lf 1835104) (lf 132504104607917) (lf 132504104607917)) (lf 181426532737034)) (node (node (lf 79791760605869319544422404) (lf 62129856946281) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10805829785) (lf 3424553) (lf 10805829785) (lf 10805829785)) (lf 35737953558553) (lf 16174948497)) (node (node (lf 112709673787525) (lf 13872496543863466033208) (lf 112709673787525) (lf 112709673787525)) (node (lf 1035927981531652230) (lf 3424585) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 68723570810925) (lf 1810587)) (node (node (lf 29138736029701) (lf 69826438225983) (lf 29138736029701) (lf 29138736029701)) (node (lf 11068316684945203691532) (lf 3457387) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1153027619828400288) (lf 9445746397715736690848))) (node (node (node (lf 11074117765) (lf 16846250155) (lf 11074117765) (lf 11074117765)) (node (lf 12550627467) (lf 3244303) (lf 12550627467) (lf 12550627467)) (lf 1499317) (lf 59929625468941)) (node (node (lf 110512261243017) (lf 2007157) (lf 110512261243017) (lf 110512261243017)) (node (lf 106113677861009) (lf 3457327) (lf 106113677861009) (lf 106113677861009)) (lf 94300641436780481776877608) (lf 5973385237)) (node (node (lf 25840603750407) (lf 1153058410180837560) (lf 25840603750407) (lf 25840603750407)) (node (lf 10920940896786378424328) (lf 3277139) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 69823216705567) (lf 16980386013)) (node (node (lf 30238247673863) (lf 9445881521099734106302) (lf 30238247673863) (lf 30238247673863)) (node (lf 25841409253391) (lf 3195253) (lf 25841409253391) (lf 25841409253391)) (lf 125907571875973) (lf 7315693637))) (node (node (node (lf 4765048839) (lf 68726792429613) (lf 4765048839) (lf 4765048839)) (node (lf 120957017735316) (lf 3162391) (lf 120957017735316) (lf 120957017735316)) (lf 12416622757) (lf 990906280989720716)) (node (node (lf 80396297311661228071944203) (lf 138555110105316) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 95119098552453) (lf 3178809) (lf 95119098552453) (lf 95119098552453)) (lf 136902151184553) (lf 5839052823)) (node (node (lf 96217938911367) (lf 2072701) (lf 96217938911367) (lf 96217938911367)) (node (lf 32438747504683) (lf 3211615) (lf 32438747504683) (lf 32438747504683)) (lf 140200551866543) (lf 1843423)) (node (node (lf 13745439023113) (lf 141304224751841) (lf 13745439023113) (lf 13745439023113)) (node (lf 131403519221931) (lf 3473785) (lf 131403519221931) (lf 131403519221931)) (lf 126457260597382) (lf 7449927751))) (node (node (node (lf 40133315338247) (lf 132507192090799) (lf 40133315338247) (lf 40133315338247)) (node (lf 86441664369572064459407374) (lf 3359007) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 7986405415) (lf 16040648847)) (node (node (lf 24740152582149) (lf 136905775440055) (lf 24740152582149) (lf 24740152582149)) (node (lf 30239724199943) (lf 3440961) (lf 30239724199943) (lf 30239724199943)) (lf 8254873643) (lf 66526963769417)) (node (node (lf 97317584773263) (lf 141304224768245) (lf 97317584773263) (lf 97317584773263)) (node (lf 129205167055019) (lf 3260771) (lf 129205167055019) (lf 129205167055019)) (lf 175926223028280) (lf 193520556818520)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (node (lf 8781505959783715618958) (lf 3359103) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 114912455614661) (lf 66527500755017)))) (node (node (node (node (lf 1409392645) (lf 7315742763) (lf 1409392645) (lf 1409392645)) (node (lf 7969822186296669536392) (lf 3383707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030800529) (lf 2080894) (lf 132503030800529) (lf 132503030800529)) (lf 15772262603)) (node (node (lf 92919001325703) (lf 202317723713644) (lf 92919001325703) (lf 92919001325703)) (node (lf 88521357598865) (lf 3244331) (lf 88521357598865) (lf 88521357598865)) (lf 66524279136281) (lf 123709085556881)) (node (node (lf 11610988677) (lf 141303956300021) (lf 11610988677) (lf 11610988677)) (node (lf 57727112241189) (lf 3195211) (lf 57727112241189) (lf 57727112241189)) (lf 1564735) (lf 2056395)) (node (node (lf 1243039678253408260) (lf 14093884496544365527102) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 90673421238057828838834188) (lf 3260783) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 42336097181701) (lf 876647))) (node (node (node (lf 13221798021) (lf 62129722712141) (lf 13221798021) (lf 13221798021)) (node (lf 12550660251) (lf 3375377) (lf 12550660251) (lf 12550660251)) (lf 1482805) (lf 12249124504285601153036)) (node (node (lf 7379454317793297612932) (lf 66528306045013) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8265006124671624741008) (lf 3195187) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115288719513) (lf 7852433477)) (node (node (lf 87420906365067) (lf 68727732002875) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716705222823) (lf 3359063) (lf 101716705222823) (lf 101716705222823)) (lf 69823216607263) (lf 139103322218701)) (node (node (lf 47832447049751) (lf 9408965512754617893054) (lf 47832447049751) (lf 47832447049751)) (node (lf 61027123585063) (lf 3342709) (lf 61027123585063) (lf 61027123585063)) (lf 125358017388676) (lf 6778560549))) (node (node (node (lf 11208302727) (lf 1957999) (lf 11208302727) (lf 11208302727)) (node (lf 1302559) (lf 3326231) (lf 1302559) (lf 1302559)) (lf 16443154597) (lf 14027415695)) (node (node (lf 13624254603) (lf 2023543) (lf 13624254603) (lf 13624254603)) (node (lf 125905424130181) (lf 3391803) (lf 125905424130181) (lf 125905424130181)) (lf 9150449853405433594024) (lf 53332287348809)) (node (node (lf 6420178585566483398790) (lf 68727732019293) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 58826892337163) (lf 3318163) (lf 58826892337163) (lf 58826892337163)) (lf 140200551833759) (lf 15101321375)) (node (node (lf 48929945346057) (lf 141304224555201) (lf 48929945346057) (lf 48929945346057)) (node (lf 131403519221903) (lf 3187075) (lf 131403519221903) (lf 131403519221903)) (lf 48933166964745) (lf 6912794663))) (node (node (node (lf 13745036271621) (lf 17114734831) (lf 13745036271621) (lf 13745036271621)) (node (lf 105014032031895) (lf 3522847) (lf 105014032031895) (lf 105014032031895)) (lf 12416639143) (lf 1071978771065159822)) (node (node (lf 9887652990688889487364) (lf 136356019617974) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10847144912193109417990) (lf 3547567) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12819325083) (lf 103972048106303450790821912)) (node (node (lf 97317584773261) (lf 139105000128732) (lf 97317584773261) (lf 97317584773261)) (node (lf 1053944578930204810) (lf 3391845) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 106115691323553) (lf 123709890961617)) (node (node (lf 88520954929289) (lf 3252619) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524526737) (lf 3473791) (lf 97318524526737) (lf 97318524526737)) (lf 119310502125705) (lf 62129454227529))))) (node (node (node (node (node (lf 90119) (lf 66528037642313) (lf 90119) (lf 90119)) (node (lf 88520954912905) (lf 3326211) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783057) (lf 1294366) (lf 106114751783057) (lf 106114751783057)) (lf 972888033719779464)) (node (node (lf 40134925950981) (lf 16040943791) (lf 40134925950981) (lf 40134925950981)) (node (lf 122608365592727) (lf 3162407) (lf 122608365592727) (lf 122608365592727)) (lf 16577454263) (lf 16174948557)) (node (node (lf 95117487743115) (lf 66528440164409) (lf 95117487743115) (lf 95117487743115)) (node (lf 127005875314855) (lf 3162439) (lf 127005875314855) (lf 127005875314855)) (lf 1126004372998013082) (lf 136354476007624)) (node (node (lf 6493974569610265067656) (lf 69827243728959) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 59926403964965) (lf 3539303) (lf 59926403964965) (lf 59926403964965)) (lf 141300197695649) (lf 123709622460577))) (node (node (node (lf 4630814725) (lf 8255266859) (lf 4630814725) (lf 4630814725)) (node (lf 1270046982769172490) (lf 3260681) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 8855301943827497320592) (lf 51132458688581)) (node (node (lf 110510650499205) (lf 141303419117745) (lf 110510650499205) (lf 110510650499205)) (node (lf 123708011454623) (lf 3440941) (lf 123708011454623) (lf 123708011454623)) (lf 66524279119913) (lf 132506252353681)) (node (node (lf 1171471) (lf 136905641107641) (lf 1171471) (lf 1171471)) (node (lf 57728185999397) (lf 3391821) (lf 57728185999397) (lf 57728185999397)) (lf 35738356211743) (lf 53332555767885)) (node (node (lf 99516071190661) (lf 141304358887615) (lf 99516071190661) (lf 99516071190661)) (node (lf 792728653582860428) (lf 3408241) (lf 792728653582860428) (lf 792728653582860428)) (lf 46734412128261) (lf 15705358564))) (node (node (node (lf 2617319431) (lf 68727060930661) (lf 2617319431) (lf 2617319431)) (node (lf 14832328853) (lf 3522833) (lf 14832328853) (lf 14832328853)) (lf 4094074917) (lf 114912724033677)) (node (node (lf 5033271307) (lf 13724936103172250435636) (lf 5033271307) (lf 5033271307)) (node (lf 55528894308389) (lf 3391797) (lf 55528894308389) (lf 55528894308389)) (lf 106115288703145) (lf 5973401671)) (node (node (lf 9731956871) (lf 17114833147) (lf 9731956871) (lf 9731956871)) (node (lf 6789194545579406164104) (lf 3277145) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372719) (lf 69825498701911)) (node (node (lf 87421443301511) (lf 141304358969585) (lf 87421443301511) (lf 87421443301511)) (node (lf 11142328842320922066958) (lf 3277175) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1468229559387750471) (lf 134155788124324))) (node (node (node (lf 11208417415) (lf 69826572574767) (lf 11208417415) (lf 11208417415)) (node (lf 52231030431767) (lf 3490073) (lf 52231030431767) (lf 52231030431767)) (lf 3825655847) (lf 16040730767)) (node (node (lf 13624369291) (lf 69826975162423) (lf 13624369291) (lf 13624369291)) (node (lf 1026919682362613892) (lf 3326269) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4094124075) (lf 66526426882073)) (node (node (lf 1224988445433233416) (lf 68727329235005) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816082665643) (lf 3473761) (lf 102816082665643) (lf 102816082665643)) (lf 9371806279240076607646) (lf 17114587295)) (node (node (lf 48932092846089) (lf 9482770506747171700960) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015105872015) (lf 3342715) (lf 105015105872015) (lf 105015105872015)) (lf 57730333745161) (lf 16577781959)))) (node (node (node (node (lf 1138823) (lf 108807751488355205487820840) (lf 1138823) (lf 1138823)) (node (lf 119307280490633) (lf 3424517) (lf 119307280490633) (lf 119307280490633)) (node (lf 97318390276241) (lf 1572928) (lf 97318390276241) (lf 97318390276241)) (lf 58829040082955)) (node (node (lf 40134926082057) (lf 17114718383) (lf 40134926082057) (lf 40134926082057)) (node (lf 8191210140627843104910) (lf 3309863) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9076653869361651826838) (lf 14027399313)) (node (node (lf 112711552835723) (lf 66527500640313) (lf 112711552835723) (lf 112711552835723)) (node (lf 127005338427527) (lf 3293511) (lf 127005338427527) (lf 127005338427527)) (lf 35738221977645) (lf 1827037)) (node (node (lf 7674638256168252850312) (lf 69826975227999) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33538124849165) (lf 3342697) (lf 33538124849165) (lf 33538124849165)) (lf 1153027620231119008) (lf 8302034753247350751392))) (node (node (node (lf 11074084997) (lf 16040943819) (lf 11074084997) (lf 11074084997)) (node (lf 10671579275) (lf 3244301) (lf 10671579275) (lf 10671579275)) (lf 483381) (lf 59929625468997)) (node (node (lf 92919001391241) (lf 1153054011731607728) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953329809) (lf 3359023) (lf 12953329809) (lf 12953329809)) (lf 66524816023577) (lf 6241853525)) (node (node (lf 25839664226311) (lf 9445854497302812229816) (lf 25839664226311) (lf 25839664226311)) (node (lf 10920940896786378440740) (lf 3162451) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 69823350956063) (lf 1567320846489067604)) (node (node (lf 17044108140551) (lf 140204310388927) (lf 17044108140551) (lf 17044108140551)) (node (lf 95119165653132) (lf 3506545) (lf 95119165653132) (lf 95119165653132)) (lf 11953940565911115702276) (lf 7047258181))) (node (node (node (lf 4764852231) (lf 68727060930605) (lf 4764852231) (lf 4764852231)) (node (lf 14832279693) (lf 3277077) (lf 14832279693) (lf 14832279693)) (lf 7852171301) (lf 936861435992506508)) (node (node (lf 2885902347) (lf 139104933028021) (lf 2885902347) (lf 2885902347)) (node (lf 10773348927599102173188) (lf 3473719) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 136901614280873) (lf 7986733143)) (node (node (lf 96217938911371) (lf 17114816747) (lf 96217938911371) (lf 96217938911371)) (node (lf 828759099802173576) (lf 3277149) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200686117039) (lf 1576329145255452758)) (node (node (lf 100065759912070) (lf 141304358904001) (lf 100065759912070) (lf 100065759912070)) (node (lf 97318524510375) (lf 3408249) (lf 97318524510375) (lf 97318524510375)) (lf 15503794375) (lf 7047274567))) (node (node (node (lf 1122313) (lf 13503584176538450182190) (lf 1122313) (lf 1122313)) (node (lf 10551960982613777399830) (lf 3277083) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4228309015) (lf 16040681615)) (node (node (lf 24740152582155) (lf 13798732086115580952630) (lf 24740152582155) (lf 24740152582155)) (node (lf 25841275035655) (lf 3350935) (lf 25841275035655) (lf 25841275035655)) (lf 4228341787) (lf 66526426865737)) (node (node (lf 97316511015053) (lf 14020088513050675216444) (lf 97316511015053) (lf 97316511015053)) (node (lf 129205167038635) (lf 3162467) (lf 129205167038635) (lf 129205167038635)) (lf 1441187619047702584) (lf 1585320401457348696)) (node (node (lf 84628054252196339615170568) (lf 9482770504547611443392) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8781505959783715651750) (lf 3473789) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527523827993837576) (lf 66528037642343)))) (node (node (node (node (lf 1409359877) (lf 7449976939) (lf 1409359877) (lf 1409359877)) (node (lf 6789122479188201341064) (lf 3514795) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030833297) (lf 1966192) (lf 132503030833297) (lf 132503030833297)) (lf 1679563)) (node (node (lf 84122371432583) (lf 1657386792662171752) (lf 84122371432583) (lf 84122371432583)) (node (lf 10805829777) (lf 3457321) (lf 10805829777) (lf 10805829777)) (lf 66524816023607) (lf 123709085556937)) (node (node (lf 11611021453) (lf 113643491687329514818043960) (lf 11611021453) (lf 11611021453)) (node (lf 1384489) (lf 3457353) (lf 1384489) (lf 1384489)) (lf 11658630518499585720364) (lf 1827019)) (node (node (lf 46730922074117) (lf 14093884496544902529118) (lf 46730922074117) (lf 46730922074117)) (node (lf 11068532865973856059428) (lf 3244397) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1613893) (lf 9445746396616225063072))) (node (node (node (lf 13221601413) (lf 15772246187) (lf 13221601413) (lf 13221601413)) (node (lf 1269899) (lf 3260687) (lf 1269899) (lf 1269899)) (lf 1532085) (lf 12249124504285601153092)) (node (node (lf 6198790635083801870468) (lf 68727597867109) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 123705863905425) (lf 3506479) (lf 123705863905425) (lf 123705863905425)) (lf 94300641436780481776877592) (lf 6241820741)) (node (node (lf 9961376916589078724614) (lf 2056315) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318121824421) (lf 3293523) (lf 97318121824421) (lf 97318121824421)) (lf 34638307647519) (lf 1843421)) (node (node (lf 47832447000599) (lf 9445881521099733975230) (lf 47832447000599) (lf 47832447000599)) (node (lf 34637770743823) (lf 3228021) (lf 34637770743823) (lf 34637770743823)) (lf 125907840311429) (lf 7315693605))) (node (node (node (lf 79187223900077411688054791) (lf 59930162339885) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 120957017735308) (lf 3211543) (lf 120957017735308) (lf 120957017735308)) (lf 12416622741) (lf 14027415751)) (node (node (lf 9597722763) (lf 138555110105268) (lf 9597722763) (lf 9597722763)) (node (lf 125905692598437) (lf 3211577) (lf 125905692598437) (lf 125905692598437)) (lf 136902151184537) (lf 7986667543)) (node (node (lf 10671480967) (lf 68727732084845) (lf 10671480967) (lf 10671480967)) (node (lf 25841543503883) (lf 3244383) (lf 25841543503883) (lf 25841543503883)) (lf 140200551866527) (lf 17114603743)) (node (node (lf 31337759301653) (lf 141304224751809) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015240155303) (lf 3506553) (lf 105015240155303) (lf 105015240155303)) (lf 1646665) (lf 7449927719))) (node (node (node (lf 22541666164743) (lf 140203907735783) (lf 22541666164743) (lf 22541666164743)) (node (lf 88521357615247) (lf 3440927) (lf 88521357615247) (lf 88521357615247)) (lf 7986405399) (lf 1071978771065159878)) (node (node (lf 42332338626565) (lf 140204310323383) (lf 42332338626565) (lf 42332338626565)) (node (lf 56628540203047) (lf 3473729) (lf 56628540203047) (lf 56628540203047)) (lf 8254873627) (lf 53332287234073)) (node (node (lf 88520417976457) (lf 140754468946164) (lf 88520417976457) (lf 88520417976457)) (node (lf 129204361715851) (lf 3309923) (lf 129204361715851) (lf 129204361715851)) (lf 175926223011896) (lf 193520556802136)) (node (node (lf 84122774184073) (lf 3195139) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959233624260750) (lf 3383707) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119310502125765) (lf 66527500754985)))) (node (node (node (node (lf 2483134469) (lf 8255299691) (lf 2483134469) (lf 2483134469)) (node (lf 7969822190145161576584) (lf 3424519) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132504104607889) (lf 1925323)) (node (node (lf 110511187370119) (lf 202317723713640) (lf 110511187370119) (lf 110511187370119)) (node (lf 106113677910169) (lf 3260715) (lf 106113677910169) (lf 106113677910169)) (lf 35737953542185) (lf 132505178579089)) (node (node (lf 13758472325) (lf 136905775554777) (lf 13758472325) (lf 13758472325)) (node (lf 31338833174537) (lf 3244363) (lf 31338833174537) (lf 31338833174537)) (lf 35738356244527) (lf 1663131)) (node (node (lf 10182981059645284720644) (lf 14093884494345342271550) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11068532865973856010252) (lf 3285391) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 55531042054213) (lf 194620672491620))) (node (node (node (lf 7231862348606289805445) (lf 62129722712109) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10805797013) (lf 3408145) (lf 10805797013) (lf 10805797013)) (lf 4094107701) (lf 100344827939107644646129676)) (node (node (lf 1138699) (lf 66528306044981) (lf 1138699) (lf 1138699)) (node (lf 1351717) (lf 3227955) (lf 1351717) (lf 1351717)) (lf 136902151184567) (lf 5704818709)) (node (node (lf 96216999387275) (lf 1702429936701104234) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318121824393) (lf 3424599) (lf 97318121824393) (lf 97318121824393)) (lf 96114251522628260181950494) (lf 15101305037)) (node (node (lf 10256632915856673923078) (lf 141304359002361) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 61026049777679) (lf 3162487) (lf 61026049777679) (lf 61026049777679)) (lf 1630279) (lf 107598678076773038304034852))) (node (node (node (lf 13355786375) (lf 69826572574827) (lf 13355786375) (lf 13355786375)) (node (lf 52228882915343) (lf 3375385) (lf 52228882915343) (lf 52228882915343)) (lf 16443154581) (lf 14966988999)) (node (node (lf 10403045515) (lf 69827109511271) (lf 10403045515) (lf 10403045515)) (node (lf 99517413499013) (lf 3178813) (lf 99517413499013) (lf 99517413499013)) (lf 9150449853405433594008) (lf 66526963769431)) (node (node (lf 1187857) (lf 68727732019261) (lf 1187857) (lf 1187857)) (node (lf 32438747488267) (lf 3342687) (lf 32438747488267) (lf 32438747488267)) (lf 140200551768223) (lf 140202833862815)) (node (node (lf 48932092846103) (lf 141303956250849) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015105904807) (lf 3219847) (lf 105015105904807) (lf 105015105904807)) (lf 57729259986953) (lf 108203214782563847118569510))) (node (node (node (lf 22541129293829) (lf 140203907735727) (lf 22541129293829) (lf 22541129293829)) (node (lf 122606218076311) (lf 3178789) (lf 122606218076311) (lf 122606218076311)) (lf 12416639127) (lf 1071978771065127054)) (node (node (lf 9887797105876965343236) (lf 139654554501302) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 100617059377319) (lf 3178821) (lf 100617059377319) (lf 100617059377319)) (lf 16845889723) (lf 136904298930377)) (node (node (lf 114910844559501) (lf 140754468896988) (lf 114910844559501) (lf 114910844559501)) (node (lf 1053944579064422538) (lf 3424613) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 141300197744817) (lf 141302345474265)) (node (node (lf 119307817394327) (lf 3260675) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849709) (lf 3506559) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013061) (lf 62129454227497))))) (node (node (node (node (node (lf 141837671120900) (lf 66528037642281) (lf 141837671120900) (lf 141837671120900)) (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607919) (lf 1376296) (lf 132504104607919) (lf 132504104607919)) (lf 972891882211819656)) (node (node (lf 22541666230281) (lf 17114718439) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010483411371519295630) (lf 3211559) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12282290327) (lf 14027432081)) (node (node (lf 112709673787531) (lf 66528306077785) (lf 112709673787531) (lf 112709673787531)) (node (lf 127004935774343) (lf 3211591) (lf 127004935774343) (lf 127004935774343)) (lf 35738222026797) (lf 123159866572952)) (node (node (lf 7674566190327676371080) (lf 69827243663455) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538124898317) (lf 3178857) (lf 33538124898317) (lf 33538124898317)) (lf 141300197630113) (lf 141302345441441))) (node (node (node (lf 78582687194285503361908741) (lf 7181262891) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 155033153003530) (lf 3293449) (lf 155033153003530) (lf 155033153003530)) (lf 8855301943827497287824) (lf 59929625469003)) (node (node (lf 92919001325701) (lf 140753663541456) (lf 92919001325701) (lf 92919001325701)) (node (lf 10805780625) (lf 3457325) (lf 10805780625) (lf 10805780625)) (lf 66524279119897) (lf 8855446076609772716176)) (node (node (lf 17043571204107) (lf 141303956054201) (lf 17043571204107) (lf 17043571204107)) (node (lf 57727112224777) (lf 3457357) (lf 57727112224777) (lf 57727112224777)) (lf 69823350956087) (lf 68725987057749)) (node (node (lf 12147925125) (lf 140204578889951) (lf 12147925125) (lf 12147925125)) (node (lf 96768634470564) (lf 3441009) (lf 96768634470564) (lf 96768634470564)) (lf 55530505150469) (lf 1876069))) (node (node (node (lf 4764803079) (lf 62129722662989) (lf 4764803079) (lf 4764803079)) (node (lf 14832328845) (lf 3178773) (lf 14832328845) (lf 14832328845)) (lf 4094074901) (lf 121509793800333)) (node (node (lf 1812062219) (lf 13724918087123332661300) (lf 1812062219) (lf 1812062219)) (node (lf 55528088969221) (lf 3522869) (lf 55528088969221) (lf 55528088969221)) (lf 106115288703129) (lf 7986683991)) (node (node (lf 96217938927759) (lf 140204713140411) (lf 96217938927759) (lf 96217938927759)) (node (lf 828759099802173604) (lf 3342681) (lf 828759099802173604) (lf 828759099802173604)) (lf 106115691372703) (lf 53332690001951)) (node (node (lf 100615985504407) (lf 141304358969569) (lf 100615985504407) (lf 100615985504407)) (node (lf 11142328850567594852366) (lf 3309943) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1468229558448218118) (lf 1892455))) (node (node (node (lf 13355901063) (lf 69826438324271) (lf 13355901063) (lf 13355901063)) (node (lf 52231030431759) (lf 3522841) (lf 52231030431759) (lf 52231030431759)) (lf 3825655831) (lf 16040681671)) (node (node (lf 13624500363) (lf 69826975031351) (lf 13624500363) (lf 13624500363)) (node (lf 1026919682631049348) (lf 3211583) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4094124059) (lf 53332287332425)) (node (node (lf 149534722342924) (lf 68726792364093) (lf 149534722342924) (lf 149534722342924)) (node (lf 96218878664843) (lf 3490145) (lf 96218878664843) (lf 96218878664843)) (lf 1581121) (lf 1843297)) (node (node (lf 10330428896601853558792) (lf 9482770506747171700928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 131404458746023) (lf 3391869) (lf 131404458746023) (lf 131404458746023)) (lf 12101532535098123534404) (lf 16577781927)))) (node (node (node (node (lf 9262121092) (lf 108807456308923179341512744) (lf 9262121092) (lf 9262121092)) (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030833321) (lf 1638472) (lf 132503030833321) (lf 132503030833321)) (lf 181426532745291)) (node (node (lf 79790579942186610048679940) (lf 9372026984762366017710) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8191210140627843072142) (lf 3326247) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1515577) (lf 16175079633)) (node (node (lf 9731940485) (lf 13872496543863466164312) (lf 9731940485) (lf 9731940485)) (node (lf 1035927981531660455) (lf 3342663) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 68723839311925) (lf 1810635)) (node (node (lf 7674638256168252833928) (lf 69826975227967) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 59926403915789) (lf 3359083) (lf 59926403915789) (lf 59926403915789)) (lf 1153027620231053472) (lf 9445746397716005191840))) (node (node (node (lf 13221568645) (lf 16040943787) (lf 13221568645) (lf 13221568645)) (node (lf 12550660251) (lf 3326221) (lf 12550660251) (lf 12550660251)) (lf 483383) (lf 51132458639373)) (node (node (lf 110511187435657) (lf 1153054011731607728) (lf 110511187435657) (lf 110511187435657)) (node (lf 15100813457) (lf 3408175) (lf 15100813457) (lf 15100813457)) (lf 66524279021593) (lf 5973385285)) (node (node (lf 25840603766799) (lf 1121531563521802424) (lf 25840603766799) (lf 25840603766799)) (node (lf 10920940888539839889416) (lf 3195219) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 34638576082975) (lf 1567320846287667276)) (node (node (lf 30238650343447) (lf 140204310257855) (lf 30238650343447) (lf 30238650343447)) (node (lf 96768634421388) (lf 3539313) (lf 96768634421388) (lf 96768634421388)) (lf 125907840344261) (lf 7047258149))) (node (node (node (lf 2617434119) (lf 62129722466349) (lf 2617434119) (lf 2617434119)) (node (lf 87971266199692) (lf 3293461) (lf 87971266199692) (lf 87971266199692)) (lf 7852171285) (lf 990906280989769868)) (node (node (lf 5033385995) (lf 136905641205941) (lf 5033385995) (lf 5033385995)) (node (lf 10773348927599370608644) (lf 3506487) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 136901614280857) (lf 6376054807)) (node (node (lf 10671480971) (lf 17114816699) (lf 10671480971) (lf 10671480971)) (node (lf 828759099802157192) (lf 3293533) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200686117023) (lf 1576312652513853470)) (node (node (lf 100066162565254) (lf 141304358772929) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015240155307) (lf 3424633) (lf 105015240155307) (lf 105015240155307)) (lf 13490512007) (lf 7047274535))) (node (node (node (lf 13745036271623) (lf 140203907735787) (lf 13745036271623) (lf 13745036271623)) (node (lf 10551960982613777399822) (lf 3293467) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 7986470967) (lf 16040845511)) (node (node (lf 42332338626571) (lf 140204444672231) (lf 42332338626571) (lf 42332338626571)) (node (lf 56628003282983) (lf 3375425) (lf 56628003282983) (lf 56628003282983)) (lf 8254906427) (lf 48933972287513)) (node (node (lf 88520417992841) (lf 14020088513050138345532) (lf 88520417992841) (lf 88520417992841)) (node (lf 129204227498123) (lf 3195235) (lf 129204227498123) (lf 129204227498123)) (lf 1441187619047702584) (lf 1585320401457348696)) (node (node (lf 10330573028832560988168) (lf 9482761497348356702400) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8781442908838841073806) (lf 3506557) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12101532535098123534344) (lf 62129454243913)))) (node (node (node (node (lf 2483101701) (lf 8255283307) (lf 2483101701) (lf 2483101701)) (node (lf 7969714099905612644488) (lf 3547567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751733905) (lf 2031736) (lf 106114751733905) (lf 106114751733905)) (lf 15772262603)) (node (node (lf 92918464454791) (lf 1657386792662171752) (lf 92918464454791) (lf 92918464454791)) (node (lf 12953329823) (lf 3506473) (lf 12953329823) (lf 12953329823)) (lf 31339772715033) (lf 132505178579145)) (node (node (lf 13758505101) (lf 13872496543862660726840) (lf 13758505101) (lf 13758505101)) (node (lf 31338833174565) (lf 3490121) (lf 31338833174565) (lf 31338833174565)) (lf 11658900736126696767540) (lf 2056415)) (node (node (lf 46732801155093) (lf 14093884496544902529086) (lf 46732801155093) (lf 46732801155093)) (node (lf 11068532857727317475340) (lf 3211631) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 46734412161093) (lf 843877))) (node (node (node (lf 11074183301) (lf 1126030764498567338) (lf 11074183301) (lf 11074183301)) (node (lf 1532059) (lf 3293455) (lf 1532059) (lf 1532059)) (lf 1532087) (lf 12249052438445024641036)) (node (node (lf 7379382255801213173892) (lf 68727597867093) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 123708011454617) (lf 3522863) (lf 123708011454617) (lf 123708011454617)) (lf 94300641405253634983526424) (lf 7852499029)) (node (node (lf 9961448974183116652550) (lf 69827377979499) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716168335525) (lf 3342675) (lf 101716168335525) (lf 101716168335525)) (lf 69823216672815) (lf 1810637)) (node (node (lf 30238650327047) (lf 9445881521099197104318) (lf 30238650327047) (lf 30238650327047)) (node (lf 61026049810447) (lf 3277173) (lf 61026049810447) (lf 61026049810447)) (lf 112163609419908) (lf 7852564549))) (node (node (node (lf 9597689991) (lf 68726792233005) (lf 9597689991) (lf 9597689991)) (node (lf 120956615032972) (lf 3277079) (lf 120956615032972) (lf 120956615032972)) (lf 16443187381) (lf 14966989003)) (node (node (lf 10403029131) (lf 136355885383860) (lf 10403029131) (lf 10403029131)) (node (lf 99517145063557) (lf 3277113) (lf 99517145063557) (lf 99517145063557)) (lf 136901614182553) (lf 103367511432038939215052822)) (node (node (lf 11745222791) (lf 68727732084829) (lf 11745222791) (lf 11745222791)) (node (lf 58827026571307) (lf 3277151) (lf 58827026571307) (lf 58827026571307)) (lf 105015642808479) (lf 15101321375)) (node (node (lf 48929945346069) (lf 141304224686305) (lf 48929945346069) (lf 48929945346069)) (node (lf 97318524477583) (lf 3539321) (lf 97318524477583) (lf 97318524477583)) (lf 48933166964805) (lf 7986798663))) (node (node (node (lf 40133852209159) (lf 16175194343) (lf 40133852209159) (lf 40133852209159)) (node (lf 122606352326811) (lf 3473695) (lf 122606352326811) (lf 122606352326811)) (lf 93696104730989123407757334) (lf 999913480043151502)) (node (node (lf 42334217707533) (lf 139654621749478) (lf 42334217707533) (lf 42334217707533)) (node (lf 56628003266567) (lf 3506497) (lf 56628003266567) (lf 56628003266567)) (lf 94905178124558541550600218) (lf 66526963769369)) (node (node (lf 97316510998665) (lf 1153060609606975708) (lf 97316510998665) (lf 97316510998665)) (node (lf 837765199746654346) (lf 3342691) (lf 837765199746654346) (lf 837765199746654346)) (lf 106115691389105) (lf 141302345490649)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 3408255) (lf 97318524526761) (lf 97318524526761)) (lf 110514274869385) (lf 57731273269289)))) (node (node (node (node (lf 4630618117) (lf 7449960523) (lf 4630618117) (lf 4630618117)) (node (lf 7969822190145161560200) (lf 3490055) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7084346957107568115856) (lf 1663115)) (node (node (lf 110512261111943) (lf 202317723697256) (lf 110512261111943) (lf 110512261111943)) (node (lf 123705863954585) (lf 3309867) (lf 123705863954585) (lf 123705863954585)) (lf 35737953542169) (lf 132506252353737)) (node (node (lf 112711552835717) (lf 136905775554745) (lf 112711552835717) (lf 112711552835717)) (node (lf 57728185999399) (lf 3260747) (lf 57728185999399) (lf 57728185999399)) (lf 35738356244511) (lf 2056347)) (node (node (lf 1243039680132456452) (lf 115457101795695841518534718) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 97318390292645) (lf 3309935) (lf 97318390292645) (lf 97318390292645)) (lf 46734143692805) (lf 1892581))) (node (node (node (lf 1105927) (lf 68726792478797) (lf 1105927) (lf 1105927)) (node (lf 10805797005) (lf 3440913) (lf 10805797005) (lf 10805797005)) (lf 3825639461) (lf 12249124504285601103884)) (node (node (lf 1006739467) (lf 66528305913909) (lf 1006739467) (lf 1006739467)) (node (lf 29140078370853) (lf 3277107) (lf 29140078370853) (lf 29140078370853)) (lf 101717107875993) (lf 7852433429)) (node (node (lf 9731956875) (lf 1702428837122228282) (lf 9731956875) (lf 9731956875)) (node (lf 101716705222821) (lf 3490135) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405487) (lf 16980386013)) (node (node (lf 10256777031044749778950) (lf 141304359002353) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 61027123585039) (lf 3211639) (lf 61027123585039) (lf 61027123585039)) (lf 56630687899719) (lf 16443547845))) (node (node (node (lf 10134610055) (lf 62129856929839) (lf 10134610055) (lf 10134610055)) (node (lf 52231030431771) (lf 3408153) (lf 52231030431771) (lf 52231030431771)) (lf 1098979476296204436) (lf 16040730823)) (node (node (lf 11476787339) (lf 69827109511255) (lf 11476787339) (lf 11476787339)) (node (lf 125906229502117) (lf 3244349) (lf 125906229502117) (lf 125906229502117)) (lf 9150418326558640242840) (lf 53332287348761)) (node (node (lf 9346855575561) (lf 68727731888189) (lf 9346855575561) (lf 9346855575561)) (node (lf 58827026554891) (lf 3375457) (lf 58827026554891) (lf 58827026554891)) (lf 7084410014100092207262) (lf 2089183)) (node (node (lf 31337759285257) (lf 141303956250817) (lf 31337759285257) (lf 31337759285257)) (node (lf 96218744414351) (lf 3244411) (lf 96218744414351) (lf 96218744414351)) (lf 57730333745221) (lf 16577847527))) (node (node (node (lf 40133315338245) (lf 16175194287) (lf 40133315338245) (lf 40133315338245)) (node (lf 105014032031887) (lf 3260709) (lf 105014032031887) (lf 105014032031887)) (lf 16577405111) (lf 1071978770662473870)) (node (node (lf 9887797121270128132100) (lf 2039929) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 96218610196615) (lf 3260741) (lf 96218610196615) (lf 96218610196615)) (lf 12550758555) (lf 123709622395033)) (node (node (lf 97317584773257) (lf 2089087) (lf 97317584773257) (lf 97317584773257)) (node (lf 1417261) (lf 3506533) (lf 1417261) (lf 1417261)) (lf 141300197744801) (lf 123709890961569)) (node (node (lf 101715094462601) (lf 3285391) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783081) (lf 3539327) (lf 106114751783081) (lf 106114751783081)) (lf 972891882211819716) (lf 66527500738633))))))
set_option maxRecDepth 524288 in
private def p700557 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x34d42768af7142a2d9c6558d429a9b2d2c3974d359832088400d819101d6139c223825703321d045258c1113f603dc56f85189a671dd469a822699cf2f0c598419b84420644075819b19571c8c12b419b803603046898567195a05740cd81d10576096c6098cab09ce111c6a68225086229a4535849313e627ec52389f9033e001c375806f0366339c3ba4cab9a26159c656815d0336074415d825b1826030400d8cef15ee28545b38cab0ee933d635486cf033e11040f74cab8dee34ca0cdc19b0036030427384471955066e6898c030526301400d80c1195a304c2768aef15ee286c50a8a7316ce350c3938d6f10ea066c3558007148e1d1c09581b913e609c45348cf49a87350c3a38770995b08840c880eb195a095a43ac6b913e221d44fc4d718c2a193a69ecd3d033d35be35c8b2d166221d64f989fb148e29ac43a4d6d8dea1bdc6078c170d4627444584875845610b40cf486f90ea21ba6b5cc151836302c43e88aa9937302464d8c069ad334c41158d67966222be5e18a6a90f721ec4574cad9826344c60082a718060ab46068295195a30126b2c4ad0952305c60389d118f52f665ed8bd89ac728ac07e4d618ae6357e66d87749a9b139c6a64d5d8ee2356e66d85729ab32da457b4cad8e4632b46abc739183135563518c0e9aa72ae42184d4d957a33164fd8cb594d608aa656c0c10036353466280fd01f6215c6a88cb5182e12b437b877516c22d9c5058a1517ce2bdc4b7856f09ea097c6564cb5803623fc65a4d4d8182006c288850901f628ac4f98a69045533165158a2d13e627ec5348ab914963314217822a996b35446a68441089e32d42ba4d518dd61afc6a7c775189a25c26a6c19f148e293c4f98a0315722cb45dc8d310eea2d845b38a0b142a2f9c57b8caf0aea13d424984309a2708840c88d129a97113c35f8d499a82067a6a3cc53000d29e650a8a789a8b14940db82709a871dd4359819b1a831aac5238bdb165934fe10b847d043d34f62188d3b948e34e65ed8ab89a6f21e443987a489db15d42b8844109da32aa059c0b3180d33be2ba85710926127c2768cef044934ce37581e30aea2bc45058be71a6610b41128d3594d627ec5988d309a67067c5238a4f13e6280c5348bb9044a13d46574d318dbe1bac3554d2f99aa15c2696c5751a57335c44f4d29835607ba693c5711a4b33540b44d23833e13d4690c6bf12d9347e3ba8d1d82d2346e5b28d199756290268bc1691a2b15d466accd51481344e075824e9a232dac687c5711a1b285c57c4d0b80ea0bb40f78d098662298c54acbab152932ae1158cab0331341e66c87709a0b24c460b4d0399d61dd2680c9f319ff2cb43554c6796ce319c4b74cfd99821dc2437c86f0f4933963a18ce5182933ee5af8cf997ea2ab267bc0a3001d33d6276822a998b3314218819f09ea1bac35f896d19e731343ba4cf195f21dc450b8b6a99df10c45358ced97862af2656c6f70ede2d845058be712e222e46564ceb9982227a674cbab1751339e0f78ccf16c533963a48c1b10f626da671c87b182933862278970996b32d44b84cdf8432087c02c81ce938b271460b4cdd8ade1dbc66dcaf719b32da45b34cd7975233565d58af499a707bc668caf3199f2f445304ccd975e332e1988a99942e2a62664cbf517e5331e5f48be6998b10b411540a5814a303a661c89f0ed633065d48cbf97562d9265ec9b5183531366268be699771d0c0a4828c997302840074cb79332266c3e888ea996b2f9c5f48af099672bc42b64cb1815a301a657c96d12de1ec44634cad8456067c655ca6917b6291a654c809113d329e28d852d180a051c1474ca58b621822651c435086e1362650c58f0b2615042a384c90871327e3ab8c9d8e661e42645c00b05a60b5c1bd84390aa623c46454c9b85a60eba3acc759111a052c348867c874b0e946044c9990b6052c1f84c91856a08720ebc1d303ae17c22acc977119a32442a9c5530ab1323e4a28c8e992f1d6464ac88d136d324e5ed8a7c9923232c4448c8f8eaa26da10ac21518053236465892a9917220c4a189b28ab3156421c4c89919625f2643c59b0b2e31560038c550d5532163aa87909907050c09e800e99030d7409883c698ff021c6038c7d881e22c263dc41b1161222644188890f4931e60018017073a0e4c41e836298ef22d448c4aa797562a9a2e8c6090c0e16bc2d887a50ba2003a639c971123231cc5f34c758ea61ccc3c54c7397d22f322a6c54d181531c631f8c6f96c231b65f48b2498d7052c0c44c69878a0c641cb4c6796d22fba632c8ad1829318e1a8839898c32dd43ce4c5f86a60f1a62ec3c1078e2a1c62dc7d505f131665408c57800e280c5004c559666314e5ce89fc98a326c460d4c4f8972131421c4c4d97d22d82625c773189329cc5fa8b5e988f21f460d4c45926624c446688f30871310e26684c1087131064028918987f201c48c42a38546300261ec6fd0e02303c601808d03e130ee35b88c8987304141b383a8986f185c3274c35891623ea619c45d11ad30c640286f3121d30be18282d108710c066038301181530b630c800e9857123c255834b8696301a614c8050de6179a613c6510caa194a612cc0718120b541d7465b8ca6196c3284c23875a0ebc1e8837c9843213c44f4c1f9232243c23488ec983b17c42f380470b95) (ReplayFast.packedGroup 6 0x304263dcc7b180d372e688819c91631a4c45846b38a5a14a43594b2584822c92498c7031262181c10d848b0b9e073a6e3c29b1b8305240c34d97853636460a381849aa31a1c6b84d439b96301a690c29b1b2d33fe6e08430988f2d8c5dacbd116252c966018c01032203ac153825890f3362c00d87270e5203f46e986aa8e73118c28f843084831ce412042fd87ee0fcc1f882fd06ca10e2120cc13181a090443c81df188e078c391877516ca284c520816917522d845058be7164a12b424984411832371c27780bf0036067c67f8d2101fd13be5158a2d13e627ec55c8bb509dd3486288884d1aa133fe35e86bf1096354444d89690c6a142440e84310c262af45e18b1c988f1ce460a84ad0952301c0ef81e30926110439b8c1318321c8c00d8c1101de1c34387877516c62d946e38d91141e284c0cf84311626290435e8abf02d227fc09289fd000e013409685e91816303c43f868b0cf521e660682411a421ce46a146b3988e302a0cec7750ee21acc0ce8a4713e61b0c67f43a990f221cc3d282d507520d1a69cc4b7086234e45694d438e6e350a6c8c50916ce285457b85710a3a36446f14de180e617bc02681689a87110400d8199148e27cc55c89f11826306460187231b1606440758c1101de001c6f08c171bca125460284310a3e350c2848d109bcb0a4c6cf4de38a3a14846058d33183537866098441033229244fb8ad5062a300c391819111fe12dc23384630e26093c1498c050256350c62482689a4309046068d21180d377e6648aee9bbb05a46edcd1b0ee1371e5238a4f13e6280c55c8bb909dd36866e38a4689df13bc2184d218e7234826c0cd7f1475348622084910036066452389f3157210c45278a03177212ac6098723183236043ba84ef8a122d845b38a0b142a2f9c57b857109de34846574d818e6e1acc22084910036066452389f3157210c460c85091826300c6c58191182203bc6c08c05052636826ecc79d0b5a2db45ed8afc9baf10c45038ac287530f841d44dd59806123c0c886d91baa086c243834c9bab300c24781910db2086c0e780650699374e3a380bf04dd372e20d8dca9ba314b460d4dcf89c210e26e6c6b30db635040ce46a38d4622c26e5c69d116121ee20a887a9b93001c5158dc797b627c26c0c19d148e27cc4f88ab9165a001c218851f1b8236042b84dc597ea2bba6e0c51f1b821aaa6e1c6cf038137063a381b904d9325660d8c95181536c63a4852d1b621dc26dfc8cd12e936ce660889a9b5b33043ba4da594262ea444f4d979b2e02540c74da38a3615c2120cc0d1b4a36b46d182410e7236ca6dcc369181536ce6c58c130e4607540f18db31836124c2568c170952301c0e88c010882123c00d80eb18321cdc3888c111b721c1c058877516be286c5398dbf181210341a782d105aa236449588f111de10e43d284e106da10c42828ab90a3627cc1348a2b017e03ea6dfc51110ae36f65af8b611436282c5398be712e21afc0cf8a4713e62ae459684310d56147c3a3826c9b7330642548c07095a305c2478db9181210344998d1311b21f041d74dbb97b62db26dcc4ad182e078c247851110ae24cc4598d4e9b6f09a462487749b6b1dd45af8b631436283c5398b1304d201342f44db38e9214b43b78db1989209b26d7c0bf04d136b66008c03054e368a65cc095197136966d28c009b57219444d4da98282003a67bc09719ed369e1a880e89b4b301414a8da3832236860758d9f8e26093a6ceca1516ce1dd24dac9b5136e1f7c61a4d9b8792226c6cccaad17ea2e8a6cbc18b031e04ec65c4d95880a107420b8c0b182a301c4328d93900e225a6c8c4031815363e0b483c71b1b33e451d4d8b833608840c880eb0e6a095a6c4c8b11829229e4538c149adf1ae46b786aa9b0f2f54532cb6914c936161158be31b072d6c537469f8d3e303a6c0caef1aff2fd45394d2385aa0b446914d7d977e23aa6b3c22b1ace1aaa6bdcc0705fa302a6bcc76d16be2d8c50d8a0f14e629845344d778f56231a6bac03f00da01c40398c07181e135c38189310436122c0e74d7385da0f0269ac48b039927e64fc80069a6721f44544d3182d233542b5419b84420644075819b0e72095a691cd1d0b16134c62788d7128e25d268ec5430a9210e262dc3c718b60f02689c2d1075d33be4ec88b0995b17c42f487cd0b9522be0d684ed800e08ac112c8af13f1066e689819b181a0a5c60282a9180632b460980c1003603ac677822509ce111c276487590e221dc3d244ed89da27cc523819f0dd608ac3ba8a6b16ca27ec50989f9148221d2677c221195706446554cc59a3a1dca112cc191a26066c6068297180a0aa46018cad1826030400d822494e3281c5384a69835e09c423181ee844b13b44f98a47044a1dd43758d31033e2cc42168cc4844b13b44f98a4716c22d945058a1317ce2904112822b14d627ec4fc8875800e01bc095816889db27c4596800700de04ac0b48a4114262d946988774844b10b4691419b995a05746898c130182006c2b3819b09da074415d825b10ea33bc60c80c10442064407584e7088e095c112874114d230444f980f719eb2b7428c487595e62bdc5078a1514c22d9c69986b91ade21d41138d310d56001c534877300de27cc5238cf489db03ac0c88221182632b40cd8d130182006c6018293180a)) (q (ReplayFast.packedGroup 6 0x77c6358c051bda05a451d8a411436284c5398b6504d21dd439c86b91a7522c60cf83a99406293a120c5cb000e2c1c5ee89f4833b322c6098c0d02020ea460a8241180a11046c5801b0332291c5248a4b13e627dc4fd8a5315722cb45118adf16961ce44588db5000a03b46ba8a7314ea286c5078a3b15de2d7c5d18b3d02d215c40ce86b91b8610c428c846708d212444b380930d56227c6e685dd0e8e1b5a6dac8b10882006c0cc8a4713e62ae439c8a4b13f62d2c4f88d8b1b6a36dc0038dcb00861ae41348a7314362bbc2b885110e5d22c605f815f1b6d09066018241116133fe67f8c0e9ae310e46a8cdd5183133fe3408d70915b306460d894512f10ea66068c13048204046458d511822301467f8c09115a11046c5801b01d606646da8a471496001406189f313f6294c55c8b4b0e7235d45398a771436284c5778b5f1566067435c8c050e72123c2b88dc30862119424883c1180e302c20783a89b8714243974d7584d209bc2338dc2915b04bc4564cff980a300c2208d8b003606440768199148e27cc4f88ab9165a001c39c812b1b961ae467f8a73143628ec57781690ae235d42838c17092a10c267fc73904d2119c67f4dcb88821ce40ce8dcb16be141c50d843114e6119c1344def811605a21d4c3a9115122b6605868510fe0ff44564ac395861aac5038b369bdb110400d80bf0256001c4f889fd13e627fc5158a47157e1ce421880ff0036141c0cf85710d72357a635c24118d5378e55f84309bab23344be4dd1800e04e44fa8bdd146136860cf8da115fd0ea620783a89a67100c6994db78882362c00d81991b6a291c6db89f308ce118c4f88007025605a46c082689b6f110400d8199148e27cc4f88ab9000e1ce4218812b0a0e349a6dac01b01fe378c0cc4daf8d0a30b26d0c9ff149930b6329864f005e30b26c8cbb5147d354660188b1832203ac4584c8b98263034080815d0482362c00d819101d603bc07b8d91191635424dcc9b91835354660484410322300c0cc8a47149627cc4fd89f115722b7c00388b1180a1ce40958d5100e201140218c0704d229cc53b8a1b14262bbc5af8ab30ae236840ce83f70e52302c28c84e50781368660284411baa36826c8c10101de05741208c13181a362c00d819101d636440e88259057631ae0c880eb18d5364603684410322300c0cc8a4713e627c40038d51116230126a8c4410332291c4f98ab90e7204ac0b48a3b1482286c5098a7316ca09bc6d087690339322e0e88c6b05760962635c23104ad314e629843091630a4c12c4101848204044584ba9880231aa458c8b118012c964668a2d85a2117a458cc1101d63542277c4011b210fc634384ee82033034609824118022c940808df3116230542548c07095a305c0ef81e303aa124c6f68c0517523004604840d0882123c00d819101d6095c6458c0b029606243468c0f1b422d7c50d8a73145a14b460d834d069e223417f83f0945b362c6d78a2c9b431dd43b986b90e8e3522516cd8b003603ec5158a2d13e627ec4f88a4b1b69322e6008c09081a11042478d8b0a52322c05f80c304d229dc5098ab307820ba41a64c8b9b16006c07d8a2b145a27cc4fd89f1149636da5d4cc050882362c00d80f1175210046058529191637fc2b84c8b95de2bdc50d8a1514e62d9c134877502661ae40038da1033d2ea60788c050882123c6c5801b01d62ea4605814b03121a346078c8b0a0e15a42188ab9157e27cc4ff8a4713fa36d60cf80070d721af46da4c8b909e30146c58c8b0cb222346e88dee9917213c6028d8b032203ac1a6834f05fe095c1f8871d1bdd0fc628d852d07e2306c07184ff1916003a5d4c441091e14a45d48dff8a0e10c455c8abf13e627fc52389fd1b6f067c00386b9026636da5d4c529109e15c45778af115ea0d3c50d8a0b14260af45398aa317520e5413483b7113537f611c85049b5304ec6d44dfb910a302a69dcd3b033d29ee50b8a7a940b001c5038a049bf317a42f787ad0b5937de0e682869be730341208b25095237cc6034def8ae22bbc5798af515ee286c5078a13142a29cc5898ba916ce09b444d87750e86216c3178def0cfd37ce6008df319ed221e4438c1a9beb27dc5834df3832203ac11a82569bdf16f42f44dc18fc61e922abc557087136f6218879d157e312e5ce8b72916312a44588c0690f305243b0867a81fb372407e44ef852a3702080cdf31bde30546098b250482303460c81e30882006c6fa8c0502021c9c0cf8a47149627cc4fd8ab9165a28b439c86ab189621e2080c1e3092612b46c5801b0eea0404288884d1b790406220801b09de04026facc011bdb06440758dec9b8b37145564c4b8e8e312a58aca13162937ce6f78c151826303460c8b2503c6075460082411b16006c075872910961dd45af8a1b14e637d46028df31b7a02fc2b482689beb06446f64b9b93fe2e6a6f9c1e30eea124c25684411b16006c6de851109de03ea6dec1e30eea075424984411b7936ee463879d1b762ec23b2c55d0eca0a3a6f5c2951bd5314e0038c53157d37c61f88c0a9bdf303459284a9180e3004458c41b116137b614a82589bd708b41284de9913a243c3e88c1e815b02b42008d96936726cc60d4b7583220962500ca0116b62dd26f3c1911bcb03ac12c4de394962f0c5164dd3941e2c4c2f84c37986e) (ReplayFast.packedGroup 6 0xc540ae837f083d109e1d8831502ba22442b384268317062c6004189831230020c7c18f1801328660b8c051942303208ec11d18211a1e608868718011a0e608868318250436608810d1811041e60881071801044e608811318011a6e6088c130d36300234bcc15181e1a5c60846999822305434c8c128d3b3054600869d1821191e3238c108e6730643998c128ef71dec60947818f02304a39dcc1118261cec60c47378e6e304239ecc110e7a304a3aacc1b0eaa304a3b0c76118091d8e60d8763180909de13b8c048ebb304c60d875d18091d5e602875718251e563ca8c128f1b1e34609478b8f16304a3c9c793182530e66058c0118723022455c8ab182922a64548c1493d7254c3b38567112225fc4f549e792a623fc2b3897f1122279a4f4c95312fe159c3b388ff13d1327e6028c19193e304a203cc0b181a101c60a43ff87fe3032202cc0d1802101460542a5981a30141528c129393305c60d89c9181927866068c1713c2304a20ccc0d182a1064603441d982a300420e8c0c8573300460982b918192216442888b0f490a1e1478719050d04566008115181124ce4de88cd12653b3e49c84309d9b1bdc25687751d97245c764cb63136f2f445e749b1936e12144d84ec7909a213c3a0cc190e823042762c29705623014609873f8e921dca2acc16b02ce021c09783fe85171cfc4a2855881bb0a2c10e828f01ba06721ffcc0707fe302a761c08b010e303c37fc6ff18053b06044816a9d7f250c44089b69d7b1a2437e87929d771a2415b86ff1d731ccc3ca4eb78ebe185433d4eb58dfa1c04607808918053ace39d86ff056e1e52758c4c9097a10e2710c6ab1c422c1a757c4cb0346087a756c8b7116a384264ec9d7193928565218331142a2a5a755c1f11b0e2462754c2ef05da2802753c6190ced285e50b8ab68c2f185c33b4217842e300a752c89d1d47059c750cbad1d3f2da45214e9d9d32244448784a70de22b0a74dc96f12e224e474cc8b711722b0a6ffc0d51bfd1cc634a87310f213a5e6fb8065050d2b0e56184309d2b1bdc3b94e93825e14ec6c74a738e521dc2507c43909fe13e41b58351068e16242c5834d05a601b467b8e391be6003c6008c0f00ae017402c87eb141e304c4f182a513c2273c60a8c05182e306c402812f0a76219444e8d99078d283e6018c010dea283c60b89c918360a5c6028a13825e1d246624a0f91fe283c14889a111f1283e47f8c030dea300446d8c05025e29cc60a880502d2331451f8a4114861d245078a13142a306c5e78b65175a270c6188775113e258460c4a73939a23e250dc3650a7e0fb20cdcb5f16c6286c5078a7314c209ac0cd81e89d23015c747c0df001d3a361a68347005a0b9a745c0871d131bdc6624e8787320e741a98357057e0b0c6de4e85895615ca741c4ab1ab1292e25d8a4a9d03146c2948e7f850e301273ec3ab09fe093a73dc14d047215441464e0f9c1e302a2c7c593189e150c2c74e7983e2299e50b8a669cef06c47264bbd97b62ef273acb330d5539ce22982e485130a246024e7185163012737c9e3054a1e4a736c2bd066502ce0598c029c5306c437281ee90e72144714436990e60da2690cd21180939ae68a816a9cd32be42f88a171631399e697816a9ccb38ec0b54e6388721e94730c4850fd5393e0058e4e9cbf2c9c5d58bec9cbb24dc6254b17942a2c5a72dc909121617c21f7cd2f02c50da61b483ee9cb31a3c63e4e57982e306c47787ea9cab2144729c5990c7d39462568d589c9f003405b4e4d8d562ccc5ce81ad13fa001a649c5991c3618fc5f3cc6d1621282e5058be712e10fce6498bbc85070a0c14283f29c97164c2638d1d0b1d25de4bb8c189c9312ac2ba46538ca63042723c3f3181539164f880068177002c00680ba9c87002c00680b88aaf302c2a885569c83163c6064e3f8986133c21c4e3d99aa058a71dca17148938e6055809f001d38de219843708f20bf41be4e3587de302a719c933182d38c64f189dd181a12b460b4e2f8df207c466885729c5b2bd42b943f587ea302a715cc59059d387e08a8e1e915f09c4457826e844b08940034e29916a25c270fc6a5082a387a53ac7eb0f4927fe4ff8a749c4f36041374e258386388e3558a551c432f745974a018f3a28040034e1f855e062a70ec52b1ab1386e37c87ff0be1386660d8c19128625e2547c45b05c9281e5038a8e9c2f10c40e18e1595762f7452a4e139336267449b8e1191be23746254e0f86ca0faa6accd5902d53836294826e9c1724443ec82fa9c132c545e94e0797ea2f2a702c43106c22af45e18a9a87fb0ff460a4e0385f638062188a8717ba2aea10cc219043e01646ffc029001d37ce04d80a7001d37b610c8c028eb70a7c3ad878c98971aac3ce8c4b166537564ee89289b9b01cc03f80069b970a942c84dc3936e306a6acca431ab215ca6ddc0eb01ee0ebe1d78c089b6f1f6c3e785ee9b6b215c289839c9aeb0bac29b83c89a77200c1994c8b86a614c41e34c6b86aa0f1a5b9c63f18da28f2596c5930b1e15046274a7596e61e72529cb710f39292e2638438845f1504117828a940715042c649fb8316063c09d8cf693ef226c44f897112de1f2440e87ab1b7527ce3a4852d04dd1ce60c288a5030d067604e80a9001d04066098c0d020211046c5801b1916067424981d503c6))) (q (q (ReplayFast.packedGroup 6 0x40c600410b82163042346cc0f0d1a3002344cc130d12303a2fcc5f9181d1a066088681181d1a566088c130d2a303a350cc13181e1a84600469f98261a7c60a468b982a1a2c6074685982a1a14608468f982a1a3c60946a5982a304c3528c008d23304c3488c0093df30546aa8c008d2730543498c00914b229460a4297981a0a5c60242a1980a30041508c0c853b3034602829d18050a7e6028c03053e304a14dcc0518020a6c6014299980a0a646094295980a0a546004293980a0a4c601477f8efe304a158cc0d0562304a154cc0305523032156cc01055a3032159cc0118060acc60642b79806303415b8c128547304c1518c048f0b1e146094207840e300a102c205180505d60ba8c008423084460142ab98060aac60942a798060a9c60042b59826300c15a8c00855f304c1578c008303060460049a39346306a4d0c9a118351dde3bb8c128ef31de460947838f06304a450c8a118291df63be8c12938b30544e28c1a938f305c60989c71835274e60b8c1913a6304a4e0cc1b1826270460c49df982e30544ef8c0c93bb305460b89dd1825274660a8c1713a230624decc1b182e26f460c49d5982e30644ea8c0c9387303460d89c3183126fe60a8c1b137e3062491c923182d276660a8c1913b230324e6cc151836273460649cb982a306c4e58c1293af305460989d718311e263c48c128f0f1e1c60949db981a30644ed8c128b0b161460649e3981a304c4f18c14939f303460989cf1835161e2c38c0c92a723fc61948f791fe25fc47b48d392a623fc469470b91fe17540e8870a912323fc4a988910ace1d9c4f742e786fe0b9a47ecc0b19063002214c37f062a0574448856708510aee0e887670ace057412d82ba911f25fc47e45d38baa174a1d8c3b1112225fc44748899836222460548d992a6236246bc8ff11ad323e60c8c1b191e304a1f6c3ed1815174660785d1182125464a9897f12a126ee4dd8c1a992f306c6058c9718250dce1b98c0a86f70dfc1bd436d86da3022617cdb918110f4e1e98c0a873f0e7c60443e387c6302a1e7c3cf18150f461e88c0a86df0dbc604436798120d9c605437186e2302a1bac37518150dae1b58c0886ef0ec41bf837686f30ec41bf837886fb0ec41be497b92f630624bac97518310fa61f48c0a87cf0f9c60543df87be302a1f0c3e118150f761ee8c0a866f0cdc60343398672301a1e6c3cd18150bfe60582ff180d0c4618a8310866b0cd460343d787ae302a186c30d181526966038c2f18110c1e1838c0687ab0f54605431387620c4a185c30b18150c161828c0686070c0c60343098612302a19ec33d180d0cee19d8c068acb0ec412d897f0ac90c3e18a83b1061d23ee47f88fa839f096c0e741cd83a207322a9cc1b0aa6302a26cc1d10ace0c5426c48d592a623fc46a44dd91fe07442b384dc89bf23fc18a81d109bd136e47f83150ace136a1b2cc0b06ca30224a7c94f1835252e4a58c18847708ec6024549981a152460d45778aee30322b1c56712fe096c2b14543981a150c60d43e587ca302a29fcc0b0a7e30322a2cc0d0a8a302a142c28518091d664d28c1a85030a04602427f84fe30122bfc57f181915f62be8c0c8af715ec60645798af230322b0c3b10ace25fc2b0455f8762159c12d855e8abb306c602855d1815155660d85551809154660285511815153e6068c050a9e306a2a6cc0d0a9a306a2a5cc0d180a152c6054547981a151c6024541981a150460246459826306c6008759181516d62da8c108b5f30442d78c0e8be717cc60746238c8a30422d8cc110b62303a2d9c5b3181d16de31185d50b6d27964a988ff0ece25fc44889e493db23fc448876712fe159c4f64c9998023264605434f869e301a496c92d182d087e10f8c028437086c601421d843a300a648cc031826324460045898b1230322c8c591181924be4978c16925724ac60b49299252305a302c605181d311660b8c451831180e3018c0e8c13182460746078c0e303a2ffc5ff181d308e6118c08874f0e9c60443ad875a30224bec97d183125e64bc8c1887570eac6044c89982e322460c45938b2630322c6c58d1819162e2c58c0c8d4f1d9c44885d50c46057435345f78bee303a04fcc0f013e301a058cc0f180202c4603417982f230020b8c171180102a660780a91805082e1058c028403080460140af981e30040578c02814b029460040a19802028460140ab981e02ac60340a7980e029c601417782ee30021a0c341180d05be0b78c00816702cc60740a3980e028c60040979802025c603417f82fe30020c1c183180102d618a81d102ba02d205bc15d03a2175405b4423876222440ae831506fe108a210c3150ace0ec41bf889108410b9618a82e4987b304c61e8c168c83190460846438c86304230dc61b1821186630c8c10817305742ea83150171048e1bf862302ba048a0adc3b104b605740ad4185830a3002146c28d18090a461488c04851f0a3c6024187830e30020c6c18d180116ee31185ba835307440d445b98baa16e21d0c3a11811046e08d8c08823330446008119181110366048c07081a30021fbcc0b18120fdc6034413981230342098c1488233034600841118110fe66048c0d07f2302a08fcc09023e3042088cc01022230221fdcc0918020fec6054425876222442b3815d06fe109220fc3b10ace) (ReplayFast.packedGroup 6 0x304c6018eb3181d327660b8eb11819301e6018eaf180d305660a8c13193a3062547cea718210c5618a8a8e8ecf0c54739419b8ece066a707cc151c62304a69bcc151a6e302a604cc031c7e305a600cc15181a30147378c1290eb303c71c8c06845f30341178c048bab304c6048c011c3e30520e8c875182905760e8815d0baa393a437cc1b10de30526eacc13182a375460b42198432300a6fece7d181137de0e88df7180937ce0e88e971809155e2ab8c04945b301c5168c089bd737f46024a1b9816303450d8c089b97383c604458f981a306c2c78c0698fb30546038c7d1811371e60a8c09180e39646094dbf981238dc6034a0f980e30245078c0c86d33054604836918150a0e6028283181536e66058e7b18092cb66068c05165a301a0cecc0f033a300a1bfc37f1d1a301a501cc0d140630126d7cc0d1826372c6024a4b9806292c6064da9980637cc6034d97981a306c7258c028eb7304c602875b1805185e30b8c1081770c542ea81d10175365618a85d502ba390a398cc1118261cc46074d139812344c60342fd9812302c17e8c06964b301c60b8c19164a30226a8cd51182d1ace3598c148ecb306c6058765180930b66168c109ae330446d78c1499ef300467b8c069973300465c8c0299ff33fc60849fb980a37ac60045679802301c4fd8c0482031d9c2b38100936b35c460b48ff983623fc4da43f1980230441f88c0490f3300443c8c049a43300c6908c009a6b074469a4ba9980e30045d48c0a815b300c6058c07180202b46024d33982a302c60d8d33180d1a8e60a8c010d46303a6b6cc011806371c60244ef980e302c60084ef180935966018c011816365c6024d55982e36fc60c4d43982a30446a18c009a7f30346ca8c008e73305439c8c00926330046d48c0484b7305c607825b1262300a43dcc1b182a300443d8c0899bf300c12d8cde9a47303460d8c19180e348c6044d1d982a30046b28c18994b30446528c0e99df303468e8c1a99c734fc6014cbb982a30646b68c009963305460c8cef1819328e18a81d10ace328a653cc0b194e3002646cc011976301263fcc1518fe3022445c88b181522064408c1a9107302c4418c1a90e321c460a494d929a306a4a4c949183126ae4d58c1a928730644a18c1a934f269c60d49ad935a306a4d4c9a9183523d647a8c1a91e723cc60b48ef983623bc60b42318462301248ec91d182d247e48f8c16919f233c60b48d191a23062465cc171196306248dc91b182d25ce4b98c1884f309e460241f383e6300a13ec27d180909ee13d8c0487d70fac60548f1982e23c460d41cb83963012466cc17119a30620d0c1a11805068e0d18c02834b069460141fb83f6300a61ac8ff1869071660181c5180907d60fa8c02838f300c0e38c04897f301c25f8c0283fb07f460145cd8b9a303a4a2cc1b128a3062446cc0b111a306a4d7c9af1835251e60d89471831156e60d855b180924964928c168977303425d8c0289a3300c60684d1180d130660b84c1180d130e60b84c31805133660b84cd180d131e60184c71819132e60184cb180d133e60b84cf1805135e60b8c0709ae300a0ffc1ff1805132660b84c9181912f660b84bd181907de0fb8c028407080c60144d5982e300c26a8c0c8e07303c60b870318050b861708c0885ab302416a8c0685b70b6c60342df85be302216cc2d9180d0b7616e8c08867f0cfc60346018c02303a642cc19191a305a1a3c347180d0d261a48c06868b0d1460342d1980e0b4460442d398120b4c603434d869a301a16bc2d7180d131660384c5181912e660684b9180d313e6038c4f1819310e60b8c43180d31ee6018cb11801134e60b8c0709a630324bfcc1518f63002326c64d182119463288c10839307246014099981e0264600409d981e0274601409b9806026c603409598060254600423984723012116c22d18090f6e1ed8c0a827b302c09e8c008cb7196c60841439816050c6004145828a300209fc13f1801055e0ab8c0a82a30544605413b980204ec602414d9816053460241539816054c602414198020504602415582aa301213ac2751809053e0a78c04828f30146058147180123e647f897f11f1309e6138c108b9f173c607414b9816052c600487790ee3052641cce3183521fe60a887f181505666058159180905266008149180921f660d8c0b10fa30521ecc3d918150d0e1a18c0682e705cc60044019816301c2008c00882b302460084151829102e6048c0d0816301a1fecc0907fa302a201cc0b182a100c603441b982a301c20d8c009147228c60a4409981630542048c00882f30346008417180d103e6048c15081e301a2c1c583181916062c08c0c8e6b1cd460946158c2a304263acc1318ea30623afc75f18351d4e3a98c128c9f193c60846498c923042325c64b182130ce60d8c8518251e3e3c78c128f231e44609420f841e300a106c20d18051bfe60786ff182507e60fc8c028413082460142138426300a2fec5fd181d17ee2fd8c0e8e03305c6098701180517d62fa8c0e8dfb303c60986fd182d1c1e3b381d10baa1c1a384c1d10ece23fc38447058ece175447f87049243248460b4927924e305a090cc110242302208bcc11022e30021d1c3a3181104260848c08820b30240828c0082fb05f4600410f821e30020b6c16d180105ee0bd8c008207)) (q (ReplayFast.packedGroup 6 0x219464c4f7b8b9e3de630a8f778ec219da7baccdb0ee13dce57d8af90ae93dc63ba8b6b15f62be47244f6f938a36227b6c5cf0c0d3dae2dd86029ed31bdc7b24f67990619f27b2cc43069d3d8e32186029ec3320c7afc7630cf93d7624785749eb71d8c33d4f598a5615c27abc7e5111d3d56425884d02313d4e2e7800e9ea302344048333113a3d3e5498bd1174d3d362e786029e972fa45514f49937a39ca7a3c3551d513bfe2e78efe9e8b27446324f4393a236227a0c9bf1b11377e3a4852d1336377c7424f3f92f63cee38f82569e0b1b6437986089df71c047194e1d845a093a530c5950c7d29166928e848c473bec311806d1c39188e5308f0513ae291445089d108663b443f18f3b03a20b641a784cb0c46022443f83131e7b173c788c7090c0d188e77d8f05137e275c4e88a6108763c443114f3b9da21f8c21986f71dfa132c034834f06260b6469b4efb948a21fc7828a61148a26fc45081d105b223443cf84330a563bec0368f0d068e123c6ac80eb1e753bee16c88d10f3e10cc768831300d2018477d8f3b8e82193c799c71b12f53cbe17483c89e5308841374f0b823a003a522ca451e5d32fe5208cbf0ee5291652288aa9b9b1dcc67d83c0948b2984794806d148a0b446e64a4594c23ca40368a451b9b0d3c2658b3381121a2a522ca451e52298478289d701ee10ec4e889bf00da3ccc7858bab1482059c02081251da210cc21a82d905ae1e943458b3305fe003c05e83751b9a37c44fa856317ba28c409c4f299e0a29844eb89bf13a210ec3118f331e213c9e149821e8c4738745308f05137e0b44311834e9c3b3c144df89d713a2298421d8f251e220b4470e8d13074e016c01480d9001d38761688a611e0a26fc7628f03145a188e6dd848f1c3a188a522cf05137e3c9c7978f29060222ac522851b0a5a3ce60ac8e469e533cbc3d18f2911553cde0368e51016529167828a6113ae27447628ed11e0601b44bd8723148a2bec5b58f358eea3cce379868a948b2be4522857302d6123c798c0f714593cbe34288aa9e5b0b441a34f2791561a1445587a31e4e3b441808f299e521a2a795ca1717fd3c9e78289bf13a21e8c4558a6113ae10ec036868b0de63c9c7628f291e563c4678580f71e213cae78289730c4628b2794cf05137e275c4e88a61087610d459982d11a260e9c06c837c9e4f3c144558a6113a2275c4df868b0e361c5c21d8301060e1fa4599867f1bfe344a521ca43073a2da45544f258de61bdc0594f238a3614a43b189b89e43096406b82529e3f08b414982529e3b146c4dc4f1b832207c278cc02f0b6d3c5e11882529e2b1a3c6c44f139a32059a788cbab148205aa784c2d11de12cce29586f31e1603dc5d58a4102ce05ac0948dcd13fa2e7455f8b331e122bdc5b48b670ee61dd43a287250d553c164548f0503a13c3e1a78f0d80b60c4a785caf516ca1dcc3ba87450e4a1aac59a8b5b15823c24290852708613c262b98571092a141c2184f078d163622782c8d11ce529863498a6112fd3c0e22b845b068d29864df8c1b14c232ee295887e94c332ec63d89d70162274437c84ad0ae62bdc5b48b670ee632ec63d806d13ae02c44e886f9095a15cc5798bd114c207bc0d589bf183610cc21a87430e9221fc0a48561052a0a3a65dccbb1da13c0628d852b0a5a051c7234cbb8d2625fc34984331976025c45587e3062621fa77fc74902923bda77ec6d90de6181a65dc693197622aa77bc7430cf932ee4df8ef70a56275c4e882e90d2610cc42d87e3062601840c4818d022e045414a82a70e9232ec256857315de2bdc5fa8b69155a2fcc5b383c3133a1dbc1ab872503a21e9c7084efb8f8a191c32186771df31c5c4bd4ef78d260bfc45583e903123bd60818ef3821e003a778cc2f074d3bbe14a818c9ddb0b441d34eeb8a5215c2774c4cb1dcf068c10a4ee5849e1c4c12c4ee38e0a087a770c4571ce53b7e6ad87729dbb21bc4544edb8e46096276cc22d05193b5e2568ed58eea336e66d85749da726a44bb4e4f895a393a768c34908a60d32762c45508b20d1a761c9d71b113afe14d818c9d7b27bc4554ebb90ea0d3a75cc87f11553ade2e7867c9d6b2324759cd0117612dc63ce8b9517862dc2758c8dd13393a5e43e88a8979f20a45d28be917212c9e5d58b2694eb2f3c5e88bf891f337cc38c828e8c4710d422b8453074e0ebc06c8e97099a10cc6178eb1069200a443a800f00ba015c311897b11f21f142db864691f334dc3d288f90fd5188e21987170e3623e431187c51a6e29d2311c5b70c4619da758c30105fe1e9400780350f893abe0888cf71d4f003c17f83489d2f26fc4ba894306fa34ca746c7f3122d39f63ff88c89cf703ac14a81849ce725d4388897c95772f7455d84309c2b070470a84309cdf0b5c17f800e9cb333643b94e4f9abe15ba60dc6931155306669b88a8982f26fc6994c1390de26c2607c1d1114d303622e81a8981703ac07b874104a9301672085930a7e313a442c88518150a1e1438c049267305c60c8933183526c64d88c1a98073b1460645598ab23032145cc1b182e3064609828b181503766078c0301ba3012725cec31825390e60c8ebf183538fe6098c171d7a303a71ccc031832303c6098ebb181938de60c8eb9182530466088eb7183538c660b8eb51825387e6088c19181a) (q (ReplayFast.packedGroup 6 0xf1a825c73520931d5c3c850478e6a41163a98790a0871cd43ca50419c8233bc2648592a07f1bf4304503d8d7a008c0cf503b8a160d4c1cc4db5857e36d2560cac1086140e65028b22a06f38ec5f850359a361dd26edc0f71bb6405a819cddb20513e4e0368f92a06308c4738502f99de1632816c70d0e32094a815c1a31bd940a607b816aa04f04bc66250258e6e08dc811c25504a600c40d45021846e0952551c33315462fa4548501f892e0cc26a9cbdb1aa539165ed8e44a03b182c390501b8e8e339e30986ab19ce2c7280cce6516d5405e0978166a02b0d5c3094f4787920d5c7a35013843a00ac6f65011856e1e52807c7031f1a1f94682500d829e19ea800c5412001402e28b8ced886233b456f5009855a164a803c2a10b25401631d876d0c161d0c33a50038e0e3412800c54708713fde14b823116253e362ff8f8d0c0d3f763d683329f1b00bc2dd4f3f8e9214ec097826e9d072494399894b12ed2d9e22381f096270954129803118192be64d984dd919a33ba183c6971b1107f639183071fee3a0c26e8f8d0a563cfc0fe8ab793a2074445441fd8e460c1c7fb8e8309ba3e342958f3f075e0af40fe83510de64004589806d01122d9c097873f16d62bec55b8af9078215cc174848f06992c4e74186f30e460c1c7fb84dd1f1a14ac79f81fd162615cc2568a1316cf0a4c12a8259045a254c7e3897a96270c1c74184dd1fee1c8c7c6852b0de63cfc5798af515ee2f445d58b69162629045b381690ee604a409687451fba321c3928e2119593cfe1d782bd1e7e0b544e890018116202c2558e8506663ffe5798ffd97a22a4a7c6c9bf1fe63cfe1d7897d05aa0b8418a4cf59476059a26ece831fee07f4183872301d603647e3897913a226fc2958f8d0c4614ac1d180eb1f823cfc1a4834f00ca1374181843889bb14ac21b84e109f213fc67a8125025e13741498e7e9e7f01b4728809a9d073fdc0fe83070e463cfc07580d91f8e25e44bd89d1137e14ac34588ab03a23fe43df860300da3a0c43a4f3f8d163fdc1d781fd0e4622ac7fe802d03a21f0416a897b1f8e00340718f3f016a081412a4ffd915620bc1d78ffb1ffa180c3e181d09ffb20bc3f087a50f820b7c17085cf001e038c79f8255035208227fdc6070c121f843e187a49ff3173c7e04e598e8639627fbcfe70e521c8c3428ff58ca622ac0e88fdf8f860eba559cbab15653f7634281d111553b764e28edc9e9b0af41d24ddf8c3620da0fec3070e460e9c1d5803301d63f9c7ee831512fa25ec4e889bf0a563f7c7a68fdf095615cc57a8bab14822bbc5fa8bf3126a22ac42d81d11336377c16f87c30e8610e47418f8d02ce13f4281806d010e0494304829103fa0a327a6c0eb006610cc17287c31f823a0c7c6806d1e993f7e7c6868a9fbb0eac7f380eb074e0c1c39182d105aa3fcc2958fdf12fa25ec4e881d111561a2c0848fc11fea0c0c7ee8d59091e12b46d4834c9feb3f9c4a584389fbf0eac7ef83a69fe726fc76e4ff1869a121c10d4fdf85aa3f9c0e88fdf1fdf27444544fdf85aa0b4446b4fdd80da022425f834c99eb3f9c075816714822eac57a85710ae610f424a8ab988622ae45ed8cf49f3b29045d58bfa860f1c8c7ce89d912fa3f7c1d383ab00660c5418383a70e4627644be83ab00660c547ee4fdf8e463e744ec897912fa3f7c7e3800b01b23fae18a83ae9f3b1c8c3948fe707560ebc7ef8feb1fde0df43d088350c9e194434b803b1f393fbe00580e70c9e194434b8fed8f8616e27f5c43509fe095412b82a91fd300dc0d44fe78e5204827efc3071fbe1ca40908fe59fb60eba7efc72313b225f44bc8fc700163f7a183cfe11fca1c8c3948c9b02420ebc16883069fcb3f843948fe382420eaa7f0c9d911513f7e7e380e30212095c12a8c0d05513f761d38fdb85aa07427cbcc2f05fe0d941f18c4f068e0b4416a84391f2e1e927ecc45b0f820b9a7eac53f1fa93f5e33e87150cf13f562a284389fa7313c2c54fd190ea0d227e7c54d1c8d3f3671a8e4709f20dea7e5c94912f13f2614b8b2c9f8f20cc280837c9f8b30bc1d54fc39f860b4c7de800e9f870ebc7e0c1090236003a7dfc3650746313c1a24fbd82123ea264dc11b19353eee46f8ac29f730fb41f58d3705aa0e941a48dff80ae37fa7dbc37f0f820d1a575caed15d53ed607583aa9f67313c2a2858a9f3f0bfc69b87a51b7e015c031834d08fe1faa6dfce351b7e3e7c1d183469f631c5c7d7c71b0cfd3eb646b897a9f5704347d4c36707553e9e08f8c9a9f4b313c1a343158f820c527d1c7c1062a00ec38d86509f431c7412b4f9d85ca116412b871d1f39388e71181c09f3f0ebc1d582d105a60b541b28c2f06ce10e400787a51af60d34748805d1cc13e6e6128d3692af255c4894a0f83520aa2183c2d51f360c1c21c83051156283c34b430586060c14007836f0f49283e1a68a0f06fa20d47cec5b90ca1283e071815d05520952183c43706d60db400787a5060e283a7cdcc4f09fe22a42c282549f3306ac7734e9187da3a447234f978fbe0d3402c848c9f2b10c449f8abd17862f7a7c9c08b010e1c0c10e4f918d063e3e425889a9f1b022c7414f8b8e06181a7c4c7e306213e1e04388071f0b05ac750889c9f07132446689d51c653e06644871112e93dfe35582cf166a3df65ad8a809933) (ReplayFast.packedGroup 6 0x2b165ee8ac4800f2f740034b3f97ba2eca58dcbdd16912c165ee8b1a94932f745244acf97b62b3a57dcbdb16092a165ed8a8488ef2bec23b445195f6114236bcb690dad01565b4805496532da45944b3d97562cf2506cbab14192ce65e88b3895b72f4456d4acb97a22b2a50fcbd1143d28465e88a1093eb2f444fa482997d220a23decbe90f791b065f486c089ef2fa427b4a1997d22862069cbe901a5009e5f4802696772fd459d4ac997ea2b2250ecbf5143928265fa8a0890532e444144b3d972620a259dcb8f10511f765c287dc96732e0c3ee47bd96f61ef259bcb7f0f792cc65bc87bc965f2e043de4adb96fa1ef23cecb770f392b465b7879c959f2db43ce46d7967e1b5a566cb410dad2b2e59e86d695932cec36b46c196721b02355cb370d552b1e59886aa958b2cbc35544f795b613da23bcad108ed2af6567847694532b3423b4a1f959611da50ecac908ed1146563845094332b142284431957a10c2069ca2901a5015650f80549423287402a4a0994320152013ca09004d2836508802693eb2834013400793ea001a125c40f1a260b441d380d9086a188c4ec8fc712f2313c12585929a433484082829b197242aa6dfcd7b1b7d4406880854e9f3f00347cf500f8f3e403a691c9c31a4538be2568e2e98f3004c63c437f8f3e0dfa862c85321893dee0aa8f7a9c9f1bdc7274fb988063ee2812c43520490a2e4e3828aa2a326f44bc4ed393463b4a7c8cf910d1d3abe2008eae987b1b6461e50b5819642d2856d0ad215542261559088a0e30fdc8384f2d87ee3cb28a7c2970b25401e4ea90069d07274c7414f238a563c8a73dc0f71cf5387e34a8e1e991b1d246464f0987ee3c2268ec9ef1a393e064658f809f6f3c0c7db4fb3886e3eca8a6c3fd1f7921ee349887a994f14ac6534e0d825e3832640c52f190130fe2558c3ea223276c88851138d06444a8a5c689208d45264e18d96a28f270c2c74c0587fe30128a2c2a9157d425e2069096a2870fe455f505187f24142831c40520c5414e4f09052a0970a648255041939241028a0c40b0b1d44fe4e98c9e9c73276c71c513d88162cb21f8c11707e11d960ac876494370fe450d513b938e30ca117c297045d323e4e08c8ea2731d0461b513787fa36221b4c3fd06d144d62018d8892ff26fc4bf4d4393a2350a592c4cd164927ee08189faa267104c6584c3987f630e2898c54b1be144be0da81eea25b08c4128512b83220942894c19d0ba1449e0a9800ea24b05540074f0b82163c2a79cc54b1e71448e12c8255034208b4007512183460962549c14f001d290625786f7101605ac5208a3f17562f445318b6517a62a4c0f787751d2a245c19887270e8a23840278e2496eb2dd40f8511f800a172a88ec6190cf1446e45c8912a2231ccc88851198cf619d403185d2a22f165478251018552146c677826f0346440288ac2eb0661444e39e9111856e411286ad0d5202d443e4a38976a21b0b041cb4e4d9c5239340f7510b86a62b02884c2bf0665441e0d8874704e144161738348a20711e412a825909f6115421c51018442094a87fc6f70e7d43f60368162a1f713442c94e07928a3142556ce0715592fce5fa8bf2a1f3094c87bc71f12ed43d631f90f397ce17c2878c8e1122d43be5fa88db17e72fcc4ce50eda1d2044c08388fd21d732e40c650e9831e062c09e8cb8a1cf0af401e4ddb8e92376a872c351072d438e37990e1a06a05aa86fc50106f53c6e5318f1a86ff0c041a3834d06fe0b5c74850dd98921cfa86dc7350f2143663798774a1af022c07b86f302d6435668d873ea1a71bcc66250d182a2003a867c09b05fe0d32866c72921971dc4864cd1b02cd431e3949032a18b22d41618801073a1ef45528bd116f9430e1ab893710ce43064cd8f2b078d42fe46f8e229beb237448b45c98f3a17246fa8b6e970f1f3c3ce880f16da2f6c5c350bd85de0bac6de50bb8e521dd285cc54d07d92bfe5ce8afea16f185433a50b5825640e681c8612a167021c0b550b1916e3972857c93512dd42ae0c690ab031d42b604c80a51262003c082818aa1570444498509ba14e32e40c6909b031d42a6088800ea14f041409f818a966b2cd435550a5917225c2851ccef0b1542863aa867ca13f11e426f84350ac94276082909b822205140075099926a266a84bc18d0316041467b5095835e07ba849ce9912e1424614e859314961504720508fa0021622846c3650755422e0d0824ea113083c843c73504a52afe2c98abf1495421645b85aaa107104c15485931c82292c29f84f9025e3ed40b35081852e390283fc1251c8d41f63ab81550cf941ee116837ca0f31d1464350778476313a83ac0e70cf13df64008c76949f0b3c7be8a4e93e307bc71481f1035e06b400389f113ea2f6c5ee8a47177e23b448988b9116e067a839c7e91c8d41c66278301143541be2cc859b14013f763dd8fdca0db0a5c650506b8562164a834c613126e25a2833c48f1d9f236c6824abf8a7e39024fec1af035a06c400389f513fa2f745ce8bbf157e3b3c65b4f2d86023cb2832cb650ee129be5378b5b153d418e1569050a0c30a5c82fc54b1c814176347887f18c9416e0438160a0b32cac555cafb1555415e1cc90559e9628f2829c2b120a3390429f8c9d0b25413e161880315454136177833095472a8c1ce4f479e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x24fa691c351078d05be59f869d22ce33fc0b781891a46466a6dfc6151b7d48664f18d889fbf3f7c3295217856a02540c64e8d966a38447468c60a3c724647568916967f2cfc34e8117055e1cf40c7818b00ae30b27fac8c90b5a35c65808bb8967f045c59f4d4b8e921bcc3b94d43902e0e6259fc69d167e352c156818a967f1a7475c8b3f0d3a352c0c491e30e9235c457b8cd92432350a6b8c69d03160a9c8f1852d0d3a22ac0e8920d1849350e34e876f0e463fd259fc69d242e2cfc3798f42967f1a746a5818b23c614b490b8d4315ee33640c48749167e1dba6a1c573054e12a42568d42967f478c296806d0d3a1c8c3298d891ae216544e8803f012a025c2568e2f101647b45798ccf1ffa2ed44db8e2906620ccc2f6891905de1ee422585cb18762cfc58352178d3a352c0c58189242e486637a8cb9012a028430c8c2d0c9a16e4386879f0ba619da90bd1e30a223d6457b8cd915e63ff46678aef199214b403687490d3a0a9c3b787230e4e35c404b88ab0952216c0e881ef133a266c3d381b11cba1f2c826520389ea08aa6a5cd4b0d3a466c8f5818f24060ab2909c3af05c20742901c69d1a96466c0a591eb031e480c39191e30e92484c57b8cd90ede1bd415352138a76484c153521585a60d3a909cc9b241b12a42b952038c9e19b44554d4b8d3a480c908813f241e466c008814b028a04948f1920d1a9548464ef8d88a41f0acc65c818e9a9714ec3a486f30ede2dac53d8b63136e299c88382ad031e4584036880b095e07c46a58918a41b1a743918d71055a063a901c69d24063d0c0a5869d23c614ec09f8749240a1bcc256857315ee33643b7920b8e46462a901c14b0d3a478c8cd8011027e04942888eeb15e22bbc57b8f4b1afe33e466c89f324064812904c85b1155480e29d874921861bd488392030ede0d548ff87271cea0f1c429886913fd481e2548edea40b32e4153818ea40709c437a9107035a1dbc6a392018e4e39d28ffc35501820e6275bcc830ec63ada8fec2c1073947ee3f491059da244128fcc19f03d547de3ae8790a3eb2c345e351f3886e0c428f8c51f0a4a47be6eb8bc911d947b62948e84a3d700b41d751e982923d6a8f3c5110e814796387864ca3c71a748f0cc831155477e40e896ea3bb02340f7833108e20bbc476413d831e062c09e8cf6a3b70b0419951d9939a36228ebc35306ae36f28eac84d1135474e4e782b10b1d47463aa878aa39f273c15b8c32a39b022c7c251cb96422a7a8e4c53f1b95471e4788d04a38b15344448e46a387022437c91baa383018402f848ca37f186c2e851bd86020d228ddc8050be145a602b9168a37320140448f84a36f232c2dc51b590c6217c63051b3938625f44bc858b128633bc46887a4a313270c8c451b1928e25e28d7c80523493eee48c890f09363eea8d6c6810b5e19228d5c15723531a045ce51a7810e406487f51a5a32e3a52083c113020e003a8d1c15705fe391a8d0caab175d220644388810f49467e59a8bc711d5464e4ea919312f2251c64e519d80da0234159818ea1d7212416190eaa337051409f800ea3331dc48cbccc1113946564368a531731464e4ea858b09ba25f28c8c7490ee1463e35d85aca31b1a0c8c5c6150c9d46264bc8947189d42de34090b6a30f1d0467f51858ff61fbc4ff5183907a460642f889aa2ff134c4ea8d051f0638cc8b788cb09121f9c1898f0d00120b9c1a7517d81162014379884d113e2ebc5d68e3b19b245dc86c87730e4e45ee3a38e74a2f32b3c2e18e44a2ef05ac0b480ed01e604ac6a35175939245028b9c2a90392408421c51718552096412a81a3046610e28b7cfb71c6545b63a9916b8c2a19da8b4c02f001d05be052809902de003c30c864d0bee1c3433b51678316063c0a2813f22cb029400751638dea36b444a51618316063c09f8cf6a2bf04bc8aec89d22b73a840b451599b82194a8abc653185a1f0c02d8346a2ab1bf44f0878aa2a7211445a90eb912e2b6c5d350ab8cce3d8a6e0c34f069a1f0c6e04fed89a60d3a7d9c7531f66185439e864f0c92035401a800e9f67018c85b4f9f93c2201444f4f978c2a1d4c33d4eaf8dca387e46f89169bbf2cd473a8c61058e351a6dfc73d0c9d348e2d88bf58c2a193208fc10d023e003a5f4cf630cf12f7601d8fec97b701841a64bd18c2a193432785b10b5e1c34388867500c6173400787a501be377a5e1c5af0c052f06327870d0cf52ece15990ea97571afc4fb4b9d8b9e2e4e30a867897230acc84d4b8f99ee003c40480a4970b27242c54b8382ae391c034867c9703313c2c44b7f85b2233c22f4b7d9be20c2c41a861906f50c2e39b864e85bb0c34185800f05ba10e25bdc2630ee52de61fb8dbe96ef103c7cf4b6f8816348a5b6c3f91f2d2da63408f7a96b704147574b5993b6387a576c3ff1f652b965768ae495b32bb456c4a3995da28e2517caed145d29465768a5095072bb45414aa195da2a8252dcaed14b52cd65ad8b34969f2d6c5ac4b4996b62d3a590cb5b16412c365ad8b0c96032d6c5804a3796b628da513cb5b144d29665ad8a58963f2e7458f4b0b973a2c2a53fcb9d14fd28d65ce8a34944b2e745124a9d973a2a72545cb9d1515294e5e18a52958f2f0c5634431978610c24fccbc313f12d065e18bc096132f0c5844a8997862a22568cbdd15a1) (ReplayFast.packedGroup 6 0x1b4044882d18ba134414e8f0b186f0714921402386061bcc08980eb02d634645b2877321c61d0c51f8bb5199e20b462e87451b1227643938f0b158a340401f815514aa2c1c57e8cad115607443d385ad004630dc0f8849b038607a261bc29709a2026c0e28985a4c60852181c82d18ba044c926806d011213444c2830321b21c8c61b915911550c0e0898b6b1c76059c09284d1053a22ac1a7834d03a21f0c16d82d90c9a19ac30c800f038a0c0c1478541087149664ec8b2c930b4964089924d00fe01cc044882d18ba1bcc0769091140a27344ec898521b21dcc935c72724cb1d143554985905a31740898089212227644e6807f00e603b45028c5702be134403686f316c22dac5b18cc7142e26dc93288ab10b6322c1a682e907920f1429b838707162b0445c890f130a25aa932c7ff0fe622ac1a6879d10b60ba41ab83c4a4b320b4089924d0112134462e829d0a961622926c82d0de6044c75c924d02d6438c51e8a3f1a321c8c5da8b651b12193c3298773139a2764305859511561d1439385f110b639d43ff87f313fe39741ab8841105149364168c5d052e49342c7c9cd0b1d493608980f301da3ae441686f324b2495c0968d47249a43643b987451b1239d439389d8a49b3ae408986f324b2495c09680f301da20b45b28b63162a26dc2f785f11b1222ac92889d910b607442df87a72499496608986f301e603b441687ff0fe6362445589d910b6074492690d90ee61c8c39387450c9e194c73a86190b6a351c01f800ea49b03cc0768b6b16ca38ec0b4812d13f2281458e879d06ae210449b8611167941fe5b28b15249a17c26b5c7b7231d20b662e86f3022620b4405808b20fe048492c92571ad6049493281fd0ec61dd47b38b650b7a49a658a85ee9ad741fc41681130116202c379925924ae35ac932c0bf0956022c40586f3075e0af41998a97152a2c5c74f8cd917a617bc2f88de10ee61b2c8f3c01f24a141fe416811318ba41fc93280eb23cd499e57f8e74a4cb12ac045880b0de605ac8718d59147e3464291851d1ffa2ed45b283330bde17c43b982bf0d961ad456151e7a3ce12ac045880b0de6496492b8bdb024a2c6464187630bde16f433e51e78956022c29591e701d6356283fc82d0956044c045880b18ba497c2ae887d18ca26fc2888e4915e62bd47fe8d19066205a4174907ea4bf12ac045880b0de6479c075816b24be356451f850d0a0e149c7fe8bb51e162aec198803f150e36dc17d51e78956022c40586f324b2495c07680f317b62c645b58bd70bde17c43b986cb009a49425edca991a1a0ccc1c68574905b20b409088ab19063ae4089882d18ba1bcc29581d10f4236244f4862324ca01b404492671eb215cc8f3848f1e160a4c6e08bdb038a192410a866b24c5499e07586f315ea2bdc68c8cd902ce1dcc09287431e160a4c0e282890476090c21c84bf04294996075816b1ab2346424784ad16ca3c2c14981c501361dcc5ed82150e86498e1218288a4c30bfc0a98e46a4bf1bcc0b590e31cce28fc68c85210a4e2ed457a8b650be215d43b986b50942482e3a28ac2905b22ac416887e9fcb08ec21c482d82263f946c486f323c227a4416920b23ce462a905c52b1eb2399c5798af515ee03b40798bb51a3233643a081690ee6194c09687450b2a001c5838cac905b044c4558fe51b1247844f4862318ba01b4044920b23ce0a4c327865304aa20b46e0823b097e10e2905d1e11eb22bdc66c920b21b1497614784fb0511496e0768c569fcb3f944554c37a1b21c8c61b525782d2495c68f52598de605ac8719257947e1c8c5da86530b2a17c292acde314fe0b3282bc12901da0d5482b8166a4a715c42ba84630a3a12845605251800e39145838afd0b961e5c46e918f121d493e0038a869f373e6c455524d8b2a2fd2925c8ab1fb60d3a62ec11318ba476475c92478de61cfc5b58a7b0e9204bc509853b00da0224045827109a206ac15492438e0a087262ec11318ba490c379873f16be33245b28b1516d638ec686852d0e9248fc2b98e85091e10f425684951f4e22ac42d899d120637849238fab219e003a924c12502cd491e39f8b6b1c7629ec0978a131e7e059c03f80c109ce314a921c6f30e7e2d7c6648b6b1a1a14b43a4923f0ae6143428384951bc6490c48188ab10b6267262ec11318ba35aa922c7270e8e2cd2921cb6b16ca38ec58a8de122ee01fc6a39241824e3d06076816698bb1bcc09785291e8248e40fe87751a3e2dac0458073142e343471d85710ae6059c2878509092a03ac1d58abb06a2317291cc12f0de614447758af515ee346466c901702d248e486c523f8e7e14b4688523d8da223b291dcaa715e948e63b9872701da03cc039874718a92cfe4cd8b3f1339487e2e7921ea46f1cf482452358e7a1e42919c73d0ca548c60e182fb245f2a2c52b522d95fe37e2915c295031548a627f837a8227045c089469d9d1a2cd41ab8a8d05f20f0a089c1130d3a0a540a4818aa44f2d0c37d52258c3207442d7864c968314b43a485110ae22bbc6bf8cf9199227cc883827119160f241e3899d035e1f641aa822b11d62d04535522388e20702910c5cf031a1e1c3034d439272266a59fce11104a350a0b7c18f0316029447e4113967e05bc34e81070132044c8cd85cf1726487e5e181d0a43b466c0c6521b86ae)) (q (ReplayFast.packedGroup 6 0x2d29afc7090c114d762d8935b82ae43429acc6df1ce94d5e2548f72a6ab12a40438e6a88bf131c0d1845ea6a706ac10e4c5d855231729a8c4991bc54d3e3a1874902b219ea183c30725d54d36247891697eb24e427b4307860e008c34b88ab03a216bc0908bf4a69734640b053498e4609529a3c4a50646378c1c983551a8d4d1629d899ca687375c9265341942e0f0299fc9ff267a06ec6f1533d93fe39746f188e113313cae7a38f2b1c254cee199833126730b0c7544319942e0e4c18c83c0a66f29e45fe5335894a375a999c6e91ce94cc616082bf18a5341e6838bfca65322d44298970a3ff47fc0b0903b073a010c115801704494c9e092812f244b1d8433e4307a652044c0118697060e22ac4ef89d10a5614442b88af51a324cc49939225264a03ac82d53318d2e04940978761264a3c2c8b5c5cf22d54c9639b8cfea44b48949928f0aa65f199c3a091aca65b0f245598a76a6570c8c489532980461a5c45581d10b5e1a5c9938bf503a216bc34b8f0b0b9e1c242ff532783a216bc34b93271e162fd2993c697013a487a992c697013e487a2bfc2890afe0a42991c6f721c148960e885af0d2e489432688750cce180a855c5af235a194c85593218c3221d298fc51d0ae14c76269858aa637155c17e5319a602143c2848ac1262f124498ac5270ae54c4e1498f9aa623135c867530f87560f8c7efc3ab0b160d9464e40238d0a22ac01181210e6e07443428fdea61b3c2c891530b8aea15c424e8491261314845605307938a3a5a011c02325d54c1668686ab260315c49808574a607399c73593018a4e148424e8dd6a5ff1d044be52fd94aa0702885ce23166a442c6b952df94e22c8a011c1130046022c96f52f599123fca96cc6db249919b63738d1e80474bac011866d0d0a3dba336c0230cda274496b466da5b214ac08992f500fe01cc044806d0a223d645778af719f2336433652fb8dce1aaa336c6850046135c1a682e9022622ac42d83c9025e04a4149866d140a3c2c8ac81c525f31b6410e52f7938a34ca97ad2df25d54b8629092e0a5e7068c12752f19b524bbe00781a1043d4bb611680e8a5d71a1475c52e98e6e448a96fd2df25b14b9e3618ac2a5cb310c49552e3966a148c28e92e1893e2b02787d16f0f3e34147878e32a5bf044c01186851ede362429589d10a223d647338af515ee03b40798d1919b205a409692dd940a351c8ac926b8db61b9c73a51598ee649ac3ba466d8526135c34288ab10ee0744438866d22b20d1c1a687c31b524b6e30c864ca2b3135c2408f0d0e6e456296cc02313be4b5e3428d88a5ab0aa42c94b7f93be22a469b84d315da162c29f83e708720d1c22c8b7ea5a714ec1e44f0f8f8223c478740238d0a008a968c3a306914b3e1b38da8a59b03ac0b552cb8aae0faa964c2bd075d4b1e52c81c0a58b001c62b8a551582070449c88df13313eae00f8dc89f4f3e9c7d5800ea587125429185728aab15542ad8438a5830b441a24f3b9e7625e295fc5451ce6116c21c52bd9c7605a295dcd1316ef3ef41d78c9b07560b540078c2f06ca2ddc21c4dc99b9203fa91ec917247a17ba917c2f9245e070295cc333256f3ff451f52b5891e1622959c93912d94ac60078da924294abe4e688a8a55b14dc2988de2a4e30a5c93852ab892a4aa62928572a54f15d42b884a1092a4a9628f8de2a54714342838de2a2470a4c89152a1824a4a7e118828ca53b0a4c12a529b839e085294cc79f1fe54a5e2c4824f0476292a94ac1a104b14a1e45c9286a52709ec127529184e23e6421c528f89a21622946c08b095639aa945c54d1c8131762a581c518b94a26019834ea50f129448c528586ae27fa941c51b0b114a0640583af057a0ccc54b927d99b24362011c023061520b60e28286804720b4089802301d63ae404581fd21c5496639b825486171854185466d83a249640aa866d029e19342da800ea4b32fd42da876124af0a34147822d20ff07140074f9b8e6e096262ec1531cfe08ec5beca4b0b1120b608986f31f36008c405882d0116495c0928c5d24b2152c14b907f0ee61d0c146887f04762df292cc82d23b23e6c0118113105a32c4379880b0116495c096812924b149ee4ec9090a4b3022c40586f320fe022c40586f321b21dcc39187270e8a194c3558595140a17c40798e6516313e6e089802301161bcc40580eb02d628fc5da85f10bde34645b28ffd105a362445589cd13b2438c3b987270e8a07447858e750f4e00fc57f8b0b0b5a172c16087db065d30de090927682bb344c8004023905a3e6c6c48585186e044c41680231f36492c0ae8fa724f6003a7cdc113105a008c3798c5d186e49647cd81fd0eea2dac5338d132002022493e848f189e07bc7d383ab06d613fc0d5800f24ff055473f527d98ba20b401186f3186e49dc92cc11f24b249ee63e858524f1496608f80eb0226022492c8fe70eea2dac5338e3b02c6049489e8113011222ac93c81d1091e15e462782d503de0e9c27f81ab1cfd49e6455924b03a2016c16a8346986f3174416829d09a2008c61b92779a26423a61bc4d1053a043408f8da9186d49c69388588a4eb22e4939c939126e36f2938c297091e313c0f8823b0322093a937ce7f091e34a2936cee908713ce643f8f38a49b1c9c3554303838a026c9214023905a476408983030046) (q (ReplayFast.packedGroup 6 0x435432381671a322d943b987431e160554975464781d61bcc86a8b3083771d1473a4107948227440dd8023114a228c083841f108242dc59e80d51bfe181c30186470b6216bc384800f0e2e01847d684cb12f63f641a54b3d97d24c8433c4a41837603ac52089c5167a045c5a0c52b0a223d647338af515ee01cc03f8d1919b2059c09492dc967b06ec52089c50a56144401188a5114603ac0838f5915e22bbc57a8af71e9635fc68c8cd9105a2cf40b0806d108242dc7c586070e861d8488386d904e23cfc3b791ff16821c9c4298b3f90d2312a59ec02311462294083812f1663049430a9390948306ec01188a5114627a452081170a22107c91c8763166219f40aa8f0a96631d8c0758b3102ce346457a85710aea146c2568f0b0526055459bc067051d2cc607581251e16019c02e8b3101120a4c1478ee90aa92cc67338e6b0a3612b4149828e948306ec4f48023114621044c0c75f216d21062e78f0a905b0d5c4208398820f05b40bb81070b9e2fa20ddc02301d627644e689df083210742c3857d1e1606ec045924702aa2904416482990ce20a24abca751331183e160832e863340643b941bb9e16008c2c3841d0832160c4ef89cd13b2229445180eb167a1d2409781bb0dee021c257905b147628fc68c8d7f199e2d9479f81f10ede08840c8872304a506ee09787490a76430c2e7803f01d602748d48efd0c06017c2ca8215032226043938b3702c201f40dd85130a16259c4b2895f063220041618b310f7a35fc6648bcd04e2266424c90be8633430c7958e1110d24e644ff9350837714ec86190c51e5638444348ad114a631843ce8b07163a2cd462b85c70c1e0d5418c8bd717fe2b344cc8957037624e499a4b378a76430c51e8a3b1e9635fc6648271166e257c4cc88e1217d2cde29d90c5167e384443489991cba256c0dd8e86930314ec09787490ede2d845b58b5f19b2285c53d8e3b199209c40b0807d1302144c28586c1267e22d4429880105862cda99fc53b21864cfc7a346c1916e1b024c0c7490a761dbc5b58a7b04e22d7c6648a1716c2331c8619329063226047a38353117222dc99fc869267d2cf678585cf0046229445181552449255e59e8956a733266453a891297ef0b0c1ce4bcd979a2fdc7be89579c22255c4cc4b3d8f32219c1ab89371082384c59e8bfaa72f022c871539586aa315a18ccaab06314e463b0867a93034e4c3b78b6116d62d8c6638a17136e25b47a3898127214e4e9c98f4710d2219c4c6898718c225b462b8beb06aa26dc1e0890f063e244a9c9caaf1562331c4db896d13064e46487832912254e3e19787f513fd36fe15b9142948b0adc6cb411381162912011c11300461a646df538d86ca158a9c5cda905fe0b541a44113822604829c4c12f24314e1e7898af49cd302244058e68a70b02247354f039e0623529bbc00706ba2aea9b8c7430f194bae30a867aa5af34342b641138046044c4e593708227044c96b41b3940a06cc6eb4c778ffe31da90ccd2f02cd39a625686f91cd215d2855c00f1b520b6c1a7411380461a6408988aa8c233d6457a8d1902c217b6092812f0eae19ea089d2190046275c288861102261a6442d81d110fe14ac7ac8aef19f217b403690ab26ee057c3e183c905d20d22855d0ab022617b404492190046275c288887f1eb22bd468c88770d32059c1558125025e1d5c8b682310ba6019c14445eda432008c4eb851110fe3d6457881d10f4e216c4ee90ab0d32044c2f687f325d603ac07680f326ee1cf42da864f0c161864007803f140a1e74414c357108224dc41452eba432008c4eb81d110fe14447ac8af51a321844089869902c2049409787570e7a1a743e186150c9e19dc785805d00d20d2234ec6150c9117b690c802313ae144443f8f5915ea346457989b7176a2bbc67c852b03a21e9c42d89dd0c22044c85586990bda1a7407580ed01e64ddc39e85950f8616d43278619001e00fc50292eb078e0f241ab82e90f3a0d2446e809b0df2245a975c12f26fe1b642f8469d8c22486401189d70a2221fc7ac8af3176a2bd468c85ed136e2bbc67c852b03a21e9c42d89dd022642ac34c8161025e04b43ab873d05321e3436c89171232237447088df116e1a728abc349069e11ec18945ed90fe21c40e88023022642ac34c848f1c1e17b407593770e7a455c6e045ed82c20494097873d0eb61b6430a916d0c9216f42ca85ec8c23008c34c8ec325ae42ac01189dd1016486425585111c922bcc7fe8aef19f22bc408990ab01160ccc16182c10662008c34c92eb115614ac176885b1e8e04a41d98a0526762c8c42089370c2220a29c1c93712dd4e0637f875a9a8b27e46a28430a6ff0a649bec7570f194dee36c86ff0f0e07c438e912aa6f30a6436c86ff0eee4dd60f7823126e9493e92782f8a6ef03ac919537583560a227d9cfb31f2d42ae0118699115607449ba873d21554dd608980230d3222ac9bb81d10b5e4bac9ba806d1c9618229bbc0eb0e7a33fa9bac02325ae48644eb8511139614ac7338112a433008c34c9218a6e71bfc3ca53718d3236229b7d24d26d21aaa7afc1591ebd4db610b8ce3039d4dae0ac8f5a860f04940978f5a8047008c34b830711554da6374877484eb096413a8256a6cf1d445638b54860f0c1c6415365a356047a9b1cdf100c20fb29b0c00b001a) (ReplayFast.packedGroup 6 0x287c5fc544b8dba512a94bc297048e091411d9297149609ec6f6544f8e8a04b4094812501ee15fc14681ab0a36400421d938f09320bac47090291d3e2af2a26c12d0252049407b8857052e1c8c36c870f0e2619dc2bf828d0b7a06ac28d90010876512c858807d13f2351c3ba8b1d1cea2d8445b8c6d198e41a431d544b91be1d1436b8bfd133942c69c7849905d623845148a1d143e2a545e58bf9222a1fd4858538f90ae512c2858ac11bc64cc462b8b350b4a18fc5958aab15320e5c1ab83b3271d512e74d8bf115560e7481d9330a3a31bf48e8544993fa09c291bc2a3246d511e2548332a88b11744965443856a30caa20c2b520894dce1559372a87f0a64824543d80be003aa1dc29927f94c2662b8527261150e636781c2a86f1fa41a554359f8e0eb2a19c85b114d50bea1782cea86319dc549c155152550be52c8a80a3ef0a948fb542d854a4122a15c1870342466aa14c8ef0f494e9e9d39002a84f14346f1542585524fac677942392f24fb64a393eca8430bac1e1541f8aaa26e2a0ed0d912ca2462890d3e708720a4c890541b84763272a0cc0ed1409505e9f5902ea82b1c446e154138dce2cd2a08c29d038a39c2a03c715280d503e17783c8a81b24c4057829b030d502e37486aaa81312b466d8e94a80f1c6c6285405a586375a979d2f30aa9500e04386f71a3d3b5e37b8ed6a8031f1446a843518454ffe14993fd846209529fdd3171bc54fe6248849d196e14846f153f790fe229a9fac16b01e6315a9f9c0af1f154fc60d0912ca7df141c56053ed949616329f5c2a922414fa646c8e32a7cf08ec12a53e59bd610e28c5c2a7030d1a16039812d02d1008e39b80230d0a462a9f1c2c306654f861168288a2cb02648b253df88fe223a858c9132162265a9eec1c31c4a29540ca8006a7b72c8463053d381e628029aec29327a52f06326935d17814f660ab800ea4d349a45b253d799e23d629eacd0d1eb129064018a40a7a7068410b53d1852609629e7c29320254f363a4812f1bb93bf637b819d1df93bde3a481591ded44760a8911ca697003489153219262071414d82889a871bdc0578efc97eb14c41a9850b17e92cf649c8ac290a722d44298b3c8d3314c46a1460f86660cc41769330820f237447082fa8047183c34c81070046229a34ec73d0f1505ee39e913a80471a74307810703a2008c39d8c888047048401181070c1e1a6491a817b10fe320c990934b05614f2e3a9878aa78b01fc62b521f8e161e2a71ec941116a25aa398c7550e611a7634e860f0d32041c011921f1c7a05ec9e253c98f224f1e38b89789c7b183c34c8107278e487c45380eb10fe4c849e2852b05320aac09784ad011238f42b953c7820e183c34c921f05624f1639d9044a43f183c34c8107114e045c785860f10fe487c9e282b102424d2e07585111eb20a641558af5025e02249a553c58c1e1a640839234a43f183c34c921f0b9e37fc8b653c3857e129419953c1825a4efe0948d46a46b1d4c91a53bd91961d044a28976a7771b6437a81c505120a3c10e84fb18114ee62548ed4a76f24d49dac72312f1183e3078116a0cf15cc8338998a6871b6c9a14c6398c60fd29d9c1c502a60a1a9d8d24d0ee14ebe4db88b312311a5e36d86e71585183e307887f0d2d4eb648c89130fe623b29d5c24304294ea64a687a4a73701743f54b41929e1c5c21c88f11371183e307869d99061a5e342939a8c1f03ac09086970c1e2d043a08685020e25f445387410d0a07443df869ca74f46c462146978c1e041c011869702423c2c20f809f243e229a9d2c93512f14e8e46587c4a737041c45350ef8ec6370a307c1070d0a4e6434290ef0c1e008c20c810701d61d044be93a3234e4e6a9d1c7411fef3fdc4be53a18e8222b288ac49922294e7e14e90010872071c143539d9a021704722539b914e232c0e84b378b7a19d2324c1ef035608ba307d0ef0046106499086f50116041c342860f14264e62307c68521de008c20c80eb264242cc68c8b65147e2ed47fe8a3d0dea022c083877506321c8c3938743052e3c2c01f81550c1e153c59b8f668c1f1a14011841908261d1473a8aff161632b42ca86490c1620a445381d10f4e27fc2d687f705de183a9cccc83114d4e5614e858ca6a308ec12950ef8d0a008c20c93210116041c07588a710b6320c9a892471426405c3a4853b09aa1b6451d90ef1a094d4614e8f0b038a055499fc761266b08c4144409d813a3e2a990c1070d2e229c0e88737260718548d652dd8ec608c4818805f051945ae785815522d5497e148857b051148e63b19030a3ff26dc48b50c5805202d27d6c5111c7a3922083c1071f59387e0938c54973b1b8470f4b93916e1bb448c41078046041c20483fd0806101c45288a3173a26fc4e8925f10823c2c0ab8b92973b008c0838409080e0ff420180eb0a2243144e28b9d011605ac9818d1916ca456436d92fa973b041c5ce81571e152e7601188a511462e7478551a989120c42862c023020e101c1fe85110812100c45180eb251a430e8d58f0a820f041c09050bf8116399a80cd39515813f667098fb390d23182083c1071f5b008c45288a31f653cae0d5826897d32cd45e6cbe3127d2cf64008a4185861ef2323ccc91329041e01188a5114629044df89d1020e191c08b4b3180fe351a323c0eb0de6)))) (q (q (ReplayFast.packedGroup 6 0x7ba9f2c0eb1f0a04525b6c8071f0a0a82516c15907f2152c51693e506ce003c5b69260a7cb28b41fc854b07d644c46bd830105fe003c7df87a510563c249f24fbf85aa0e9a516c3f905a60e9c2a582d328ee00a47df8d7b28ea00c41b28c2f07c210e43d288d114593efe1fc8fbf07d551de1fc83aea8eb0c041fc8348a8e701b41a44b7d853a2df2a38c08702d151b64ed8e40a8c70a947205461993a27542c54a2da636313c51653bf911a323a940c52d1d0949e6378819e8b4b518ca3085a49c2b1d240978f3f04e2139c70a526f82aa0a2287ec68501ee40a4283816700fe4efc6f145a58e46008c6e090fd21b22d9458a8b6b1c7629ec04486f30b4a1d24097853b04e2058c88381ad01ea03bc5028b0f190e32b22d2c7231b82169420990fd250243645b58e3b14ce022437988ab052e104c011887103a20b546dd83a7075e058c06c8fc1048e04941be92790a8249ba940c089095e4c8c0759280a71f202c04585f0a1fb16942098dc121fa22aa94bc08b142543f601189d90552104c38286f30e46216c0e887a7252e1d24097853b0e7e2d845b58b5f14f638ec6648f3f04e2384c0d585970d8206446c590fd042d4a5e94b92ef0af21d846edc2a91ce250440fb90b08b4b3704011872301ee169404493228b4b008c4ec87231bb60a5c6e0870528da160c20c857d101616941228ded04f209f49c7546d9b8251b445545a581ee215c379808b21ea16642cb85a510d2219c63089ff28de1dac5b08b6b1e962a6481d8db5222a378aa37c745166951b601189d90e46376c14b870510b6228c0e88877252e1e9c2d284d10b1240042a382d9180e3c341a345a581ee215c379880b011643d42cd85a50ed62d845b58f4b18da2a6471d903b1b6a18ec88a81651bc6032c0968d468b4b03dc6ed8743289e16940b2546b88063ae26e0d4611b8151a643f946787fa22aa6e0cdc128c5449e0a69126a8c7101c75c4dc19b8251864f48d56a7c3053c9f0545f9d0a15cc20780b3091e492aa2ec6f7095a35829c9c5bb0c11370601189d90e463704a2e93931bb64caaa2ec7230dee1c243ba8b6116d631b471d80231156516420953939b822a94995c41311554bbe14b85892002068c127810904314ae654a8bd2a55b01f416092b902c942160388c5697d72a545144aa5a656008c4ec82971b8222ac2c184190afa51843b08297154a518c1469411029e06749774aa581ee215c39186d928be1c44387903102aa053c33a81ab001e173400887a5102620dc1a8837709c22fac45a880105860e5c5528aa9154e26dc66c8bed121e1dac634c98312d12fae07b885728ba05940388c6910d231845808beb0ed62d847a58c6d1b6a18fc84292ac97d71d145f588b7166931a6634874517d63ab474c849905d635d429b8ab314512fae9568beb0a264e4aa2ec857147a1694a2e8c6d10d222dc31f8c61160216aaa32c7610519518e122822d033a087a995c02313b20a5c6e088ab0b0610642be932b0ec203749c781c5029e003c0ce85b30c115186092945f8ec24e3a995c7a10f4e03dc42b82970e461b643b087110e1e1c4c8188675051a504480681ab03f2071c2fa8125001e0de41278011006614143e28439116610eca2e816500e24ab6995886910ce27fc956932b10d2219c4ff945f0ed62d845b18f4b289a40ec6f1545f90d2219c4ff9393131a261c28589691bc62fc424c945185d611da995caaf0a6214dc5608c5706aa2fac634c76b16c22dac7a58a1718d12fae4c8898b12d22fc45f58aab136e4cac1cb4aaf9e8e2abc5588ab51e96331c4db944d19b240ec4b48de30ed624dca28545d90ae28f468c85a5198e2d944b489870ed5370601189d90e46216c451887103a21e9c6e08749025e14ec3b88b6b16be285c53d8e3b199209bc138899b1c26267434c89370d5223744708a5315a229ac52a8a870456001407780cd0382058c1e5808705f1370639182971b821bdc3ba8b6116d631b471d870928b237f416a83af1f82516e2e7907b813e181a6fec6f70eea2dac53384af010e07c4991819101d6093c6fe907b0755516642b80f7205218fc03685950c1137063b08dc128b205540a78fc1075e0b840075459852e516494b828d0afe40040e281a32161516614b870f0e2619dc2bf85cf28a707e4858cfc1049d370614b8dc12162514a6e0c76109a202cc1a78dc105b2180c8008673271d514e07b8761052e1e9c3919453252e515c0b2806d0c12181c7fd87bf0ce6117c800828ca8af215c42d8a3d14763d2c6368cf91b6a40ec31f8d751bae16542ff8673051a146c1e483c705de51561ab879ca8a703dc14b885b0e461b6438985a502ca01b4038807d28a6146c81882030b11514e42b885b1e8e2abc5588ab51e9631b466389b719b236d481d863f0c761dac2ca87450c0619cc2bf81ab289a2b046f18e9918ae25a43069451930627fc3fa890ea89b1264175944b91c2287a2d2c857147a28ec68c8f4b18da331c67c8b651b6a40ec31f8d750ed62b043a28b351d3216944b4898b1e8d42c63b0829710b6049485884d101660d3c16c9001271f1c4c14650b1824a0a5c3d3944d252e15fc14681ab0a3615e480081a3049e087c10c80db0cee16f4a25806d024a0a5c14690010876146c2bf81ab025a04a407b87a70e46513c858938f0dd2126417588e11c26) (ReplayFast.packedGroup 6 0x97e011806d091e3b4c4ae94df0e8e097ca778ac109ce088c2b88d4715ee39d466c86e70ee953be62b8b350182033c37385970eea31bc31b54df8ee22dac50b8d0d29de15c429494dea9df15a42738ac118ae031c06683c129bf1024a5ec6931edd257629687490ee22d845b58b5f18da29ec6868cc90ae2139c5608dd714b2315c5f280c1018e033c138863b03821b544ce8999102a257449f4ed3a97a085410e81a10db21dd45b58a7b1a1a3b4c29689f30ae204943498187031a0454204850729bd3b4e68689c50d26320c3af919b030e063433d8115049a102438d94071dd6370c48e85111da552f60d594ef1b6253dc10f86d90eea2dac53d94fb25360024033806500be53fc136851b0a521acca5e54ff8e861a4c7b354fb890623c40e48ef529f353e4388870d197953e6128871f0e3232f2a7bc1ab1b6253bc0fc91c7034606ac6d894ef0046537421c805f09c2253c5608dd718ae2f94a7894fb107e1834a7b882529f203ac08a863b29fb41641cb54f7a9ee008aa7dc023128253dea7b94f98d26061aa7bc0eb022a144442b839d29eb25bca79caa717d953c66ab8978a9df36c44e254ed8116023415354eb89c22b0249ec817127953a63a394e78db61db2a72c6db0ee5538e05f8c54989331243b854e18e92320aa6fc13118a553760d181a129b710e400784e1017a314a661c7231d8e330aa6cc6b50d55535e413861323960d8aa6ac023024e04ac7838c5701ea01fc0b554d38e7e534636e86aaa99f0a4c78f8218a99b1a3c60a54cb900a3082a64ce3b1a1a05ac0b392a700e601fca63c1271a8d53164a28cbca9871d5c14454c18a5a399aa5fc6d9251a48fc37f54bd91fa102472354bb84aa52e638f897aa927106445450f78a9a0ffc2c5430990ca0562141c3090eae0a0c18482a50a9652ba141c309054a152c4ed858d08fa0a0c0048757039a080ca46428386121d5c18482a50a96276c2c6847d05060ffca4990f7001a36e40e68a4aa1ef11f40078153038a0a3426f873308ae43daa5bc4df08ae25f2a5ac2310e662c4c4be54b19aae094aa41c253276707dc0ac8e7ea73f252c4bc4a6591c2126448b498d80da0872184c283061210141ff9493131a355c14e854b14ca4ecc11882530062068c091814d01b20a349cf87170a094ece532829d0a964ecc7854a65853a4ff24c6c807010e1bdc257948301d603dc14b94b10e82270c12c819103e2298c6678a6519d22d8c5ea889d1d2a263448b5483895e1bdc04390b328fa4c8c7799483147e1b3c238804f1c4a333ca59c6b903e152c637b80eb01ee1d0412c81911d5622cc4be54af82b20a3aa56c84929571ff444f54a990ba20f444d54a78dbe1bac59a54a589121f9c44750ef928a43baa51c2a50eae0a32a50c7570f1d385e238804f1c2d380e0f78db708e2013c701549f8d9e3892a4ec4d52729524e4ea854b2926526e64e9499852e1632a4bc19103d152567c08884a9270a5c0ac854b29231d84a47c23b05195236399878ea91724a43f588cb0f4952264a58504a90f247c4ba54858e861dc2a3fc16702d6010409c807b28c727e4519510591f626ca5b6c4af29050a0e14b8282945b01bc03d8c5685070c24516854b28c61624720848f13aa0a0c0ac8b6d220a0a3c0d5847d28fe520c52581c509fe0fac7c49130a907021c37b816b03de52066678a3ea8ff03ac07b823b0e8210e422a8258a20b1c645b64e79832239e2779c0870dee0c625b6c54b02b25192141c1590a9639044ea94630b12134437b84b9189e0c245b68ef3051a37dc6f987430506002402c83eb0ee6216c2808b6519d2226c1a49105109e1f043a0897a9de7134425c8c4f0a963bca5b6c54b050d28b62a581470542162451682870972134462782a1028e152c5b68ef389fe0fac17f81cc96db051c1468df71be60a0c02c947e945b152c1508e4113aa16240a3830916da28b4723882f24520a3473f847d1de60dec5be800d1bed3bce23e854b028e391c21a837109be198c5d94a2d96da152c15083090b12051c23d8a2d06221e8c9148df71cfe292c0ff83711de60612914c0e324512db62a582a10b12051c1f5913108f61f8c1888a2d80ca0a1a184c54b07f20564516830907d644c43f18b6d0542162423d831100ca016c147947f8cc60632a31c9db28c52db60ac83f9061244c442d854b145a0faca3f89d5100e22745d78a9905d20eac0758b6d0b12123c19682bd074d51fe17490910b16021c24783ab01d605ac51f83a711f33ff415e832a861328b40ac83f90a960d941b39461100e2df418488f91116391c17482dd28fa4f9607583ae91f30c242a583f906ca0d9c0ac88f91116391a47cc30d05ba003c08883ae8613152c1fc836516fa30bc51681590f4a4f9472382e905be0ebc075830906220194a3f82a111f151fea308b7d100e51f6257808706624adc0b5430986123f02a3dc08726450b7e1b3836505be0b8421c8309001d4f9661787a506ce0d94516815907f2152c42d83e127ca10e4a3d83af057a0b843e0800f039651f47399461100e270c44e8baf153251fc47b848ca8ff123c5258087066551f6150818b0cc60a3aa3dd46101d62db42c4847d050d4f9642d87a528c20b7c1d780eb27ca2db614e82a1010e2db29f2d4610b12292c9f2808d010e1a3485653e590b6201c9f2547994ce)) (q (ReplayFast.packedGroup 6 0x285c66492d301fa2754252901907860f1429881250862061c56f80eb0a2e4d1a07ec08500f2022c18e904307e22194194889d175e285c5d18cc925a62e946638f4b064621344f29441087a54bc1ca839d0e5203f2a20c25f0646023425a951b15aa142c55d52d388c611a4a9445d98292466c0a281a5834a4a6a1f8c08b04be123ca20952708221014a92808d05660ca418e806d0bb2045c0c38125022e0acc1f8919b028a068410a929b2a5a122c241884d113e53e45d7886525a51766045825f091e549c20884052a4a410c04682b306520c741918079010a213c2c695190e5232a45d28ba71e9631b4663952f2a6211a4a9a80eb072e18fc1aa83570b32176462b8c61236a2ce2a8cc25f091e023404582b32a4a5104a938411080a163428d884f20860c8c03c808500da546410a8ee7034233bc800919b10ca1d240c38ca901d62e945d18f4b19920e741cb899d087a11a480c55198906355ca8c821f04a613ec21c90f90e0a2332a8ccd57034610e427e8978a8830234045825f0566123ca2084050b255106247808b04be023415994412a325494343858d0b26120c0be95352a6e10e427d953b9aae0952a9cc60b01d154de6ab93eaaa6b146c4279043011a022c12f82b3063a0c8c03c80850e5232a45d28baf17463d2c6638a17199254bca9884692a662194a94cd75133a0f0c06487492a5154ce67781a31b3e4faaa98d019072a0e5c28580f118a554be221843d12e103f61aa80fcaa5b1d042c6825527d6120c27d8438aa57153c2c6550585665412a20d52520860234045825f05660ca418e8079010a01b42478215043a1b64a2084050822163428d950d175e2e8c5d68a17199233640d18cef200221943a483c907861dac4cd80c906a60d5c62b868717c61ca449f5529800e28c409a550daa1a227a6ccc3c91b322272a92c08d0116097c159848f2a49549e046808b28830acc2c95043811a022c12f82b3063a01b42479043043a1c0424c84a52881549620e8592a8830234036808b0566085410e8691011a54940459440aa4b0234380808b056601e404289e30f061ddc4ed89cf2a4a2134a9384050afa34fc80c8865175e285c1e1853b2061549e046808b056601b48ce818d0062466aa92c08d01165486159951f8822426a969ca1725a5410e046808b04be0acc18e806d091e410c38081f909321294a8f89e30efa1e0c4ed89cf2a4210448ce818d02220414a1e5521811601e4042884d2a4254942028d3f2032219429d8baf142e0f0aa92c08d01160acc036818d00be073ca91c4830b115486046808b05663c5aa8fc08d011654763489440aa37022c03c8085073a0e540759019080a4672a20c735288154662088592aa0b101455f54dd890610e2821c08d0116097c159806d091e087c0d0808d0116097c159904329ba12944f086912a0a4042821c08d0116097c24c89e105661a4482154dd811a022c12f82b300da123c10f81a329b954462c9858d0aca1012a6ec08d0116097c159848f0e6a53dca6e89db04aa40440be9008a9bb0234036808500f2022c191825f0566123c10f94f70e6a5444a6e81c91dea0952a6ec2b329ba10e412a806500be13840758117022a2b044258c5719522e947a5839706a20d54202853f07d55446045808d0d4a10744f1919d049a4042a6dc1c7038a536a91dd23b073954163868792a91b274ca464b2996522eb2a76c73d0eb5097e046808b091e097c03684ab0e023244a76821f03460684042807909221274a7b87352a32544419483232a0a545aa7bc235046e53daa82c1ab01d6045c77a81152a0a07244278ba5175e10e47a58a7b09c20e741cb8ac10ad2537c62b80c904d1546635289dd0f29545e39a8254aa271d543c7425fa9da1274248808b011a01b4247825f0462544c10a81c52a2b3bd41275513811a021403c808b03425444498933eaa23071c0e294dcaa1f0fec6b2550b8e82541e4de88aca153041485454fb92f224844bd54bb838a09e40078111030941fe0a38d651cfe0414088907ea64334443b8529da53a4a5677a810f264140661a990189b9b232c4bb425f84be1c8c247806d011a021403c8491093a53b40458329095653ec18e83232a0e52ec0118725252a03ac77a81150d2605140c684090a52373456083530a0e15c4a84d23b0725373662b8b3502620d543a38dcca52b1a4c0c392952335541e3918baf175a29ec6868cd90ee61d1ca7f87251c462cd43558ac1140a147c111857104d2141c0928131022a0fec0c254ff822e1854a7f54bb8e462274a8294bb04aa541438e94ff8d0e193aa5dc85b2a0a1c8c3948c211da60964a5d82370e32068c0d08315087253fc1d7886507f5097e247806d011a021403c849109561274a76808b06520c74191825f2a0e068c0d0950b16d62d946868ce9113a227ca82885b2a065424a87857104aa1c7438c95112336061c0c2868707f6212c43294feaa23213c2888651236e52eaa87c52911fa061c0c283fb2a1b213c3435509887208dca8454fb8db653eaa85d4e929f61dd2a84d50504a9541e10f86d90eea2d94674889f2a060964a82c11718420452a81c7372a03212c6ab51b1937a46c44da54ff937a25144d854fb8db21b9c10e821f0d56068c0d08a051bae02f427094f7801e072421c54ef9aae22b2a6fc4f1019a314a769c11504a9) (q (ReplayFast.packedGroup 6 0x22a41a782d510dd3eee37a8ebc9dc7529c5604ebd990632c634588a698371a2c75c458f8832163a56dc68b23b125562298457074e0ebc4ba80d91f8d18f64ba84b188b611de3e088d684bf107435141df831a075610f821d01aa00c4a1e406398ba4d34658825f083a008c156951913b21ca4a91876b16c22d7c5b18cc9136e11dc28d857912aa306c4cd8939126e07548f1806313de1ffc4058e130f3a165c6eb86c10322065c63d8ee280c7008c20e8cb118ba4d34156951913b21ca4a91876b16be332423b851b1836266c49b81d5127225545b58a6716c2097ca9288ab03be384c3ce8dd7032e07c4360806d0b2a165c0c7818d0c06018c77a41df8f4e07420eac9552a3227649a68023083a32c462e82ad0e52548c3b58b5f199211dc28d8c1b133624e475e88df1d3224dc5b189b716ca2c545b58a7b16c2331c636825f1206077ca9284a71f7610c46eb8a6b15be51043ce92750b462b6c28a86c1071a075431e826d04e2032c11541df933624dc49c802313de4ad459e8dd70962165c3ce8e1b03be1b0295accc7088210f443995371c2512c649c8b3d1576165c56a85f101fa12c260dc85b083a306a75ec95508ee146c011841d196231749a682ad2a32276439495230ed62d8c4db8b5f1992097c4ce899910b6207449c8ebd0f3a375c88d8955269a54644ec8cb10046107462e82ad0e52548c3b58b5f199211dc28d89991272097c4ce881d16c626dc42d8ebd0f3a375c25395269d7b22d448787ff1d792556a8c84770af2146c011841d196231749a682ad13b21ca4a91876b16c626dc5b58a6719b223844aa9526957b433c94d4955893606bc48b8abd03de0ba40368321069911de0118c5d19624d34a8c89d90e52107415695230ed62d7c6648b6b14f61624247952912aa06bc470853908ee09c44ce82e9024a0ef442d8e4692ab54a420e82ad00463174658825f269a54644ec87292a461dac5b08cc70b12123c5b189b716be332495a887324ea215c41f9441022a0ebc15e953f127225546eb89131432065c708553f92da22e46eb85331d5a266295ac41d055a4ad408a953d875e0eac3498e8eaa6f165c3604e8f831e062c02b802d1d1d4ad620e82ad2a32276428585131bae1a4c95a952caa6b06340c580991de954b68b38ef5013205140c652b598ba32c412f934d055a54644ec80230e521074a91876b16be2d846638b63136e1a4c42b8cc9256a1e7449b8969116e54b429d953190ce384aa96c14b10fe06340c58e4700b63bd2a94c41d2a4f1a4ca9252b5a56a31daa92d52517670ab40c581031765549609f919b021e483aa91c6f72a4549d6439896f24ea25c2a91c6f3015e27bc0c795250319547e43f88a8a69b1a4c20e91d8996310743a494e1139a547a12fd5230566317420e8cb111ba097a658d5230566107412f95230566317420e934d0de602bc4f7818d19623324a93814a996310744f78cb116be29cc01155258de627bc77a80631a854d3662e80232a4a2d7c5e5934d2a371ca43b5534d883a2764804951b26995496a918cc92a4a2764a82952790d24d12a92c0230e521dac6649523056610745b28b150d2654944ce87c910d21f4c0a5818d00da17bc05755258d260acc20e851b0a76052c43f90e91be203645d9552398ba107401186f72a3227644e687290e921dbc5af8cc911ba306c42d934510fd547e3498c64aa371fcc3515519883a53e24d5c947189e162c4d588a8aa1b33bc7204ecb8dee3b2c74a54f98d263622a20c851107e1e72969c2b309aa164a62ec41d18b9467609380ef02c5410e09781689b2f14cc5604d6393be104c6c44c5d8d2648421f8c41304bf27346cb40fd80da0234042807901160c8c12f82b320860fc407e802313b210744e689df0e52126437984a5034a1dac5b08f4b18ba1a4c046808b056601b48ce818d021e23f262ec023063a1766349909a863b215ca9841a58e921a4c0a4818c81fb0fc4821825f06520c74191808b00f2021407e81a50bb21044a868ba5175e2e8c7a58cc7142e332462e89c31392213424c84a52a621a1a62ec86525a63174252901907860f142988de31a8e02fca20868698bb219496989d518ba21346b1839507860f1421e84e3017e314a6b1d01906aa54bc72287291ac51766247806d011a022c18e832904be069415994f9030a546409282b30a3636644328cef0a921762a8cc2b30b1153e6045811501d6069407e83f12086097c194831d0646022c03c80852a1a2e945d78ba31e96285c6648c5d0932129480c81172883213c1cb4c5d93aa2724426886525a60e5c1ce843d20310696247806d011a022c12f83230652410c1f88c5d268d050e47e814303494d1e20282b3022a4d1a62ec405056601b42479441109e052c44f8185174a2e8c5d680eb1dea3d2c6648cd9072e31741a885890a3615342a2853f0e9210e477381a300ca087c71a86d910b622143b5899b133a1e9c3948725104a38444ea5441880a0acc08b9347830a359447e814303420854a91929a81fb0234045825f056601b407e84050296063207ec08d0116097c159951f07e2410c046808b04be0acc194832300f20214036848f01fa270c4e4884d0932129444f8ba51e9654c408b81872336068477140fd87e2410c046808b04be0acc194831d00f202140368865113a2e945d78ba31e96) (ReplayFast.packedGroup 6 0x1d242038e969737101c8a28023173636ec0b18d1916ca3a543b887232ab225f25cdca7316d638ec6dd816295b7018c01189d9139a1d2456d499f836e101c031802300da021c8a289d9139a1ca43a4877116d629ec5cd41b9836e101c03180230372267c4ec8a7316d629ec56d806d010e2e6e5cd90cc9acf15142c44b9b855203ac07b83ab06ca292c2c4851b0a8a4a4256dc7291bb9267e03181b7080e451404381b90046555c45487c110fa267c56d81631a322d945398e7295b703ac07b930e933f021c87f86f7095e2dac71d8a6714f6058c8ce81ef03e203d40d68d8b18ae09bc72681971b2d06e62038749255d06de0318023036e03dcab381b9133e1bd40448d1e933f018c01181b701ee104c56d81b900c6008c0db80f701d6104c1d780630d163c1c90885a521fe2dac53d8f3f044215ee12b84591fd10fc604390428373018c01181b701ee03ac20983ab05520fc40dc881913be1bcc2bd48199c82164c23c954c8af70aa41f8874900c6559c209868b1e0e48442d282550ee208845b58a7b1e7d06e60318023036e03dc15483f10a761d24075841307560ebcab3876d16d638ec53d90831e7e09c44ec89df044206ac12a85a511421a2c07582a901ee1d243b68b6b14f63cfc11082550e1e1c345af8cc916ca2c545b08cc70a7603bc94b870509a20b542c4821d09f201b46d4856506de037c23087a50cfe1f1c2de85e90bde165c31887ad24ea384c27388670456360c7ec41b780c6008c0dc857b036e1c9474986e70b2e206404580890552163a40cc163147a28fc6368bb50c6e18fc2f485f110321ea43e68c6116422c3488f86128af706e44e68747133e2e6c3b686d90dbe1b7415484d51a0a38cc478857b0b192e6e8648062836f06e403181b71736021c044841915b52e6e5cd8d6700c632fc0b14b9b836e359c0dc89cd00c61d0ca708e750d562e6ca494a29835e14d424d8a289737294458589cd0046021c8218a3d147628fc7a58cf9199e3ff45da886b1736375c2978f0f1d7a42542f785f1207a166c0f481ad1a8e172c3e98c80a12b0c7c45483c106a6104a787c1f103de40f40d68cad1d792e6e4e680230876128c67781f11372112c1998ebd1152202c2098db51ad121ae24b9094836f359c0dc89cd00c6008c15483f10b1e405c51e8a3b1a323d2c6bf8cf916ca3c3c86586ab10d6375c29a81b690d70aa42c783f1139a008c21d8db519de4fb467241b78372267c0118063139a359c15483f1202e28ec6bf8d1916ca432c73a8b9b15fe33e451e8c6d0b1e0bac1e483c106aa0d5cab6901b10d609a431b87970f9206dc2338c87255a16aa865c2a90eda1c8c394910128453c3e297835307820f1c3ea842d085e008c73a910b173609a443584e710860e626b3d0cb1acd3a4e0dc934c9acf008c0318e9303720aa41f89017147e3ff451d8d7f147a31b47a58d670db2273426a92f91e1e1ca442b8db5207618fc75e808b0bbe2b0c29a82eb04d2119c1984e9383723a4a6b3c6d9037227348658fbb139a018c01182a920820fc495a8a3d1e9631b497c872910ae40ec31d80cf1acd4be626a82a9248f35a42c684dd1259432e0dc9518a0df068c66f4e93939a3eea6b4c8f11aae46c24cfc9cd004626363918729115906e603187490a76432c9238167147a28ec68c8f4b1afe2d9479f827103564be40dc90ff0e7e1b7415487710db22634ab541b9a5f21d24031853b0046491c0b38a3b1afe09c40d58f3f044228fc5da8cc9147a3d2c86589df1ad20aa47c98e930e461ca4ab3956b12f2095412981b90d921b4c36a89350342267c091886710d202f4ab1906f0bd13a4e97c874900c614ec011924702ce28ec6bf8271035635a41548f9313be3cfc68c8b6519f228f47a590cb0eda1b242c984132ada35cc1e08e9305d6295c0e0556d819a13c46b34d6993be018c9238167147635fc79f8d1916ca33e451e8f4b219614ec3a49107010e55ac3b686f52ac60f1c27880cd1ad155ae03180231cea1aac53895671d2613c4066822a9d273a4c433886913fe55a61618855072d559e20981fca5f314ec86580630046059c51d8d7f1e7e4be43a4827109aa06bc88389df1a322d94664955f0ee1558e42d8cb0aabf1c8c3948979158a24d45df8cb6a5f31d24031802302ce28ec6bf82711a322d9466490ff0e7e1b74525877129a64334270872314e227644bc822b126a00144cc88e11c45491e29d87492abe28ec68c8d7f19f22d94138924709a643fc2685247883214ec031956325f2491c4ef949310b60f24174834d22de01b436c8a12a5f306acab290ff0e7e0aa405992f8aacb10644ef8f06aac710643a480632ac307f43b8555fa02e018aaaec4f1115d432e01187250e92432c031555b88263c1aaacc8cb2aad365e29c8d96a98f04aca635227958a489aaabc4071831555609580711bb9554e354859719595546aa58c470ee1553e2c5853f0a8a3e0c21c554d89f21592aa5c6f3271d55262cd85f0aa8f0d9c1d355458256550e0398162aa6f008ca9b95418d161822a9fc68b11550db61b68504aa6f00ec3e185ba9e1f10644e694931dba3c3c43e5529915a1c346e1552786a220da2bdc9cd19de26b422e88a90af6337aa6bc0d129ad54962e585990bd55466379934ca87b320c454534d939a3af2957d4e1255d4ad680b8406a3b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39d443f86db19614ab60088b6b16be343466485730ae2124424e8ee5298e2f146f184e709d209b48c5c9990daa32da772c1a100123bd41538ee4a2033bd48c54d6f837212a474c857315ee33645778cc9255a06e4254857315e6333c57b8cd90e92004413680c70ee61dc437586df1ade1aac88081e6a55b06c40d7874900463a543b987710dd6557a94bcd0d0ae530661d782e118314a4666c8a729afb06bc0d88abb1af947e62cb85991895447e08a83aaa1af0d9421c4e9992ba06e46788e99137e14b43a48e8515ee336486b88a5223e1dca8cec5cf1fad447e36c86f70de6350c1539117815e173c9b68ef52855442e8cd8186a1af06e46788e99137e14b47428af719b21d244ae87731d2a0a9ca914e998372257486b85111d321a4ca7090a49d3306e486b85090a1e33c44f480230e5212ac88586f70ede2dac5b18a671a1a26dc742852515820ea488b8e991232244c3fa91f0a22f1aa471481b1010247e2885c95d0372435c2888415022a142428780230e5233c425582a72a461dc45b58b63153234344db91ed1d0a43a429289ef15822aec4058b93075e2a1c48b8b35057a238c1968333008a0bea86bc0230e5206e467884ab0aea2bdc66c877112ba008c0dc8cf1095615d45788cc70e52435c4b78857082a2bdc66c8f3529c222aa86bc023037233c4255857515ee336486b90baa20301d450250d7a20253843a3874300461ca40dc8cf1095615d457b8cd91e6a2bc4663887315e63ff45778d7f18da27a44ae86f70dd21bcc0578b351a022f8c57e911f12e2442c88b8907128210bc86b8e22a23f008c42b8e92a22f1bcc37481b90046442c4a0851f09ea09a4092867b0c1618d431d801f0b55442e0118823222e18d2880c0230e5206e467884ab1ee904de0638136a1af010c02783309fd32f8c4a04cf1804627444e287290e9233c47f450cb8046266c4b7885b10ae429620a88aaa12b06b4136508381d6462a7f4c9c5037214b44e8895d0ae615c425485111d270a9c2ecc4150bb134ce7de8cb892bb06e40118d3313a22714394852d0e921dc45b58e3b14f634344d585730ae2124424e84a90a12378ca6389f31bba01c44ae4d33804606e42558d33137e14b43a4857315de2bd457b8d7f1a3233644d587710e7e1c9436e8e750d56531c138816702d2010c0778a049a6706e425580231a661d1c74982670ae62bd457b8d1919b226ac85d8fe1a98e4cca749c02303723a4c5b590bb0dd22cd43558fe115ea34640b3816901de01c44d58a049fc33a1472485250a3e3e662878ac09d27008c0dc8e3b1a1a26ac0b381691d0a392407780710a4a147c737c50f18a534ce011872903721dc45b58e3b1a1a3a1472485250a3e143c5608de31356531c6ee816700e22dfe0778c56935701f407a816a8373018c0dc812f080e21fc4d5953e95b708840ce8f9904d926ae03181b9025e2dfc2a687490a362b6c093812b00463a4c3948a7316be33244d589df21ae55442cc859b1cde315c49b8a8d1a66041c4cc4eb9949a40f2749c063037204bc43f84071fc12dfe03181b9025e21fc2038fe100c606e4097840710fe008c5bf883f10a254fc4548e6f95b6018c04580230e5206e4093812b139a277c3a4877116ca2d7c5b18b15199226dc40586f32aa217bc94385970b36315c6308d970fa6384a5bfc063037204bc43f8407024a391c1748adb00462dfc4d589cd13be54fc699c7290e921dc45b189b716d62a64093812b0116202c37995510b32166c62b8a81250e0b3c1974b7f80c606e4097840710fe04946f8835115b6049c095802301ee2dfc8a28c65010e42cc3458a3d147e1bd47a58ccf10d60e5c1cc850b26612dfe56d8063004606e4097840710fe27344ef90d72a7d2b6e03181b9025e21fc20381270256008c5cd8d330e9226ac4ec89df0e5229cc5b08b5f18da331c66488ab0d162dfc8d18e6f10ae18fc56d859b0a7214cc62b8ac10a264292737c4071f824aea5bfc12f10fe101c455868b13be27646998b9b0046146c2bc8fd515b6215c95d82d11f820bfc1a34adb9caa18fc31d85970b36384c40f90b4935706e4031812f10fe101c45441b9836e101c0dc8adb13b22dfc5768e6f0a9a21f494c89ab220939be0db840703722b6c5bf89d9226a45140318b9b1cde43fa56dc1b70372101c56d8fd51d260aa49474e93836e06e47498d33939a34ca749c1b700c606e45cd84071d263ae2787cd7b06993a4e011874914e639be5b58e3b1666058a726cd9704e12e6e203802301d603dc95d4adb80461ca40dc81b7080e018c2628b9b0b1627343a48adb00da377256dc1b9098a06dc2038b9b0b1627343a4802300c62dfc56d86f721762dac53d8e3b087639341388d971cde066c0b14e6f80de01ec62b834d069e02f47374e4d837213140db84071736162c4e687490046018c5bf8adb0dee42ec5b08cc708761ca40d781ad0362377403d834d069e0bfc16882d710ae003c74d80bd0a16314a5cdc02300c606dc20381b916fe2b6c37b90bb16d629ec5b08f4b098a10ec394851b0a9a1d241378271035e06b46ee806d00f6537c1a6834f05fe0af416882d701ee215c007839b017a139c4574adb836e101c0dc8b7f098a008c15481a30b1e16243a48a730a362dac53d827103563ba46f6899f8e0a02ca0dcc1b9036e018c4cf8adb1736) (ReplayFast.packedGroup 6 0x21c201882d06aa478c62b87af11a906ce0d991568c231bfc37e825b0bf61b6434595590b7a004401188ab114e278c3c38e0f1396184420a840908361444295856d15e22bbc5798af71e9633e466789b71efa06cc39cc02301d603c439c812502923d1c43488670f3a3aa450281ad00ea01520d9cf7d10ae36d4416839920760e748f183550fea0c9c3ce81b303dd184634588a713961bfc70789e311561bf412d85f50bf61b642e695590022008c3bf8403081e14ac07b88570a2215cc5788af31e9626dc4168399073a478c1aa87af0c2201bc62b88d59502318416688dd2235184637f8e0f13c6272c295857315ea34645798ccf0a22008c07b868b0c220584334812f26f11dfe45389e30efa272c70787870ea61b64aac80091c961dfc07580311f823eb4092867b0e3a094a3bfc8ab0016002401182750f4a187433d81251b9a0ff40ad852b1d0a2bcc66781f1032244b213ac275057a0b8407b88570a2248ec2ba4275807a1f1422e88d484b7002c345934d04b646f413a86fd0ea61dfc7eb86750c3a1e94aaf85b30c0601b443a80a5005a556409280232802373607b8fac8eff09d4345934d0ea61bfc37e942b237a002c0048c8310fe07442d9860300da21d405284af0efe37342958e8515e6333c8a5873526f6094433b815b046137364f1914a8eff1dfc3a98299001600240ad8fa10ced09d6345942b237a4d3436c800b004609d4641887f03a216cc301806d015221d4052802d04ee1d846e6812502d228fc68c89b715ea2d9485d87c51166232c2578d1f1d12244caab89910ae5373601186d9002219dc38d870f0e1235bc39487752a462dac4ef8e3b1b1240a42094d6f93a2373213bc1b90a5235ba13ac68b04ea09dc7eb42758d1650ac13a8fd6a85700e4015860284ef1a2c0a4956b115509d634591bd269a1b64008800b04ee180c03680a910ea50ac45380232a9a1ca44e88275137d09de34591bd04ee19d412d85b30c3a1e9213acdc104e946f601480350c0509de092868b0022002c0048277033a3e2c3b0875f0372056c29692ad19e3100c45542778ec206e438c870d0576094212dc68b0016002443b82770c0600ec01c80352ace33c47eb95710cea1d843af81b902b614b412d91bcaae31c3c7d0556f85260942678c68b269a21dcab382770c0600d401d8cf10e1235b4ab7818f18ca084c74c834eaadf559c678868b04ee180c01a934d10ee1c246b6956ba856106a678c68b04ee180c9a688772ace00ec0058cf10ec21d7c0dc956b0a5a35bc20d4cf18d1609dc301934d10ee559c01d800b0cfa19d40a58149037214a4ab5841b19e235bc4779406aad7319474c89271d75559e34582770c0600d401c8877269a1d4c33a870f0e3a1a2cab351bd880646f2ab3c8772acd09de43b868b269a1b64005806d015221d4052802b005209dc3a986750e1e1c74ab3c8a70f0e0942aafc9e3114d55664eb88a6aaa30a64128427790ee50acaa8872304b209d412b82770cf9555e391829704b1554643b80112a9b008c3ba8b6b1c76548c814932aaa471dd45b58d0d14ce38ec25481f103de15cc2ba8d1f02d6111c23684e3009254660778c52a8573a64453534d8c0e00bc2ff52f98b9a19f27ddc9b715e519b64df8ebc84b72634a7087470e8600440dc80230cda03dc12d85731ab22bc457a8af7011631b468c8cd90d16059c09294c70cf639d430587250c6e1abc3ba425b804619b407b898d0e8e35bc74c81b9092212ac24e84a904b642fc75e425b891e008c07b8011001606e428381a11bc62b04a638b3502ce1c9468c8b650eea1b9c0ce868b04b519b64c68d6f1d3206e433684a9010e3eec2b98af315ea333c68c8c1983de098c0b4466d931a1d1c6b78e99037230641fe812f0cda15cc57a8d1902d2022c75e466d825e008c74c81b90922127475e808b208628ec68c8d7f19f22bd42b892f90d561c9433652f994b6375c27384e504d235cc0e04c19931a538474c88a8931b004474c81b9131a2dac53d8d0d25f215cc2b88491093a3b9479d94c7025e378c283811b07fa306297cc98d16d6343490681b8a26f1a2c89b52af9d323af24c6ce991ade263279dc1b9004609bc97c8270931b008c4c687709adf06e46b78d7f15de483474c87491ade35fc5af8a771a32008c0d0934d14e61dc4957872302ce03ac79d53ed8e3e25e29a6c1a100123bd41538edb0ee14c3e40e893e9adf008c0dc80110e9235bc4f9827125f24c3c9a6857309523b929a6c2210e9200440118af115de2bdc6368cc919b229cc3b987710db21b243918725166a2f8c5e3934d035e06b437b86f5196e351c4f780a509ea033c0608609127e165440b8638a69b002477a81a1054e0942987d30f15ee33643b987710d921c9473a52f9a5f22dac71d8d0d25764c3e2b98571092212742738de2a5f31dcc3b886c90e4a2cd473a92bb1a322bd42b98571092212742738ac0a577059c0b480ef00e2351a956c02303721d247428af515ee346466c816702d21dcc07780710dd22814a694d6f8e9206e400880231ade4ab495d8e850256049c57b8a0519b2534c3928770a57704943a481b90016002465c8e8515ee33643b986f313de4402956cd6f0e9206e474c92ad255d4ad636d86aaa55f1d2400480230ee61dc4391872503424abc77a82a704b14abe00894c7025e)) (q (ReplayFast.packedGroup 6 0x229c68c89bf13a22bd429592df895a15ca5bac68b05460b8c0d9825b004603dc5ba81250ce6056445389bf13b2274429581671a322bd42b984ad034240d25bac68b05460b8c0d9825b0b9a36345ba803120694abe1448483051948163b0823105120a3486ac483039940d66ab8f1696eb1a2c15182e30366355c9f8868b0c121b640b982a305c606cc6ab802301ee40d48598a3f199e2dd44ec8ff696eb021c2548b74a06b3c1445381d11ee30b6c3e2870911953c1638489d09daf10641bbc9d91f910b8e00480a5052a3bd40a4818683670ddc0b9802310ae1ca400880f705c606cc85986eb0dbe28f47a58c6d0c7e18ec73a8aff163e16ac3cc82c318e3184c068839683670b8c36c802301ee05cc42b87290546096c2e6800b0d1606740d942e385c60ddc01180f702e6215c39482a304b61734005868b0ace06740d08c71036718243b081b298e3008c39480f70ace0a4c34587030ec231c481882030b1214447b84c7180461ca407b856704621c0c149851b154a42444e685a504a52a966af8e8485c70ddc01180f702e61ca4151825b0b9a002c34582e3080e05642888d8d26aa067430486d91ee21c0a171c377004603dc0b988570e520044345841f05c61b6455290b30dd61bdc36f8a3d13be31b4453863f03a21e9c73a8aff0b552a96151829704b61734005868b033a068455242e385460ddc20f8297004603dc0b9872904b61734005868b0ace06740d082e3154b18249ae80351b1a09e412742e382e6008c394837701ee159c0d082a3083e1c0c11882e315492abe14b903104061632552c2970d16229c4e68aa504a50b8e151817300460ddc3b0825b10b6320c0e8867305c5159e81a90b285c716cc20f82970022159c3e282e320024a7a2b3c7a7083e0a5c07b88570e5222cc118925f051a06ac28d90010876233c557812d0252351c53682270eea2d845b18bf5289a378a1bbc17304b6173400580090d1621d42b386090db20ddc43f81d105b6455c638841a86ef002c43a868b0ace182436c817300120ddc77a8c7111550dde00588750d16159c30486d902e60a8c1bb953f18e3008c07b88570e52100c20c85110eea2d845b58f4b1c7634341cc8167131b0ed42b845678046215c0b987290546096c2e6868b006a1d841bb80f703650dde14a841b0acd0a8e0b9825b0016002434581b91dae1d24296898d10ea0ddc77a841b054606221bbc00b02e606e476b852d0e92263443a825b0b9a1a2c01180f71e0a1b6430485950b6600e401a81d10f4a18741bb872910ae31c453943779aae2524455883708060ddc27f82569e0b008c07b90d528d53b5e0b981b904b61734008800b0d16008c76b819d240a03dc75e89c5137e1ca442b8511255e3c143ba8b6116d63d2c6368cc71c760e6431d896f02ce209485a52af8ebe06ca902ced7001605cc004868b1dea4814957841a9daf05cc0dc80231d7a27144df87290a223b5a75fc529271101560d6807505da04cc02a4d8d8d1616cc0e887a5182b1d8430e867a854719cc455427582923afa0d9c68b004616542d9863f03a21e94595861d1c76492433d417382e621fc15192df025e1a2c00581d10b661ce4641853b0f4e096c337885b0022008c0d98875005a00a42fd827501ee3d1c6c6905a84eb0ebc4518878836705cc43f82a325be04bc345800b03a216cc39c8c830a76216c304903f0db206cc15884ad0ae62bbc5798af519f226dc68c83c707920d4460a827505c20eb213ac85b07920f1c2d987a700223d1c1ab82db04e930562d987a701d600cc08d905b06ae09d65c3891911661f120d9c17303a216cc34586090db240fc005873905464b7c43f8c830a76096c33785cd002200240118c152296278c4518e0f04ea15cc075803302362bc457985111e96333c4db81b2a5bf096c0b9867300121a2c05282af26fd0a8e345817304b619cc00492df014a0a8c9bfcef5030d4b7e345800b02e607442d9873904b619bc43f8c830b9a00440048023053230548a589e313ba228c707852b0ae62bc45798f4b199e26dc8de86d90bf609d40758033023614440d951bd853244b639a878c8e73067437f86088c23237c48941738d16557c308868b001600240b9819d0c1200e401a87391f59429696f86128e730aac9b641738ea605cc308868b04b61734aac800b0012008c39c88ab114e103c1fe89cb13ba383c043852b1d0a2bd468c90a502b604bc33d81610c3a1c7438780eb0f4a16cc13a911b8056095a852d0a50c1200e401a8faca14b00ac0148fad8e6a3e8611895508e7305cc345955900161ce443a802301ee14449aa4e898ea61a2c4ee88788e7305cc345825b0b9a184430485b30f4a1ce46e6c73526fd1ce63a9861d0cf6002c004815b0e7221e639a878a8e731d4c30e867b024a008c07b89cb1c1e14b42b98af51a32416c67841738c221a2c12d85cd2ab216f40088009014a18242ca85b300721e9430e87530cf621e46e690a50e7205cc4f14739856a4db20b9c61d10f21d4c33d814b0a523734288857115e22bbc57b8cf911563d2c011885713ba272c3a9861d0cf6052c20d817310a61e3439c87112a4e0e626e6cc6502e61e4a62cc71b280e26c447d48d5895a14442ba8af51a322bcc4db8af11e96107c4168355025e478c0b087af00de3164166477f804603dc0f581f10086) (ReplayFast.packedGroup 6 0x19ac7bb4e2da2ca3bba335c0231e9a1c74335868b1d32096c0078eb702ea03dc7168f11038a0a4c1444f1184b6003c2e7868b0c0e1b6401180f71e22159c39489d09c5b067402c90b30afe346429584a91c593d36345825b233a003a6fec0af04e907fe77a922a82eb1a2c07091e10d1603846c4802302ea07fc99589e3226621c474c87291e9a37f415090ac9bfb0a5c6fe4f4d8d1603846c481ff13c63a649958871226605d412d8b910ec20a8e6e0829d0546003c2e781c502aa19dc38e857e8547053c30f82a29dfb1d8414e8f3d0c0e053c33382a3845a1c84146854112a107fe0ba868b01c23624295953f10e207fca2f8af719b20a8c0368efd1d3234840fe87750db2548c7fd83ae9e7b003c0ce8f6c85470a8c77ec1ff28cd38fe37f940085471a2c0708d8902ea14ac0ff945f15ee3364255825b1d3227a46908d5703fa35643ba80eb26963bf20ffc0e102ea14ac3458d8904b60a8c74281ff15e50a8e036808723360624082800f1e7a0a8a0ffc68b01c2362466781ff1e9a3a6471f4f4d84b6466c2ea42a3a336003c8b2922083ff05d4255852b0d1603846c4825b26b207fc7a6800f02aa0a8a7a6c68b01c236240ba852b03fe4d64255814f0d160a8e14c937926f507fe37b81fd154905d634580e11b12096c01189df13ba27442958e990e5207fc254857315ea34640ba85cf001e02f471f808702d226ac0968d47054538fe14a90ac9bab0d447a6495d8f960cc20bac68b01c236244ef89dd0a5607fc254857315ee336401189d102ea1b6485d41758d1603846c489df13ba14ac0ff80231d32181c2ff8f8d0d161f0c3b08dd522ca0524856817512b9375603684a927ca35620ffc68b01c236244ee8e9904b61c0c0ff809d0bfe4ab400781d10ec2053c7e087c312bb19dc07383a483ff1a2c0708d8913ba3a644ef825b0b9e003c45586672acd0386070895d24de55ac0e88877114607fc6ea866f055638fa6eac7030d1617fc3df8efb2ae237520ffd56b114621dc0e8895d01c21c0c93781ff119624a471995718986223a0ffc95d01c21c0c9378413082a55ac45181d10a56096c34595712ae61d8404e8f8b0bfe003c3df82931c6607fc9f055738b9e199cab3800eaae3008c394812f0e924f34539807d16d629ec79d5567845a3f04ab3556b92ba038412d868b114e277474c92ad0b9e003c3b092f38c3e4032956c25b0d160274007814f244949be3458c83255d257693780e1190610543459467255a257445352ad8826519c12d868b0ec60a4c97992ad1d0a146caa6800f1d6f055475b554d829e3b62979c2930ec6519c12d868b2a463bf40a7822d25e60a3277ecefd001d548e0848fc11dfb173c77e52ad95ee336401190bb0cd949be20984ab01c2105412d868b004614aca918e8515ea2bdc68c8cd913564ab4149954d0db242ec11887611aae094c12a81f924de3f02aa6c52b2a9a173c0078109045a187cab352ad825e4ab2ab3c293029e1d84074900d051a0dac7b88560aa9b181c036819d1ab2410c3b080eb052608b49f0952783ea093aa91c0e128cf1bfca15c68b28030aac9bd53f19f1a008a9bdc753225918463ab829f0f25038620984150c22038464188a322960a649acc52b240b12a42b98af51a320fc26c6c8df0d9e2672070c611082612a420a825b0d16229c4e5852b0ae62bd468c80e10b9e003c3a9861f07e24032070c41309521054308868b114e272c295857315ea34645798ccf010e096c3a98fd7264e19d407081610e1e003c075805726f6181a308c611082a008c20984a9010e1a2c6c6920501ea4c8c6ac852b255f27144535205882a021c209868b255d363620a802308261ca439288a713a226fc37b852b0ae635645798af515ee03d46c64611882a008c20984a9010e320c0e888a30a5615cc6ac8af315ea03d407789b71a3205a40968d4705461c8c394872512fa39d445988cb0dbe1842151c0872a461bac9ac427785a6455a12dc2a302e6002c004868b1f824814207825b033a068413b81d1114e3a649bfc293242708c412742778b660b8401e425b85461a2c0048fc1240a103c1fe817324263af413b825aa4270a8c34580091f82481420781731d32096a902d2131155096e90282970546328c254868b05c6021c0b9802300123f04008825b0e461ca4392937f07fa4fc445389bf13a214ac37b85731ab22bcc57a8af71b1b03bc6678d1919b207bc0b48e950d9e36329f8c3fd0016074445182e1286a25e29bfc8ab03fa21fa651c40f1935096e902829702e61a2c1718023054600247e0825b0b9a004400592af190621fc0e888710a560b84a2e83af075a103c451837d2a4610dc65186d9111e3412957c0231156229ca33840f2a9a12a437b86eb0dbe271429585731ab22bd40778d191b1a05a2902c68b05c60a8c0048fc104b605cc008802316ea1ca41189205049e19cc01c802b1156182420786d9010e55327b8c66f0ce64aba782c4a90ae936360968c5496eb00247e08d5727f90a8e34582a305c606cc5ba802b0052355c118825696eb1a2c15182e30366096c2e6802301ee2dd4149829726fe3c146c686089e0b1a2c12d82a305c605cc0d98b7505260a5c2fa8f051ee14fbe25680871de62db49aa8d5928de11b49c4c50d27dd3dc66c488a710fe074420f8f70a6ff0494339815902ce))) (q (q (ReplayFast.packedGroup 6 0x2ad462b8e9f0d0946de5e98bd519d2336444f86330ee93cce25680890df23aaa613cbdd05561e243c38c0d005618225eec2bb0412081430286090cba195439044b1896225ea556c8fb137511de3e08952805f576c8c9874101d600bc328847709623cca23bc0eb0e8200bc3288477075a0ebc07388350e3a0df4611825504ae0fe41e680eb0ca61a0c61382bb040a06840f9806b001d00be8c9874101d62ab43df88d712a62f742dc843308ae096412b83af001200bc38f89790e3a161c0e7864f0f120aec382821a955b1d044bd897d232603ac38f825517ba0ebc38d864f0b0e1e24281c9ed128911de3a080eb08ee095c281803917ba16e41d687bf0a0225ea281c0eb0e8211dc12b82552326194c328850325fe25ec3c489470a0227b42c383aa8a07201445989530f820eb41d7835106ca140427c812f12f21e242c389ed0de60aec2948427040e081432b8659069626ec17488db07822ab44874477886a464c3a080eb0a0613fc4bd84770759464e3a080eb2bb6464caeb89d32bbe25ec8db82372bc146de3a080eb04aa095c15d81a1236e185432855e18e82577c4bd88cd0872232c07595db2a16575c49194fb13a61d248c9852d04421c6438e86510b2a46dc5ee802f075a0ebcaf0803904360aec12c55e18356121c136834b14ee20240458427162a22141e885eb0b7a19faaefc0eb2bb6542caeb89d323261d044b9894b126a1d2429680eb0e3e095412b871b057619440d18207041208142ca8bdd08720eb41d7892f11b612244cc834b17f220240458427176a0f4c1e885eb0b7a3ec2aeec3f72119575e3a0897d12f21c7c12b871b0ca200e48db5425884e0ebc1d582e525ab002c7e35193abb61d040758fa313aa35444bc89351fbe04bc96a94251ad2464c67780890dea102c0b48809147e2ed42f885950ca6194432b865913714b563a495d710ca4b527efc3f91faa3f7a96ac99b17f62ff46748cd9113a1dcc40486f50816134496a55db8e8257660758cfeabaf146c29d83f91fbd57563e5919eaba71c7c12a4949aba625243d255d392963112ae8d1c708711a763aa869ca737127c2ba52cf87ee0eba05bc34708720b4c479939b016d222e092812f11160fdc1808e35259e0d32ae7ccd71135474634a89c70e7a4742510ce451442024aae6c2d50f49572e28f85251bc5470639d918c91eb154c44482fd07ee4d8c61783650f4a10e447a84bf2381572644e889f108a46d2ae3c49b094e2b02ae2c1ad04e1570e46d892cab830f1c1e483611536294c17b89f8ab7f1d2c0d89337933a4cdc13855bd933a56ee5fd95b999d2226aadbc06f1a8d56d654382f8ab6720e444d50fb856e43eaac3c2e906893e8e39d89db2b0e3e8a02ac79d18c2281458685c500a956c62d8864aab5f36945f655ad978e23b2ad5c6950c0d56a641c885d112d569e7fe89b70662041c48855a5859e2a0c3ce55a38ea61e32ad0cbb50bd617bc35785acab3f03acace5589959e3aa453e9576ab0b20e45004fa3ab0a56247d1532da65a09a2acec73d2319566e0b495999d42227aacbc07322bd56561fc84d105a25602ac9c40b075556461e083c910420d82ac7c3f9075556363dc82ceab17008c43289cf2225562639d89db12fa25e4280843908b623441d783f91f8e002c073864f0ca216e434a558792fa25e47d18fc70016039c32786510d2a1efc2dc4fa393b61cec4bc897d07560eb47d1840aab0b10cc7ea83f9086e1cec4ed9461075e11dc4be4c4998923832ac1c9f304da531c3648e749d233f5474855819faa16229c1c839270555fe4f28c049f4f0fdc17f8fa6a3bf20548ef557d82a236a400782d3068a55ee1ef83a4aaf30fdc689557786620cbc21f82ceaaeb1ff4422889eaae727242a683f90b1555c624e8574aad71c8c67f53bd937a4ef2ab3c12f1119548e0388168a9eb232c49454df87ee3e9a120c7db00a60902a33c3f709ae433c7d3545fa81a33baa27c7430c2a513aa2bc5f70c99513e3408bd197a219eaa06c40b1a254bf61e483c705d60bb4a6f937725fa09a29f2c54d07f239029bcc87d07fa31929acc4ab09521c025fbc84917ed4d2e14f932b8eba1e3a8cbd1970ee54bce36687d118954ab603685ef22c949ee3a4888ca4430a4c94f51e184f652c2634cbd317da31a44874f539272142ca7a903a9e9b19ec33e86211ea538b68ab8065069119ae12981a320010a8e12d8e9915263d343358e2d0c3e0a8a716ce2d04b63a645498f4d0cd64784549868b281a02bc13a80db114619ea8f0c00d052a43569f090d52a993d3612d8e9915261a2c43f922504b6173c007887f1d321a2c9798e2d9d321d82151ce990d164e4474c868b0cd6003464188a30ec219dc71682a324f6355c11682932a9a3dc42b08efd89fa1c82777c1f5299d0a8e12d8e99190621c434587610546008c39481751dde3464593945885471a2c38189e905453bbe01187290d16096c74c81d10ec21e9c4388c8302ea03dc5b28bed14e642ec3a286d91dde2b145a186fb13d2370414e8efd00da05ac116944f28ad3bbe01188570e521ac437489710a22277a716c02302ea03dc12d868b016a42cc51e8d1918da2bd45b28e2d0c1216547778f118e52215c31f4eef9146320c7a189d90a563a12716c0230db21c2485d89d08cd73a6412d868b001e173c7a688a31c5a) (ReplayFast.packedGroup 6 0x274c9e3878e9b03226c594863e984f08ac1344c239476346474f8cf915ea2eb41e383c90ae615c4232843d09ca378c6a98a8b15ba14641c488970f9e0c7c17c4bdd9c020be2507cf0b04a925ce39e884d024233fa2dbc2b1229515ee46f95be847b0814432853b025e23dc51d8a3f1a323a7c6bf8cf915ea2eb41e383c9047a1d0c3a5857b04d2226c40d8471199e000444e87cf0f5227fc5688a571cea2a1c0e082f9032a0c7c40488070ae630f434489e105621e4a2bdc865025e14ec47b8a3b19f20f241e38e9f175a000c278889d11361f3c3d4881b14a632d2258c82706c2472c309423d90ca04bc29d88f7147633e41e483c71d3e2eb46648d7f000608f413743d18daa070211ec4f11336227444d823d104a1ea44ff8a5317c22a6c49f884d06c10816432853b025e1d24102857b047a0f442db84b111ee28ec68c8e9f1afe33245b28bad04e2267439f889d0d921ab4480919e91ef04bc0b38013208516de3a488650a7604bc2c383c7156a3a7c53c816701823cfa2c3c0c3019a389c0b344b1825e14ec43287490af60f4411e84b105da001c5028a550b0e0f1c2db889d232e2ebc71d8a7b07e209c43c2c6c9038116de19087fd20861e7474f881b175a226a2c3cab519f23a7c5d19043064222722bdc2050e92219429d812f1b320f2455a8ab314f233645fd82710e7e267436486ad12021f2c23a919e89631d24432853b025e08f41e8924f008a013c82183d39b0209c21e8c47308e24cda11ec7cf0fb222744ce820999922e8a102c74910ca14ec0979191279a46645b58b5f1c7629ec50b8cc902ce3cfc13883c9133a004c060804306421f3c239924e806f00dc9f68037044211dc01780f501de03ac4e989d5137a14b4102820910c221741e9873f232208f436c86330e4a09641e782bb14ee35fc68c8ce915de227c2b98571091e0f440b4806d06522c941fb95dd1fe210e21e9c7490a5a2dac5af8a7b1a1a33244f9826d0ae615c409594c708ce10f462b8bc5158213a48c5423d806e08f423b89bd005e08844e989d504122174430852d01ea03bc39f91910db218cc39283cf14ee35fc68c8ce915de227c2b98571091e0f440b4806d03ca08740d181a129ed0f4621e812b298e281456b8ae11cea1e7428c86df0ffa10bc25b43cf8e9214b4ac142098e9214b407a80ef0962082439f91910c661c9444d8baf174629ec6868cc913e609b42b9899d02561b2473b84691c4508263a4852d16d62d7c53d8d0d199227cc2b98571133a531c21e846909d2378a102c8651e7e29dc6bf8ce916be0f4a01bc477005e03d407780eb04aa095c1e7803713aa26f415d852d0346081c1048205034207cc1e8897b1236232c2dd8bdd0af604bc43284b10b0e2eb455a8af7113a226c1e385710ff620ec27295c08b0f3a7c53c86851e7e27e427a8cb48af703ac2bd83151b760eb4aeb90d68af70fdcaee83ab069a0c1421c43d1937a1d244ea852d005e03d407780eb126a25cc1e883ab075a12c4432886110ba0fdc17287a70f3a24bc50288db025601c44cc8f9d02d112c63a4899b17f62ff46748cd907a7226c319919087a325cc280843907a224bc244834d073e0d2a1e8c501087225cc49a89bd0e922754296802f09620f441cf87c3125e236c244848513322fec5fe8ce919b246443198ca911361824302885b10ca198472343d192e627540178dbb084e0d9c1e983d1079a003c03587c50b6e17cc8ce44b18a0210e441980eb0f4a0b94a1288f3096100de1e780eb04ae095423b8d51191225e44be8037040e08244a444b1abae36ea01bc2bb181a3f7c005803728690f3e075825504ae11dc01789d305560ac46a8897912fa303400580371b760eb441985011f8e308c1fb83d3079e021c25485030e2e12c438d87850cf5140e4e98b4089631c5c296878b0ae61a247d88af315ea20242de8bb519d2227c31885ea88ef03ac2c388f708ee0aac613857a88ef161c07584770962095a23bc8f70b0e116423b803712fa25ec2818a0ea183227c42391b4984f161c258c71f096123de2c380eb04aa096423b94b88b0f00bc0758dbb075a23dc27f871f01c625e44bd871d11661c642c3825908ba254c21c87a70f420df41fc83f707a60f3c2558807218227042968e8515e62bd44db8ce9187e2444613889d0d1221743768e10a18327b44dd88db08fe122c48891b70db21bdc3798789833a08722c3c8b3005e03d42c3878913da43041fb83d3079e12ac40389bb11b624445eb91b71c761b743748e75298e4aea860c37d0f421e8c41788d7086623ec2af89ba8f13161c1a882ab0f122704256852d0ae62bbc67c8c27025e576a613c3d307a219ea47bc02f1b7603ac1d6825504ae0644613897912fa140441988b308ba254c21c879f0f7e430447b82ab095a3034005802b06fa0fdc40380871e663aac36c86890c11430615483f925aa303247bc93506a20aec10381f3128a23dc29687492bae04bc43290c0abaf0f3c1e6848c984f03ac12b819104aa0eb41a8802f1b76161c613897b0a06161c01780f501de0aac4e084ad0a5a15cc5778af319f2333caeb815f010e0fdcaedc865078d575e0f381f10de239da613c0eb04aa161c12b8191005e03d407788b312e6254c3d387bf184e201479982ab040a1bcc8db8919187e30ac1fb82e9025e14a46cc83c1236a)) (q (ReplayFast.packedGroup 6 0xbde0e08037047a219446b835306ae17141ae82f7010e12bc754857ba67621247fe8ba7112d0d76097853b10ca00dc2bd823d0fda1fe486b8c610f3a360c62b806f05e6375c1ae8a5d1afe309a1aec4a703ce065c59a42f78b8a235c1ab8353038200dc432853b025e0d74037804f05ee1bc46c188bf175e29ec61348bf86ba219401f88d701ae081444b884d0e763c2c8c646f1ab8e31844248897175e38ec5338a7b117e05821aec5c511ae0d5c1a9812f0a76219401b857b038208f462b8be32b8e1bc43cb87d906ba308c5fc8b95176a022437c918a8de3281462b857b249e31844708849112e1aac5d386f123fd2e562e288d706ae0d4c06b8037040a21943cb87d906ba2e52611c53b17950d76426835d112e33a45e94b95ab8e2f8c432853b172a33245e5c93f132d2e5639d869515de2f2c96f891713b61b649e545c591ae0d5c1a981c1006e08f4432853b025e0f2455a8cf915663a7c5d18bfb0b8a225c426838b109205840378c5717c6318449f8ab191ba265a2e2c865025e14ec1e48ab1006e15ec11e88050fda1fe45688c61160e315c03781ad0b8a284246bc0d7040a1cb245fc2690e73362c0f3472d8e7a04848c641c190ca14ec09780c303820f242cecab51d3e059a0e0c0c3025e070467a43898d7e07aa1aed5c718c20bd43ec8ac1117224420e0c0c306ba03341af8355000a02f41a880d7006e08f410288650a7604bc6bf8cc904d23634238868307124ddc562872d15a21fe445f81c114ae296454582f9058a235c8a985950b3a1ce246bc683018644449c38476917f10ec3d388d70ff222fc25386f112322f5c5e98d0d19d24b7c44b88450f371cec4ed897c8e5b04bc06188650f9e3a921c4c47110ca363452a8a8703820e240b0808703b6076417c87cf0fb2245c5eb8d0d25be102c7f1438990ca28fc68c8e9f1ffa26dc57a8bad25be0e2417c8087095e201c19988970f6a294c630879d172a2cd46eb88590de24a1a1c4c7cf0fb23a744cb873b13b64e9206bc037047a219429d812f01ae059c51d8e9f1afe33e45d683c70792227444d87ed100e1fe441d884f15a21e745438efb000a03347ce82f881af00dc11e820510ca14ec09780ef01ee035c1c4889b175e2e8c71d8a7b142e332482183c9008a315c4fc8007153e29ac52a83c70e5a10bc27984f1132e266c13486cd03811cb61b08825132e266c36684730382309a23bc5710ae64aac272843d15810e2607b884b0e6611da06bc0ef006e08f4432853b025e0e2406b92df15ea34646749043113a226c03787ed0ff220ec5004389878e363c67c806f1746315c44e889b0fda1fe441d8c6081af0d4407b80ef01d600dc11e88650a7604bc1c480d714763a7c6bf8cf9175a09a444e889b09e21fe441d95c0871303dc07780eb025e035c51d8e9f19f22eb41e4889d113620ec86b40d787e2564a01bc23d10ca14ec09780d7006e2ebc71d8a171a1a0f1c1e482e9071206b40d7872d02ce0fc482180ef01ee493c03681d90f2e1e6cae084e109ca310c2b5840b06991cb606b812f006e2ebc71d820502ce03ac39e9043011233fa1c4c865025e14ec01b8baf142e0f1c53d8e3b01ae08f413484f1019a410c03784ec806f035c71391b7184600dc1c48865025e14ec0b38a3b19f20f243e783c71afe28f4636823d040a32943a5872d21ae09a4278822b14d629b45298b1f108e1eb43098638a1af1f3c0d681af18ae493c789c7fd18c11cb640d88270c7218ec35a8ac716961cb2652d55d04dd0e261028e27071204848e043898a7604bc43282051c4e035c01b8167147633e41e38c8b0e7635fc61189d3047a22bc78990d705620224a608389113500de71388650a7604bc6528a3b19f20f1c01b838b11353c4e3a18e318d061e4201bc2050e6600da652c2051c4e1ccc61189d301ae08f41f8904300da0224718806f194a03dc01b4ca58e6603ac6e4869522721e543038ca50c120ac42d7842523f61e92611ce2710ca14ec0978c23078e2ad474f816701de03b48c94c23800a389c06b88650a7604bc06680c31e262bd453b826922aa15cc0ec8c2302c1455606b812f019a14ec0618f1314ee09a40d780c306be00148db8e27040a219429d812f0b0e059c3a18a3b19f20f243e791550ff6202456895b4a2ab1a243999154a36f219444e518b9b6e17bc5688b070b95435e39d89d30d2a1bf49e54ff195a22e244084e2781ae08f41028865025e227444d87a9109620e4426873d0242389c51d8167208601b40448e3100de1a546e4864f017a46fa713c23d10ca14ec0978d7f19f20f1c1e487cf15a21e745438efb019a389c7cec47104d13bee1e483c7140a570402784f104d1389e3e7800505f2202467f433f929225e206bc2050e6a081415587010a7604bc19f825901d6035a19fc53b040a389c1558701047a21940d1833f13c21354682858d090a223c3cf88d91df50cfe1558f9d067e3f7e42685112b9e3baa7cec1a103460aac0978aef147615cc0b39043091e03ac036821d29ee095219fc12f1afe33e41e383c906a20cfc44d8baf1c7634340b390430ae615c40618045087a11942848c52867f04bc425812104aa0eac1d68221084e0cfc134834126a5035e12c82530442035c10c848f09aa15cc5778af51afe34641348161035601b410b4e27840a380615587330e02) (q (ReplayFast.packedGroup 6 0x20fc4c389392b81284e6a38a6d0a7609bc138822b085e10b4962497390ce3eca45fc86718c1203606884b088ef0f24433861287df166442a8638847b278c20c90fa819b035c01181730a7604bc0b48a3b147e34646bf8cf9176a2bd406681db0d1e277411e8c7d11ae03dc16583ef0e9611dc4068ac1092615ca406cd83161a2cd42cb86ef0bd232b40028051184d11de283921887df14ec13881ad035e06c41128a8d15820d4c64583c110d20be2165c49f0a1a15aa112cb0d166a1bbcaa941db81ae05cc09781691a322bd451d8d7f0a7606e43a48a131e7e15cc2b882710dce1b6c273843d08ce2b0a066c173025e03343a490d2819b0334000880d10d2219c06b8173025e05a468c8af50a761a3c0ed802302d2346457a8e3b13ae278c2b9857125560fbc25085091bae378c3ce944114fe16643ff88b505962cba066c0d7025e05a468c8af5147633e46bf853b044a0f0445f89730b0e0d5406687490e96371c134847713c525ce11288bf025e14ec06b8169147633e41e0880d10ce346457a8a290e9228ac4f1897309ca15c2515c68f03b528a645f812f0a76035c0b98169147633e41e0880d10ce346457a8d7f04de434c278868f12e6076e46b92df03b525ce01189d713c615cc1f784a11c0922fe06b8173025e05a468c8af511c228a445f90d30d1e235c96189e291af0aac82348bf8e921a3c961823c844b203443480d7004605cc0978169147e2ed451d8d7f0a7625cc45f842f08e2235c61380f5044922fe45f874b0dc209c423886d3249e166c2f4497390d2219c06b802302e604bc0b48a3f176a28ec6bf853b01de235c45f82f90e961b84543827115a21b4c2cc87ff0bcd235e06b812f02d228ec6bf853b08e2119413887490d1e356411e480d81ae008c0b9812f02d2346457a8a3f176a28ec67c8d7f0a76363c1e4880d000a161c1aa80cd0e921d2c6e3826913c611c423bc47725be4b1a406c80d0e96235c13488d52ada29ac2cb86ed161217a40298cac91af013c643878708e222fa46ac26909e2309a45fc2f9150e2a345628b0d0dda554a406c26f04e213c465a804f08e22a244fc82f90b361e1e3e787db0bd51dfe2788827214a08aa378cad1171220322dbc6bb0d5e243a0b9c0d70a7604bc0b981b90e9216dc90286f102ce486451d8d191afe2bd45b28f3b04e215cc39f800108ce1b2424e8e148de316dc06b802301ee05d22dbc0d70d16035c0b981b900461d2429d812f0b6e1bc407a80ef01ee31f420789d103fa29cc9e68b6b14f6343413885730086076451046f181ae06e401187490a7604bc0b39219219a28ec68c89d11afe2bd45b28c7d04e215cc39f87710a1a141c23386c90e4a2b0a2dbc17301ae06e43a4853b025e16dc05986f102ce486451d8d191afe2bd45b28f3f04e24aac2b9873f09ce1b2425086e915851bc601180f7081e54fc37881d10c061f0c6dd423d93c6076e20c8d8883a71cd49b9417381ae14ec097857b047a27744eb81731d0a2bd468c81d30d3e008c097817501ee416ca0041d38046392c1f7817482e7035c11e89d713ba15ec34f80230a7604bc0b98e3f1c1e4b7c5778af315ea33e46678d1903a6076c36c877d0f0e22fc30185bb0f86235c3bf953f0692216c797477f8a764b7c57a8d19025e058403d8af3136e333c5788f4b01ae008c20788570a220e641ce877f0896235246bc02301d603dc20783ae917f01b443a816103e208d4075912a83b71a7c011860700da05841f780eb081e4fc4a9f82d510b6348c1d241d38a76035c2bd823d13ba1a7c71f92df15ea34645778cf91c1e05cc4eb8023025e173c00780bd03a601b40b083ef01d6103ca9f885b0ce6199c11a8da7078d074e2e785cd0a764b7c57989b7199e2bbc6bf8af11e96035c011812f0de203dc42b851107de40ec1cc839d00f601bc15e89f922ae29ac61381d303b61dfa378c5cf0b9a103ca9f8fdb22ad16de01192df15de2bd467c8d1902d2059c07b840f2a7e216c0e883c905aa0ba4a39423d81ae15ec34f80230a7604bc8a582ab047a481463e80f70a22486211ed14b0556035c2bd80230a7604bc39986f1095a08f45778af315ea33e466489b71a3222fc043816101ee16da45fc69f004631f407b817302c201b403d806f117e1b6446b86030b761e9c3df956312ee0f1c1e4893506aa0d5c5c382051562493a46bc1730d3e31f42e79559001e558c0e880bd078e0f243d38357170e08146fa924e917f1a7c3c586070cde5562378c0d70dfa3a221f7c0f70a220fba2e2cdc70b6f0384783457b93c616da252c8df0e96267217bc68926f508164708465122d03fe36c85ee81af081406b853b025e219407f83c7156a3a7cacf8166847b0aac96f82b083830ac44ed914a81ff00dc07f880501ae081417b86ff0d2a500207fc1c101ae08f4432812f094a0d4c2bd9597113a39145d78a2b1c7603fc0b3457b894a1394278842d05ee070406b823d040a219429d812f0af617145d18aef112e15c44b98b588b8b14ec6bf8cf904de1d2c97e457b8dfe04bc059857b208628ec68c8d7f15ea09a42b881ab056e134410e457b94420114021932c894b219429d812f1b320bdc0e08037047a219429d812f22be01144fc800714d6295444e8baf174629ec6648c271b1a488a1aec2ed05d63aa462b8d471bc62a7c252857b06c1) (ReplayFast.packedGroup 6 0x3f5460395471b512e1e1fc8b86972b0fe439e8121170f09549f58fd50b12292c27f83aa9687212c4564b378246008c426889e965f03d403e816496130ffc2688c072b012ac637f82f69037278c40d4a898466093a535c3f90b1128ae34495a291ab03ac12a44f18dfe2972111c22309e2213c07b897302ce26ac81490b3024e04ac0458c57140a284c5d68cd9145623540458e4b14bb1a24a004a2b9c7227548c8872529a5284e44f94a9295a27d63f88c6092e7346474f8b65175a227c40389e113aa23563a48a72915f18e431d86b50b5513c642780f70a5a0b1c457850d0a0e14444e984f10ae612446f18dd711aa227c5d78e3b02ce26aca6348d58fe21ff4194879d02d63a84a5448af8a5a213c07b857129822bc457a8f4b19d20e741938c20858f201c6958e84844703dc01382231d3227744eb89e30d1e12ac28888570a5a15ac6ac921926aa52fc5788aef00fa01c40938f4b198e33244fc8399073a2a6c15582c726620d8c4708821079f24dc4cb42c790ae24e41ac896f12d61c8c756878d0e862662111c02710fe088c0dc868f02e5088e07b852d04461d241638507247e48642b890bf29824d54093812b15de2bdc03e8007140a35fc6648cd916861dc439294d3079e1bec27a86c713310b1e111802710fe0b1c65842238446009c43f8cb10a0e14b407b808b02d6346457a856b095228a240dc4070d3e36223bfcd45196913c63a480f715de2bd457b8d7f1a3233640b389ab0ee21dcc09394c70e4a29b411583ce8447009c43f822319610cfe2488ac08447088c163c08b01ee06e43a483190a5a42fc6ac86e70db61434162c4911585088e01381db90fe1a3c4534173880e3192013c12f0a76035c0b98199011605a40ed8a3b19f20b1411182c70d1e13c4013833f1ae913c6347833f1915075e0d881e8804f035c0b981990116076c34782c7025e14ec1628223004e0d5419f8d8e804f035c0b981990116076c34782c7004604bc29d82c5044603dc0b48a3b19f228f463681d70e861d2c01383ef0b3a18dc39182b10f21009e0eb874b0e86035c0b981990116076c34782c7004604bc29d82c5044603dc0b48a3f176a3ff451d8cf9147a182c278859d004e1fdcaaf885b1b1e0d5c360d3db0c25009e013860e8b3b166c2cb8f47166a25ca013c5eb0be216f436c86750f26216c15b83c91e8e078c18b802689e3008c3d388030b32074459b85ea83af035c0b981990116076c34782c703ae0cfe42d955e83af14ec09781730332022c06b802302d228ec6bf827104de076c162822301ee28fc67c8a3d18da363c1e4835705de1dfc1f78f4703ae04bc29d80d702e6066404581db058a28a2163c12f0a76035c0b981990116076c162920514510b164ee811313c5088e0b981990116035c0ed8a2902e6066404580d7004604bc0b48a3f176a28ec67c8d7f0a76088c3a582c5058e360c1128d73035a2352163c2c504461d2c3a180d702e6066404581db0d1e008c0978169147e2ed47fe8a3b19f235fc51e8c6d0a760cfc6c783c905da0bbc64382c71036209c31a86390e4603d43c582410db217a2163ca9f18c20d842588803058e13c42f8833303ba09a2162c2230e9605cc0cc808b01ae008c0978169147e2ed47fe8a3b19f214ec0028225067e363c1e48c8106be0bbc6308803058a35d456042c589460b14199433f81ae05cc0cc808b03b61a3c011812f02d228fc5da853b10ce21a463092050b32386c6b1422382e6066404580d7004604bc0b48a3f176a3ff451d8d7f0a7609bc13881af035a06c419f886710d2075c2588223044a2b0463084a3058a34ea0ebc1b1035a2ed404580f50b3608946308803058e075c4fa44b198ae28146308b0f1006549219fc53b025e05cc0cc808b01ae008c0b48a3b1afe28fc5da8a3d18da363c2ce826f067e13c413881b1035a08946438a9f06c2206c31c80f5115d0cfe27884b0833305cc066807300fe035c011853b025e06640dc874914260cfc5b58e3b14f634340b3826f04e215cc07784e7087a119c629433f819a06643a480d7004605cc360808914e61dc43b987230db21bcc26b8e3311960cfa509c0230ae2486457b80f719b2103cab046c183321d2406b81b9004605cc29d86c1247e15c43798af725222742360c0d7033206e40b986c10a12139c4e88f3f0de64372360c1990e92035c0dc8173019a01cc03f80230a7604bc36089d10de61cfc5b58e3b14f634340b382710ae603bc07b84a114b91b060cc874901ae06e40b980cd00e6022403f806d004614ec09790cd14e627a428880ef16d6135c2078c57142e0d3454f82e92b2106660b980cd00e6022403f80d7004614ec0978a13047a29ac3a58a2913ba275c28885090a1e28ac0cc816701de351c52e8a6d184d066651e8d1915ea4b0c56083a9166a06642cb872b0dda1b02535c0d702e603340448a13047a01cc03f80230a7604bc51489dd13ae1444284850f145609c452e858701de16740b388691476346467c8af507824b0c5ee4a5d98ae2a7c560847125863714ac84a2b94ee35fc68c8aef02ce4b0ca8c459d825e161c077859d078d284e0b980cd0112035c5098a298d1e235a509c17300e6022403f80d7004614ec09789dd13ae278c90c857101de03dc5788aef1a8e331c6bf8cf91992284c3a58e750e5622dc439897112da))))) (q (q (q (ReplayFast.packedGroup 6 0x4fb656783591aa54f6e8c28de29b2302248148d910bdd4f362498de2a79702342b98af3266e333c5da81ef0da617ba9e3c6f526ed4b9640492e4a74b2c5c5544d0985d6125c684886aa70f03b41cb5377913e33043b9535d928e150c4d952ff937a4bfa9a9c7230ee94cde404808d0dea2bcc57a8ccf1ffa2ed467481ef06660cc444e889f009e1ed440a918aa65b2bdc3918d9ca5fb36cc3b941dd83ba09c296ac75d283d42261189088a48f33a444e50898eae022414f806d0e6a491c963908922494b1e0fc8252a48f01b40448757053e4b1484381f7248d4b16144935d15254a465958b271a1a2fb42b6849524e9164620c8590a48f1d5c044829f00da1cd489281a1038e07140078efd0871488e34194eca3f70c4c1a547e38fc60d2a3f0c7e10ba53bf60a7861f1dfa0a32892c21527c20a240d09124a3971e7c1d851c199ae22728dfc89d234f335c2b9519386020d2a7f2c557051e0a340e38fe4a31b125498a515f966203cc6a34b3182ce05ac0208b30a2ab068c8a9c55722731d849104d678e92009c5b58b651c7633a4a548fe1225631846b3812b1f6605a428d852d00e201bc26890ff87fe0aa42c44d679ace03cc92d4fe190c238527d9ca7b1c7604ac0b4804304e1359e7d98d6702ce05ac0cc8041024e3a7603e8c569acf1d24013852d1fc2359c5b08b6b16ca2d7c7a58e3b1a1a33a46648167255615c4a5481270a0e14346f18dd7153a531c1b18017072e212474e879d21f7218444e4d678a5a1d2439f8e050dd243ec67494a91ace15cc5778cc9166a43fc4ce886118c244ae42491198ff2227a87fd4a912023844424889e9acf43ec67494a9121a227c44e88491acd43ee2968af5255615c428390df8a1a2b0a7f0c52d02d635647338d19092a12842838b6515821cfc7028d3b8dd22cd22c3c027109e34ec0b58cf51a32201c5b285870e7e14b44868d589a77213c69d880700fa227c5d78bad1c7633640b3873f1c0a3f8269dc84f1f661d24013858721be2dac5d7873f1c0a3084a54889b0dd21f2469d50df8a5a009c71d8aab1a1a059c95585710082049c283850d1442378c00b8a9d072e0d8c410882529524376104899a9f671d2401391a71d2a161c5b5852d1a1a4b7a334d0b70cf6173c7858668903706e440d4f2b825601bc0b14c9587fe4d8c00780d507552f0616882d51faa3caa2c3c1991f6632544268bc10e92464439f87270dbe2b1c73a8b351536435c51e8e9f1e962eb4a54889b113e21844ff87af073a0e5c285851306c6365c0938586a1af059c0b5807b298d2f061ff854d178242fe4e4931c978315340cc8fb3192a21341ff8e950dee1d0c93d87752176468c3918f0b214a42dc34085cd178223ec4dd86690cf637c430c861b21bd19a634081510cd256c40074bc18d0215341ff8d7b1c8e19a45e050a5900a3bee0448cf4992b3bec2698c4f21fe3a542a1894713861d0c64a4efb9df643fc39f86d90f253ece5b58e3b02ce04ac093819902d601ec62b8a8113f22a6c5028089024a2d7c6648b6519d22d847a58fb3109a20f4424884f0f3a1a04852889d10b6218460850a587fe224c3f687cb09a6275477d858b0e92146c4ce4fb39136227c3e48fb30f321ebc1ce839709ca0d8a7d9c79d10423e761cb8399088a0b320ccc2a903313cfe80b8d191d3e2d945d68e050eea1ba459a8e0f108a20e48da8e1518c13cee3af8aac9e57221417e4efb938643da74ec8930fda267471cc79d11c2375a6fac36315421e7255ed3330ee526b64a295288f2727541ff954e83332af409781991bea1e4c74e90171476346474f8d7f16ca2eb43af89ac968315242c649ad833204bc2688b410db21c0c71c81b913923bec2c689ad19de23344954efb928a3144477891d12ee1c3c3a086a7223138e60dc884d1c713bb64a28c51123a25d271cc1b92306227c3b98775230a1d1c71c8e74968313445a08ea59392491a5a0c1b91392213444d885b1c6634144788cdf08ba33bc5a08dc29d3b2af40cc879313921c0474e87350f1d3a7655e81990ea91e4e55e81990b1e2af409781991bea405c74f8bad1d3a1e4a5acc73311591e4e3c991d5113a226c402884f16b11e4e4e7958b109e1d5444f88050dfe1a243c94e9d957a04bc0cc8df50372405c744ca3b1a323a7c6bf8b65175a38147138e3fa6d238e626887230e4e270c2c6851b19de068c79082531b5208847958ee69c4f460c73a8b351c1e21248da89ff1c2b1fb444e4e0f913e226c3fc91b49c0b1b743a387729beb059c68c8b652282273c4e19175081613442c48cef05a237d485d8121281937d6792834e957b2af426883ff157d369e42d83ec957b134455e8a6b1b520d9c1ff8eed1fa936364028b0d18ae166c2f591bb0dc2172a6b1c1b913c52af655e81b9047935164f08592957f2afc1a64d3b8ff2312a55fd0cf1af634ecac04abd87fe134455e854d0b112af61ff84d10b120ffc26885451faa2af44268abf13b627543a48d451ac5359e4308c4a9ac7433c69d4d4580da3c9418c4d3b869e116494d4d2381660d3a67ad59902d52af67ea8c0503462af403680b31b523c840b587231a323a7c5b28bad23223e7a55ecfd5034615141ff84d1157932c61ff8d66994b0ffc2c44c53a7d65602613c7530d061e32611c7530f1d2fe642e8c6097bb0fe426895950b12) (ReplayFast.packedGroup 6 0x123c0e48b6519d232a486741c9891e3bd4153874923221dcc35686d90db62cd410e8ac1039212449074a79854e15943a482730a5a052c3468a71101232a49bb8baf17461b6c3738d0d199215c42b9843d09222b1459a8bbf158213a465b4a718802205e63d81848f531b6c8cf4565823231ec26b88650e9209cc29682a714e235542b2821d03563b3c3d4889b175e2e8c5d68a7b1a1a332466c826d0ae215cc4ce919109ce10f436384690d5a2b0a3d4c8651d9e1d2429687a923221c8c356881714ee35fc53c8ce915de2ff444e8573133a1b1c23495d4902f09b41108687109e3b4a3d4c7490a5a2dac5b28b5f14f634346748cc904da15c42b9889d133a266c27a843d0f52205a767c7490a5a465c97e87731dbe1ea45b58b5f14f63434664826d0ae226744cd84f5087a205e23487cb102e36f26aaca71054e046463d88650e9209cc4f58cc10db24bf4425868694e30a9c08c8c7b10ca1d241398a7113d6330436c92fd1096213408b840d031d330626b8c07043a3414245888f0f3e4fa2538c11909ae21943a482730a5a33042b282a718f6087c0d0821d180e21943a4852d1aae53dc7698c7b054e301c10f81a1043a53dc0d5944104aa4bc408b81c9109e10e444d92fd09c22ebc37386db14f61aac138826d14e204c411545658db21dcc6ab856516bd330626b82a718f61c0c10e821f27e6019c0d08d572882003a5a3c2ef05d623aa4adc5090a1e355222ec49105d615cc7ff832c82332194139852d0232256c22e84b591362274aba88390969256e43287490a5a330444d889d168e2dac5ff919112b6266a660c865175e2e8c6868b4719924c048cc895f13350466432874904e614b408c8cc1175e2e8c6868cc9260215cc4cd843d09d235562488dd6998321943a4852d113622743f88b4716d62ffc8c88773133a266c35686c7102e2e46473919e968f285c68693010ae610f4248831f1bae2b6627283c282332194139852d08ba226c44e952915b21fc43d4879d107604648c3445d968e21943a48ba3175a332466c91910ee611744ce86ad0d8e1bea56cc89d230652b425ac7f10f3911765c895250d5a4ad2139c2b300c6104420b841d080a11744f089d513921d24426853b10ca3b946aa88092a522e945d78ba3174e2eb47a58a7b1532285c6648bb519b21a644ce8d9904e60f4436d86d10ed617bc394806d19810f4692686ab0dce1daa139cad904e604c450282c1010a0cbc19982eb076612d4289839484e729c452d853b1aea0f1c1aa822b07a209ca6ccc13305da36626aacee505661c0c057868d2336061c0818f3c9a8b36cc5394be981d604940c34b919012466222ec063083a1174208884d109e0acc7638117145f574c4bc456599924264a7d445d89aa0acc22e85650b3b25142c68d5519dd15962ce8063083a1b642b284050e92219497e48e7885e239c5f4479589020c3a2cec063083a1354159856508ba1014752874910ca226c5d18cc91d9e4d122b2c45d00c6101426a82b30e0216740c1817d043a1e542458733039e1e3c2c689af0aca10d48b9479589aa1c04682459d8e021ccc808445d89aa11743818d0509aa117438182b3015e087424581cf001a00243468f3c88bb1e5436c8063082e1074404859d113e2eb466c845d09aa0acc51787290db22e4410682b30342330608b868722152e465c887290e46045c1598258972313541598a2f945e1daa3cac063082e1074404859d113e2e8c664845d080a0acc26a8d050f2a28be3a4902e8f2b236c817853b10ca26722cec45d0e02018c26a82b30e6a1e540c1817d192234148b9848b039d117626a82b30b1a10cc21a8063080a0acc2b2845d02ee54ca22ec4d505661674380845c8b3b018c2028433086a159420e841709aa0acc0d18ee72536087c033805f0e062024816889f174a31b42ce88e52a6603ac0be863b0c1619da472c73729fd16763918729022e4faa22ec21f01f71174719406389aa0acc2c984d5056616244e4859d00c603eca888433086a13541598565028606147aa82b30b3a03ec21984d5139210d42b28143030a27844e487490b3a018c07d951109aa0acc0d18ee71dea045c10f80650e521b64381834d0ed63304654459d81f60acc65c81a3020608d4127406389aa0acc0318d4481f7135415980fb0b11077e34390ec81f7135415980fb0e0602bc34681df22cd120e426884b1fc503ee96989c91ac63f5428d89e113aa120c3a488652a522eb466c8ee5174633244cd8937133a2ebc50b8ba518da3d2c472919b19722ecc05e86870e52212c3b586db0dce1aac5638a2f163a184c31d8635003e166464380fb02661672472cb910e920acc772919b1766061434380eb0e521dac6da8e550db61b9c59e88e51cb92e463a48b9114e61a1a241d2d31faa475426a82b318f60874241920f839e01941a651d593c227246b188650e92275426a82b30db2483c3b58b6519d254a463d834f23aa31ec169919b022a0612a94c8091139483e4f089d505661c8c3949441022e1a1c90755259012465aa88c433086a1354159914913aa544282cc39d20b218faa8cc1a30aaa48828f7c2eb05de47ba7bac5110e523dd2a76c9332ba14956192843f24a9534e6868b2aa97f134c87b5441846a040c12a4cfd99fa32a2a1ac491284b148c2b5541f904e406a9f8c9bd12ed)) (q (ReplayFast.packedGroup 6 0x1a1c65c80e306d60d9cb008063042258340b881812c5a10e4b178c45125a23c4242848b023239fa622d62f0d0e32e41b5836f0422232c62287a4ac5f1a1c1068cb901c6018c0c08105049d58b63438cb901c6018c1088181020a58b4106824eac5b23347194f89851e37c41f581c71f1124ee49d8ac0ac1b1a44031c2a700c61c049bd4063854e1a1c65c81050142018c4989441845a33f6a93817d8ec20a22072c7232245018e34380af00c65804af382a71972041405088e523360b140be8ca9175a336467e87431aae26f464482551102039433d417dac02018c34380af2bce0a9c65c810502fa583267ec687054e32e43b8872328810b16057884b0e520b1467e4f5b8ec60a340728f5b0fc219daa76c9370c252a264de94ec80c710440318d2084231a1c65c8105181208441058a88ac5704141d55629926239fa343c6872c45589e2958d5cac4b14b46ae5623882a580434994f91a42588674c89dc8d0f1a1c34895178e0250027b9cf73175d469e4258ca8985b469c44f4687822a0a9c343491f8d1a35b2343d51718121a1c26a9601091e159448f8c2d175e3434b0b92c5847654ea48fc85b10ca26f44a38d5712ea440c48f89b2985b54a4381868d030e30b46b6518190764602343c6872a2e302426a8baf1a1a0a9c08a848f0aca585c11d824f04aa083c0fb870d2589585e29485728d0f545c26a9601091e585c44f880911ca1ca447282a7022a1a342b28d6d0a521a1c6ae561fac3a55d444f889b12de1fc44c3894113fe2f82b0ec83923be226ab0dd617113d58663af8c50a9f31054a7c561790962392b0ac4150d4a063ab09c61f01d158264ef9090aa2f3b9408a82a72336545cb0493fd2c221c34389912503f2093ab08c21f043a068c12281c5038e003c21c870f06d603a2a8bc2a70e023244a8b960f843e068ca7b5609ac1210441fd8529022a0a9c8cd8187082a580404e88e50d1a583c6548bad19b25844b0687290d0e1dc2b08c7230ee21a1c6ab4dcf9b9e375ab07c84b1aae58364de8a2eac17573c2b85609854e04540c28ee52335581e3528d88ac071034349924aac030454b008c7b081a0a9cb01560586d60eaab01d19b0309580626b8c7b081a4852affc2d5074923d616888f4a00f018c80355fd8572164a729c8471ca557ee42d935b1c6957e63999044abeb57d4afbc9d51ce557d6472884f13aa23344658fd5200257cc46d90218e922394427886511364bf45d686d92bc63364682868d1f1a464464e85cf0e463bd41569020abe71d24addc8652b764d12721c881137a26e47219428abe316642cb8ece9c0f1d7c4de8f49119622046b48e06abdf26f448e8e06a1e743cc31a4a0980ea04cc0d682ed1411514629a8497035e5142af6c9bd26ba327449655eb89523c146699336abd31b3c70b55e78a5a1d24af38edf0de61bd404e55e7895612a404e55e5919a4bfaaf1c6f30dea09caaf0c6f5011a49a693487729cb30ba403483310cfa396454b55df8056003a975c75525d5334e254808d1e0a1b8c0d88cd2abb7217c41c8896ab331d54acc4c1f978a307460f86bb1ce9575e4e489d50e92219442692fcabab2194ac555d38dea20149348e94aba32a0cae0c2cd072956fe166839cab6b052c200818cab6306b40f755a5829214a40a5559993821cec3c841378ff604da3f4c7e90691463e011889f113a1ec443191b516022c348c78c1cab2f4d9c4db86cd122d56568c28e74ab2751bc6305161882e4582ac5c749232d560e0118ec70ca548d64f09234aac3557c2e586cb0da22672aafc053009a0f22aaec2ef06594a161e483c705de4a12aacc14b07f60622aa9c2fb140e1e72a9fc33106660bbc22580212b4954464658880aa031d0c33b54ff80ae017433b54fb88020d229f9c89d0bce4fa658b8bac890f008c39187410eea21346d94291862612042438290a6db1c4c2d885af001e1e9441780e8a62306ac0f552fb89523c14668ccd103e14a6e5d888c6a41f299c5d751d59772231a666c807095e333444b5173904a2502885c7f1189541363f8904ca1db0ab412c5099939233bc6e1501190be218c6de4d0b835a342a7ffc2c307293d56393897112d213a44a04ecf966a46d26aac9c312f929e66eb8be494eb29d44ce4687822a1d1c153884b14f2103416386870e061a340c38c2da33605140d0936c94f304543a382a7031e0614346919b028a068434382d312b612fc2658439049e13fc1d2495b842a4a6c24383448d0f1ca44258ca9175e2eb46868cd903be4bec3ba456587f6052c0c242c58e52212c3a380a118f602bc65c919b19522ebc5d68d0d19b21dd437386ab03be146c29483fb06ce49ec6f841df8ae6256c2b841c9937a25d44968947181105f6a8088e4813b159404e814b02f30a9c0bc8687022e077c0c383fb012a3b1c6164179854e213c1fd81151a66061209bc7ef18c102762b282a702f2027487483fb08021d24139852d0296061c057880926ee227c37386db175e34342b88573087a141c162409d82f20a9c2b2874904e614b4081810f022a3bd465c88fd007e0634200809d175e2eb453d8d0d19b215c42b98773087a141c24784910db22b0410e8a37035609c409b826c813b32a42e7809c82f31594139868d14f205f40bc8ef503922bd46748ca92621072677a81150a5a15c42b9843d0a0e) (q (ReplayFast.packedGroup 6 0x2facb309662914b16242c68423114a16944e64379886e1344388850506f21e8c8fd553b9bb608ec2a0829d2ca254ec816566381ee0cc49e1860f066604a41618165217a28f43068828acc303dc5488a971e963a7c6da81652cbf4f046f14beb85d6238429b8beb22295976045825aa9e753cc4b8565ba17a0cc2b2ac4d10b1216344f28418aa770684091871701b21412a44c29d0a8208ec6ed94b1034254ec09180d9291151960929464a4ff19bc4534ddb853a08ec2a096550b12376cb288541053a08ec7e081c524fd59666f78ea12a51595611d96550a825964a08829d1f821c449f356478e6e591ab2cc7172ca935164258d44acaf3f0484556558476150414e850507420dac12a824f0342003c3869410aca718243308604aca31c3412a485790b621946e1484d90ae213401140b98172015c147564f88460a0ab26c4451581592ea678258ac931d5c738459193c61642b23c1c526193cbe3ab86892379116628d857d2002152c22c88651e5e0d12b22c80723b5500e37b877516ca33a45b58a99100e021c2579403113a0ef4198564388323c1a6d3c2e91b4d59063a9963f8d121e2ab1ec71f04a558ee0f581f10086070ab1cc3530a3a0f1aaaecb351d6a2f1c15f955d11d958de0e28d571dea448ab1ac8cb1c6558c617787f5066158be247858cac5b10243514b33966653e2a86c41513de42b2599d52d08762ccc013962d2c5e104c158950cac5f1f7cb16952d240a371ab16d52d025e1f7c0db9631093e14a4902840f1fde58bca708ede96671f7ca96842b145e127c5ba8b332c6258d42b9851b0a5635a4a7a962cac6b2bcc57a8af7199e346466c962f0eea1dcc0fe840f010e07bc0b481f10d9e04b409493dcac631f7c24f80230a1e1ca42ba8af719b21dd4b17c6f518fd3b560778c5496672dd43ef8a2f093e008c36c8b330a1e1ca476a4b3398fe1f7c59986d916ea28bc24f952d085610ec01196332c6215cc6ac8edf15e62bd40778745199e34640f881ef0d0a4f7263fcf0701c303842074b33966631fa66dc50f19b5582666781f096eb1a3c8254a2f882641b23efca292a5a1f7cb04841316ea127451795710ae6143c28d852b1ad20724465962d90de26b2517c0630fbe58bc045952d2c12104c24e962d00462bd468c816b01d60a4c5178af51a3226ac045816927822bdc66c872924d749ac3ba4a2f9aae28bab18c7630aaa58c2b19c51b0a561d8cb18cd69190626e2b17d52d02ea1f7ab16d61715ea3464821808b02e92dd624e80630e06022c5ba962bac2e33548214b758046018c38086d92c5604945498d1f0e520a4c5ba562b8ec21c0436c962d16d61dd4391829304624b1c99f560980c654b43ef962b093a582436c87030e02022c0fe8d1f0eea04940978b6b0ec258b668685730a364882b15d091004e06e4522560980c654b43ef8023093a58240fe943d0a56589c2b9874515ea2bdc7838d1919b2022c4d5877502d2588e373960da78239d2b04c8a9190654b403180270c231a3c3084fdb8e6a52823efc40f115254b420784d72c1234143ef8fdb1e1b0d1c1a784891e195826a969601081e018c01390910a561b6438081fd0eea2dac6868571087a15cab00c40f287957ee6bd8438ab330a6494f55638eae3f92a96c3fd2a3d348e26b8d22a987143c21d851b0aa6155c3a48a7316c22dac6638d0d2a5e15ba9b6d36d0cf549c62059270996312e465853f989564fe287ec50d21f93d6e0a78f5a97bb0aa45ee46698d0219a2243c4870e79140e466850282330a4c08c54bb8556093a9e5c3fd11512c261548b08a57720249e54b2f965e4aeaa11c9c328454afe14d94ba8b4b16944ef507f853641fa29fc53f257d4eee37993baa497103c92553b38526549a5a1d503168526b64de89aca40b14a49024207840e4eca968c3a125a14e2e006938aa5eb271497a533f85264cfa7cfcf9f13c5401e1499006972b0aac5ca52e5900a4b927f2c2931fc92e1e1548b86a9272194ab1508381ee420a9d0c9d52741038607083fca8e7144488f544d8a6e51329b5c08728e5350e3798d42a6bb0a7ca6152ef8a223f8a8f8c52d23e149562888e48a46f104cb0452358d0656628fbc7af24a945560ac9154a393270c9ae4f978d063e5a0b9cd6302e507566ff81d4a2db1a34a9642e38d1a0b8a6fec68d1bf900be01780228d371a6c91b5167939e47da522c9cf14893fae446936a9ebf22347af4f39880e3ce275bc3f9239133f63458eb699c31a0c8b646878d0648d209ec40102790b1634691668423277ca4941838a1e33820c0c599100617c2031c0632c450466116962e820b0d9c6f8406399fa0464b06868700c605c40c08183042232e408288e5058a3fac116824f041a4bba6eaca1715320cbc6ea83c2a5a70d441d24feb93d61d8c11695fa858b583408c86872c020b141394cfdac1a04643438063030658049698cfd058a239267ec6871972018c7f580e302e206040828cfcabf7549c1445007838e08b473f411982323fae3438063030658ac65c4c4590ca57ea08cd60d0d0e018c0c18211200e58040b8818119720414050836706d6038c62289bd023258c42b08433038e0a247f5962d041a40b2b18ccb9020a58bea938e7eac5b583434380630422580465c8367188a26f408c80e306d605c40c08439038e39fc242892e988b) (ReplayFast.packedGroup 6 0x9422f8a0511662c8c83441f580da0e5c1ab83b30c262c744fc859b0b4e02cc52987f1065d037614e83791496299405c951501ba591c0fa824481ab08b412780d505190916118902d049e488406a802881bb0a741bc8a4b14ca37b480981a308720374143800f200e03541224287850e2992122c70d224503766f6828f1ce2075402b8245224502e6a8a837914960a74193858908161fd45578a6511fe2df48098757017203725bec1c52cdd2abe3ab9031133f08c4a4447f5853a0de452583270b12102c535951501f61fd45f58865133e1c0c045952904622ebc71d8aaf038a514a557c2311cfe40c4092870d11aa05924cfc32706f2292c14e8a65133e0714143c057050d267e14e837914960c9c47f8a65133e003c11693b32ca239c24cfc29d0462595a47fc1091f82075410c81c5048639fa3fac0fb053a0de452583270b1a599c4f287f50872071c91c47f581f60a741bc8a4b064e1634b3389e503464b7411890b08b4b3f04891432786f2292c14e9001034608f413f8281212208c4129870d24bd0a0614e828081f703ec209829d06f2292c2c49001034609fc11e8593050308c447f427f838a09ec858423d850209fa07dc37914960a7407d854b080e162207dc37914960a7407d854f139a163207dc32701f608f223bc12d2a8503ee19380fb08ee267c23b8327083242441bc8a4b053a1fd45578ee90b120a142d24aaf86f2292c14e908e8feb10641bc8a4b053a1fd4773908e8feb106407d83791496071c0e28439001e0b5c3828eba8b4b03eca8a829d045a4f840fc82530e0a1a2c2d2466b84024f846d44477864e106484895150046599c07d80f7109a1ca47a9837914960a74532806d1b52029c0598f25017a08b45498b7d0a3640043b0843b0346093c33580db08ee22dc2cb863f21ea31b43f99079272a16f4450867688ef1d14a378ac7158a2b0458e8b070fea04b41798165147a28ec6368cf908ee18ea3facc870c7e2f9c656466b8e5203dc426876b16c22dac5af8c6d1c76332431f8e5502ca166c2cb812d18ae0f16a988fd8864f19ac3fa83272a2a008c1bc8a4b053a0f143a1903300da29921e2d6672a2a008c07d87f50cd60c9c1bc8a4b053a2abc36e86e9078a03dc4268f53201e1dc4a378e75256e28f451f8f4b14ca36d40ce8ac127c206aca2652b782ce48de4d593c0a01f03dc5b58e3b02ce26acb064aafacce545401180fb0fea19ac1e283270d1642ec5b08b6b1c7631b4a2c4a65843e08740d181c708710f1637983c48cd70c9c33547f5864e008cb3387290cd7278c30843278046599c14e83270e461ca43ab89e3046219ac5574327aa2a599c07d832713c628a2193c02301ee21347a986d9201e38ec5558db51cca01f4038816714ca04a440083270fea2814a2a839694cb42ec0b38b63278226dc5328de2a01f008c36c8b6b21750f1607b884d1ea6202c04590f50b360f1451e8a9102ca44549e1965e878b03dc426808b101643d42cd85991ea63d2c6368db50c760f1491b8b6b201e1daa91bce3b1532059488a965ea01f165c045880b0e8a51bc6438ac1025a445495b8164878b03dc09483550c1a059485e8a3b1a3233e45b283c1078a264c3b540fb80465454b33829d246e03dc07d87010e525a048075079947a2c445b081650bd21dac096812920f14e5639480bd01aa19fc2de86c1147a2c445b081650bd21dac09690788d8331b4663863b1caa25a441186c0a01f277c20c8b2c81f74e5480089df06f2292c07d89df053a0de452593950a9e328420c95150a8e008c6f6821f04f6093c10c8d951a0a223c345900e9417282c51e539593be4e52b40c6d90e021c0c04590e0acfb105c2c4562988d22672a8ac37914960a74b149001034654547738cb902063872a8ac1c504f65452b14c379053a59f41bc8a4b053a58a2b3fc6cb26cd59f60e381c508723bd4b3dc1a3242559be39a9122ac5358a4050966f197159e64118612acef032c6355675904624fab14c215034208c4b1456738d1a061ab37c22d2c512df61bc8b7caccf599c0e383792cde10e2b38c03308bd59b640388050165599eb33966cacdf0a74b3148ff8afe1c34129427f84fe23fab36c29d0ec240c2b35ca9302aa047489147178e3e1c5c738566990ca226c5d28baf175a31b471d8cd90c7e05ac0b387750ee2006435787452c19599e14e9663200159966a89000acc708c40d194b0805300a4091565d9b661daaa9dc6ff1e5d5276399879091ff068c47f548983f2421a9cac37914964e52845cce9142524c62ca865286f30de42a0829d04761d5c117828d0e6a421c12a81f703f207521bcc541053a0de411d908b126258a414681c51dea5942845c10f211550462a088651386251c3b18856a1cf0d5c4a04ddb87320e5407590e697d72724a4e48ff849e37fc10a437986f208ec2a088a5853a591c3b08e7086f3376c11d854109c20a74a44953b051a39c4a0881ab02b2553454980110342093c1298dff006a00cc1bc88a5091e135410188ff2122598cb3089cd2cba2faab31c125109a03dc403889f175e38ec0b2965d8116594a47fd489053a15046ed823b2a760a340ac8a930342094ca088e712a9a093c6ff803306f2229426a848f0b06056454981ab2cba253c47f565d8846598400884e12cba2faab30c80b04b55976211965c97d7)))) (q (q (ReplayFast.packedGroup 6 0x2e40b981b9056e270c02b82a9025e1c641358e8902d109ae02b80b902e606e44b988050ff20adc4e18719033203dc39b80f301da03ac426812f144200fc02189210db223fc3b992fd16d646d453d8fb31b0609aa4b9c0b902e606e402b82b713861c640cc80f70e6e03cc07680eb109a04bc154889f175e2eb471d8a7b19b2410c71f8e051cea351c01f807312421b6447f937692430aa4978823504a91c66097884d100e1fd444f86e90dba2ebc3558e3b2086059c47b864b80e2506215bd4ef05520adc38c426b8a5e08ac13545f580da59b4acd42b782e602e40dc80570db21c1415b873712e621343fa819901d623fc97e885b0c2a1d7c34090b70bea192a47fc7430c2a1a0432585f50b5e220485b47f5909a201c44f93771a062ebc3a3872709ab38ec3558e7522ee01f403894c71e82281215bc173017206e402b82a916861ca415b88071a050ade3fa80b880af0aa405c81730372015c15b89c91686248426a87f5833203dc8a0459d9392167226ac70301160aa426a80b90fea2ebc71d904311fd24864e484d505521c665a082a90e3202e23fac2a9139213540b980b9037232a43818d0511e21c66837902e856f015c26a82a902e602e40dc80270e920adc425872914e62d845b58b6518da38ec674871914d603dc81490cd033218eca54807d21691c660b980b90e920adc5398b6519d206e4425802709aa0aa42a28fd50346337c3818719124232a479881988e3332a460242b7817205cc3a481b9004e135415489d50b1a30148a185451faa213c0d1871919bd015e26a82a901721cdc02b89d50b1a0adc0138fd50346233487c42b7abca33ba02bc73709aa0aa405c817303720adc02b89c9208225cc21187f492e70aa4090941691ff27243fac54d0b19015e05c817303720adc39b84d50552009c3a480570a8a3f540d193eb19be0484426871880af02e40b98749004e06e415b84d5055229ac42680570e331b64381880926ed015e26a82a90172015c219906e80af0aa405c802709aa29ac426817303720adc39b88ff04aa096411a871d0e32068400794f71f2608743fa805d00ae19fa47fc02701d63c2c0ea88ff10b6226c5d78e3b02d601b40458f9300ce221434085af0c0123fe78580eb004e23fc5d78e3b02d6022c8d548ff8e6e227c40486150d0219e433d85cf0e32283a06fce4701be0fb23fac84d0e92216c44d92fd175e2eb471d8cd922ee464439386151cea193c36d8680856f02e439b84d50552066407593eb056e009c1ff95808f7345dc73a42b78e6e4fac26a82a9139240ba0b9c0b9056e05cc268819901d61ee401389cf228203dc39e94168f7302e40b9819901d6134415b83ff180a1ee43be8c528f7302e40b9819901d62c246d487b90a8a45c439e80f717b91ee615b817307fe4a3a0b9c173056e2ac20b9c0b902e6009c3dc8d630fe91ee605c8173004e022c40487b917ce23fc6df80f719e923fe05c8173004e1ee45f388090116088c67a80eb017205cc0138735170d1ee605c88ff024e04ac4048173004e022c15b8b9522261a1c4ed884d19ea227c0798ba5175e2e9c7228c57198e2a645da89b715fa4f0c3dc84991582142c49c896b1ad6396a3dccb9d06620ccc5c9824105861ee247fc809017205cc013808b056e37bc51f8e9f1ffa2eb447f80eb12e62e5439e93eb1faa2fac426838f13b658bc1994beb9f3e444a4b9c8ff017237bc0b98027056e03dc5f38973228523fe05c8def1d3e2eb44048173004e022c47f8cf517cf212c42789db1b7d23fe05c8173004e2e5488989db109a3e7a469c84f19e9229685e832e8feb101c8a247b98b5a17aa0b9c9cf16b2273c889808b017205cc8218e9f175a469c5144173939e444c04580b91b7e223407b816b1d3e2eb40b9884f195105ce347817288bf315c09b43dba81a40021bcc54b19490a7630a87610d0219ea11ec00718ae28c48da813884034fa42f741f58d9639d207dc07f004a17c206ecc5720322a0447082cd0f72243a06ac7570cd502e607d95152cce0de4525829d0172213406e86d903ea08f410083db0e52117c11887f5038e07e421c902d049e03542c68123124259c23fac2311cfe40c418487432cb9117e4f2858c87b707d406e829d155d080611e81f501ba02e407d95152cce0de4525829d2472071c0e281f9040210e42c48beb04621d8c129824f2442035438881230066117c469879f186a26ec1ed842323f50a1e01282868b4722dc4b8428781e60e72140c757206108f60fa8231114907d605c80fb2a2a0de4525829d2002152c0d1823d050e07d4b238ee7050236a4211909083eb0a7480081a303ea0c9e118908683eb02e4a8a80f701ba599c42680fb0a9e152c432889b175a33645d78a17174a331c6368f4b19d2400428d86d90e521dac31d863f0e8a59dc0fa428781ba599c05c884d01f6153c2a5886511362eb466c8ba5198e31b47a58ce9053a40040d186d9001a02f41168f21049e1c8c0758f0b0c7618fc843876b0e8a07d60fa88b30d76117c56382bd163a091680a839683eb1b644b489370c262c7456385970b461c0c52987ed18d10376a8a80fb0172599c426837914960a74532806d01ba153c800854b10ca068c6f6964704f603dc129824f11361c8c0148ba5175e02f47a58c6d198e38ec54c863f0c76059409681f5057a) (ReplayFast.packedGroup 6 0x184c5908be2828721344b489710a162502042c085049a050c42680b90062239434682730d221ca41ae4085849a050c426808500620d7c472872909a2340c139c0b9006209cc1598807100a105c8b644d1810a0d7c01880b904e60acc36c95e3222e350a24cc82318950d7e39a91ce849b00c4a90803111ca0d7c24c80850062104452281430e52212c05c827319d6093224cc0310822021405c82730566201c268834f05a233bc2c4435f810a00c42088a4502861ca442580b904e602bcb36835dabc6340a126d0d90d19024600f8a04810b050c05c803104e60acc0428c7b012256d4abf8690812300c40428c7b082e13440a188e5109602e4159853b10ca226c5d78bad142e33641ae9161031a04948cd83c90066561a042c143017200c41398807010a54841ae8b6519d2586a042c0b9006209cc403814311ca212c159889f174a2ebc5d18ba7175a285c6648bb519b20d74126853b10ca12946cc809106be1c8c394872b1cea2cd4585820b078a4a143a181310f1a321c6a386d9010a32b2105c59910a5024640388e51096227c5d18cc910ca14ec2528bad19b22ebc50b8ba51e9602bc048820b21061d242d495f31b6a266c4708b3c86bf14ec40388651b32212c44f8ba3199212945d389b7175e285c5d28cc718da33a41af859f12d225c463489830a261bb448884991679167e45a88b71cea4a140988c871a8e03e431f435f8a76201c4328d991096227c5d18cc9094a2e9c5da8ba5198e4d1434c899b11ba238474d8513046e378c59e81311616351c376859f18390d7601888e5028602e434686912bc61d24a8d424d8062052c2028bb2812323944258807015e14ec4328897174a2ebc7a58a99142e082c0c390831b6a40ec11b8133026202441e1839705d64cc2048c8e51e9636d405783b3049a001c80c8a2301224452126c6ff05820cb4247821f049a568a11bc84b100e219444b8baf142e2e941e383c91aea1c6417690bd2032169c429420b90ca201c092919b078e0f2438c8c8b00220d54176835d000e288c0484143929e02e40188273046e1074403814304162194208853b11ca23444278749113656ec6cc8ba5175e2e8c5d688df11ba3d2c50b8cc919b2266c2d48e7506be04c4635435f909e0d7c6a3882501f244322d4c6e90e4a1daa1afc84f06be0d4c274839907860e5407c933886bf201c49f8bdf13f2294c56388bb0b5243aa11bc94f041602e40a1853b046e00c413982b32012358c4ed8865100e1d2444e8d99175e2e8c5d38bad142e33245da8cd9268a129446e88e522da578c3b587251cea2c2c60e8599190e27fc098835f078d253e4a9894f0062105c159916c92a700c420b823713b657f24a7c031041602e40a182730372578c40295d4929727fc2a2cbe1127d1206240834c828700c40a18c7b080a08dc1598abf0171050e05c8031080a08dc15985891faa15144a580af02861a340c6494b929608dc01884051a664d1a4a5c0312a0a276c05c8237056610142c48fd51ac609cc403820b0e9200c405c95e304e60acc66181a327d63c84382821892432a845f248ff9ac606e420e960691a300c43489110846f355c11b451782624cc419683b3072d08de52584e109a2082c05c803104e60acc4a5823704aa3b4c075811712f2358c4ed8579100e213c3a48505113e0d445d28ba31e9633241cb8399057e145c56f8add08622f6429c88e113324c3c4ce420b9aae02e4018820b04e51fd65d78bad1c7633642c185428e330d5c42f83c68bfb173430345f5a742009c4a583f91faa51822c3ce051ce9160e0b3816b00fa531a2a1ce0526661dd226ac12b024e315a263c84d098e1c9c9268b35140a39d450980711d4245da263c749232255545b28c57211512ee4ea858c87431fc487d42b78d022a3a154c3652b1d082e4e182a9284625e44be8cef2c7a23444a9419991b647220b9c7231d8e340a06cc6f3100a340a02bc681223a003c0ab8fd680630aa40b980b90372015c0cc80270e9200c428d8fd50a8a131c0d18cdf0db21c1439f8b6b1ace29ec8a189e51aae3c8456d8252806302e40cc802702e606e402b82a90062292c5358d6723221cfc70286ad0de62b1c5a5858d13ca1cbc07b8586806302e40b981990e92009c02b82a9037208dc01889e52286359c8c88a730e46095412996550b1a45f4785820b041e173c3408606806308dc0138d5712960954129850501b200c41b281231ace464439f8e050d5a09ae5638d4c8333015c05c8199149612ec2a1894f04d6049409795670ebe26ec79d8dc30f3e1f9c2c191c484d70664525894f0a8608dc28280b902e606e402b84d1100e0aa4135825504a603ac01882b701b2059c74f8bad166e508a15bc0eb017205cc0dc8365074245247f38f3e84d7201c39195030e6e340c44f86e90dba2ebc73a8e3b165d066615480b9056e270c13585f5025e13540cc840b01d654cc2c445f58a9a29aa26ac057055202e40b981b909aa212ca81812127d6095412c82350e3a0684328864f29ee16542fa8def1c762c64aa545f5833a17f410e44d5900e227c2fa8baf175a38ec66c8def02ce381407584d51a0642ecab544d582ce03ac36c86e9043e087473a81a303422cbca7b925884d70adc4e18173017206e402b884d04d6201c3fa889f0dd21b7426a8bae84d709ac2a690fe84d7)) (q (ReplayFast.packedGroup 6 0xfac7a590e4870f1bd45a188750db21bdc3c98143169606cc036884d060235ec1c388b31236198c2fc85f7170e28f468c8e9f198e2d945d6889b17661ca45398bd9930e25a25d9c10b25b52e5607580f725b52e1e0b5902901d64b6a48dc9c921ed198e6bd830116960ffc0a8891b1a0a27245c387430cc61e9444286210cf2431c340466382a2233c3df84391faa17fc1b886631be12e1e0a88b87056e1e9439488cf206610e43a482971b71246e48d94a521ed0e1e37b86d9070d2e1e3d0888502a2188433f4b438db21bdc3c9814307fe2d0a5a5c3ff01622d0e1a7834d060235ec1c38b4188b61f0446c4387925e38cc44789c88287050c0d98793109a1bd437b86eb0dbe260c1c389c910ca226c5d78e3b1cea2cde56d80ed01e62b7e9e089af9a8e01bc0b443878366213437586df0dee1b6471988b3135e1da49b38865113639d45d28baf198e38ec50b897112d2262c56d80f3070e4f041e34adb82d6059c03d93c0935f341446d884d2932146c2a788652b79050e0d987930dea1bdc37586df0db22b7c4e48d051c6623bc4598983025e2c2456d91830a3633bc4d789a9119e1e9430e94a71cea2f8c55f8a3d1476331c6bf81430e461da4794872095b71bd43c981b315be1bdc36c89c915b63412584c6eb0dbe2ebc73a8e3b157d2b7e06b898295b706cc42686f50dd61b7c37b88db2be6272447794a71cea2b6c44d8baf1c762afc4c14adb90b646d43af87a72752370a55fd01722ee23dc07695b68f271bdc0d986d913aa1e4c682917f082e097c06b8d6884bf27547c19001293106ce37a86f713be06cc55f8f0683671bd437b89df04be134c56d81b318fd2b6e37b89df0dea24ec4ef8f80957f1bd437b89df04be104c20c86d903662ac6b1a893b8d16303a0d9c02301ee42cc68c8b65147a31b437a86d9109a1ca4539863f0c761d0c2ca860b03661a2c30494ff016902e61ae833301720cc2474c413210114d603993c488a32cc46f142e3881e0b5476e425d900e227a0f0c98312e6239401882ad22da101420e884f03c208dc12e82e308a21ca4245853509161ca449d8aa9154e33645f68775294e23a249dc86310be1ca449d8bed17de33a466c94ad0eea2986a538c60949703e40788c569277218c42f848b0e52213c4748b21294e1dd46818b610ffa31b44ff8be1176e050c49d88c70d7618fc31a80f10c2524ee2168a4a91d3217c394884f17c646d40a194ad11821edc5d28bad18da336431f86350ee203c480d45358062226c5d28baf175a3d2c6638cd90eea1b6437586df1cea2cd45f185351a0a38cc46d902f1166514421d89691276050a29acbc717c6285c54c8031091e32742708a4b15820bac29a9451079223a409981310102351a525c2bf0a2625bc8738394891721943a48d4488a30ab40f0823705c609748b6841d11ca25cc42784051c0e21943a495f325fa236c36c94f520410b8e12e82ad22da10740f0823712e605241718e072bea5264a488c9c85c70b8c0a4825d055a45b420e81e1046e23944b9884f0d1a1ca424580990b9e061c0758a61174a292c63686d908a1298644d885b2449292e5d28bad18da336431d876b0aef182ca80448b91ca1ca420e884f080a0ab4018800f045a283c432848b11362eb466c85770ed5283e2a786018ec65532245c22d1dea239420e8149109e1014156803110ca226c5d18cc9091615de3a18c8d0a2f4f842a381cc89171b64245851b0aee40044ce824f11b65112245c0311cfe37dc24584bd1a090976156916d083a078411b88e512e6213c20289c90afa2754432872911362e945d68c6d19b246440a482e304ba1dac36c8451001e1d84aa644518d1a239404c85cf030e18040758a6084bb08c4646423793c2452a0f0c8e512e60ab48b6841d109e10144c18031095e201c507914b0382273c4328d3f174a2ebc5d18ba71e962a6450b8cc9136e292c29d825d0a2e049464583c9078e35d411b82ed06aa4cc49e192871172144c0f084508a2f14ec40388e5109e1a340c380eb1dea4dec6da903b007e1b6411b891711c2145a12ec53b10ca201c036916506660cc488a9645017a0b0c17693311e8e1a6412e8bf494970ab48b6914b0afa052411894a2941f25cc4c182ad22da1014507841c948b14c4511c4e91335283e4728a0f100e00c437b84af109e227c5d389b7122e24645d68cd9175e299c5d28f4b26ee05cc68190bb0d9a1c946808b350d564d9c5d88a5b11c258ec0c8844f21da30ec56080eb06a655a2507c80700621bdc257884f113e2e9c4db891911662eb466c95d502e642ec6aa4983882e0ab48b647e789121f9c189497388220ab4088492d91b625a4459892c82230b1434690a70222459490e495d8b9e07324a9c0311392163464e84c90476093c6fb80090351253e3f887fd0f39248625486df0dd639d459a88ff175e299c68685730aea148c28e8ac1088e11140f3832b009e585c71248ff913622748c088470fe227fa474cb4712ba23a2468d55d08563ad245dc6f52a49214e40391a49047232c4ba473183622dac5338b6118da1bdc714819b03d2129c81e863e8b4f00c437a8417037246bc26995d72011167e4e7873089a314bc62f435f8a5e375a1aec4a322110ace26989e12bf902e616190bc810b1cd489d4031817200c404288fe84e724841b1424d9282) (q (ReplayFast.packedGroup 6 0xdc44247938d02181c03688e50cf22d0c9b0911d019a1d7a321c6f50db216022fec52b237d160634085ff269a2a4c3b08677098f19043218cfe856f053c15b4483a6ce1dc21efc449118d088e59a8a128287003409d8df680731bd40f0814304461bdc4ea89c90b0a327426483df0476408c37b8143193a088c4e489d507be08ec2698087036615e42c286eb0e4600e412780eb02d6346474f8b65175a1dc4aba874328de0a340ac91b517d500e637b81430af2161425e84c90dea1b640d4802b0072002430486050cc237da111c6f7028612f464e84c909a6123c1118297200208ec2418087098e1c8c2c0824f032206a40048df7024a05a451f8d19199e2d940f381ab290a08ba2c0c4c70e461bdc0a184d30906021c264822320020a5c64e823b036603ac0b58d1916ca355c3b88743045e0a3402f8fc10bfa3c2a263c6f7028613241118297193a08ec81144838dea0782111c6f503c2088c3a486f70286134c04383df0906131c39190330e81131e9cf8c9c8907088c1ef86f7028613240d980371faa134c0438c9d091e0fe4a4a88d287bf1bdc0a181b3006e134c0438c9d090a0f7c1b283f91fc50f7e37b814309a6021c0d986df109a0f7c0b58e9f175a529c50943df81da03cc26342238dee050c64e84d303660f7c820822309060fe420285fd2049120e37b814309a606cc3c984750821088e37b8143193a1b6411143df8dee050c64e86d907be088e4a3822310462202111cc9d128e521c11143df8dee050c26982ad010e06cc2c084c919de327424786eb0dbe11d424187b903661bdc0a184d308ea223437a85fd0d0221342648cef193a12f436c8e9f175a52b444f94a70fe2318440988f906e214042e889b321322e1c1ef88d90ce23f3a47cc88d0d0242e46f8936302a20c445c385d089070d9424188d310b6559c5a548d386ca286c6f8936305d204947e08169074a23e451f447587e23a7c5d689f48617153ca4c425f81ee234a111c9d515f257b20a1c6f70db2088c12f847502861bd44a48681172a03ac1854537852e14da5cac223036611d40a1894911ca021c14b884d0dee05ac67a8e9f0ffa2eb444d94a7236a284c2a58ad9939216324a4c1b30dea07842fec729109a021c07b902919ea28f474f87f10ffa31b45d6863b1136207c5304223828606cc23a86f50dd61b7c37b86d915b225244268223139238cc45981e1010e2e5407b90290e5233d451e87f10ffa31b4663863b093225a2111c5fd15b211d40a186f50db207841118b958e6e23642e78b099e1633fa46cc6810c0e17fc9b08b430b5e22147eb45fd8366252456c81430dea1bdc36c8d051c660784043848511b210cc44786f5010e121434086d9172a17f246cc737260623624a4c6f70db22754b1a89490dee2754a784ad988ea050c0d986f70db21e4c4ea8f8315b2035c21190a295b31b6437b814308ea1e4c4ea8d0511b606cc70395f3109e23923c9c1b30dea078458489f488eb06cc37a86f70f2611d456c89c9052e00dc4b94ad988ea06cc3c986f512e62b6406b829695b3050c36c86f70dea06cc3c9847512e6341456c829697671fc47894ad98dee0fc474f8bad1ad227d6aba94a7236a226c44e883913e911d60d987930dea11d456c80d712e52b6623a814303661e4c37b86d913923a946828e330b2623bc20883f1025e163451d8e9f0a3633bc67c8bad119e55d43d294a7102646d4a078c608a6f2724a954475828606cc3c986eb0dbe1bdc56c85890976163420889c9010e219423a85310a6e2ecc5d68bf519b2128c5608dd728de4ec223ac1b310ca021c37586df08ea10ac2518bf51767226c1d08bb297eb1bac36f8baf1c76299c0b58169025a1aac73a8a5b2782070c5fa44758366219404386eb0dbe1bdc23a4ad9828606cc3c986f50dd61b7c37b86d90a36153c800886508763e0c4b9808708eb11d43b4946f153e2b8c5dc8bc715b22fae44d9575074220e46304ad9974a2ebc5d18cc71c76285c664816b02d202fc5f58997195e2d1c56c851497d724e449b8b3d06c2508223ac08710ca1bd437586df1a8a04845f58baf17462eb471d8a67199233640b58169133626743b880bf025a2cf49268a05092e11d45fac01b03cd2fae6a295750742397467f899b0e46341a3c9c6f512e61bdc3c99572890b1d243948484970b15345c247938286021c0d986d90dee1e4c5f5872917ba1d24242d1912aaa35146ee8b6b16ca218442e848497d71bd45f3c12126492f762a5829714d52ece422883918952e5637a86d9170f1e7c9b088850d0217345a18fd69697456c44d4b43a2d21a042ff479387f22754aa74485824e38ec67489ab2aea28021efc05b2351050e36c86f702860f7c20589c9170a34142a68cef11de0b4478643df8286102c37a8485069e0b444b981b3069a0f7c06b9001052e16221efc2d505a60b447ea888517820f7c64a448582861bd44b986f703661b6443a809f01561212331c10d0c990ade3b082b6890b102c084838701ae0a5c1168589049e40046068ec50fce24ba1c3c10908160d9c0a88bc10749050e37a86f70db21e4c426814307fe2d2c5a1806d10ea027c1c38fb722de0d1c49789c9057a34d424286630d021ca481987430e920a5c9f0466382a217fc3e1888520ea38d2242c15100da17e42e685f7111e2e1c5ca8485147a) (ReplayFast.packedGroup 6 0x1a8c01c817721521b6413b84a90d1a3574294922a97eb05dc1d548238dea45940bb8673a15219ca351c6f502ee42a436c82770d46208c03691650ce62dcea5380390952131c5a58baf153234344908573077646d419887af0655208e3518177098e1ca437a803921521b6437b827709521a34aac8b4b175e34344114b4b913e1ff447c48238ae6585c411852b0ec51a8e26394a702ee1ca437a803921521b6437b827709521a3441d884718c21fc45a59559236a46fc294852b0ec61a8a5a5c4c7294e20ec4238c6102ee1bd485486d904ee01b48b2867315f300e425488f91e9e41324a4c8cd1196155472148f9898e1bac36f94a71cea46d447f48238ae61a8e28d852b044519ce1fd8fa884ef42a4346840d01622ea430381890b9a09dc8cd44839aae26f46444223937a3e047214177844605dc77a86f502ee1a3436c834381323db20bbc4c7044605dc4118009001a048a0bbc4c702ee213c11180eb0dd61b7c814825f11f21a8a0bbc6d90dee1bd401c84c704461bac0bb89490db21bdc37a8039098e088c37581770b9e1a2c24186090b2a0d0c77a457783a221fc3e1915686871bd436c86f70dd600e4263822302ee173c1a18729109a03ac4118b7302d5120e37a86f70546271436c8039098e088c12d86eb02ee173c00780db06861444075806d0162399c65d8bf482ef0d0c394851104b61a2c30385ff00da16540bb82a3016221d405e8c3482ef01b434580eb24de229c6c4887f02ee14ac73343438d1627445c386071e86229c1a18177083e21fa111c223098e00e437a86eb0dbe1bdc36c8577109e120c2ca88f90d1a19cc0588608934f124c98a48f9909e1bd437586df0dee40a407b825f147a3a7c3d68f4b175a226ca538d011cea1f245c58afd13fe20442d588212219120e2638577109e088c37586df090640a407b825f0d4728f474f8f4b18da2eb431c889b294e2b1c3e4881f18c22c743d78c70890715dc35184c700721bd437586df0dee1b6434680b111f22ea424f8493134e2ebc5d68d0d19b2120c7038f590a0e2b0a241c5110e523d647758482934f213c44d885b10ca381c288872913ee2fc45f68d0d164e3bac31a860b23d11a8e263884f00721bac36f86f70ce712a457c8e07166a284c5d78d0d0aea15cc283850d0a4e2b022bbc223098e00e437a86f70db21a2c12d86730c0e17fc2ca8c0f18a612a45a58b2b18be03dc8cd86a3109a1ca47ba85770c691a8e37b86f50db21a2c30386a302fe102404c916504b6466c2638039134e1d0c33e81d129c253d469a93e09697096c3458e3b1a1a40a42b9919b0d462d2c2044c5f8dea1a2c37b86d90bfe16542638f111f021bd434586d91f1a131a629c68b0c0e17fc2ca8c0f016240a407b8a3d18da3c441a1c68b1e8624ec1a19634986b40a451e8c6d01ee40cc31f86370e86210c305901b2861303e4e882a3109a1ca4058902901ee2dca339c6f50dee096c345822300721bac36f85cf001e25244e289d10546144430f8bf5114621fc3398f5915ea39d468c8b37016206225fac4c70e5200e4288884d0dea096c34586eb0dbe303c5fa896f093e124c59e4c0f97e22fbc6868cd91eb24d3c3b84bf58a223dd42ba874315ea19ec68c812502d2466a4a4c4c70db21bdc37a8b870e5200e45fa8e33129224a25fac511109a1a2c459897124de229c5f893d510fd252637b86f50b9a25225c3c5cd24de24ecb1a93df29e9269e68e825b233617fc5a5857315de33244d388cb0b75269e4e8892911b625d449a8999134e3d9a5a5c5290a563d824d9c0f923f9252623f888f24dd088e0f2806d098e00e437a86eb0dbe1bdc36c8223007e173c5c380f700f6181c302868b0b2a213c5ca8beb0aea15cc283850d129226cc31f816718da04945b08ba50ee2226c3a1885b16961c3c33f494980721bdc39194a712922b025f5caf115ea31b468c86390f26059a5cac5110e5215d4a69863e970f1bd411185cf00da1b643468606844701b437a86eb0dbe208c346822304b6466c0078189017a106c03a808118a9088e37a868d03ca01b426380390dd61b7c37b86d9109e23e457c8e0711b2052c0c38223175e34342b9852d0529088e427822295f3213c01c86eb0dee3dd428887291e0a2bc457a8cc719d227dc4fac42d2c3d23e6427868d175218242ca88d91c0e1444394857515e22bd46368cc719d218d44b8896f1842226c3d587c90931236629588652b9e15ca411c1e500da131c01c86f50dd61b7c37b86d901ee021c037807b11b2141c286851111f227d40b38af9109e208c6ab8b4b965631b46868b61174a15cc3b8889b1687264ca834af993a2355c530c97d119624ea4fac4c70dea1bac36f89b304b6003c05e8c5493673a7c5d68a3d18da213c610863f0c76226c3d6881f0f92298247cc6f50dee131c07b80390dd61b7c39194a70d5634045408ac1140a2bf405e800f04b623e40b38d1915ea15cc4a4c5272a0d23e642780cb019223e45958c6d15562e941cb8c210f5e0b3247cc84f0c7222bc3dd87ad072e468461048d981ee15d45788af51e9634640b386ab140a02f4064800f0732213c12d48238f2618ec31b884f0b2a55023c9c0cb18a9131e37a84c70b9e3c2c37a93248c87146c72144c78dea1a0437b86d90c8617fc26386810bfe16bc3dc87930ce91ee647280231102))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x384304857710ea01840bb8fc106dd17de075836f87560ebc1b795cc8b770d9c71a8339074d15de052806102ee02d486291ea88eb131c39480cd109600e437b86eb1e0a2bc457a8af7198e33a466c89f713ea1dc2070c6f50b9a033403080a502ee1bdc36c80e10aee1e942dd803b062a0b940078767086618841b78e33125e0c444478881134224cc4d1900d08ea0fb22ddc6f50b9a15dc3d2806102ee0e9c1b7800f006a0eba2bbc0a5010e033403081770dea131c37586df0f4e1f0c2d9800f1cea0e9c1b38b7315f220ec4ff40e18dea17dc2e6806102ee131c070857705a616ea2bbc6f502ee018407087a522ae3bc2070c2d50b66455caa3800e819b01840bb86f50db21a2c07086a3019a05fe30386090b9a15dc45540cd80c21bd437b825b001e05dc63f86a30d1603847b780a500da05fc2e685f728d203344558a9303a219bc11682d505221f14491834682ff018437a86f704b6003c05e84c702ee31fc4e887290d461a2c0708f6f014a1b6437586df0bfe16540bf8ce70c0a29cc3a18749061a2a4c06d80e70cfa57fc0e8460596c231b431b88ab03a20b546dd417f8dea1a2c37b86d90bfe1654263817718fe274439480e11ede096c3758799107e24dc0bf86350c16529c5dc830d0ee22d84663896907be25ba186c7430e9250c20bfc937107e1e643948c6d164e2d845f68a7312d225bca37844923a901860bb86f50db2173c030868b0d4641ea030c6f50b9e00fc00480a502ee1b6437b8039098e1bac36f817f013e18142ca8c35061a20ec8c08ba5175e31b468689950e520184490852b0ae530d61fb815705fe0d341a48c4305aa0d943b4c8851c690c3618687690db21bd437b817f0b9e027c3028595014a00fc00484c70dd61b7c6078c35108e2484629c039014a131c37586df28de21942958e7517c6318462f889d237e2ebc5d1849f092634346298cc9158215c43ec84e9132d317e29587cf0f96314c5ff8997127e13a427985711b8a0f0a629ce3b142e2b6c1e480f5278130d62ca803f001226546368ba51b562482607c769014a1bdc37a84c70dd61b7c425899518da2c9c5f68ba511361e7c5fac86506851e7e44d889f10c61eac7f843438ed225a44b884e9294e3fa2186c6d90dea1bdc0bf85cf013e18142ca8039014a00fc0048177098e1bac36f830d0ee22d845b58b6516be31b46868ce919920d0c3cf89211096265631f80f51da924864de8f810b751e7e4d388650a56226c44e85730ae226744cd8847093e1f2c2748dbc86870fdc0ab82ff069a123c6218d5d0a36372a186c6d90dea1bdc0bf85cf013e181401c80a5001205dc26386eb0dbe1c8c39494a70d5639d41a18061061a2ebc68685730a3614ac1fb815705fe0d346e58c42861b2f8c391803f00120c3403d8a0501de16ec3d382d5119631844bd8861126a22743e5899517fe38ec56d83f70c8f0bfc9b540618db21bdc2638177001205fc37a85cf013e181439187290686529c01c848f093e124c56084e10b761e843cf82d511963da41a5897b07ee01841d88fb0868726f464485ba861b002418689ff0f4e16ea186c8611136227431987cb1cd635640b584e3147624fc323417f8072029401f86f7098e1bac36f84a9010e09dc47c817f061a303c5b583430ee21ca44de94a7074231821a1c8f90686212c4de83a12b250d0e47c910b113d0c3647c803f1076226c40f885d103a26f43948c530ee21aac1868b2b1a1a0d0c2b9430d97ea18ec07a8a0482ff131c37b86f50072029401f827711f2173c375892102fe30d4409883b1136216c40f885d103a0c343d284830e521dc4629cb6116d631b46638e3b0c7625bc4b489ab01de143c722929a861b0c3472b4c35814a00e437b84c7010e09dc47c84a9181e2dac3b887230e52529c6448c610f8e0e8470c87a4981f23e471d8a9902d626ac5a580ef140124862638039014a00fc13b808709521bac36f876912422bc457a8c6d1a322fd44d58c5492431da43a184c70dee1bd401c80a5007e09dc04384a90b9e1bac36f8f050ae6146c1a18b2b16d605fc0ab8bf5124249ec8c88c0e924323e461a8c531096138c3a184a918d222743f889210a4e223462f4c698e86216c4c98c5f8cfe1c3ca834c539136227c4c987f1232930d628d87431076226c42d8993181f3ebc6e14bf591f203bc0b58a3f1ffa2d2c625883b0c1a18ea5a5c7f106621f5444e417f898e09dc0bf4a318fe2218c44e4921810e27fc3ce8a571bc628140e18447135652040f3434391f238ec54c816902d626ac05f8267000e28145188139209a46043ce4277814a021c26386eb0dbe2ebc71d816902d626aca7140a58db21bd4346834302ee1bd436c8277014a1a8e1518c7e814b1b6437a817704ee42a434680a52ab21a8c0a48295030d23e642394aa904739d49b3886511fd1a8e01c84a9098e585c57a8ce902ff23e44238b4a814b1a8c37a803902ee1b6413b84a90d1a02948b2919b1046303c0bf861f0cf505fe01c86d90dea05dc13b84a90d46208c60780a5233645940368bf502fe24842948c349243216c01c84a9098e15cc5798ffd124130d628d8ed8981f1d0c6ae96270a521d8a5fac8230dea02948cd916500da05dc85486d90dee09dc34684c7181e1d0c5fa882f01ce19dc2e687a50762120c4258b72981f208c37a80a52336) (ReplayFast.packedGroup 6 0x2ebc5d68e3b19b21dc49b390d701ea03bca6389ae8bf32e7c5f1884b113e226c3e4881d10da31844a0815b0f56142450545f392d225bc44f8577889235da26ccc6d0c7618d426c8c6d198e18d43db896889b303d42d5439f898e018406686f70dd61b7c1cf84d910c2312c26c84c700c2033401c86eb0dbe15dc59a83de8b672d845b28cc719d225a43d5889e8aef1ca44258af115ea2bdc6638ce919b2227c53987ab17b1136606684c700c2212c01c86eb1a8a226ca378baf1a1a0f7e4d38341075b14247cc439f8e52212c3cc885d126e351444d946f174a2ee4663896907be4e0a0eec3010bed02d67968f090f49018601c84c7294e02d40bb80a500c2033436f86eb1cea07741cf8baf075a120e5f188652302226c44e884718be31821d6c17700c20774170439f9c76056c1704341934e15c4970857485c30fdc7e1427787ee309444241dd816a1b7c3758e75294e00e405280cd098e12a404381dd1076217444d8baf04ee38ec54c8d0d165e269c782857300961484b26832a83bb02d436f86eb1cea529c06684c7176617fc1d088f913fd02d636c86f70dea00e426380a5019a02d4a5386df0dd639d40ee8d69137a53d43d28881128658620eec9bd0f46221c4778d051252522c23d88cd09b20d0418040e188660c4478440b582ee02d433086f50bf2197c32a85cd01c20b8437b85f3073e1e940ee80cd014a1b6401c84c70dd61b7ca5383411ce907761fb81dd06850e7e16a93a286870bf41fb8c2f106e38d427e95fa86832e2c5f1815b1a323a7c57a8bad0682219444d889d108e460462f881086830d04247849f092653ac5444341937a15cc6b48f2285c30334a5382e117661812170c0a5010e1bd42e6817701c202d432a85f30cc2033403086f7098e204c41d87a516e6232c3e282e1001e0d9c4658fc11aae52e407443158a36356216fc36725d9038605280cd098e212c070808716e605dc030803901c211d42878509014a021c25480b50cbe198437a85cd019a1bdc26386eb0dbe18143fe87f105be0c541fa831108c22b0a18ac6f702ee018437a85cd016a198432f80e1007211d47e086eb098e029406684a9010e142428786050ffa1fc416f81e3073e0c5216fc7291096146c2b98d591aba2bcc57a80f51ffa3464674816911360794a3784d50ab907962d98ac083c737c47238c2f0f4a0b7c1d740e1898e1ca4066884b016a197c37a85f90cc200e40bb86d90dee1bac36f80e107ee077498d82fd0a36530c2a989eb0e9246446ae8b6b16be124c6868cc9167a419a0eec43505a23da2070c4c70e52033442586f70dea03845788af515ee331c6748cd923021e7c44d8bf50ee103862638729019a212c37a8039014a1bdc37586df03ba127c24981e503c61d9c3cc866f113e1e7c44d87ad0f5e21941a085710a12378c070812d2782303c07a8a0d20c903862638729019a212c05280e102d240dc1a1434180721b7c37592e283bb00e437586df0ae615d428e85230a1e2b0a0adcadb01ea03bc56f40e18ee237745b5806f00f638ec6a380ef02cd02d601c80a5019a05dc36c86f5098e1bac36f80e1016a0fdc0ad806d03ca01bc03d86090b2a0d04425872903ba217c6078d5d0ee214742918b6116d631b4686863f0aea03bc737434182b607940bb80e1016a0fdc01c80cd0dee131c37586df1aae0d045778af5199233a48c095070a5621948df889b108e314c4ce899b0f962e421a0c5730a56541a0eec84b0e52226c5d28c6d1329056e0bb80e1016a0fdc37a86f70b9a033426386d90aee056c42581dd09061e9441783ad06820b4c9c944838f420ec424141dd819a131c0ad884b0dea355c0bb857701c202d41fb85cd0dee077430e87a505aa232c1d6897b0c87039c7e341dd819a131c0ad884b108e20ec0bb80e1016a0fdc37a8039014a1bdc37586df03ba19ec092816914763a7c67c8bad294e39d45f191b518c222743e78c5f0792120c32141dd9aae173433881dd0f4a232c77c41dd9aae3f2c4de80371829056e0bb80e1016a0fdc37a86f70b9a00e405280cd098e1bac36f87670f321e9c3d2866f113e226c3d6885b10ca223c51e8a3b1a3231b46bf8af516ca20c430e815b0e861d8cb0b852903b9056e03080a5098e1bac36f867b129a233c0ad823126ce1c843918770919f02f411a8ce70e421c8c31a483190b604b4183899510621c8c3949150911f05a4821812518291d9e310866f975e38ec0b4816b025204b407a8c548c43460444f889b10c63fc205ac06102ee3f0401c80cd014a021c2548177098e1bac36f86050ffa1fc433780b511362ebc13b8e3b14ce2a64686800102d23c1402580490656079c2228a4f033d02d636c86f70dea029403080cd01c200e4213885b016a0c522d9ca811772318416788c7103a0cac4b4846b252e2fc218ac6f50b9a01840bb80390dee0eb4617836706ca1e9400785b30f8a232c46784750a12143c21c84611dc502d62e680b50c1200ec3e1800f062a0b943b387a50c4205442198e33125e19ec44789a08cdf20ec62540b5805a02d2302c0a5010e00e425480cd0dee131c37586df0bfe23e444e889f1076212c3028b4b1895181654b8ffd1d3e3364579816b0ae618cc6ab8b430ee117fe0528087007212a45d782771c762a640b4804b066115de03081771f81038637a85cd0db2)) (q (ReplayFast.packedGroup 6 0x3d4a8c8b3119fa3f0470e800e836f1ca40d28e990a52009c09789c5092a06dc28481771582378c54e82b516d6011671d8a1702d2059c07a80ef18ae0114ac842b58eea3814a0541b7825e123c7758af515ee346466c81691e6a01b492541a5887a110c21f81b7093e128407281a50e520ad42c88b73004e3bac5788cc712e2212c4e287de96e710f4221843f036e069415a8591093a127c5a1c48f15f30fdc8678a4f06ce3f041d54a4f87ee433c9584a43a42a003a308c3f7219e18440a88da88c230fdc1a782d321a10ad60db80e5034a1ca424e84a1093e10fc21e8063109a54bc5f88bed17de2aac6868ce919b23bac20082b50ee21d24a5e42b59dd62134394889b29860e542b8885b06a256946f841a5836e1274250849f087e110c21e848f0e02069452182b5149e271c3084a4f856a1c0463d821f1922018c0d0960f056a31ec4258a4f174a3d2c663839d12e203ac9a448fd91fa29c256fc86508023262527c89b10ca1a44ada4a43836e069442584a1093e1c04072849d087e110c21e843b091e0aac52189c7004e14b42b88af115ea3d2c6638ce912e2226c3918a4f01ee0e72527c3f7219e4bc47e0800b06ce31146bd843904660952521c2ab10961c048a586110a5a33042b8806d1b522bc457a8d27298202f46638ce9025603d44b5889b113e315c40e8136941b0aac38086118e6a544a0d2c1b70942127c4ee8a28827727746e340e5836e128424f813b01ca050638089dd0c21039609d8757087606dc24f80e5094204ec380848f093a31ec6488063109610fc21e8141073a3d2c5538ba517da06920a0c0eb16f903960db884b091e127c24e84a102761c0414f88510876050407592f1141a08b41b794bb0b4a226c5d28cc701ca54ba2d2c865029e54620a0c1b7109604ec24e84a1093e10fc221843d087616941ce8aa91e963a7c5d2889b0eae05022d2c1b7109604ec250849f087628342d28a3d1d3e331c5d681a5aa5e069444d4a0d82761d5a2d2c1b71096123c24f849d094204ec380829f10a2110c21e843b0282226c5d28cc72a5e1c8c2d248518136071410e436f9fca054c1b74141909606944b881412b5d069614f87010e461e3c4e3886513dd05063e4884b12e22fb4593863f0c761eb440f8ad1171220442f1816a827706dc24e84a1093e10fc221843d0876123c394813b109625c45f88bed17de38ec5558d0d164e33a466c81410b22226c44f85710eea1dc43a181a502ce05ac31f863b0196179402080191441069636c851b10b603bc07a8293034a0fdc930931b06df053497841a585261b6428d83bf2a9a05a497885e5007e28820a0c063073a226c07580ad10ca1d842aa8149244104ee0db8729093a128424f843f088610f4247836f00c6106c426897117e22fbc5558cd902820e7420d806318f60a6c73d813b21564bc476e86d9034a1daa0a0cc7b028239ec1ce436f836e128424e8729093e10fc221843d091e16443ef840f138a2834295857115e22bdc6638cd92a5e25b43b8877510a21d0c3a286d9148622ac34586e71cba1f1c149836f013605549dd436f85263f041b792f09487103c450887703a2492c16a8da901360d1c0a7822d052128360db843d088610fc2c8849d087627d2505c2d3001d27d60ac887f26351646394884d01ee53cc1ce41b7887e110c21e843b091e00c425384a3036e16444fa841913be3f224fac03100c21ca44258d4e8b2340044f082a51b5e44f42c883ff082e213407b839d1e962e946d589e1054a40ba0dbc0310946129c4fa81b705670ffc82941b78062129c4fa84a3036e105c15949f5891e10ec01884a7094627d40308a0d037106de247843b087a10fc01884a7094627d40978a0b00c206dc506c84b0eea3134a974a0b804e272409782b1228227de42680f7073a41540b349f58e461ca44f082b1180a27d4013902e93eb27841588691208927be0ac95628f7b16643de49afa31a05dc4d1c5710aea14842508dd681a70d5406949a1854a32824bdc6ef296525362ab823b0526520a3c3cbb51ffa1fdc3c3832e9267266c3e8899892534c2c284850f27f5248e248857292431a2c12d8f3c919f008c39490d913d23c1a447c729109a144407b81670082221c5958b6b1e2218ec53990bb0d5e00643618792910f01045558d0d073a0e642ba8571087e005c0649308906f008c8148a2e906304940b3814a8fd3020caa447a3a3da06e23b3c02300c223943b98b63136e2d9458a8b6b1c7602242f790d31bc2470c0b580bf23cd1bde27c88368deb002416987e922ad1bae21c8c431e1d1b7e4e8962c8683269c9c483408cdf27bc20495348cc303d45bf465f87fa3a5a32acb3d196d181617f809f069917fe24f84931bad17e6521816a8be716cc9cd8dd68b67124c954457795762b9c29e44c7a6ae2eba23ac55305f90e7e42285b283cb054c17041778a12143c6eb40138026007419540cd87ee498417040a5947a3a7c6638bad0be5018601c86eb0dbe1bdc26380a5019a01844258729073e529c5dc8e750bfe227c2fc8177147a331c4b4857712dd05de37b86f50072131c05280cd00c2212c2ff889b113e1f24394839f294e1b7c3758e750bf2340457e8b9f171605dc0ad886d0f32207c40884d90952021c23a89ab1522142428781e48bff1b7c3758e75073e131c0308729014a) (ReplayFast.packedGroup 6 0x499a2c8c3f705aa0d3c1a392cf00b6047a27dc7330eaa251427d8591123a4fc22c8c9bd1256544462844fb924a4fc21b5c9d7193d0c4e3ab948c850b0b8c01180f702ce05ac80b812500da0c4c142808b095212ac3818290850b0a1401180f702ce05ac092901705c60dac044877516d6343444585910ec23d6487e8293244211842b084fb24ba07148f08d5703423bf4007488b81ee05ac0b381290a6a125487e92528b231d8c27ec9491e910dae1898285004603dc0b3812902d60104092901705c61dd45b08b6b18da34341b58493093e2b6c6f1851d0a0e15c21b5c06d00460a44510870300321254250863f0c6e210c75e86131eb22c74283843086270a1401180f702ce04a40b5804105c627444df8775095a12ac24a84a116c22dac6368d0d1eb243f42838a211bc6006458f863f0c6e210c3094285804603dc0b5806d02ce04a4020901705c6123c36c806106d62d84636831313a212ac379868b1442096c1498b3f1e7a006410e823928ca18dc14284fd1aae4072189c2e3004603dc0b5901700c21b640368167024a0c4c148c68b052249fc3034313804603dc0b3812902d6010436d831286d7018401180f702ce04a40b5804105c61dc41b589d1137e12ac24a84a121b21ba4510946f002e2b0428383532a123d621b5c74300c21b6401180f702d601b40b38129024a405c171836b05231a2c12d86070c123cf42e68b870b9e24ec3e1822d052230aa1b5c6c3004603dc0b5816700820c4e373915f1ce90b8e01180f7109a1ca428881a5056a0c4c82b836b02ce05ac02082e30eea222c2c88971002e0c8c5f68a21164e178431f488b8db2123c459890b1c650dae288884d147a34647a58cc715ea2d9481d89710ae21dd43b886b108c64b9a189c045036e14444268729062628f468c8cc715ea2d944b88f590eea242c4e24313808a21340db851120ae0ad407b87292052059c447812d138a12ac171877521b2242c51080170b210b8e5b08b6b1e9634344c68398836f011407b884d0e52069401881b3036e277c4e6877509363d4c5b58de31c762cda0dbc0310366011407b8729036e159c20c41b78372123c8a74045808a123c1718729008a01843ba8b6b1c7606dc15a816b0826123c07582970b2616244ef9001095e5032171c06d010e0224345924a856b018439481a509261dd45b58e3b1a1a0cfc5608de315b603d433093c100de347a0dbc04500c21ca42478027025e06e425684a91a3e01b415a404580620b8c255840f092a01140db81a5091e0c4c85d8b6b1c76343419f8ac1096e02cc8ec4313806212ac207848f0db21bcc7929537069d0b8e02281b700621ca4247831316d61dd43b886d90e860b8c28d85290526222c467823b1ce2095412781c503420dac00748cf8526471cb3d843885c7123c0db80450e5200c41898b6b0eea1b641718771119e138419f8af51a3226ac5b99043011631fa5b9c6c30db22cfc036816927822d5c3a84b3f85262992467c031091e06dc022872906262dac3ba86d905c612440d284891a322bd4467857086d70dac3888dea919f1ca401887750ee2069424888ce95ab2a4ca8c48cf8d862dca445c29303aa0424a8c821885c7103c17182b51a0a0d1c04d87e6862701140db8031034a123c71d8d0d067e12242308491081e0b8c15a834700da026c3f3831302d234144458125101912266f18d3913564f04597433f8a124c7a15ac40f05c60d3a022c1b700620694013852b056a14242448b6b1c76285c0228031034a31fc25b833f006231fc25b8a9f004e0a4c29581a5091e34e423288cf01d603bcac88125101a2144660944125e12036149880c919f0a4c0b3816b024a01b4660880d8ec2488499f81f904fd12de342866102ce05ac0948534808b38ec2558495081e2b046f18a9d008a04a49e08f0701ea2cc2244c03116fe12ac20788ce856b00c429581b70e5206942b88af115de2bdc6368cc719f2332466c87750ee21b0c40682b5167a1b9c63f42b58db2123c4b68ad51166242cae141b780621ca40d281b7056a2e243ba87710d86122429589e90ae22bc45778c6d198e33e4664880d096e1a8c373946f167a2ee4657480d8d8610bc232846915aa24dc4c383c9078604a4096880d06c22a6c56389f90d5e03d431b4ad592da25bc4cb86b10f6220fc59f44b7896e2b545628abb0d624aca244c7750ee21b0c3a1848f138a12ac24a86e91e4a242c207834d069e0b4416a855510de2e442b88af1198e25b449a89bb0d5612246e74b918a3a375c9b74b89806206942478b6b1c7634342b8851b0a3a148c2958ac11bc62714255840f171205a40b3806d01ea03bc62b8293007e0d3c1698601001d2e26207848f024a04a49e087631906004407a8b3101661a2c9128f4d069e1734ae642b5806206dc0d285090ad20ad45bf8b6b1c762e245608d531bc62b4c54e84b7246e01125c4c031036e0a4c24784610922103c5c48761046219ac1a6912500ca514a5c4c40f052621447e092f1045a093c0d1960508712dfe01882930e52069424787750ee21b64361874316e612444288fc122464bc4005822d27c2053c9d9961096e700c428481771aa61aac56986e70d4612da15ac031036e15a42848729034a27a424a81771582378c15a8b6b0eea1ba4a6842b5953a0a4c71d8045024a04a49e087630022))) (q (q (ReplayFast.packedGroup 6 0x320223fc47f00621a6c2fa89db0e761a0c3a9921e88ff115c01180310bea12bc37c869b011a20243b3888d0a9a270c23f8d71122e236c4dc87432ba6214c9bb87d3107a21245cc4d7197ae2f5460c871799b23a5223fc69b0046202401884570bea12bc3b389c30df20234017939702d61c8c51f93af12f9115e472869b00460a0c2fa847f13b60a946b8854f08ae108c7204457854a276c39d803112fa3e8c4bc858d08ae047c38b81cb09bd35c601180310bea12bc37c869b011a20244328f512a522ebc5d38a99176a26dc8e180fb12323f7422686bb1fe9314e6b888c888ff1a6c0118283006217d437c94030e4622ec42d88650ec6153c4e19499137211fca5b45f58bea23923cdc0310072562a2fac02318a61a6c4ea85f5084637cc6fb89a08beb1a6c4ea8df30e761e6c6a889790bea0a9480087570f1e24942c64df38046314c34d8df31bef00dc9d04df3806200e4629869b13aa008c37b88bb811a202445d95292cb247345d38bad025a04a45da8cd90be217bc3ba801f0d962814a6c4c5398a623926e2c54d191d314e34d89d50062314c1588dc498a71a6c29f874100460a0c018808d007237cc5d68cd90e7e1d7c2a68c529be72024a56889f113a20f45cc88612a0d2e666308a53173221b43a48cc5063237ae07984d49b8b1d0457dc97d12f21c7c589453f93aa0fe409083af211a14fca30469b91ca008c34d803115f630561f88e9f175a004a57dc0311b8a12bc37c80230d3602344048013182a2ebc5d38a99176a26dcb189645181e470c2f78f7d122e2e4c2d686d115fa2bec2e54c15982a0a940188dc5095e1be4011869b011a202439e8121002609645d78ba70322299c54c8bb5136e07b46b58c0f066617bc9438f7d0da6070c07d942e8b87170c2f74daf854a1a1a34dc8e50062371425786f900461a6c60a808d10120ac46d7884d04ba42945d78ba701e638ec5338a99136e45dc0f8835d1726373e526819e9b5f008c01884af0df20234404873d024209640c881f114c6346458a816b1bde37846d791c29b8b30546ba4dbf8322421a6bac2b10d0d2a161588d068d3b1a0c34e469b80621a6c25786f9004602344048d75109a09745d78ba715322ed44db83312c8a17c42f78f7d122e2e4c6db85ad00a611cc57e8a8505f535d634d8c150062152c152873d024229ac12c845509be11f43ab94ae8d3730541528d07109a27842a58031011a008c6548baf1c761a6c0b481251a931d5cacc4c158062008c01c8d491b7e35d4472803107e2305474f8bad2ae936fe47284af0046023440481f51b721dd474a8c19175e2f5c12e89611231306671d8a67183136e65b58b651c762c540b4816b1bc217c46d7c1271f551d9e3a4876711be3b2a6bac8e5006235240118039011a20240fa83f91aea2724446854d1aef162c24788d3193935d60118809011a07d439f874916d62d94af08cc51c762c54026812702d63eac2f84d6b85d6407a6aac54b080a42026a7c54b006229ac64e84bd1a9b08ec6f98dca9a93239401188090062023401c81f5052e1cdc6a0c12127f934fe1b28c9d17b934ce2579287189607c260ac12f182a5962696c80529922ebc44f4d1d90b60c2433d4d0793c2414266fc4ad100a34b25e8c6810c9d1c3667f87030d021c3430d861922511c36340870d17a1330ea548fe122561e7265dc0610f3252a441e8ba5175e2eb497e8f4b1c76299c66c874928de1d1459b877522b21ae4141963b095232bc037807b18ae0b341ad9386995f01840b5816903d203b40248138994b22747c28baf174e03b471d8bb51bc2457a64fc85d10c227fa188c05b0621326647785d28b7732646d4888d07ee16ea64cc88d08ea0b4421a83f71ec9325619c8e349923211c3fd8d0295133024544496da8de262c358896c98e3275498e4c6baaf24c6a634c23d1139317e3af8c53a77a390a626c44b00423522625d03d0d7a3502615c5291ac1303e176807506611d36137826903621d325cfc4a900c24aea54aca090bde1b8c112485780721dd237bc8650ec6153c4a28856802755d45ec91b510ca00c40438b9f0072303c14b854f0ec6305409283bd17220a3c0d58ad903de298c68c8a9500261bda56cc031091e12bc56c4c15a36a303c0188039169e21940438169198a347c51f8729176a283c3a888090d9617ba607c031010e04bc5fa4b9f85622e7a5fac031007233149228d1e941f1a048da8b4f10ca00c404382970a9e167c507803917ea05a46628a3f199e1d4436781ef091e12bc29b4bf590ca1d8c42d812517220a3c33e801100ce003a5ecd529113621344258be6973f21943aa89cf2296202444f884b0e7a38c25c8d1b509aa04a4096823c96ff55d4518879d10be12d237bc16702d604a40968e9c8c3b251425589bd16fe23bc4788b91119623343d284390ebe187437b8dc2972312ac24789bd1c652e26399963e96ff26f4b0c4b739aae1d7c4a295ef27e126362b485270a420ccc2228de2923b2d9458a8b6b1a1a2a64533880909524aec04681f11e0a0cc422384e30776380a467c80909524aec04693370bde3c1458c84e314ce2a640f881ef0662111c70b41f5909a33d444f8d0326ee03b45d78ba70e4e38ec5da8de10bde457c0fa488b811a202425492fb1e0a2bcc6678ffd176a07bca2385f10bde008435e85ad0da6) (ReplayFast.packedGroup 6 0x5ac3b980fb0d9602fc1204859841a1bcc04584570046202474282930f1603ac7858f85063207144c987648f0f11ac23783312572245a178d2d7175d08d60a3950f023232e200ec8e508ae0834255802301162b0c178801d0f0e1444284850f10b204846f18d531402291c42d82350df226b481e91c3163238ec5338d0d1bde07bc130920c846b1cf4155825904aa068411a93d91f2d2b0e22b820d00462b0c00ec08b095620249468e4915e62bd47fe8d1919d20ccc1988def04ba55d45a5801d009602fcac24ac388ae008c10685110242216471f49ad811612ac40486f91e66258c12e8ce914c607c24b2c29904b2448c0d181532ac5216640486f310b209746818ba712ca26dc61f48598de6258c4b38c3f1d9243623c5c29322aa3e6a281cb7110b1083610688e487a322242a989ac84df47042b8420d841a022c22b826f07a22ebc281812f0a52349a1e8c26f07a2083422b8d0d0ae2146c2968c5e8a0709bc1e8820d1246008c22b8809113a227c40a808b0a5a53044308d27005e376409394ad27a509be1e8820d0116008c22b8809142a2ebc44e889f10b61a740b58d1915ea09bc432852925fe1d7c2b995ef0c3909be0118457041a022c1e88809142a2ebc44f869d02d6346457a889d10b609bc39d89d312fa25e4281852d0ae61a0c3a993590f15140e46685530a05285671d8d0d02d6233c017850d0a0e45dc6f1426f87a20834045802308ae202444e889f0d3a05ac51d8a3f1a3235fc6648ffd15ea2d941378923abca154c62f426f919e022c404852d0e921cfc2b986db0dce1274491826f025637cc59a84e9178e32da491c4e71585233e29289228d3b0e440174655938e1a721e8c02308ae083404582f10f0e202432a83d126aa3c145798af51ffa346467494471bde227c00e8127025621346e443d18046115c106808b05e21e1c1e885110e591e1e821812f0a523a7c6938bad02ee2dfa32ac3d105561cf43808c2687a3008c22b820d101219543c383d111391e1e1788baf175a38ec6868cd91bde55c42b882670a3e1dcc9a1877087a3008c22b82f10116202444f9575109a20e43c3851f07a21274ab88e6b15e62bd47fe8d1906662d2c6f7801d0beb135463043d1811620246f18dd714fe27fc3ea87d30bea28fc5b18def04ce0f4436d92688f0f008c22b8809113e20e4426957505e2022c69385711cce049c0958af31b923ff400e801f065e1e1caa9465585e2142428786551bc6233c500ca8b0116202444e91cd175e2e9c71d8a99140237ba178c08b1012149424885731ab22bcc57a8ffd1a3233a419983311bde227caba8b4b003a0bc40939584919f143c2848511011620240bb8de315822e845458a7f119e2ebc5d38e3b153237bc0b58a018256531c00e801f065e1e1c17d48cf8116202444f95751072259c43687d50fa617d45b194e928261dd232ac8090a5a1d2445d849102ee19548cb92d9233122ee2b98d5d15ea259c6d2465590ba2184287880902ee2f243ce88452aea4ddc5d186db0dce332432a420d841a239211ece79175d083611e820d08ae12a4011880907760a64341817b0bfb21942fe43bb811a12a44048061173e22ec1df83bb142a05a211ec20d08ae02342548023101208f49aa8f0515e62bd47fe8d1919d2511c1988def113a227c5a5801d009602fc40a87b5140108f611e8df70e8208341c689d305321a0c824438d88ae008c04684a91012018448e92bb0ee61d144c988cf113a47347a88baf257a00741c680bf009a372211ec20d08ae023425480231012380c9aa8f0515e62bd47fe8d1919d2511c1988def113a55d400e80bf009608f2701c20d08ae008c28881211c0638fe14c873d27f938c6341937c9c07143c284808d09522024030891d0eea259c44f8baf174e299c54c8bb51c060cc248ec06110122d9448e9246841b083447248a5a6622292106c02308ae38c41068e3f1cae396eaf2855518bd395e4328f5919ae54a271fc20d1c62008c22b84271c7e20243a0850d0a0e3864b3587612442546428d8865237e54a4b2c8491175e04b40948de31c76457a71fc741052604841d78e19224609541d581a30342003411d837d0f420b92718c20d0e82455470cc2931e2d3766000808b0046115c4048d270ae2012c0268af31ffa2ed419785eb0bde1eec3578dd89be721846f18a8b1be6327a6fbc55d18bd37ce17d87b5065d083610688e499031d8c9104b99819202fc1cc46bd818a03441cc447f8e02271c9a5420d841a1c0491142518d8e2672106c08b0046115c404847f041a213444f8cf5175e2f6c0798e3b1a1a124424e8169067e597a106c29308ae008c09086bd19021d8c5cc87370462094410681f9041e4492640c8650a5654a45d78bad1a1a33640ef91588d7b115c01186d90d7a2e6614981211732302411d92589733048446d8a93279e068413c87372add236e09087678ec6546498946bd8dce1b6c432852b2a522ebc68681df0d5511fe23f869b8ec605642ae92208beb3ff45da9577065e00942f5447f8046022c40485f503ea11fa2fac02308ae202436d86e708fe2134288889f260a2eba23fc737052604848aa825888af239422b80310bea12bc37c808d0046202423f8d0b07e2342451d8a3f19f2333c7fe8bb503e20ccc8e180fb08963f7435e85ad15fa2c047228d53236a)) (q (ReplayFast.packedGroup 6 0xc9c0fc823126b91e2e366936688af155c6e5409180462164402878b16e20224379809115862b9c22b850707222bd45318b65258607bc74a8dd70d9e2d743a8445795ce115c0118859100a1e2c5b880890de602445a4897b1b67138c55c4b71888e1124799497b811215cc76f8d6115e62bd46678d1903de25ec342949e96931bcc215842f2586148c28c8af31ac22b8c667897b16921cba573cac30f16022442c86f300462014048801d18d61434283839115ea298c2b981ef15bb11b42bb43919a3233a40b58391113d2b0e22b878b10b2024400e8ae71bb231ac286850715b9115e3c5808910b21bcc01188050122007428885090a1e2b0c0668e0302ee115c56040cd911a15740664ac38a1e1424573817716e2378a3c5c85901221e2a51ac293224112fe25f84cb08711e2e00e8a350f160e3456184cb0aa91e2e51a87410526008c402801d0bfa31ac8aa878b0a1a141c78f82531e162b746d4823b038a11849364a3585261bcc01188050a2204843c58a350476395c0bb8db31b7a22745d38bad136e3364a0e4e5788c2148c21c8d6103463b6a710c01b1b91309e2ab81531cfd2d461188a358526048492c48598122008c00e88591cb6236c5738dd902b231ac28685071bae378c55d8ac116a228d453f8a551c421fec8c28c27197538860308089004602fc1068c9f0eea2124397889f241e25ea6eccae700c2022429585731dbe35845798af50e8a333c68c81ef12f61a147124c5f82b2317a573c0610112149c4d38d591dbe35845798af50e8a333c68c81ef03e225ec0b480490036538a46dc4d715cd21660488023003a1444284850f1bb2236c044806110b2380c0bb8de315762b0452a84570ff646146de883911364bf45d78e3b14ce1a14a1c81ee9c07018429185731dbe35845798727199e44bc9b348598242216246dc1212626236c6f9c1a11525376628785090a2202440118dd9011201846f981771bc6193c8c28b709be7018429389a71ab23b7c6b08af30e8a1c9c667924d03e2294400d819e9bb3048400e84d705264c4c0d08a93101a21449744091812212b42478dd9158537be1fb90ce958700743828ac295bb1bcc01188051bae354c5878b5115ba14646618ba7175a2ed44db8cd921b21dcc39787450d6a1adc60e88dd121d37660488495095a1bcc01188050ad210f4288850902ee04846f18ac108ae01fc29a878b278236cc6de889d175e38ec50b816701860f1a6dec85f10c61e726d9c845116a4ddc44f8d03174e49344db86cd121d2dc68ac8b6519d2227444f8845193d03ee6b49002812303ec72d8023003a2dc404887fb0fde36cc43284930ad210f46de85ff1bc62aec6a98ac10f3a28d453f8a5515ba32ec28c4dbd8046219403080890a0e13942748d8f025a36f458c8b6b17fe1dd43b989970e8a467c47586b5178e2c346564dbd804602244328d8f025204b400e8e3b14ce285c0b583c31b920be400d801f151a07a452c81c30daa1b4c4cb85e9162e2ff26d9c1590926396c21e8023184e31ac28385ff1bc62aec560879d146a29fc52a8cba98d705640908c5f84ee31aa5bfc493087a354c5bf8add29521462613c02310b6327c6138de281230184044802318be219444e8f85232e2ebc5d38bad0e8a38ec5da8cd90d0a05a42f8877502520244a6c4c5f804601840448c5f017f22747c29197175e2e9c5d687451c762ed466c8de102d217c43ba80bf29b228e409c4c5f82b201840448023003a216c430885d18be227c9bb8d03175e2e9c3a28e3b176a37842f785f10b961ad47104c5f80462dfc613c507024231aa5cfcd1326352dfe249843d0bfe354c3ce8add109214625b8c0fb091e00745734b1b927e46145f04ae98a6a04da573c74115863864b3581f9267d2b0e3a0829310a24c3207dc43d004600742888509024203ec044849300c217fc6f18ac108ae461441c864f10b2217c97e889b175e2eb471d8a6719b205a40b58775278226b6926801b11171b3c0f4485982b22234abc84748c9f20e48ac885d1b65115e10687750ee6259c92686cb0402227a106cb6b16ca38ec58a816902d637842f880bf003e315a07dc12100460a4c69c931308c2068c0d084390ec22a4c11d925d101a54649d989eb19810076472864f01f6007422b820d0956008c404808b251a15d40178af315ea3ff46748333071e227a327c64f11c91ed639d86a9938222b2327c0fb003a115c10684ab004620240458a15175e227444f88150d3a05ac6ac8a3f0a4a147c7fe8333169611143da8dbc81f703ec47242f190ca14ac1789528877b022c40483bd0ae903ee011845701f6022c00e820d0956202432783bb077a4b7c29582992469193e07d808b08ae083425580231012193c1decaf315ea3ff468c8ce9066237bc1de889c8c9f03ec00e8457041a3a1428d852b071b1d8c3a082932cd60a3ca8c81c51e16096207dc457004608341c680fb0df239a466f87b311150e361c6845701160834255864f2b3e3562327c159071a146c6a4438d88ae008c10680fb123a3a5486c88090956022c37c92bb0f0e138c00e838d0a7a2b9c5748b1b169e1cbc354875081f7022c00e8023101203ec14f873b004618543ab92350d0634747c280eb0c9d03ee10686f30116115c2558023101221645798af515ee3ff45da8d1919b20ccc19885ef1bde) (q (ReplayFast.packedGroup 6 0xe3405f817b00c202240488e5b1bb214ac24985711a4e399c5798af7025a04a46678bb519b237243b9801f00361d1465681e9102e2c3a1c6c0bf004605ec3a08091003a0a4c986809b038a3ba42fc880504de15541c645f982f6007446d40bf804605ec3a08091003a17e43248721017e37da390c0610112201466f84ad109215d47358af315ea03cc0768bb51a3233a46f08c6902d102fe03080890046024439080bf15e22bcc57a8af71e96333c68c8ce919b205a40b5889f29521dd43b98b9901e604dca3786b912a102fe03080890ae215d41a089a70c86148424f8a59146e378c53f87e1017e32ec8c247e190ba264c8c293c68e43018404480230122212441e87210fc22bcc57a8af7199e346466c816b0eea1dcc07980ed0e8a254435c826a92a301840f48caf0092518a3f0c83d1092018404485710aea269c3218521093e1e746f188610fde3292390c0610112331469381691326346405f8af50fde190c3ce45f985264c3404d81c51dd208c4613417b80460244501884d0bf21f84557808919be0a6439e87570d0605ec295861504621c848128d270bda20ac4a84aaf8bf221623f0c5f9053205643ab82311f2e338414480670fc126b614c873d261a026c0e28ee9155d17e650185f91bf2008c048884d1756415c73c8da10a461474734812d077e26b47b9889a9bf3008c0488a03109a17e45d587371c4238625d5cf5910ca573a2fcca03109a008c048801d0bf220143798cdf03ea4ddc0b9829300da1d0c9868153038a3ba47f245f994063344011809100c202240fa8e3f0fde1fec4268e791d122eac3ba87730e4e4d9c36786cb03de124c24f8df901e600842fc4df9803a067c5238a4d27da29fc57f82cd1bf24e941ca4bab80c20224426802316c22dac5b28f4b198e38ec6868ce9162a05a40b58575173203cc24f8bab0e4e067c5238a4d273a48b25d5cbab12e13a26030884d03d23a243ba87730e4e3a5e36793669d1301840f48b6116d63d2c71d816902d632bc0248b9901e6518a6d0ce7900460244030808903ea38fc2b88e6715e62bdc0798bb519b21dd43b9872726ce1b3c36581e903de37e424f8da09cf3008c0488061011207d471f87ef0ff6213400e8a5f14c6333c7a58d19162a2bcc5b1816b0aea1dd43b980f30926127c39393670d9637e457e8b0327da574271fc7ef0ff60184327864315ea2bdc6748cd929521dd43b981370e4e51ba327c64f0f3933468aa87371c31280e0908a031c7d2d4637c84ad19a215d2501c64914062d42710c7632cd65462635c6f3100a2bcc57a8af7136e33a466c889d113e576c86c8773108a25864b0872725e6243a137c52b10ca09ba501c023012202245018c6b0a461474734851d0a4601840448023025a04a41df8e79135a39ac71081f0935b0184044849f0bfe2b046f18c571ba6461441c92fd11362ebc5d68e3b19b205ac4d687749ba722747c28ba7003e374a73cca63199e33a4579889d113615d43fd87ef107239be2ff879c9cd301840448169198a347c51f8d190e4e333c5da8af526ce15d436786cb093e07a42f48d53148e40f2635cd27025a04a403085711cce2bcc57b8dc9199e336400d87750ee607a40f8872708ce527a501c061011227ac6ec852b092615c46938e6715e62bdc0968101199e33640f4877322b21b3c40bca5b0385192600e8c6a8c8715c42ba85210bfd024604888e48543105c269927682870a84018854b06f213bc62784b919ee08ec0a143b192f2190c32840e3830a0a340718cf685370a6c40b40918122007432483b10c2f1cf414b854f139e1d7430b858c87630244324873d07621f8e4ed868328590ec604886490e7a00743ab83b10c2f395c62743b18122280c6df80230c9238c442685130a16201401886f90112219444e8ba7176a17bc2de91c30b2a2e8c6648baf142e38ec5d28f4b052e00743ab86830b4239a4075811d1e160594549907d0c2e0a3c1d881ab00b21f1c3f182bd072e0ed41d99561160e2c3455d95c7289539a63248e688b431a0c3ab85bd0b2a008c43280310112146caaf8e6901d604747858165152641f409486770c2e0ec430587c71052558458380070b422b42734c6832465395e14b8541047608bc12a828d00be3c2a718c73d052e0074205812104aa08ec62792768c93008c0488a031b7e00c437c8805011200740ae81f50722298c5b287750ee61d0c35a854f138652642478649189d1ad637c8805011221943a28ca5113a39d45d386b5176a470a0aec0310df20074205812102ba380e2058297006216249388c4f199e08ec5b1935304a936fe0118297003a30141bc8c4f047635062a5828302b2528c14689e50ec5280e0488687803a134c29b829706f2008c018868700722d2461b89d50e8212ec501854713691c1e3838f82986f2134432889b25fa2ebc5d687451c76336459b8b5da4021dd25a4c01d052e134c2058c3695cf25f44598c40958708c46df40919586022404882990e7a008c00e87570d0638c43c886d915ce20142568b49024231ac12c85fd0322270479981f112c636945314b49804620145b884ad011214441c8923515ea2f4c8c6850725be245c6f1898f19492b9e14c873d0d0644fc2888d409587024442c4aaf838a0a644b28557184e2abc121821692f7135c380885090b30a6439e8e312cd6) (ReplayFast.packedGroup 6 0x2c6c44f45459092327c2a243d381221d240ae85070a1a14b400e807f07a62ebc5d68a7b1a1a33642b9873f1a72119c36d86e704e2531c73a43d380fe01cc048874902ba141c2868023003a52a41e9889f0ff604dc2f28c570e7e03b466c81fa87a7008c0ae94a900fe02443a485070a1a002c00e869d109207ec74f8cd902ce1cfc26a85e521f631820fdc52d17fa2bdc2b98d3908d2119c4ce886118c213541e9816682bb00740ae87e1011216440fd94de8b23002c048801d0b224ef4296823283f7055c00e82ff07ee02443dc8e35186a30bc1b2805d0f4a10e447987ea801717cc044800b004602440fd8511109a16e44e386830eaa22349758615024a055c33a8d2719323c722f9c00b0e0217ca328c2ab2a2517ce0058023012207ec288884d0caa16e6296857115ea33a4a54889f026e16d621f94c11bd6349a21fc07f0a6a1354076921887af1e740bb837f8be60cd628f857083f7002c1bf80910fc214b400586830112007411981fb0b221ee419a8d271cce049c09580eb1b921cf400885b90ca50cd61fb8334803f14b4044889f19ea2ebc5d18ba71c7634346648bb502d216cc1ef857102561354586850f003e17c42f586e30dde172c59e88610fae265a1bfc683003a223440b92ea866b537c4a891a307ee4bbca6f8c2f06ca0f7402e8e6284670fdc2478c431ab20d947da41fb803a30d4a6f400b8046024400e88db0a222134501800b011201840fa87fb03f60f5c410882501e608cc216849f06fe15d40f88af108960cd2119c2330a4a147c6a98de314fa45dc166833514790f5e97e889b175e38ec686816904ce15c21bfca5f199e3d2c57983950b6647dc2ba433d99e65872173c4cd1da20d3c18082d90f4907ee3f787fb230a465497e889b0e8e2eb473a8cd900771c9c3ba400b8046236c426801d0122280c139889f0fde1fec44d84d70a2222348ca88131042209407580f3001601b404d8da902a2186401d833d03f610ec11985250a3e34e46f1857519aa45da0fdc55307ea48a41b8843911e212340fd95268077054444684d7109a144401d843b0ebe19fc119851b06fe174a119c5711a4e2bc426a8f4b1502570201dc5531be2391c1b895fa8017236c01180910a22213400e8a0304e6227c44d87fb0fde4654410882501da03cc075881309ae10fc17385b5001605441eb800f06960af401d8395154e196c5f687232c39002e00e843f111a002c3af81a30ca219fc30c82328ca332644dd871f0e22095a2dac51b07aa15c41a58af1057a0cd67a58394801710fc44684d70aa6002c119c233001d0b9e426889b103a2084288803f05fe315c1a58bb9057a0e547a58aa715e22fb42ba961d12d61c9c22188c68467068411983f524521cdc12b423386020cd42da400b80161864119834b05ce1f0c39b8650904b0e645548f4b1d3e3364578816b02ce15c42f283cd84ce1dca119cd7b079a10e411980e8887f223426b90cf069a0d3c18087a505b242ac0a884d7069a0c0486785530dd637c41b8837321561e92139c84d0a222e945d78f4b198e34342ba85710a4a147c69c843f08860e541ce896b22e603b4412827294072134288852d247e15c436d86e715ea33a4a549595113d26b668d8ec091b71f8400e88db111a254440b847492a30484abc4931911a0fdc2668c4308ea0d940ab815114160e9246dc0610112008c048852d0e9248fc39f8edf0a1236e42ff87fb0fde193a42cc4d715f1205e0ab82e08fc730d417047e1803a519a308c4d70c2216ea2d1d24d0b461aaa048c09111c91c86426963917d240ea35ac8b909423102343c4952849023e0208019011d16d601e85b50f49185ead08a3e8bf318547f545a189d61fec8c28dbd2b6513ae44e889f108a36f2231cc9f1bc50e36231889b113e0e641ce882109d610fc9ed40dd81ba226a143c6f30046201458c8bd71852245c48785ad0942314a0e5c159111a1d8c2ae8e47060235ec21c8947155905762668591016903765d780bf9c76221c0b34091817e057439e87e302ba02fc00e861700460e3405f815d0bf238c44268865100a22745d28f4b012200c45d38bb523860a1c04486f90bde26dc5d18cc9175e285c71d873d052e00743ab85a11cae037421c8687023a3c2c54981cb051d1a1e01180bf0062057439e838d0bf22014432889d174e2ed48e186831261037621d93fd01d611dc0b2839d073204a406e45f982ba02fc6d7415d817e00c40448297003a008c2fc828302ba270c185913d09a6313c40294110476302c7c2415d804602fc2fc8283006202244328687100a05748d7889d0d6a49f45d645f9817e00c401c8089003a008c2fc854f0c9220140fa81211c05192626985368bf3008c1c680bf006200e414b801d186e44f44f28b48871b02fc00e8dbf06f30a5c269837887170a4c0e3855b247105ee3ae9518817f008c048817b017e0a641c6838b100a09bc91a438b8bf202fc0bd838a8bf302fc42c438d817e0a640bd8741012200744d68089071a12b45a88de71cd50e3600e89ad07171d044e9829915f502fe0bd87410122007401180bf071a19242fc950701123d646ec852b10ca09bc5d58aef0926349c73387ef071633e4096812901e6493c1e1464980c202240118805281212b45a885751cd6006c5798af5199e2ed44db8ce903de3104367918e8bf3))))) (q (q (q (ReplayFast.packedGroup 6 0x42fa086c0230122002c061810d00620224426801d0566201437c90a52b36227c07580f301da04ac5d78ba70e7a0ac45338bb5136e09648e185ef0322075c92842b3821a009c159410d8062022442680390e7e1d240fa8b6b16ca331497e87fb1c7633a4093812b10ba4fd42a240c391ca002c01180910186035c1c889c3003a102c0188089208628ec67c812f07621cec3418755231225e42c589470a362dbc08643b18046002c01880910112030c8218a3f176a035c1c893a12386165437c89c3003a102c68c8b650eea1c8c09083b11fc50e4601180910186035c005801d08160a1c8e9410d875e0e9c08f810d06a20df41e0861b05d253fc1a242878046024400580310112410c74f8bad1a322d9409780390ee61dd43a3872717ea39d4ae487fb230a46d4ad940c3803a002ca6f840b1f4e055c5e08eb71f490306385937a8077468c170400b80162392017c40d091e12b463d82a711fa002416981a112b5002e04880230016201401d812f0a5200bc06082870186022496f8d2707222bd2143cd0d0d3a3baa061c0230122035c4028b1916d62ebc5eb912b230622748da87b910c62c343798e0513fe307a017c091007614a4011800b01863afc2b88287005d030e01180910076035c0058805018600bc80b8a3f1a323a7c5da89b716ca2eb444e889f10be218c28187b30f621ed440286f31c0a30748fa8de88187024401d8529025e008c005801d0a12143c2288baf1c76285c6868685202e23dc9558dc91bc6030c54583c70782218c17c4451804600ec005880509d605dc961828798d61cb201dc02300162014048803b0ca60a1c04486f9095a057458c8baf17ae470c2f7912b113a227c62087d3102a1aec5678afd176216b446480f30a1a39aa143c653001602442288287175e38ec68694c9254e03cc07685a0850f008c0058805113e227440a885b0ca644ac04884510b2200ec8ca87d30fa2185c5798af515ee34345da89b71a3233643b4816b106201fc7cb8c290b6e0a1a3b4c0230122002c32984510b2200ec07987b9050e436435b8c308c2f008c0058805113a194c895889f102a02442288591232a1f443e9885b00764aac95385710aea146c28f84a11bae2b045dd861729922dac5eb8769191d185e57f809101e603b429a861722ed1646296859088a3194c01d802300162014048850d0d3a2c645b58baf17ae44ac44e889f102a11440118805012246543e987d10f72381461487690b6e3aca3dcc2ab24691da686c8c3b18611a76283850d1c7634349558de3158245dc920853488a3194c283850d0076008c00580910d3a212441e8769175e38ec68681672556049c22847698a5a141c2868cc30a8a375c955849515ea356468c807f0e5f13540b346538076008c0058805012200bc329865b81121be425691b902d605747358d59147e2c645eb8b71199e17bc48b8e290fa647c2329c01d0b72537a2f9c4cb258116e617f83f702ae37bc25f83651f7e1da201dc02300162014048845f007614444268d2d113e03cc0768baf1c76343495385a19a8e01cc8bb445f900a022437c84ad02ba2c645d78bd7238617bc44e889f188231dc3e9883912c61ad44ff8eb916a105762568e3b14ce34340b481ef04c24b7a01dc72d0076117c446801d07ee008c00585a10ae2146c8d1811f02b91686379880515e62bd457b89b719d2336444e889f21b21dcc422883912c1117e011800b0122279c22f843f8de648fa1e9c1770f3900ee090801d0076057644683f729be0ebc0ab82d108e900ee00580230122279c22f852d100a1d2437988bb232e4ddc24a8861108a05dc327400b8046024400580d70076542c060c529025e14442b88d2715de2bd421f8cf919d2572438c813680770244005802301ae542c048800b0a5204bc011803b0112349c0b485090a1e346474f8af5175a15cc2d985ff0b42378a01dc091001614a4097802301ae007401d8ebf0ae2349c1e98aef00e601fc6bf8cf91b92030c06083c70782383413488630e8e11c4917403b8122002c294812f0046035c00e85090a1e0f4c0ae8169147634646bf8cf915ea2d94b0b8d3908ca119c1e0827104d21d1cab686e700750f4e34189c711ad057628785090016008c04883d316d62ebc0ae889f11361fec2f291b50ee649143ba43d380fe01cc048800b0a5204bc00e8e3b142e34340b396171b9234e423280c3078105764b380230122057480b8d1916ca1dd4a7486e70bca2cd4ae4415d92ce01fc03980910a5204bc0118dc901860304624874702ba224c2f283c719f61dd20aec529025e13acae48177166a1b9c3ba8c2b16d611949a0400b8122002c491852d02ba008c1e980890ca62ebca5485f30b725304693884901e6195626a85448ca738ec686816902d637ac1a045f38a0e0224048852d004652a42f9889f113a1a744308b7f1ab117ce283850d01121fec3f79185026e1e746f185ff0b66356457a80f31a3216d626a816887a7057401180910a5a0f4c2c8c5710b722bd4424883d19d216d42a2cc61026e43ea1e9c00b07a6274c22fc68311ad0f4e0ae809100160f4c22f8baf175a38ec66c91770e7e46445a686e70e5d117e1e9815d0016008c048801d2952151474f816902d6049c095869d01e6117c44f4545a9521d24283850d0a5a2ff457b85731a7211a44ce89990a8a) (ReplayFast.packedGroup 6 0x23945e8864d0b6216bc44280270ec22a4c33b85cd0b9e4db22d0c443094f1c2400d444380161a0430d861910ea1742090c00b023f1cdc5e8401b823e002c8e8801b11c904364e484d30b19006e00d810d023e4e8200dc0230036043401880390242110c29c885b094d14e6426889b25fa2ebc5d687471c76336455f8b5c894f002c340811f0c2a1d7c33a85cf1e164c92221c10d023e006c01182972082108c32441218886008c086803100363054090810d023e102ca2f90be890f102c85f4443821a047c2a78023003627240188297061604848ba84bd010e004c4a98baf024a4af2086c8e5023e542c0cc801b056e14440868ebe856f1cdc29c411f91ca129c01885a10e46006c0118865004e36bc01c877516ca33a43a0848717b2110c205811f056e3fb42fc82d315250ade005868110ea0adc30c94568bf3006c0118865094e009c6d785a1006200e4391877516ca33a4243874117b2110c08f840b00161a0430a8fed0c9a0b4c00787610cc60ada253c8e50036009c011852b0b42219425380910e81129e00586810b4217e408f84a70b6219043b08a93001e2a3c331c5cd26d916862d088e48ca71f3c1e145f980163dea2d0c01b004e14e6221800b1611110e0058b6883b30184903410b8a72378a048c511109a582a00dc0911e16002c00d85cf02ae3382048d59d00372394048810b006200e400581d9010e006c49187410e92576418c401b8122042c01880390046006c0ec8087109a110c39f87730eea15344e4888d0e861d1c3938dc3166a39d449a8bb922ee28f451f8e9f1e96331c6678bad10d652b444d889f1766208429f839512d60afc463453f8a26142c56044438016024408580310046006c0ec80870d022dac5b28e3b19d203cc0b4889b024a135442d8a1318210766005810b07fe134c3028f0b0122110c0ec91868887134c01880390e7e246a0ecc10b09a6246c00d884d00462d94674889b113e1f24085803101222dac71d80f316c2331c7a58039295207642d084430e9200c45b58e3b01e62d847a5884d07fe00e466281670a7e01b403780ed085a3fb44fc82bd15360d8c1ca45a18e922dac71d80f314f6299c5b08f4b109a144c285853f024e531c26a8de3153e31846cb81af06c61ebc0f5826d1b160e5a29fc74916d638ec0798b5f199229ec662816700de03b462b8d97289107663e48b6b1c7603cc5b08cc71e9621342d081d90887049c26a8a9f18c21eac3d7896b072a24e41b141d98e9229ec4268cc50a7e07642218271131225aa2d0c74916d638ec0798a7b0a26142c29f8127298e13545368de31b2e06bc115826c8a7f1d2471d80f314f633140b3806f03b203b462b8e4c8037024408580310072002c090801b0e7e1dcc446944e8037042c01885a1010e008c29f83f9012200e45b58b6516be38ec5338ce9199205ac0b4886b024e04ac6e4801b03e207a424784a30362098c1308b852aea0e843278dd71272266c65b8c9f1789168608584d30b41042e472810b00c202440cc8617124614442fc8f050952021c5798af515ee333c68c8cd903de2dec0b4461780c214b43a4923f0e7e16b4286850716d6124c6f18ac11c763ecc86b80f324b517e60cc810b00c202440058511109a48fc44685f90e861cdc30a86688bf3008c048810b00c248fc005877325fa4ddc5b587c91a1a0dfc5c68ba110221e6443645b7891e24c42d6c52d0e923b7a2d0c3f700161814a6f4581919e15c4ab892a488a31b1435692268217002c340870308a237ec44291290b5e042c25344518016430c1d8c00b264903ce03d80f302d50e46633877481bb0a4c38180b309ae301c3b1836e81870fe42a5803117ba123c2698c9d010e234a048c00b02b2024437e8f97110a1cf42c086672359024600586810122030c2fc40918046024414180dd109a00c401c854b02b2216c97e8743052e4a7a061c02301220a0c06e884d006200e4005868101860e4497e40dd8762002c44285af01ba129a1d8c09107f2152c0ac8d3f1be10246011815900161a041d8809103321144275829d110a4cbc7bc45038016461a275c0610a22213444d8baf175a343466c864322b1129e005868123ca33fa06ecb69023d02461d8802311ca05640058091021a114406e816b1d3e2eb444d884d0e82185414e91ad11090a76005829c88a3030c1d8c00b0d0217e21c8c615269d06660058be681bb043404888e50046056400586810c2a03743a091ad110a4e4206ec511109a0372086c00b01d64c92061c02300161a0430a87611a39024600587030d0202446fd88850b5e160489486670cc5024600593650e1900766eb88ed094e07c4227891480170664005810d003a0ac491a401d80460e444028199001600c40488039018600744728089025e566c8ae90272086212441e88630e8e28fc8da89ff176a26dc5868c1e8723002c08693a10333024400e802711c90076472810d0332002c00e82b393b607d61588c048333008c00580310072030c044810d012200740fa8805050e270c44690f7091e313c6b88199122d0a1e6b3873e83eb04340058031003a0ffc63887071fa9043608688e483af0ab4b3e410d8186213400580310122008c044810d025e075c402959a83af075c0058d7483af0a1c086c10d0046030c005801d07fe474c2a683ff0062022401c81f5100a)) (q (ReplayFast.packedGroup 6 0x1843ba8cab03e10b5e399829927cd053643f80e918be174468c8b6515ea0532076c73301d9053600588a91fde275c4df86f90eea1dcc1a0872528dd03a6074800b18be144442680f7029a216c44d8ba5175e3d2c71d8d0d073a0af47ae82d8829b002c62f82e70a22213407b82d705b605341a782bd073a3d2c578864900160af4288812513ed05360368da9029a1862173c00b0a22213407b80890ba24e147338a3d1d3e3d2c5d6838c85b7002c62f851101ee123c30a93850aa2135c6f894cb024a3a8a16bc00b18be144442680f706a20e645548f4b1d3e2bc45d285d12996135c86782db066e35ec180833906e210e416b837505cd0cde2d0800a85b7002c26b82d98b3e0d3a074c00b18be144442680f70b620b6c6bd82ff0bf20af419b839d15523d2c74f8af10ba2186c69b83e907ce0b648558439047203a438a92208c37186c16b91270c93368c6f8461b8aae49246f845f990fe002c62f80f70a2216c42fc84350c2a0d3c03681590c3337c428d8e668c2b123c9c284be8bf3155c0ac8df085b717e430a8d3705b60b6489392ca8c2b0fb471a855705ae449a2fcc3470692123c0368e6a8b63002c62f8511109a03dc1a8839915523d2c74f8af10b6235ec17f83010ba20dc425f84390bf20d3c16c82d70f4a0dd61ba800e8bf3167c005437186e60dc43d28f5d215517460058089205116c60058c5f109a03dc288835107322aa474f8f4b15e23d742d0c34d0b3f01b4814457985a214e616a82d3224e221498d450387ee344c4fa445980161be42cc8c771c12386a221c9e3054a30121fac2d50f890ec678c800a871f244c46f963a856f571c4c8891683330ba41fa411d91ba38e2055ca1b189e0fdc1a6834701560b44748411790ba56a449b8bce804721347a58cc7073225ac45c9018803727fc7088e7503621d2c7148a671599002e1d88f0b022e008c00585cf00360ac42cf864119c1006e00583b11e16173c08e811701d60664011801b056e1bfc67081251526055c82d8cd523d90ade011800b07623c2c2e795ab1bfe3382135c2b127f9097600a819e83330664011875283330adc011800b0d2a0ec408b8f0b013e173c0cc90b7004e198a0ccc00b013e008c34a85cf02ae192433b41218af21164129411f999e06440f540ed8532095202bc0270ea9008e09080230332047c00d880711ca015c25780ed010e018471d8a99183242cc199838f26ed03b600d8023023e201c02b8061095e04840cc88e5010e35c448c8b6b175e38143ba889f0d6e2134135405791ca008c08f801b100e00c40768baf113a227c42d844300ad05ce68c86e90b0639d202bc199109a002c340825d02e6015a221c0230036066408f880701da2ebc44e94ad024247b46de8af51a32405c47b864b2085097600585b1023a560a076c01b023e12ac09081991c7634344678e850aea495428f850d142a2b046f1807d00e2315c076858282e7002c2e78f0b230d048608f801b024212bc03080230332201c472808702e6500c12e8baf1c76299c54c80f3166e07c41ae8a4d0d72067a12ec12111ca05cc12e80230332047c00d8807001652b4507889c84bb006c011811f280612bc0308199100e09742218baf17ae52b48c1889d187e245c35b92f28887021c71d8bdb2165097608f801b095e018401188531d160efc76f4173823e048447280870046066400d880702b20974214817301d63bcc9aa8b6d28fa143428395e884bb047c00d8121095e01840118199100e0a0c2a58297109a09749bb8baf0e86299c694828e82e7056400586810242047c0cc81730aba1d8c7f58f5f111a391c6f88443170618642e691f306f505ce08f88e5010e002c34080230332006c403806102e612bc2fc870b0c3618647e682e91cb20cc40078ffd0b622e9cac1889e8243008c018801b023e201c2558cd10bfa002c340876322d6002c34080310046066408f801b100e048454985b10342560c9e8889f0e82129e5d78d0d24a9048601180310036047c40384ab19a217f43b3411f91ca129c281811f004e04842d0874100161932090c061023e0664011853910b6168408f80270ba20482281c11f094e009c00580310c2a140c33487410c9b1cb4785864d235a2202334c1990046006c2888eeb15ea2bdc6748cd91c0a1dd43938e268a07047c25380310c2a002c34086d90cd2140c396c7410e1519a600d86e90dba066401185111dd62bd46748e268ba3193478544a78c2a002c253888d0ebe1cdc33444a78c2a047c0cc802300360a1c6b386d923221c8c2e8870a8887002c340861b1bf619ea08fc11f1e16002c04f86810b9e05543248f76853b270c4bc411f823e129c14e411f8016110c08f429d91ca0a741d8800b01660a4c78581c51dd2155496e470d9ff6516c8ab429d853a185400586811e16173c3208f768e17002c5e845d180161a04281d45b1e150a76011829d10ca0664018852b0122140a2d7d18d13450dbe1498c0706dd0a7600580b30d0218540ac85d1053a22142d788410c05174600586811fd605642e893908e1301842568ede8e0f4aac0bb86ad066b05dc19a8dd68d8b112455c46bb94ae378c223963a8d5b12842ba468388ea132c52746758fa24652333d5530661198e5e188808c9b002c2e789808c93002c3408f628c83055c01381548bf318542e8c00b0d02) (q (ReplayFast.packedGroup 6 0x298c2b9852b0a46147455c84470f161ece9ff87230f711e2e044806103e1169600580e907d208a43da8b6517a60c0c42587290eea1dc436c80610db61b9c3a1829309ae214497880bd045a093c2d2889b174a2ebc6368e3b0d0a321c4ca43038016201437990d90ee61c8c3928303122e17f43c54303891e12b414983028d8b1b04620851d0d891cf607483e904521ed45b28af50f661cec2b8852b0e7a1ee63ba80610f891cf600580e904521ed457a85750ae21474291872327fe022424f85ff0e6e378c423883b0c661cf23dac00b1a3233a438a84b72302211c8da813711391cee005884b0e4e148c28e873a8f67002c40286f30e161da41378b1916d62ebc3928773113e4d9c31686cb18511ec65788af7243201cc03f8c6d19b21ee23b4c70b16d643622dfc00b0112141c28690fd1aa62aec51f8a4714aa333c5da830580c207c40f7824b207a070c02885e8849707c40f7903d0da617a2114c24b045203a418287690a2216fa3b4c24b01d214ac32ec9c52c010c16005824b04520fa4074830501ee144431384610cba124c3e1465d8ae635645788af515ee0224039807f18da346466c8a3502ce1c8c3dc46278016141c28690fd1aa62b0451f8d19148e333c5da8af516ca15cc69c808900c21dd43b98725166a1b2c36785e18bd240f40f4430580161d4c2f080450ae62bc457a8af7060a31b468c8cd91ab21a140b3807f0f7117862078c25156d0c1657a8af71a32336434287b48497002c11483e901d21bcc125852b0a4614742b483050a22143487e8dd7158228fc68c8bbb136e2d9486c87730e4a2cd4366891712261ffc61d43058016103c3a990d916d638ec25b8ac10a1e26fc326424b87d208a4074824b0cc60c142f0807300fe17dc23092c3146a2bdc391927c8bef002c283850d21fa2aec6f1901914762a1c9e08cf918b517861f4866305263564871848f0e460c0e1819122860b002c07483e90496198c14982290ea6438c86c806d16d638ec68684b70ae62b8c247804509421464270870514c9092e00583e9045203a407a80f70ea64364a2e8b6b1c76285c68684b70d0a15cc9618a8d15c6123c02284a10496146465184e109ca536c21c830502be316a182c00b01ee328c20783ab184a0c141f480e90ea643645b58e3b02d204940e8800b01ee0a4c207834d115636a49f090070bee197473045bf8a562714b194229801603a43d9852b07d2034c28e8523045216fc313838b0f861ca4171884d0aea39ac5ca8af70bc23672313c00b138a4e1415a87b08b7f002c4e28b330ed22b040228d15096d08a600589c501de03d407b8b330ed22b046f180450a6a4f0468b40d38016147429186f30e162c645b590d90ee61c943a980f70f9a1f8442188550c4e16fc51e8d1915ea494c6c18535045204a406945bf80162dac86c87250de61dcc29584b702ce31849b383b9077e1fcc2df88e30fb91f86005807f00e603dc3858bd720ae14d4502925315821aac57884a10d9a3d2c489844d07391f3600580f702d639ac51e84a11e962b046f18b3514fe1b2c2f785e90ffe166c31695be8f8b0e2c3e1cd5714691ece3d983e901d215c45788af515ee31b468c8cd90d0a1ed4733921900fe1ee439193fe8f73002c3ba86db0dce17843c986368f6b002c07780f501ee351c3a9926a8f670fa4074808900c21d9a3d8c48f01f51bc60058de314fe0e741cc83570de217c43f4859905991bc600587af23ee1bc42cd87cd0bd11da62078c251fe51d9e0058e670ae203dc57b840f19b207f43ba4753881e07f23a0c00b0112356424985ff0e6e378c423883b0e7b36f48c28f848e77002c425871515ea15d40728d390e6f1cb49e647158e2a002a396c00b02b63a7c5d6889f23024612393c00b0ae22bd438acd1919d212dc44f9181026d1c2e0058d0d1c7612dc92946c1801620142b991bf15ea346467484b721811ae604484ad0df2198c96f8de515e60644b0446ad847612fa34acdd71bc627fc591861307dd1a063998945191e35bc437466993ae1d5c347866886d70a7c1b5466985325272331c0891ca1193694c864b984a0eac1d787a5106618f2324c9dd16e918ae4e58a2883f30a7c11887352ade4d2c0d181f90aaa0a0230dd1f9001518662b68fbb23c5185600586290c563a6a2fcc757053e4f846d482312249110e14f823b16fa5922108c9cb1b8d03a60058c5f01ee03a4018804d109e42941bc404d842201344ec83ff2a3d084643f8210809b002c4268031011203dc37c84430e5242ec5b08b6b16ca31b471d8a67162a3c4431d81630b36032c2fc804d009217bc0f787f312121b022fcc00b0c76032c6e843739be2391c1b995fa8b63002c25680f70a224e122d0cd5727fd03a6074829322aa484a2cfc75702b20a321f4c73528750f9e14f92a102cd0dc6005884f01ee02fc12f40e98016317c07484030ba23a7c5d694cb1a322d9457a82e706e20dd20a6cd5704b103a6074814d07ce433c6ab912287cf12fc2a8829305af08ec16b42d98a1a1ab216bc207049d05360058c5f0ba23a7c5d6814d299634645b28af501d20b6416b4375846203b216bc00b05ae0dc603087750ee61c8c3929507066f51bc1a042d793a60b5c39989b512fa35ec7db42db8016213c07b8e67071a15d216cc5d11a322d9451f8ccf0112123c621823b01da) (ReplayFast.packedGroup 6 0xa1c4e190f71aae4622143c031056600e414183ff050e1cfc5b58e3b02d620c45e0864705c12a3e0b58cf51f0a28fc74f87e10f723ff45d68b4b23292a2e3a4962494e724cc6304a5f8d124e02525c4ab100e14b41638e851ab246fc3f087b915ea01f44308d190e5e318251bc9d92c85286e2018a02817f1dc45b580bf1071285634f89d72269283e2018c1a94171eac4644a0390fe1a2c63249f7806200e4991877500f601bc5b58b651c7633a40b388f30252281462b89bb10571fb43fc8c608af315e41a4436d80da4c8c05942398d122194295823915ea3464674816b02ce23cc7f0889b025204b43f08c6118ae1ccc03d938084731a2496f86ff0e661d6a070c3f71af60bfc18083e113561e941d3882b01c20b4c21c800f04720db24d5c3f7135526ee44e889f0fc236f24dac3f70a36154c79b92df13670b444d185f293570f847df49a387ee0f741d3499f9bc62eb464f889a8b9b428433d85cd18b10f8e413836281bf037c7e840ab9faa0b441ff83a707ba0f8c055463d95da0ffc2a690f7189e0d944a38fbf111241c488245018816344c1d783ab19de18f42808fd2932b035432444578806046c7e0912705fe4f2c69b82d5068e133422b8c4280172fac00549819b02002a4b1cc91001506960d2800a81cb039400542b5856a002a022c045001523e647c800a82b7056c005488f911e002a245c48b0015120e241800a836f06dc00546618cc2002a4b0ca4b00151226244800a92b73c4400544b7896e002a3dec7bd00151cc6398800a8c4318840054953972a002a4a8ca950015208e411800a91ff23fc00544d989b2002a2d4c5a90015082e105800a8fd31fa4005425f84be002a491c9b300151216242800a923743cc00541818302002a48ace53001523ce8c0800a805300a400548f1abe2002a472d6690015238e8d3800a91b73e3c00548d3aad2002a45dcd4500150896112800a87df0fbc00544b18962002a457cf6b0015224e457800a9117416400548739b1a002a437cf75001521566c8800a90a726ac005484fa176002a425d0830015212672a800a908f2cbc005484594e6002a18ec31d0015210e87e800a9083532c005483f9b6a002a41ed029001520ee802800a907340cc0054833a1ea002a412d0cd0015205e73d800a8d4f1a9c00541238246002a40acdbb0015204e439800a9023324c00546318c62002a07bc0f7001518b6316800a8c4b189400546338c66002a314c629001518be317800a8e571cac00545978b2e002a392c725001503c6078800a81df03bc00545998b32002a306c60d001503e607c800a81eb03d4005459b8b36002a394c72900151fae42a800a8fc3211c00547dd907e002a3e6c84300151ee641d800a8f67213c00546358c6a002a31bc637001518e631c800a8c7f18fc005463b8c76002a396cc8700151a56610800a8cd3212c00545ed920a266206ac0d50cd1081e3ab94cc81ab03544e582068b63146c94f4207945216c46e340d5840e0a6402880eb0a56198c06a83272111080e37688b718ee25a448989370239035602880eb040e14ac33182990e7a144442687570d1e035410185ed024a3734118899f051117b6005852b02ca28f451d8a3f1a32331c67c8bb515ea25c41e4856d0d0e242c6db9274840703ac295866305321c8c3ad86d90462080c092899f26b9080e2888165147a28ec51f8f4b19f22ed441683c91b6e1a5206ac00b0e7a2134288852b00a203ac42d886710d20354396863b0c1617b434a816481ab002c02880eb0cc60a64391875b01aa08c434a8165024a4c9c2f6935d01b6071410181230ba600cca1b4695801621342888a3d1a323d2c6368af520760e642b6868706aa039434a473d80a203ac29586630532046c7e081c50eae17e454983b1a4ba12fa103c299076216c41038557064f068c193472da522002a1fac1591a91081e201820700a235248938dff2511081e1d885b1097e08ec103823b0532421a1d8c4030532014408d8fc1224e0bfc1d885571da201643ab933487630bfc201926107d634dc96883b11e060fd22d2d00107d32334afb40e9a0ee0c2a028c00b045200c404480e90b4a00e41f487b514c62d943ba87730e461ca43929557052e064412a878b03d208b424784670d9e389401f80510d0a003c51f81a7176a40042f7880509750fa611480310b4a0224005803100723b5c85d8b6b1c76299c81483e9006116fe67685148b4b002c11482a50062022407483030b4a134c4f0913d109e40a474f8bad1136219418545a5801603a411483030f6a298c0188089100a1be412f83e987b649c2181c41913c63f22114c00b01d208a439e85a50606213c286850707d21cdc2d043e9801608a4181884f0b4a03a41f487b515ea2d9439e857311b2148c2df87b28607169407483e904521ed45b283030eea01842d0430380161cf43dc8569087a169407483e904521ed45b28bd30606298c391872527fe022403084930ee62ae43a184e109ca13a43e289bd19121f3451f8bb526ce252472186cb27e217bc4d492e48203002c3da8a630e4a02245b280610ee61f3451f8bb50c6618bc080872d0bd207a43698e748f9b002c030815b02d639d4080888a8f8b1ed45b2877317f62194a378745132e363c5e38e7511d61f2c6e993c08f73169407483e904521ed457a8b650e7a)))) (q (q (ReplayFast.packedGroup 6 0x3dc07a89b50256531c26a8b372b964a9c54684ab100e1fd42248445135526d611e858701ee1f5428f85250a5a146c0b48b370956201c42380710aea572c3308449088a2a345a489ab975e2e9c54c89b71c160cb23eac51f0a4a14b428d8a3f1a323a7c4db8af5175a2cba2c3c11f047a26d40b3816b024a01b42c387d516ba15cc7428b33091e13844d58481890226ca4d5c3f7110a26ac1a6448187ee006c240856296bb08f411c811f136a059c0b585870faa01b40928af719b238145a895671366160c557caaf0a8526ce1fb8b37136611d25a8caf719b2381457a8ce90e922a7c5a6c5a916692cce95585730ae2128455c47d5824e04ac3d982c71442006400b87d5153b141c91d85708fab1ecc59987d115e23d2c636839729ae18e23e8d2ab284e4a9a2c3c23d047226d40b3816b0a3614b4292851f2ace2a7400d84ab100e160c42995cb09aa161c44f889d15361f543e887f515e63ff44db832d089a24423fad2a7088a2d222c3cbad0fea336439285869693201c2558b2f113e22745eb8a9b15321f541964a9d84ce147c5998a9d15ee33647028abc9667049ca6383e38032005c1f14a9dab96143495343e38f662a745258ba51e9631b41cb83e30c71292e3d9912b0d2a226c3f689ff103e2084a7e8638936b08e411e8a3d1476346474f8f4b18da332457a8b65175a4aac7028a4b0ae63a142b884a116662ae427485ed136a2cde446801a8bdb1d242f6873e96671ecc89586950a0e226c3f68de3057627fa525c239047a346457a92ab1d3e2eb451f89b70a3614b428f8a4b165f223400d84ab100e23e42ba889d113e2ae422487b90cea2442525c51f0a5a34645b28e0515ea4aac74f8bad147a31b47a587b322561a5444d87ed0ca3465415dc81f104218ec1cc872521bd047e11c823d095a0aec030800b01de03d43288d6125be1c8c3928af31bca39dc08f465181ee03ac030865102be099c0ae8b6b0ee5194628d8061095a16b452583f7184a222400dc3f70075002e1328061095a16b400d888d21ae20c400584750876572c6b08edf0e4a45ea005c26502ce049c0b5807b1e56281486b8061095a1ecc3288d611dbe4b7c392874729b2002a328c5250a3e099c6f1850d2811099603084ad147e34646678af516ca4b7c2d985751d2a38143ba851f04ca1c9459a81eb088e2b0211cc65104722c6e07583748747270499542398ca20a641d1823d229608e44e0465187461ccc11e80d713821944515c52925be2bd468c8ce9202e410c47b80ef00de28b45028e0f15361fb44dd43a38e6608f41d18a2b13822c6c2e68a4b0ca12b3eb1e89789497201c255808702d2566c68b8a3f1a323a7c3f087b91ffa2bd45d68b4b288e3a142d989ff088a4a921f6c807095614b45258e85058e46fc07a8af50fc21ee44308d1918c2198426a952287471ccc51589c10ca228ac58d8acf01ee1ccc4e085cd07da05a41d183f70aa60b444d1936a9637270457dc29922952b3e51589c10e6617340b383ed0ca31bfc32845cd824a559c3aa86890b990fb611e8a2b1a322bd496f851b277d0e8e1fb82e1193625f44bc82ff013e303438f825706920b541d1888907d928ae3998acf01d650ec07a80ef0e6608f45158ae38a5a4b7c57a8d1919d22a7c2daca2d0b692a7e7f08a9e959f1ccc5678a5f159e08f45718167024a2bea584ca9b11352bee25682990e661a243ab83f50f1a146c36c92df04622bcc1298289199e2bb60c8931095c7346457a92df0a360fd22bcc3f705c20bfc04f857895b708c42cf4acf847a2b342784a2b85561bfc5154acd8a5a12b496f8d5915ea01ec68c8ce902ce3f8426a8a9f9536227c44d87f917f12a6e3f087b918c11e4640093e2847b08f454d8791037200c401c89d9153e2b342a788e901ee159c7798b6d0e4a3a5a566c23d13b22b3407b955a959b08f454d879103720a5c0188039153e021c257947b02d61c8c3928a3f1a32333c7fe8b6503e23a540c8874504b23c84626868b066644ccb3081228f23276439982b10d3e412c02b8790847b2a6c54f8031010e12bc40381c10072500c55f80eb0c662ab444f823d2aad2afe043880704be12bc7c3816b19ea217c51f87e1199e3ff455bd53f03e12a7e54d81c1153e140414b8ab713860c2c8a08c4f01ee251c9da89f6956f2a6c0e08a9f0a020a5c0188aa901d603dc20583db0b12313c262823b049e326c0d44aa990ca00c401c89f70e4a2aa4037807b156e2b6c0b38e7502521d1450291a525fa1fb43fc87b90f392ade4328d191d3e2d945d68e9511e63f8444d946f0fc23182554c8651f0a05ac3f687f91a323a7c5b28bad1d2a23ccac9450181ae270c55480eb01ee1402557c7251ce92ab609790431a3e331474f87250e8e2eb459a8e0e9553035c097816713ee346474f87230e4a2d945d68e0511e6389c59a840b1c1e1f848c48c610f8e46ca553ca0506aa3e7254dca9b038217243cdc1b913b2199e20390608b9300c401c8087095e201c1418d71123222cc2e489c31ce5172601884af0072201c0438d71122e1cfc3a4879b11ba23844c78b6b26ee21747d98a990fc2199a00dc087100e12bc5b68f87264633d454781ad0362218442e87250fc2172400d4a9b85662a6c54fc1b91dad2a6e1438a9581d603dc323463d938618f2323c27701570ffc055803a850f) (ReplayFast.packedGroup 6 0x245c5058912848b091428d801b10fe19d44df90ee8ceb09142bcc11f003608f450785790a870a4c2a1457981ee01849f787250acd091611e852d0473006c336411f8036285434f873313ae4dcc043823d0956047c6ac80f7226d047e00d869f0e66275c11e943f0a3614b43598c8e803708f400d811f0af22e945d78f4b18da38ec53d8d0d258608e496f85731d0a15c425082451572139c33a8043825e09a480b904311ee010c0778a20847308f411c801b0af22ebc6868bad19b2299c71d811f0a5219d428e8529258612b4030815b1d2a15d435d8de30d9e111c0f54579823e006c11c823d0b0e15e43db88b115ee33643fa8674916308f411c801b0b0e15e43db811f258615cc2b884a107ca2ae42738675025e1fd45b58e3b14f6405c8218269008619823face051a760336066877487cb1ecc283912b07c91ede1d484ad00c24b7ca2e8edf15e61c9466789b7166a1b3c36681eb03de244c03d86d5889e067a2bcc11f003608e411e85290af219d62d785ed9aae38622d7c76303422b522bcc51d0a4614a42c38b4f095a01842bc94090aea2bcc57a8ccf136e34640ad8de30ea21b3c36681eb089e244a2bcc4ad0a3a148c294858708de2ae422384490af1161e70787e1153646d470a457980c229645a7857916d62d8c53389b703d658ec36a89128af3018474a87510d9e1b342c3446f8a3a148c3d9912b0a1a0f96808889a823f006c11c823d10ca14ac08f8aef15ea2bdc6648ce919b22a7c44e83e506c70d8c3b943e58dd22404a37899c82733b7c09c8d60823f006c013823d047214ac049829310ca4b0c2b98e850ae2123c25080b3023e2e945d78ba31e9631b471d8a171992091455c84e109ca13a41e3899b024a1d0c118966324425374892424581ee1ecc283883d02ce2b046f1812916424f0400c8017048a18e208fc86511e63f8444d889d0fc21ecc481879d1572281c27284e9132e2ffc50b83c7078604b417c409388da4b7a00dc11f012611bc00d83e4819b1c9459a401b88de024c08f8239047a006c5d78ba7175a34344db8cd90199006e237801b047208f42bc8807010e23e444f889d02d61ee431986751d9915e608f80930af1150e3b096630a7b05647f2446f847a047c11c809308de0a4c4f691551aae2b3a237c4ad08da463496f85750a420e3a236caf515ee33a466c83e3153d0e3e0308ab9088e11241c78a9f174e2eb44db8cd91226264474a438f80c229641f18b6b16c6299c4db838e8037024c08f8239047a28fc68c89b715ea2d9400d80cd07cb0a4c2ae8c8104624b74b2b9126819b12b403092df1d2a15d43ba872507ca1aac36680cd100e245a1f2c4e315ca2bac28c842b0a79006e74f8bad1a322d9457a8093023e08e411e8a9f07c60a4c8aa83e50ae63a1424780b3003609fc10a43e58a36006c2908d1915ea463474f8bad147e26dc25588070aea227455c898f0892244200dc3f7003609dc442938b1f810f8e0308e9506c71dd409cc72528dd024e08f80f701262bc457a8c6d1a3233a40b3816b008204e42ae846f047a047c07b809315e231b457a8ce9047234640b3816b008204e41b186950fda201c3d9889b22562bdc66c8f4b01e63a54a2e8725232a51fc9b3881f07c504e689587b319862a7c51c81391602000c065889286c708f40498af519d203dc68c816b15e231b47a5811f0a360f942378695100e44ac3d985210a4e330c54f94a915422a0c6eb8b0106c6143463c43e5847a024c57a8ce90d2a201c3d9889b01ee08e468c816715ee33645788f4b023e01840798e950eea264c392947f26ce032c1f1cb990d9e1b3428685ec81271ecc07b811f047a0f9496f82c70ae615c424a84a10a0e378c6eb8a2508da2ebc71d816702d601041f1809288db330c34d43e581ee047c11e851b07ca150c0b3816b024a320402087b3231a14842368ba5175e3d2c63688870a1a378c5608a2515fe0f8c0498c570192032c469889287c7000c1f145438a363a7c5d6846d08dd0d8e7ce889301a20d8a237c76302b24882236d18d0a42330c2d7850d1bad0f9607b811f047208f425685750a1a141c1f28167216603cc2a1857708de11b42f680cb28fd17b603084ad0f661eec39287d5174a2e9c63689b70c72244c3db85ab15fe17b23eac725095a44ac2f68a7f15fe0b342d58a4a8f771dd4637863a8bdb2edc52680610e4a30ec0cf85879226361c0f5454381e603dc8598167095a15d4283850d0f664634a3f8dd71aa603240658cc314fa2e947a58c6d072e3e743dd863887cb01843d98a3f1a323a7c66789b716ca2eb474a87752256226c4c987250aee11bc236891303d607bc464801511622ee208fc2390b0e03d41f294c7023e2bdc66c84819c0a2aba08fc3e5024a1f542c380f701d6047c11e85731d0a2ccc24780b304ee138424043e58faa161c07b80f501de047c11c823d07ca05a43fa8af719b217b416388470a851fd63ea858701ee03d4077811f047a3a142f6ca21007e0b821f2c7d50b0e03dc075811f047208f451d8d1919922bd45b285731d0a15c459980b307ee13a461285ed11122cdc2a989b307ca17ca3eac58701ea08e43fa8af719b238143ea94c704ce2af23eac7f515ee336457a8ce9047a08e42c380f70faa14b428d8b37100e211c44f85438c66150a3fac23d0a3e1494296851b0b0e)) (q (ReplayFast.packedGroup 6 0x19a4403889f175e2e9c5338a99136e00f4257808706660cc41b692871efa246445b8cf50f4f03bc07a80f7059e29f45408e450752013c0cf81ec8af71d5c34482310b9913e633480a886db008c00d8669100e227c5d78a99007a12bc0438333057a38ec1b683f110a6097c0b584f901d651da26dc8b9059d0db601e806100e31a2436c8dcc807b008c00d8669100e00c403880f509f200f4a9d80a98e52340a01ec0710036008c01880f509f20a4c36c82f70036008c018807101ea13e4075857b06da1b641498669100e227c5d68cd9175e34345d28c6d0e521dc474286350e86146c2ca890301520684671821f007a114c26d457b8db20a4c37482f689f319a4403889f175e343471d82c71c92143cae594c7108d0db603886290db200c4011801b0cd2201c44f8bad19b22ebc686829305ee0c1e3b886dd0d5626bc9b340718046006c01880710cd2201c44f8baf1a1a38ec2c182c7041e3922038c01b004654ec3348807113e2eb466c8baf1c762e9463687291a062534429816b02ce18ec36e80710f25058633085090a1e11ac56040238046058401886370d16096c549830713c60a943ab942d0e1e1c4c2e6430782c20c1c34584f901ee00c401c801b0e52213c5b08c6d12b616541b6935e89f3008c0b08637060e096c549868b083222ac43f887703a221c416a8297075e0e9c7e0810906fa13fc27c809f1c5a39fa183c161003615ec1834637804e206a2bdc5c50af5173633d82890cee3dc44ae45c581ee00c401c87290acd0c1e0b084131e0e0a8c4f1429181d6484a0b0c1610d3e0a44183946a86b321d4753430784b617140b0869f0046009c5498359095a0c1a1acc52b003614442b68af3199e009c3ab8dcd0c6e1bfa148c023003605842e280f70a222134255925515e22bcc6678f4b07321734296839d0586248c41f8af51a322bbc66482910dfe1e9a148c0f7010e416ca6384d5149a0a4413181af1bc624e41ac8a728f4f0584a1545cd85321d5c34f825b1526373436c86ff1c964dd20bfd45b081e05fa2e2c0230b9a009c0b085c48b9b058434f80230eae1714295825b1526173425692df15e6333c3b3d1bd0c6f0a6436c823105122bb484345cd8d3e0c1a2e2c69f28d112066f18d531a8e291c0d68290876f18dc4b38638860f1bfc6e6429183ce49e40f741618046006c0b08511109a08f40dfc88f10790586011801b13d244dc011801b13d21ca4022852b0ae6357457a8af70e8a346466c868b18fa25344298e752782211a02fc05f1a69008e00d80230af6273401881b90e520a5c2a7858f11d203dca3d4023803606fc4e5869f2096074c25682910a2215d45788af51a32008c43e8161080631920b0c0f703a6412c2e6905a804703dc4268f4b073a0e64663812f105a40ec1aa816120b628b4037807b17c62a0471e82cd085645cc01142918d3e272c9bc89cb0b8906fe00d81bf047221f4148868b19e203dc288884d047a059c255848104ce21ba148c1bf01ee006c288884d047a059c092883d00da08e443e87290d161d8c33d860b0f7618ec36c806116560a4c7f28d0d24aa301a11ec729147a34646638af516ca25c42ba890b109d08e6426851101ee1ca4171857515e22bd46368d190c76059c305868b19060c1a0dfc1bf1161083e28795ca823302a40ce9127023106fe3458c8302ea06f620788aa82e709fc6f6411f8e520184516877519b62b0200dc239037a006c08f817500361a2c08f802702e608f4295840f0ea63624455945d1b8221dc43880b31c321c34107924a837b006c08f802702e608f40de841f05463c1a0dec23d023e14ac07b801b004e05cc79b868b04b60a446e081bf095a125425087a7037a0bd4392894d1a360a1217ac74501ee14aca378e7527122b047ac876724320d4c57893c11e96005c1c941bd847a125425680f70036047c01381730a561dcc5b58b5f1c7634346648167050a3d640968725271229645868b35037a237c564899d10d2171a0dfc01b0d16047c0138173047a14ac07b8f370522370412d85731ab22bc45778af315ea2bdc7a58cc91a3233640b3894d025204b44808a21002e1e9c76f874528de06fc1ce83930fd60edc17a41bf971626dc295850d2712238448b81bf0f56244a3d3c2930db215e479e823b0ec23bf2148c01b047a047c29580f7004e3cdc12d8a9312761e9c407848f095a0a4c14887611367355c4d5c231258e4492407c01b023e524c07b802702e608f429585731ab22bc45778af315ea2bdc7a58cc91a3233640b38129025a24045108017129a263c17ac52b28de2f8c5c589ab0a1a4e244708745037f26dc5628a55037e3ad450f891105ea203a4d5c39d07261f341a98e111795263e2b98aef199235749db899a929b1c949b4490385262a4c92b490180f6517474a86b3940a0916392926482e71ccc4eb869f287d047e08f801b1161047e122801b047a03dc0b9811f0aba1acc2b98d5915ea34640b38125182e021c640411f803605cc4df80f7048a047c11e8a1b09033a1457a8af71a3233642c184808af30a4c25f8a6482e705cc2bc48f7acc63f920b9c0f7048a047c00d823d141e12ac74285ad15ea1b740b942458036091445848d380c2021c0f848b187fa306a35fc6bf1d691ede6ab894c8d7701840f746b390fa26fc2558403115119d65dd86ab11be) (q (ReplayFast.packedGroup 6 0x6032803d0046002c01d80d7152a00ec03280710036008c33480011e56435c0b3816b024e01ec516800713f22a7c5838b1d174a2eb463680030f2e1e642e386130c761cac73a8e770dca237c3a586d68007008c01d8065000205ac0388167024e28b454f8ba518da3d2c795807b1c8a2bf4540806d01ae20c4005803d003619a4449800300ca008c03880011e5605ac03d8167024e391457e803b145a2a7c5d28c6d003619a485a889280070ffc33488271f3a2f04055838706920f841ac811b0749000603280230076035c005803d003619a451e8a3f1d3e3d2c6368bad113e226c7f08a9f0ff2216c42e8c9f16021e7454180010006224c0688f9d0155000601187f900ca01c400d8669161a2c8403780010b8e0c243958e111cea06c4372874b15950c26309863a83cb0544320800e80df2c045908613112500ee005806500e200f400d80230cd201bc07780f70816047c1838b6b16ca38ec674889b10b607942a6803a83cb410c516858680df006c005802300e20194037811f85621ba2037c6690e520184183880f2646340c5b5807b105638ec397400b80ca01c4011800b159a03bc07a8ae28017006c011807100ca002c077806f145600f407b83f701d6047c0f2812502a2055c0b4800f05a64dac107c3f72af507963aa868907ee223433d867d08ea173c16887350e3a0e9412b8367034e003a08fc0f501de12b451f8d19199e2bd495592df0aea147c2878ac1145a1202037c4ad0e52517403083070a4a147c5b5811f02b9002e038802300ca28ac446801b0cd2002c344875503ca049409581270cf6182c03790d702d601ec5028b03041e2bc457a8c6d19d24464449420f895a15d410792de80df12b43348a3d147e346474f8c6d199e2bd45d6863b0c721c1c44f872b16061fe4355806f0b550796038802300ca28ac256801b0cd2059c51e8a3f1a323a7c6368ccf15ea2eb43838575113e226c58187ed0ff2465425c881f0e56224c1db86ab00df0064714406580ca03dc07780eb00e200f4011801b00de0a5c205913d03ca0c244f283db0b12313c11d873511a90c262a7868300c20c1c7018b65145a0486674858680df01c400d80230cd201bc4f38afb0e5201842368d03135e1fb43fc864e80df01940378afb05321a240758dcd0efa4ff2037c071095a019407a801b004619a4394945d00c20c1c6818b6116d62d943f687f9198e38ec5338d0d19d215d444d85090a1e126445b895900de05a40f78b9115b901be07a80ef00e2006c011866900de28b4502882b1606207c26c40f380921aea032c01b01e61ca43ab8723053208c48a58071007a008c33486dd13ce0c2444d8baf1c76285c09081250af6528c2bf861f2002151c2be8875039a0194768412184620a643ab816500da0484a51903102aa073421990228dbb006c07987290eae1c8c14c86890462452c03880230cd2459c25684ff024a05640b38d191d3e2bd45d685752586227c44d81770ff236f227fc28d0512156c3ac919d039903ce011803d01e61b74184801b0cd21d9c44d4309852e216c184886507fe152c60291311a8213fc5c047678dba0a5c038801b004619a45d28baf175a31b471d8cd90c76059c183860b024a15ea36ec0f300e2008c00d881b13ce1fb43fc8afb00c21b72079c071007a008c07982970a9e1ba44fb83ff111a1d948d18cb1039903ce40d80f300461fe43f68071003619a425687670f3a2b445cb886d02ce05ac51681290196465431d8b29113521b63348d191d3e2bd45d68575113605dc961886c8ecf01c425680230ec6006c3348766903701c400d80230cd2227c5d28baf175a31b471d8cd90c76059c183860b024a0a642bd40f395021d8c038801b004619a43fc882b01e612b43b3c4b9024a203c34482990af6182c31d8b2b14ce1d9a407c66900c20c1c3dd8b65103e56e2079c071007a006c0118669052e1ba44fb81e500c20c1c3dd8b6116d6209c7a58e3b01e63e72374c9cf229512e60b38a3d1d3e31b45d6863b103e226a0f2c29703ca12e2341c2a5139e450225cc54b07fe2f7462784b91a990c1e030884e80e3008c00d803100e21c8c39486ff060d01c6278868300e2008c018801b0cd2340c42787ed0ff22d845b58b650dba331c6868ce90e0e226c581879d0932207440f88b709b11a0e00d86830e461ca452f4683aa7601c40118031003619a4681884f0fda1fe45b08b6b16ca331c6868ce911361a0c36ec84f16d634344d7864e8d07216c3348d030ff21fb401888910ec616bc24c89091ac2146ca0a8e18893325c44b485090a1e20743ce940523290efe7e08b7c80e300c4011801b0db201c43918729060f1a2415588d70f1a279c3aa407180e2008c00d83070dd213c2183c6d90062297433486dd060e227c5d78d0d0e0e1aaa183c6dd0fda1fe448386690d5639d438389ff15e22bd46638ce912d2207444d41f78a1225c2038c6d9007a02cc03880eb01ee0a4c2bc8437047628d412781a10ec22a4c92e81f72c2101c6183807086db397c4b84307804600c401e801b0cd21ca4374836d113e2ebc1838bac86db1ca401886690fda1fe4486890706da18ec5958c6d1c7634345b08ba502ce15d42b9877111360494288851b10b60efc4c98683052618021b6c6e90dba1ca424c896917e22fbc183cd0d19b20c1a01ec01b0046) (ReplayFast.packedGroup 6 0x4006947f017a032c1a487b3070e1eec1a0872528de1dcc9bb92fd16c221744308c6d007618e21a4cc3507ee290a070c249006e05ac03d806102ce010424780e10a5604a476f86b31ac103860008c4309c21334247824900c200dc0b38125001a51fc06480cb01c21ecc3dd8725070e15d42868348870f1ecc5788af518da33a431c889b07b61a521a4c7b300c2269c19b8de30ee64ddc97e8b61193e3d2c3d7839681c3155c1fb931b01c2372a189c3a11611095e64f87b91135092600086fd00ca274c006821b8eae2e2201bc00d00ca00c41418037007207cc25c80870e4a05ac68c8e9f16ca2eb43b98745104507ce00081cf93aa041626985a5293100de006806500020a9437e8312801b00041918749070e14b40068019006e28ec68c8e9f1afe332457a8b65175a15cc2b888cf23221cfc47c849d0e4a489c36486c704da26742738462806f0c8c1c3800d003214b43a4800102ce05ac2c18349024e29b45a28037092212741948de3039e2a6c1d08baf1746041466484e91265073e248849d1bc62f142968749113e4ddc5d78ba314f6041466484e709d209b436493f8806f14b43a48a8b0b5a15cc3928aef0df635fc66486c90d8e09b490189988033018425485ac801b0e1c29683230e92000401b80650832003451d8d191afe33245b291910e7e1c9491386c90d8e09c41368999133a049c27a881d1b0a24fa006c001006e0c8c1c3841909ae14b43a4806502ce05ac418812b024e288400c801715f21ecc0068b2b16d62ebc5ff86390c7e1cfca54872519ce184c3638b1f13322f8454e9674801b019400084d715f204ac0938a21002e0044059852d155629ec6868887072e15cc286850706a234e4230846704da08842e281cf001a0bfc2e7812300d6355c0f98256839f1c0c00781cf04360924b0945c580021c0c10e8d57039e095424cc00d0245106603086170b5a0fdc24783e98c0a0b821c3c323000200dc032803100721cfc5b58e3b0ab242cc1b7cc7107d23f521a4c8530e5d0c8e032800105471bf411cc9d30d1231d205fc511109a1ca431f888b12a62cac1918e6480cb0004032926f017e009c11c800100ca1a2c1c381750832107c1518d88817f0dbc11c806506920004345887f08321ca435181bf109a144451e80bf18da4d3c305863a88332774825436f84720004032962106db1a2c9fb43498002277c31b866684730004032868b06da03741a489c518fe08e450d434980ca0374000868b06da0d24295836f109a103c63f80451156356443b887100da1c34493924a86df0004032868b06da0d2406e84990e0602cc0bf860905c616544a943498832019406e872900021a2c1b688b1109a144405f83490e861c0c26b80b306dd106603280dd0e520004345836d004e1d24458884d0a2202fa06ec0010d161bf44ee8a1b15f6009c20c40ab8a220e72032c6690002019406e872909721c0c05585c50ec616bc2e38a3d1a3231b45b2863f0eea1dc435786c326cd171e149816702d60494036821f099e30242aa948e8b8b1ca425c86690b8e23942e245c7947a346474f8c6d16ca2eb431f863b0eea1dc444d889f103e1abca378bb28b8b45540ac829302d601b410f84cf22a502ae055806501ba1ca425c8669000217145958b6b0c7e1dd43b886af0e8e489a2e2ce3b1a1a04142c188cf0afb14242878de28acf1ca4334848523222a2c5b283291b4912e6030856681bb019405580010dfa1a2406e9400876f14b433494c119ea05ac6ac85090a1e1ff474f8491133d037634480010dfa12a40438d59086614b4797406580020edc25c857d0db2018426b80b300ca03742bfc5af1e4d037603087290cd2000480b812f147a209463687470c7e1abc9134065876e15f403080b30db212e43948001015619a406e857f0b2a594c2dd82730a221a54032889a8aff19a431f8981165631b471d8ba51062227c2dd851100c915f6394866900021dd427c87bb16c22d946368ce90c7e226c3d6881f09b31f247f844b98e5202ac334800113d6126438180b319820a4c3a4919111762d845b2886110ba31b4674863f0076227a24cc72900c21dd43dd8b6b1c7634340b3816b07be032c51643b780021bf434483b70866120634480010dfa009c6e643b780021bf42788689076e10ce4e384198eaa21e21dbc68900021bf46e6868901560edc2888418876f02ac29680010cd215c4733921915e22bd4036807b18da33a481f889b0b2a21741db441980021bf4344945b05c10ede85a86388157000401880ab010e0edc1f0c0310e5200e487043b7856208da055c3b7006219a4000811f0e5200e43ba8b6116ca31b4674863f015618843d68d02876f00c43348001076e2194013889b052e2eb411b8cd90e52215a1dbc00109a600c433483ff0c0a414c39480390eea2d845b28c6d19d218fc1db8d0311360f6ea5487c900750ede7e08646836700c40d98774870f1a2c00089df24de31fc31b85c50eae1bf4600436d883248421acc68b02fd0d263458001080621fc50188b113ba02fc030934f0c161eea184c9dd0217100c82e41059c7634342c1858080cb008c3e480648047207c01191de81572724a5f40718a9a4c72032c03b1fe218fc3d5836c807b231c4b4403b8f5a3fc2011cbed164e18ea00dcb411c65002e4308c9f02164cf2001c1510209)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1246e8415b8e921cfc6628b65025613546748a05074223e4189885d0f39010e009800d01ee000402180df93a231fa021c0010026010c7034071890e13747a440438086006c006801301d6009c0f985a10a56219407a80ef00c201c424f849301ba38ec50b8d0d02b615c46f184e509d20f1c1e1812d249e1f3c3ec889d0412265a06ecb6b175e1dd4059c633113501c62b98d6115ea18ccadc404380e2003407b83f701d6010c6898539102901c600680f707ee000426b80b3149e07741a640438002004c00680f707ee0dbc00d80eb00c216dc1f4401b80021bf411c8013801a03dc000801b0026271463f401380360034075807100860374009811f01be16bc9bf40df80e2037400680430026047c3948669003603bc000812f01be2dac5d78bf10ee21dd4aba88f314621d1c91389ff0d622f847aa411f8e5201846af824880271ca40188013007236b206ec04300e2006c00089c701ba1a2457d920511ad037600d811e8087006c03880dd0e5208dc00680ef000207dc02182490e06135c059857e84930cfc3948061056a1dd42b9857516d6148c2878e3b02b6378a0fbc66915e22bd46868cc719d223cc3cf81f70491010e03880dd00361ca411b8245025e14a4334800d01de000419f9617034a34e42328d9b10be092471d804284932ebc5f88b2b0cd2188444f879f0f5a18d41268968808704bc07b80ef14f6285c021959114de08aa122c72900c20ad46154237801a03dc000803109a6272401c840b0a6e162c0978cef1a3e0b440368fec81bf38ec686832280e3037c00d800d01ea03bc000888d00e21ca40ba82370d3612a404380610eea092468f42378002003400d80df111a01c40ba87290cd203d4077817f048a0b5c1918a3d1a323a7c6368b65175a08da191c8cf108e05a42c0807d07590b5e46784d5298e0eb42c042458e5219a45788af515ee31b46748cd9046f55d444d889f0eea1dc43e486c3232a489c40f86af0c6905fe254808700c2358468f877504c209120bac0f7006227241fc854d010e35da06fc001001a03ac07b801b07ee2234498860501be154c16883a507ba0d1a06ec01b000201c637e89c7046d01961fb89c900e1006e00680f7003601940ba80650002003400d95650a5603dc34580dd008a15cc57b8cd9109e1b6403080b302fd05ce14984cf1812155c16b40658036003407b88b08037000433480650036009c432852b11362ebc71d8d0d02e6083e9068573067e0394248848882e719a4032801b10ca226c5d68cd9004e120400089eb109e1b6403080b30526330200dc20f00ca006c2b3800d01ee03d4077800105fa1c0c14991550646154460481728647056489c42fd8e5212a404380611a3e213c124cdd1009209165b58a670d75006e032820f13d6003407b800107ee091438184d70036348a122c00d01ee0fdc10780650cd203ac030884f16d62d940618ce902b2226c42d8b9e841f083c27841df8a5a19a41228baf1136227c42e8bb3129e135469281de848b38ec686816909aa531c494420f841e000437e8065001a3cbc043866901ea14b4061920d175e2bd444d889f1a3221740b484d51765083e00086fd0d12516c00680f705c1037e1fb800310ea003c1a482d3099a037c10782fc846f1cd4b2040c381ea03bc71d8d0d0b6a0f7a032c66900620194432889b175a3364183800100ca009c14b823680cb00c4334800d01ee00041fc905300c2213c5b28ce900ca021c44d848510b6030a032ca95001b003403280011c0d086e80b8cd52c2d010664e89471aae0a7201dc7730e8e033473a91b511fd003601d8065001a086c020407d80fa421210dc00113a21a2c63f8f07083e4fda0d9d30b262e4e2201bc9d10d1600da020c32300ca003400089d1008234645b281b30e462982020c03b0062021c0068637000201944e88836807700ec68c8b6515ea01940068001008255944e8868b18fe01ec38180b3170e3e2a03dc06106c60d02020c065001a00044e886fd142a009c10d403b80ca003400089d100761c0c26b8ab080770194006816b00da00ec0b38041146e00044e8807b00c209240948c7f145a28141a08af719b21dcc122877484930194006800113a2286a01dc00113a21a7c37e8037970e181a006c03b049200dc006806500020cdc51d8d191d3e33e457a8bad070e1c0c194819d10ca14ac47f889b113a35647338ae10f660c7c24e83c309ca14620cec2930e06455404f819d045a52c2194c06d013e2194295889d065215ca1c3cd1916ca2bd451f8ccf010e12a49aa8061134e12e46ac81f10ee61c94290844724150cde01d8037001a0194000816702d6214c020806d010e1c0c19b88650a5604a462b8313175e34342b9848f0922127459f84e109110cde036809f813e0a4c8aa821e813f133c3db8c088077092401b800d00ca000401d8d191d3e2bd45b28bad013e1c0c26b80b3070d027e00080610eea1dcc392874528de0cdc73a848305c2027c61a403b801a0194000816b00da00ec38184d7070f0a4c2bc885125e208ec3b080e19aae3bf201dc249006e05ac0b3806100762194295815b025228b407087251cea1d143b992fd232e2d7c54d87cb17e50386295886500c21dd46b088e516d62d94249849f1536285c6868ce91bc615c444e84e50ca500ee070824900c200dc0b5806d02ce) (ReplayFast.packedGroup 6 0x7211cc053000200c4044816b147e2ed48e185971ffa333c37c8805050e07ce2578e2903e206ee626833282ff268c1a34053800220143348053047206ec44f8baf174e2a645da89b702fe03ac07a80f70452022c2558331066607cc826911505da19845408bc7247a1b844768911116a136a0f9c1f302fe03ac11c824d16fa0a64029855d0501093600088050cd206ec44f8ba7136e08e40bf80eb045212ac5c98baf1532022c199833114ce1be422c86b50f4d05fe00088050cd206ec44f8baf1a1a38ec0bf870b096e0cfc9618f9882ff00044028669113e2ebc71d817f0472014c0f9875d0aba0f9a0ddc2390cd20004402803101121be40dd80eb00a212bc6548459175e2e9c5338a99136e0cc4199928717261e9a0ddc001037600c211cc6690002201411c8031113e2ebc68692ab049a03bc07a83372b361354a638328866f4aac00080730a6a351c194c3ad254d093611c803100022014334889f175e34349558e3b1a5a09242be423980a619a400088050112117c0bf80f703e6566c4e782b1025e4f920bfc1bb00010326365879329b218ea029c17f13ce00c40298001047200040bf89e700620224402825f019205fc4f3803100a6035c1ff89e5056229ac7ea82d1102a10ec28d824d02fe279c01880010df202243348805147e3a7c6678bb5175a470c3f485ef112a16642cb885d10c2327c5688a4d160e067c191c1e9035a06c42e5424d800205fc4f380310df2022433488052a8a058c093824d10ba21841918599116a204470d872b16222c546368bd30c72243c46f8ce68647049c00080890cd2294c6308b1d09aa21cc2cd8b1118da0c4e3098638849b05fc4f380310cd20004402889517462e9c6648bb5094a1cb48e1423780021be40448ccf176a26dc0f887e91726067a0bfc669000220140bf8031113e2ebc5d38e3b15322ed4126808b09560cc411b817f006209342558312849b05fc018824d0002014440281f30cd2227c5d780c90bf207147e0851106e10c4e00088050cd205fc018889f174e26dc5c98b9d049a07cc14c8ba3199208c439a94a10db2478c563859f10ba24dc5aa851b0e9e266a126c001100a19a444f8baf1a1a38ec29680df255615c40d285091bc62b0412480ef01ea14d4a63959a849300040b38127166105fe029800102fe08e602880eb037719a48524053895e014a0bfc00108be035c37c8089019219a44028c0503ea0ffc601872922c61d245b58b6510ba2184ae98a7b162a162c8e187e90a36166464f8ad118c2293458384d50e6257142e540c982fe123c3348001100a0324018889f175e2e9c71d8a99176a07cc0dd808b0662082411bc2f1209a445417685090a1e2b04439866102520592104c293064e27ba102c599059d07ce334800103bb201437980a8837705fc00080c90996123c40286690062227c5d78d0d13de14ac2b685110e7903260bf848f0cd20004029805101d64292029c0010112116437c8669100a32a45d78ba3174e38ec5338a99176a26dc19883330fd217bc5ce8b93250e08140298db70f4e2cf40b280c917222174aa940c9800202242f787e90cd20cc419980530f4e05948c582410192032c59d417f891e19a4000880501be00c40bf89e50b0a227c39a80010df202245d78ba71c76299c5da89b703e21fa45c98919032222e412c819f01d62934a63816282ff00044028669091e037c018808908b2035c0bf885d10c2318400080890cd22014852959b025619820bfc00100621be40448669100a22545d78ba7175a299c5da89b719b207bc0f887e91726246418381af117207d40cf8a011499037e2968c2c80bf0a3402f8e70803700c46ab8ff6802725143999150801b0e64a6b863a8003000400680f70026006c06f417581ee0ff49e588151a6e1f04739415f937a22046b4961880370004009801b1c0d046629b8297258a3272043c061010e0fc40978d191d3e347c5b28bad0e4a23e401d407d83ba0a0a021c061010e03d4077888d02ea12a40bf87251cee1aec5318ccf1a322bcc5b19471079a483200dc043001a03dc07780eb0036219424080b30062109c29583ab06a204645d783130cc201f40968d8e8233003407b804300361204059800101d6009c9bf81a1034600c421383ab06a214ac149870310ca03d450b8d0d078e0f0c2b98761025a0bac247849d29b64f843c440b390ca03d4043806101ba38ec0b4812d278219841898bad19b21dd43b987250375006e00680f701d6000400d8703016605cc9bf82930342068c893855702320874b0881c5224502ce27880310086004c00680f701ea03bc00087490a5a07cc248849d02be02cc42e886103ee2dac5d7919111f21c94319845118c2489c44f866100fa1354364831f02d2284451f41f7806229ec6868fb30ae2351c55c8a5709ce1e1413640b38a5a1d2407b80b31a1a3ecc2b8866115720c4c27490dc81672dac5d780b32321057e07b80f501de056c06e923f02be29ec55c84e713e507ce018852d09e21d24021800d01ea00042d68a8b0ae61c943198aef15ea489c6bf8ce90d920e8447c889b04e221742fa401b8086004c00680f701ea03bc043801b00c2056c14184a901ba299c68688d3134e483478284470a422ae206ecb6b175e03743ba8773074223e442e87252b25077625480871c76299ca3880498d76)) (q (ReplayFast.packedGroup 6 0x3ac140800102ba1bcc91f805300620004379873f16d6343471d89e9003a03b407b83fd0a12143c14394d5231a2b02143c0530062143c28480010de61cfc5b58a7b0e9203b407a80ef0efe27ca076c05300620004076808b101612ac0b58a3f1a323ff45da89b715ea2d941989281050e1bcc3fa8e05122e36dc95595ac850f014c01880ed0002022c0b58d1915ea4a0400e8287056726fc5ac4287803a014c01880ed0002022c0b58d1915ea4a042558b651c924aac0d1850f15821fd431542658b360b3a076c01d01da305c02980310002099421f815c84cb014c01880ed003a000413286f30e7e2dac143812510fe1a742018031229a0a041708da905fe4b4471a42878002099437990c90e7d0996076801d021503b6000815d0de6213c5b58e3b1a1a014c018816702d6049c000807f066d03264cc89591225014e00e80c901d603dc02981b901da0a0474c80190cbd03b600e81b9095a03d407780010df20224183826516d62d8c5338d0d136e068c4f887f301d9014e02980c9003a03dc1fe828704ca272c82e4287803a358c158881520d63904229847909bd014e064801d00a609944e5801d019203dc132865e85030ff43118b7684cb09942968af325bd099625680f501de000437c8089199e2ed471481ef035a09860038b070e5a32b2064c0c9095e000440586f9011205aca3e8a3f199e3ff45da886b03e207bc199938f1b6e06b422582fb207a29245434237880e4a2a064c01d0002100c0ae81b90192188c11b887d0aa6468c17082650ba108de0ae801d037212b400086f90b59032600e81b9095a000404483070e5211645b08b6b16c638ec5338d0d02c61aec0d181af04c203240768e4f0fba1fcc1e9410b93ae042a0d1c51f0a1215ba0aec01d10fe1a3c67840ed80021be40448ccf136e07bc48c81af1172354c5238236819312b400086f9011238a40f88c6d198e18fc0c18c4a80a7358c0fa401d80a6007407580f705020324143815d0e6603b41598fa112ca08b411d81a10346109c1d5837d0f420b941d7415d8192007400088050de605746548d03174e18bc5da938e85670a0400086f9050e0324255808b003a03dc029880505321ccc35c8de50f0e064497d8b711b650a1e14080c900a60fb414380010192022c14088050de60574163959b04ce4dda0aec0010de6032400e86330c624364623938e81930a0400e80f701d6014c000822901920574013812f0a521ed43608af514ee2d9424a85711666139c70682690d9e0a1c379894d0eea388c319807315590a1e39986a882bb000400e80eb050208a414380c985020074000880501121be40ae8b19175e03248e1428781ee08e2140c01d01d6000401880890df20a0414384af05660ca4a0187b51e36555a194c01d00a62c6c159c031050e12bc14080010df2022400e80f501de20148218d0b147e351c6678ffd176a29340f883332376112c81e42878502007402980f701d60004028840b004e14048e94281803a014c07b80eb07f20a042e489db0e660ac483591031c810a060298283000200c437c8089003a03dc40282b30c7a1cfc5b28ce9162a46ec064c631113d007600e80c9095600040458805251a33d40b58d590fc21ee451f8e9f09c63ff45d68b4b06620ccc3ce846b088a375a08dc3b10bf1032606480010502014440282871f0a097c4328fc102361d8c1a08293013607141944341803a00043da8af525862f4c02986f9095a1b149c2428780022014064828100a201b40448293050e3a7c5d68695113a3f0408d8865038a1d8c194cee90aaa240a143c281003a03240008089052601b43da8af525862f4c5b2805100a6059c25b812524a64e247e081c51dd2422437987730d8a1d0c24789848503032400e8001100a3afc80b812f0a521ed451d8e9f0d8229dc67c8bad092a128444e89bb10c6281c6eb84e709ca09a41e0804f05f1032614080010192014400e88051f0a097c42d83f71f82498428d86630b710a0600080c900a2014c402806d01120a0434a889d07ee3f0442d82ff02a617cc98d4281800202241498baf175a38ec66c8167024a07cc37987730e8623da0f9c2930eae0c9c7f240c98002201406481f30de60a043d982388503340c9bb889f0e4a1d1c126cbaf1cea38ec12441f38192000440281f304be08e20f9c0c9000220140f981671d3e2eb434a82398b720b820f9c053019201b40f989c12ace1d544a28c8f18a226c42a988fb12ea132c22d919283e7000403f84d5019200742968a9f175e3434a6485730d3a2d0a064c01d0002201432d401d80a6000401886f9003a0a0c55f80c881d30004044816b147e3a7c6678ffd176a2eb40f881811132217ca9f40c9803a0a5c0298283000200c4044880501922aa412f89c322810326029801d052e00c44ed8733227a0324074830b1626443c62740c98f66014c00e8283000200c437c8089100a219444f8ba5175e2e8c5d38f4b18da38ec6648bb502ca11dc8e187e90bde04a42cc859718ae28140648a811f3a0d5c1da8eb118c1007600080310df20224402816b147e333c7fe8bb52386165c0f980530472009c4e18001006202240b58a3f176a470c2cc88050df217bc3f48e9f175a26dc6678a3d1e96140415891410f662264431885f236a36f44ff8a83178a3e741aa835310e606b42e081ef0936) (ReplayFast.packedGroup 6 0x332a089c0d302fa082425580011016013401a816b1ab24a3451f851d0a46044a0bec04d01aa00d4029801d000201443a980eb21c5034e02680d5003a00c420981fd01a612bc000880b006a0354379877526462dac40a8a991cd9034e029800100a203ac00e804d01aa104c0fe8031264600d602680d500a600740008089011600c40e58d1915ea00d40698570806b00040448031006a12540be807f00e6022c02685690bed072e0268001011200c401a849500fe05f403984a12032072c029808b00a203ac06a86f3003a0a1425b816710861c945f18ac102524f04069870b24a629b473a8b6b15e2089c3b98f4b09ee1d1449e8398806b072c0be804d0002022401880d50de600d451f8d19136e2bd45b282d9258615d43b9894d0a0e4e246eb8b351776090a01ac20d00a60004044808b00a205f414980eb009a00c406a807f00da1bcc00e84b702ce16bc9e0828701a61c2c3b485751dbe2f5c391872515e239d47a586cd122e3c843f987ff0246318401a83570f9a376a143c00100fe0134029808b00a203ac06a80890062059c9e084b71772072c0be86f30a1a210c961852315e62bdc76f89b719b2253473a82438d9a245c11ece7d12250836029800101160144075804d011200c406a807f0de614ac2b98edf15ea2bdc3a28d1919b2059c4a6960c839705f406a8001011200c402687290a221da20bec0530002022c02880eb009a022401880d500da1bcc00e87530eea2dac71d8d0d02ce04941498fc1038a013c24784bf0ae608ec740404f838a0a4c10a824302f9013600080d50de6014c026804f01ee072c045880b251a05ac25583190a0e143451f8d59136e1e1c48b89910aed072e106804d009e03dc06a80010de6014c00e84030c46072c11e816b1a322bd45b2807b04a61dca11ec001011208f20e5c01d009a100c106862300a6072a11ec01d009a100c106862300a6000406a86f304a61dcc11e8b6a84a71d0c29e423d80a6013c149801d009a100c10686230aae03dc71d8167024a21fc8aa8df106e6355c9148252841b013402780f701aa000437980530e52213c426851121c62d8411e87bb00e601fc7a581670d7a3742027c0d5009a00043798053003a0ff402780eb0a06022c40584ab102a0af41998a97162e33649c7862f21b1082625580011016022c06a86f30e52213c5528b6b041a1e1c68683ad1c91013e06a804d00021bcc027808b10164a34255816b21c6356451f872909c61e1c089cffd15721114199404f803a0ff40268053009e188c4fa404f80a6000402880d50e523f0402790e281db1574930404f803a014c17f800100a20ff403680890be64b442ab8fb8809b000406a86f300a60074018808901da03dc02690b3101628fc42a8b6d28fa2ed4369804f1b6e11c491840ed80620074203805301da03ac5cd83af17ba114c26f847b1e7103b600e80d50f3600c400080d501120f8206ac11301aa03b407b80011016022c00e8209050e12ac29586630652275c5144329909a1444551904f0ada0afc5788af31e963ff4416903b2cb50a1e0188053054a0074143800086074454307860d01710bee3698e2485670a644e5875d0d1e436a132c77b115903b60768113803a1a3c4e580530eba0a6486d40ed80a60354076820904ca03ac07a811305ca0bec54981a11f59044e29584ab0002202c04580530df24b7c095811315e604b49e08ccf136e295c0f78b9d0385099600e868f00a6000406a808b01da12ac104852b0cc60b941b582fb024a059451f8d1904ca0aca17dc75705324cd2132c5090a1e12ac000880b01163ff45da89b706660cc488a9631173a0bb40bb8de3161e29fc2e585eb0b320992172c1c5077d0ace57a856c84130acc0298208856700040298299003a0a1e34780c082bb1d7443e855d137208c402f412b934e23848ff8af281db014c00e89e3054a104c2c980ed210240042a08453075e0e9c084837d105e22a2076c01d0826014c15289e320bd0356029801d00020354029801d0605014e00e800100a603b404590431a322bd43d18053004e0074095862b000203b4405808b00a6410c51f8ffd27862ed466786f9095e38a40f88c4b0be104ae029800101da022c8218d1915ea47b402980ed0002022c4059043147e3ff45da8ccf00621be425787e90be2060471481f10666165c2258f7e81db014c00e800102ba03b40dc87691d7e03dc3a940ed82ba014c07680f7202e346457a8eeb00a6009c00e812a82bb014c0978027003a00040ae80eb01de03d407b82870de606e43a990d91a3e2dac6868337042326fc108428782ba03dc0764211881e19320aec053025e0074000815d0de606e40b38d1915ea2d9496187f50eea4e243a9415d80a6009c00e815d006203b428882b282bb014c0978027003a000404486f902c628fc6678bb501da04ac25685290a0e143471481ef035e06b46f185f71616166c656412b8562163a076c053004e007410840538256014c018815d09560004405808b003a03b407b83fd0c561bcc40a82bd06662a5c7fe8e9f19b22bcc0b4877304ce3a12095c0530062057425580011016022c07680f701ea14b4940811315e604ac26a8ffd151a2a0419995a7089a56320aec01d01da014c0ae80f707fa03dc40a82e105aa23d2130c0f501de0984000415d80a600c400e80ed01ee))) (q (q (ReplayFast.packedGroup 6 0x1aec3c5876d0d9e312a038c01d006a0144158868f0109014600380f7000200c404483e1003a00d406a8035003a0ac48208007109a03dc01880010ab23a7c5d68ca9003a00d44e481f50062001c07b82b12082156474f8bad147e2ed46678a3b1afe1d5402887230e561e3c36c812f000e213407b80010062022400e8cf5230604dc8c283a9166a2b5c0d881e903de1104259903d14d21b2c2f44051806a00744e481f505620142029c441033d0146018800701ee00d400e90410ab20004003884d147a31b407b863f0b2e3d2c81d8e9f175a00d40188089003a33d48c1918517c22edc4a080a4806b001c07b8001006202241f0801d006a277c028802716e901462039052806b001c0008031011200d4026c80904bd00d600380f7000200c404483e1056200744f0884d03ea009c432805111362ebc3ab8e3b02ca0494acc90010a8e08c48438289034e12640e6400780620074003803500a6275414b8a2f227a414437b80710a9e046456c80eb009901c60008809011202cc7c24053806a007402989df145d014e0008031000e01844278b6519d219a46548669006a0004018800700c2213c5b2801d0e2a0de201ac031000e01840008089003a06e401a80e500e22024029817d07e228fc68c8e9f176a2d945d685f10c6218bc44c94e911e105f602980eb003a00d407283f90a9a4234a3040538002001c0dc801d006a0394038880900620184044816b147e34646678ffd176a2d9443581810be21fa42cb817d009a128c02987b90c5a53a473a861b14fe0bbcabb4053825e0004030808902d628fc5da85f11d3e2eb451d8d7f1132014c6de835f220d014e0298000809b0004044816b147e2ed403081811ffa333c404804d01d105f64ea83f920a21534a308365128e141411f82a8822723347a440e5806a001c0dc803100c20004044801d01ae0fe407280eb01de03d40ad84d318e2309405a8fd481cb001c01880cf80c200044d6873e80cb268c7624035800e06e4018806100021ca4334877516ca33a403280cf01ea00d426a8963113621742a2403581ea03bc07281a50e9206e400080310112121439480610eea2d7c664801d033635e44fe85330069033e07281a50e5200c4030800103721dd45b58a671c762d846368669011218fc0b180cf0b36165ca638dcf03d1019600080310112001c39480610eea2dac71d9043003a019402184b881cb00c400080890e5201843ba8b6b14ce07bc0d881ad0f162d7c664801d0e92033c07780f50cc2351c0728d9713f903960cb8e74819f00c40d881ad0e52018400081b90eea2dac71d8b6118da19a4044863f02c6166c2cb8e1e809b1e2c3dc953e800f0004018801d13c2013406782a51a0e3284209880901aa044c003848f01ca125c2c6851b02fa03ac00088650cd222645d18cc9175e38ec5d28cc7003a278482584b7158209ac49c87230ef624b44cb417d800219a477d4113819e00744f0875706ea1ccc7e0966502aa566206ac75713c2412c018854f061603542648c9d02aa19941178d3525a9001e00e89e1019e0a9465084130cd2000402688091a0e00c4044886511323d445d78ba3174e2a6450b8cc9176a41346078331022603bc07a8661000e2a04583817d0a364004ab0843b040a17aa0bec01d13c21d5c15280310b1a035425e8c9d02aa073411741138002013400e89e1019e0a9465084131012341c334886511322e9c5da8baf153238ec5d28c6d0eae00c40448165024a04a41d980d5200210ec08987230f1e1b642f887e90302189408b95888227000448a863f0b3638aa06ac2a513c21634a0d94a281a71ee43f088091ad64134607953f153607c40f38a590dc6070a067c04d003a278401880d3004e0ac4820841301aa123c56c851b0b3a000440483f11d3e2eb451f8bb51ffa28ec6bf8a3d18da009c04486691132218c42f87550226033c07780f52b1216640c086350dde1b8c6734113825e000404487230f1e1b642f885ef11e206c43658270819f000440483f11d3e2eb444c885f10c628fc7fe8a3b1afe28f4636812f004e022448a863b0c7e2b442cd8b532b12033c3a640d5800201340698027003a0ac48208413101200c41f88a3f1ffa333c4f0808906620ba406a87e10cd21ee46b4953f0e66079c8d881ab0a9212f424640d5800220241f88a3f1ffa303c044904d1d3e2eb45da889910be035407780f52b1212c4371818081ab009c00083f11d3e2eb44048755113228fc5da8a3d18da28ec04480e90db21e3c39189150c7e46d42eb895081a70074542405391e22262026c01d08162784269906a806b354c56984b2803b044c0be84ab00a6044c0be84ad091e035400080d301ee00d402690e30e4605ac68c8b65129a1bcc3b98af505b24b0c00e805105ea16bc38294ce82fb035400080d301ee00d4026811302d634645b2894d0de61dcc57a82d92586213c51f89b7176a39ac28393891bae2cd45dd86cb0d9a08f42f7411381aa00043798035009a034c07b816b147e2ed47fe80530062044c40584af271e2db46b58855181e165c17d411381aa0004379803501a603dc0b58d1916ca213c029801d1dad034e01a804d01aa0004069817d101612ac08981cb0c5e552c58c8e3b153234340b4833107723a120e5c0d302fa12ac000880b009a035401a86f30eea347c5528b6b0772) (ReplayFast.packedGroup 6 0x1bc437786e30d5501ce039801b01ee000400385d1147a3d2c41f8d1915ea1444254856b0a4a147c6a98a4715820b9c0448035147e2ed4667801d0d1e10cc36c81ef049606b4112407380360074000800705ce022497b8035800e006c28880f72981006e05a8035003a006cb108073010e0074641875f1dda2a244a38d6918a1021e0438073003a006c01a9621000e0004045865f008a58aa05ac007006a4814039801b003a0ff443e80352c4222a2043c01d003600d4b1080730d1e4e62039c01d003600d4b1080272a5900d600d801d081e010c00e803509ae006c2078007004e21fc527836702a2000c71a8d7b0602158c21a83ab074e036c16a83430f4900d600e801b027600d432e80f501d6018400d8007004e1cfc1408b6b1a1a01cc26a83de80e7001c03080010e7e2d7c6648b6b14f6299c3a4852d01ea03bc044801d13e6066c6c589fd034a1e2a01ac01d0036103c01a8043938a50f2020c9d1279500d60008089003a006c09d800700c21cfc5b58e3b02c60494013887f081e0b847de82ff23460da471a8b792719006e01a80f500e6006c00080410086021c42d95672cb1021e05a801d16e635a40e488cb128a057a021c01d010e010a020c03501ea01cc05a801b008102d600088090116001c33480652b362ebc68682d680e702d401a80ef01d6006c00e8073016e381c00380010f6a2bd4b0b8b6514ee14a4097801d0cd21ca439385090a1e1dd4a748d390dce119c5638cb504d102de26b83f70b76055cabe4073800202d4003803500360074044806100e626f405b812f0f6a347c57a81012c2d02de00e89bd01d600041fb89311f8a30943d288ef200501ce05a806100020224003803500360914394888d1a3e04940398474816b007400d89c7002628340008089000e19a405a812f0a521ed46938af50a12143c39b8572816b00d400d80eb003a24c444683f7138e01cc2a991a3192e000c1a4800f0e3e1cd488d407387ee0b4440a4035806a00044048007239a216c045816b1d3e2eb4032801b003a01c410d8b730c3901c600380010116202467a87b9239a216c00f816b1d3e2eb40328a3f176a465454787d301fe1872032c8e3000100d600d801d1c0e00d4038801b000219a43948073202e1ed451e8e9f16ca31b45d687750c7e177c44f4035800e01c400d801d00020224030803502d6007c4de8d1915ea2d943ba87730e461c943a18747166a1aac1bf8c891c86146c6ac85ff09ca019409791b51b1d01c600e8071003602ce4e38a0c80e70074308406587ee154c59282d100c901c600d8035008300740094035800e0004044816b1d3e2eb468c8af50cd2227c44d801f0b661fbc1eb8007000202240b58d1915ea16cc51f8ccf147a331c636801d103e207431d86390e56177c01a849f066a2eec35588c7036225ac0f483ad075240f201ac001011205ac51f8ccf000e39ac0f881ef0a1e06c4625401b800e0004296801b0e9200d407780f50082022c00c8809090a056c0388491093a07dc5b58baf232218cc6544071800e037c3198a8a8083009c00e8859008200d2028c66919d6211201ac01b000200f40458034807b00040b5801f1a323a7c5b28bad23221cfc39286db166a39d412b8544806b006c0678027003a216200dc007003a000400d808b007a03d40ef873313a60144380803480a3000440480070a5a48342548af501be346467487e10f721954a38403d8002022c003852d003a0edc6ac89d309524d6401e4041804e0fdc0758c251f8a1e94180801d0002022444280412bba02d405b86ea8083009c003852d003a08ca01ec733006b0aac611401b803a006c4e980270e663224442897905c2055c61a805d1f61007e00087e10ff633d200dc027003608e407a8669000e14b40008089003e030c3fd87ef175e226c42e81370f3a13540b48d271a3205dc57a85b28037009c00e801b0e02135c1558035043e08740d0960f007a1c8c26b83f7219e3f0412a403d803a006c26b8669004e0fdc01e816b147a079463690cf149e18ec7e083672a7100f600d8669004e001c00e800100e601fc02080df113e06945d28baf18da331c71d863f0c7609240b38597176e049c5028b2329da212401e4041803a135c00085e3149e260405e885d15d100d600d8669004e0fdc0368da9014e05ac08483671d3e0e945d68339188a226a00dc669000e14b40008089003e05aca608d590ff63a7c284850f0926267a003c01d006a275400d80070a9e0104a4c4007803600c40288061006a001c07b8001011206e43d986a7107a28f468c8e9f18da2d945d680711012226442a885b0b7a20ec3918945053901c600e84d3006a014400d89d5006203ec000401b803a00d400d803100a20184003800101121d2465f883c8037275400d4051803a00d40388051054a1a3c89f4071803a00d403882b10e6602968d88549097a12ea038c01d00a200d44ea8027080e4172028c01d006a275400380511342593c0824051800e1ecc01a80010062022400e883d1d3e2eb402880711012226442d8dc508460ac4820407180a2007401a84d305621672028c001000e00c4044883d1d3e2eb43d98ca901ae00d400e83ff06dd00d600380f7000200c4044801d006a2724028807100c21ca40dc8297046e163c0db816b147a28fc68c8f4b18da333c5b2883f12b6)) (q (ReplayFast.packedGroup 6 0x4c026803d010e14443d98ca9174a3d2c07b808b175e38ec0b2812507320d44214801d0e02006c14f80b90ef23f948aa80b7086a133c0e28b3f1f12365413d80292aa102e600e803d0e02006c3ad4057803a00f400d80570e6a11fa02bc0df000e015c00d803d003a135c3808013000208a407b87b3084a021c432889b174a17e47a580ab0e6a0af4777834e816b007400085d30fca24ba02bc007003600f414f801d0e02000411484d703aa07ca026c01d007a1c0400d829f1fb500f6009801b0002174451f8ccf053202d401e804d00ae001c25480010ba2346457a8a3f1ffa28f47a5808901ee2134288903b286a02e202bc73300ae0e8a026c03d016a000400985d11a322bd406b403d8036007401e89c720961a3c00d801d007a0a64009800700020b9c39984fb074500f600d801305320074072913f0d1e03dc026803c81cb004c003800105ce037a05ac01b0532007400380130002174468c8af5016a035439989d3147e333c02b94a081ab144478240b58026001c00e8001016a0354173828a816b004c07b80b5007a037e00d8007132a000205ac01b0532004c00385110e660134201862301690136003850d0a0e00042e88e9f175a346457a808901ee013205cc84d105a3a1c3fb80b88027006c009801d0c91035e003852b2419035600d8299003a27740ae40cfa85226e205fc72b0d55015e00d8299000e12a400e8ac31879004e05f801d00ae1c0400d829f00260b940618087019e03ac06a838b0aaa110c21c40d580ca2ebc6868e3b000e006c00e852b041d033e0008809011619a467a40c3899e40aa05fc05700360b9405bc01d0e02006c14f915513de133c6f64057800e004c00084a9016e0ef405b8007002612a400088090116006c00e805713a60a64399837501d605ac3ab8a3f0f1e333c7fe86d901a603a205bc013003602dc05f837501d61d5c0ac803d0aba566205fc007098e019205bc01b000e12a4000808b00ae0dd4075875702b20c54acc4057800e12a40008809011619a4032959b19ea2ebc54c8d0d0662483402581608027001c000801b0452004c00e80b68027007409d80070002022402b801b045203ac00e816b1d3e2eb401e89c71f82412c0098f911cce1cec42d851b07ee498201ec007000202240b58e9f175a346457a8e67270a007c290849f0079015e0038001003608a400e8057016f0a7c4bd8fc080af007402b813a816b08c4811405780360a640038001045203ac02b801d016a274ca5a40b5800e0004044816b1a322bd419f850f000e0004044816b1d3e2eb447987410167148c6f18dd700e746144dd4057800e000400d8229003a0fdc7e0815300ae01cc4e98733191222146a8931a80e7001c000801b045203ac044816b1d3e2eb468c8af50cd2143c284889b003e216c01e80ec80af001c000801b045200744ee8456809b007c01ec0070002269c6f18c9f113622743dc9184804f35a44de8c8316e63412011c7b31951006e00d80f70046001c75f801d0036008c0038027006b14447034023804600f4039801b01ee0004045816b147a31b47a58035000e21342888729017e0e6441c863b0b2e1af4a0f403d803603dc000808b02d634645b28af5006a001ca60873f119e141c2868696804700d4003801b01ee008c42685110e5200f47a58c6d198e0e6431d896f09e6535a01ec035000e006c07b8a3d15e22d840b3857104ce1dc2011c01d0046100c4e8951e8047006c000802301160132011c057007a008c039c01d137a25144ba88cb119a0f42011c057007a00d4003801b0f6603dc00e80010a221ca4139869511361fec3f78023232900f601a801b01ee000401e80730db61b9c2f2824d0d2901ce0008035003603dc01e807f000e164428685070e921ecc00e873f26ee4bf466c87fb10ba07ea02bc035000e006c3d980f70002022430b80610ba2097c00f8a3d1a323a7c3f78f4b18da2bd45b28bad0b660b6c3b9889b0a0e1d1c3284035803a00d44e9807301661c0439982ab00ae1e3a059c0730036001c059841f0002022c07b90171a322bd451f8ffd147633e4294812f004e00d400e84a90ad6141c39992f510121c6405c40b380e6009c01a801d016a02cc04340b58e66274c6b491b1098225146428755182502ce003801b000203dc03990171a322bd429482cb1d3e2eb451d8cf9147a31b47a5812f0f661c64059856b0732415c24983530862378c2ff8b1d230a22646de861307dd02ce003801b000203dc03990171a322bd429482cb0a0e1d02039c073006a021e00e8e0080e7007401a80070036000404485d1147a28fc68c8e9f1e963ff457a8bad010e12a4039856b0a3614b4340800701ee00043d9880908520e64198889906a2369a039c073006a00744e981da810f00d408580870002006c00385d11d3e2eb468c8af5147a3d2c04482da810f00d40858073800e006c286850700e6124c6f180010ba23a7c5d68089006a03dc00e87b3003e226c64f828a80e70004044801d006a274c5ac8007003603dc2968d58806b001c00d80f70a223afc043801b01ee0004045816b1d3e2eb4032801d006a271c0398a28810f00741848073000e006c288801d000216440594073800e006c288884d01ee0074000808905ce174451e8a3f1a323d2c5da8af500e604bc294903b1a620b2c2ff84930952) (q (ReplayFast.packedGroup 6 0x6c022801d0ec6010426b8007000208a400f851b120600240538033069e10944e28c8306961f9c79140458082001c00f80f70026000429580450e4a015c3a28e7500ca399c90c807f2781019600980450e4a015c3a28e750e861c8c02080070a56012400e803d09ae006c149801f0002189c2308065000e14ac00f80f700021ecc43288d9113611945d78d9b1c7604a45984057802601143928041000e14ac00f80f70002015c7338571243201fc57b93c119b2539473a4057808a1c8c02080070a56012400e803d09ae006c149801f00260004313846100ae1d84032c0650cd626aa02bc0070a56007c00087b30f6a219446c8bfb2c51011602080070a56007c07b80130002011473387b10ae101160208013000e14ac02280570e86012400e803d09ae006c149801f0002189c23080650cd626ca032c01d13a200f426b80070002006c114829310a20754b1a8d0525e2074406d8f570cfd015e00f80f700261ecc4724045800e007c00980010ee235745b58b651c761ed41424041807a006c1499155008201143918f168083006c0ac803d0081011600d803d0526007426b915502b201143a192210a3601248f0933e8093001c00f80130a2234bc0df40458036056401e91550526001c00f801310721dc40368b6b042a38ec3b09221037e478200fc01b003a01143b18089003e252401e801d1ad2072200fc045007a006c2d782930522011400f80130e520124000808b0036015a00fc0130e52007c00380490002022c01e801b003a1dc46ee8b6b16ca38ec68687b510a6083c19f89c52782148c3ef8de280af05ac68c8b650eea1b6c3739366808b00f400d80450112026c07580570e86019404384370f85019600d803d003a130c3e14057813603d407780eb00ae007402289d10092007c003852b0002022c009809f092202ac0b48ddd147634643918cc916ca25e449a80648157049403e409f800e14ac000808b002615cc76f898f15e62bd436d886710d22ed468c86850961026e02480450112015c00e803d13a21f7c00f80070a560004045816b1cce356451d8d19091e12446648b651572138427480870e860192044c01b007a0a4c406823115260554b2b4087803600f4149804900022cfc6ca808700fa2a4c0aa93cf04f2595a03ec01b007a01f43e14087803600f41498fc1043207540e2926280cb004c00e80010ee21dcc4cc89330e4a1ea2022c057003e001c29580490002022c0098729008a35642b9962701ea2bd457b87451a3233640b496230099015e024801f000e14ac000808b0026007440484270f6a015c432826f236e17f45fd9659239a2ebc24e8491025204b407580f51572315c6ea84e9178e0bbc4cd89970e8a23aa00fc03d0036056400f80418aba320200fc01d003e21fc032804080fb006c01e81c7267d019601e801b22aa0a4c0ac801d101a01943a18253018609fc9104065807a006c0ac801d101a004c00f887f07fa455414980490002022c4228b6b1c7605ac0758173049e09646f6870f04fe09f40f190730cfd007e01e801b22aa056400380490002022c009801d0d4e202402b880d013e01f40b591cd003e346442d885d10c22bd43ce808700ca4c02043c01b007a004c00e82531dee133c466805d016901f600d803d0526355c6f240658002202400d803d0526001c045801302d6473400f8a3f1a32327c7fe8af516ca26343b885730e46123cb25405780022024003801300ca13e40288baf0db61b9c686946f26321aaa024c01d007a135c0038001003608a47e0809b02aa013a01ec03d003a01f44de800700ae12a4024801300c2006c00083bb2c661d8c4a48573265a25f203ec0070092047c0094057800e00f400980610002022400d801d045203ac0b58d1916ca01344de87750ee61c8c6448743007a0074009806100020224003801b045203ac0b58d1916ca01344de89491c86443c9f88c431352400a026c84f0025012600080490ba234645b2803d0026018400e87750e461ca4a834049807a006c2ae801300c2001c00e8001009a01244de865f123a1dd43b987230e8632248a888891286033a024c04d000e12a400980610002022400d87291a3e1dd425c8b6b01de03d45338048809b00f400d855d002601840008089000e007411483f701d605ac68c8b650eea1c8c3948fc1137a49846448888807b004c03080010112001c026803d0a5601f42548057241a3b7c5798af50e8a2ed468c868504c101f603e8013000e013401e852b00c20004044801b003a08a4075816b1cce356468c8493093e2d9455c877509ca13a439287c50ea501f6003804d007a14ac0098061056a356c427404d8026001c00085d11a322bd45b2807a807b013400e803d00ae01f44e8817480fb013401e805701ea03bc0098061003601f406e40578026001c0008089070e05aa01ec013000e01840008089003608a401e8fc1147e346401f8ccf176a2bd45b289a70eea1dcc39287451cea389458586bb03d232b424f8c4a809b004c00380610002022400d8729109e2dac71d803d0972214c07782fc807b006c0038001259a08a2014c84d0155004e009803d003600740a040138002015c40480130f66022c01e800701ee32a45d28baf010e3d2c71d8a991a1a144441f816517ee2e64014903b105a11dca1a88a480531cd4003800100ae) (ReplayFast.packedGroup 6 0x61a08cc0010315042e0008410820b000409f410380020a9a080c001052903fe00082ac81f7000420440f7800221ea07ac001082903be000841c81db00044bf40e980022d6a072c00108090386000814a81bf00046b240dd8002329a06bc00113f5033e0008134819300040b640c38002040a050c0010141028e00080a2817300040c240b78002063205ac001031102ae000818e814f000461c409f926e24e4737409b800233dc1b383fb28e502662cb86ef0be1020e041807718ad022e30986350b3202262cb88c6810f2f243ce88eb079d01c625488091a5615ba032c669112e1fc43fe8e5d0e960942009c0012ab20264339916480170004004800b00260a5403280710bb214ac394945c80e300040058065082a04540a3869324550196000800b052a045400980090cd20194295886511362eb466c807080ff0004057891e80e3000439490d900e20524b3940658002002c14a8115002600241fd8147030a0194038c72900e201f633480d880e30004a2e80ae80cb00041fd811500160a540a3818500da004c33487290012146c2938521046a12b4030830716c22dac5b28cc714ce2c540f781f10356060c73f8d53157608b45238a55060a4592017c00129f1002e000800b1d26004c394800900ca43645b189b716be33245b58d0d16c2331c37987490a5a12b472781a318ee143c064811d11be23843ee83ad04062cd2005c00100261ca4004806521b22d8c4db8b5f19922d946748b6b1a1a1bcc08a87490cd2122caf388050d6a00bc5c98b9d112a068c63b885d001501964f48c7f0002045424583fb00ca0a9c16240658e5214b4a2e4057895a018466e402b8002447a009c001055e004c08a96150baa00048cd802b00020abc08a873504b1013600080b106b1004e00489e7002600f6000951c802700244f384ad00262014019c5fd00370004157811507f6007a009c001055e452a004c00100621044004801b0e5200e408a82ad007a004c03f89df0cd200cc4328087011254a4404808d174a2ebc5d38bad198e2ed466c938312de17bc2f8876b0d96262c30d82ef1ba900ce00082ad0822051c6a74013800200f4018801b00721ca400481b9232219a45b58b650722299c6748b15126e24e4019889510ca21844b98013011a21ac0c085f1193e186c6f181b1034a1aea019c01b037219a4004872923222d846638971006200e41c88939126e2d7c6648b6b14ce1d2401e87ab0082461401987ef176e2f1429d88650f3a26740268dd711d606942278070809b10ac0d784690712231a01ec001055a045400d8411007a01fc4f2953c807b006c3948009037246443a4866913ca2d845af803d198e332429d8865102625c445b8e12808b00044b9403383722024009402d9fe21f2c9a2401b8002104401882b9022a00b4019801b009a01fc02289e3095e219402b402d80020ae4208802d13c6447c40c803c805b000408a82b9082200b400f40098002104408a82ad2a7a000415681150062019401c87290012219403e807f13ca021c0449529101202345d78ba7175a2a645da8cd90fd217bc2f881810ed61b2c2cb946f1cea2a04585957705de0bb42e5408980020ab408a82a0810f000420882c480ff000415681150822164c720900108a60eba03ec0010cd20024432803100ca00e4394853b23221d244b98b6b16be458c5338cc9100a1fbc4ce8699133624dc8c28ae1178a145421581a5088e23ac038c1b103d5019600084110572045403286a5223e3a3c1d74065800200240228115057210440188865005a006c02684af00af4b247a8402d8002011443281150572104429d89730d2254a40c7818b175e04948cd8a17078e00b4969404d80020ae420889e11941012624d90f0808b000415c8691212e42748b0404180020782004c001082200c408a82ad0012051c2a58bdd028648ac6a78185210200cc4f2866f114202ec1d583af1c8e0d9416e847b062100260008031001200f46b1866900661ca401c919113ca2d845b58b65198e299c58a8973011a20248b1886b0be2060464f8597176e01040d28b66808316fc463893912d100f600082ad022a10442c98e411faa440c22a8d9e806700042088115055a007e000814b0d22062a00ec0010d4205ba004c01300020ab46028d6313ca002200dc0010d4242b2009c00109a6052c5e08c3919ee0d22007c0010372358c15c8e40801300040a58691212d001e66390ae800300f400d800f0b5e00cc020801d001e004c000801f000e0024045883d1d3e2eb468c8af5147a3d2c07b8e6b05b6123c1718026808300f400d800f0b5e00743b180130002007c004808b107a28f466380f700e2157444689c51372370c0198d69126a1ca4426896e801f007c003801b007a0a4c020852b009201140d08a930ec2240c0078561038e4f84091807c801f006c3b08a93007a0a4c11d925d038a03840074045803600f42f6404180020024045801b007a001c00f80f722aa01040198e668083006c01e9155000e007c0048001011620f468c8af503660a4c01990351a322d9451e8cc700261ca4422896d009900ce00d803d0526007c00385112069002600e803d09ae006c1498007003e03dc02285af001200cc7338571243201b457b8125043e085466c8c810db201348f04033803600743b1801f000e144427e4009807a))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac0eb40258012064c11b8101027a04fc09381d10292009439481db109a036404f80ad025a135c027c04f028d027e0048729109a01840f284eb0722258c6b08861013d08de012819303b614b43a48d11108906be093812f069a0bfc0a3413d835e04f2119c87f027e33c20f2c0090e52213403084eb13120e42012c19303b60024426814303ca0a643ab81c90a5608940d281231b5621945d28baf1e9631b450b8d0d004a15b20d2c12d012e43540944025834a123c0a4884d023e08cc0758147005220b41cc803f009e0d5424985ff20322c8c0128312844b05240a2809703c107960a1815703ca048c0a280970252051c0828118828b02ac05b8145028d08864db84ad0df231dc667852d001221344b78971126e22dc70886191d1a06c43a58e290bba2b2a0f2c0090326072429681d790ca02420e4c1570286049c00f81af840a025c0a3419383b6002442680310452052c07f809b028604fc3948039032605247e489e506f2219444d8ba5175e2eb46368cc7142e33644b7876b0e861d144c581e5012e04a428b954c8327026c0a18729027e0024426919116ca33a46d58009109a026c0a1872903b600c409f919116c200e41c8893916ca2c545b58a7b14ce31b47a5874901fe052c1148c0501c227942698221044a01b40d781d71faa10ec0e48193158106be018803901fe06bc0e4422581c202e407581470f760bfca6b8345057a0e6a110c0ff180a2794269814b2505076e00485110062026c0a180390e5204fc07f814b008221340ed81491f92279426983790b12219428d854711362e945d78bad18da285c66c876b0e861d140f28097025207349f041e58172205c0a3863f0c7600fcb3b872c83b70024288809b027e050c020874903b6219410441db80121444018809b027e050c394919116be33245b58a7b14ce2d846368749007203fc0a580410a26142c4268c0501c2279426985890a3607240d781ad036214fc6eb8961179218fc65b85971679072613682710442031c0e480b9049e01b4a4b41c981d6051c31f803f0b3613b204dc0ff0296079406181470252051405b40098012026c0bbc0f5027e0524032c1150391002e16880e92af1002603287290016018c03080090e921dbc5af8cc916ca2c545b58d0d16c2331c296809b005e04fcb10817703b615bc49c848f0926127c0fe8ac100da04a40588d83017a08ac6d88193835a06c41124177813604fc07a92090136002c0179621001204540bb85090a1e04fc032872900c601843a4876f16be33245b28b1516d629ec533852d01ea26740c9806d025202c405e82370d7636c4249822b1b060eb211bc1af035a06c411283ac8327018c05a8125028a05c413882d31afa1f1c8ab4177827e51a204dc0090cd20194005806300c2213c5b28ce91b56054408a8b61198e27ac39480e102ee04040e481110172247404b812901360b7c4b886590cae22cc98d93e1099a34d4495417780ca002c03180090032002c031806500c200244278b6b1a1a14b42b8800900ca122c005809b0fc50196032868f0016277407a8d88810f1a2405880aa80cb055c08a801b10ca0024295800b00c6050c04784a900ca052408f806d03260bc4404952901762ebc5d18ba71532285c6648bb5209a35ac0bb8b0f2ac2069c2f586e30b32021a0c9c1570dfa0bda032c0090016018c08a81570286023c254801b10ca19a4295920d15e22bbc57a8cc719f233246748ca9112e1bf43f887fd02d601b40e580bd046e08e449b89391766253c5868aa12ac20d8450483c318ae0c6c85e819314324bec3588064847325bc4cd872326e108de00d8009022a055c0a1808f0cd2002c031852b241a2bd46748ca90dfa219444b816b039602f43fe8aef199233e42878509046e24dc4a790bd15420d841e142378dfa050c0ab899b0e8644b20b5c14302ae181c08f86712259023e0a9816b025202aa000c001011d08d600084ee8467000439041d78002075a071c00101c508be000829a845300044c1422780021b7a10ec0011aa9086e00091168433000456f420f800223f2088c00102210836000866e841300042d34205800256d2031c00100c5080e000950c83ff0004b0d41fd8002580a0fdc0012bcd07de000963683eb000453841f3800215920f7c0012ab105e6000817883cf0004ad241e5800245820f1c00129f50276000809c83c300040ff41df800254d20edc00121950746000916c839700048b241c9800248aa0e3c0012201070e0008ee4837f00046fe41b7800209d20d3c0012559066e0008ed2831f0004a21418d80024a720c5c001257d06260008d42830f0004a874185800241fa0c1c001252905f600085d882eb000462e417380022e3a0b8c001233504f6000813c82df00048f4416d8002485a0b5c001214d05a6000909a82cf000487441658002418a0b1c001201105860008d2082bf000477f4145800205120aec0011ad90526000814882b70004646415780020aba04ac0010129043e000810e82ab000465c4115800204520a9c0010819054600083fa8297000420b40978002025a057c001015d02c600080b0828f000477a414380021a420a0c0010d1904fe0008692827700040b8413780021912056c001015904d60008f00825f00045d4412d800231ea094c00119ed049e00084008247000420d411f8002) (ReplayFast.packedGroup 6 0x2fc295808916322ed450b8b630ed651bc4c3859711823d1c31a8b9929d902260c080890be1064e004851115e23d620adc009109a1fdc401832524e625bc5f88aab23ae0e52065c00d000a00940078729001214440288055011614ac0a4801f027e21342b68af115ee3d2c6368cc719b225bc49b80cb0326056c3a294e683271444426856d15e23d2c4918af31ffa0ca4078933a82b701b403c884b073218fc1aa872c81970024426800f0e5200342888af1198e25bc49b80251e96248c57b8cd915de33e4636800500a20154045852b003e1fdc4018c6101961dac06ac6db2825032e40187f718c22c843a289870c363d1c31a80cb0c2502fe29580090a221ca442686f30956202c2b68c7315e22bcc45a8cc7017d022e081813f01f6059c0db80c302a901563a4852d2641007e012800f0e520034004851100a2001400f807f01860154381892080ab0024012800f0e5200140068511003e014403f81010292083429584ab032632ca028c0612771007e3a4801927ae040c070820c801b001409f800f0e520094004884d006206e401c8297008203bc0ba8149011a202c08c814503c203ac087805b00ba20cc79c85971ea6007c31d8b2b18da2aac41f800c803f12bc305830d0ed62dac54c8302801b2a445b0911524161daa002c00f0e520094004884d003e01442888055015a20246548ba5175e31b46638a99142e34344b793831272003443282f1286a14ac24e80fd1bae2b0408b8b23000a0bb4309832f07860e0c31d400d804a003c0288009003e01540568809109a32a45d389b70a222e946638729270603544b7893912e23d2c4918bad19b22ebc6868c6d001a03c40f2856d02b6149c4c5807901161dac50288c325690796012800f00a2002400f8055015a20244268ca9174e26dc2888ba5198e1ca49c180d518da3d2c24e84910115056e012800f00a2002400f8055015a20244268ca9174e26dc2888ba5198e1ca49c180d5175e343454c8c6d1e960ccc2b682bf0a4e022a06ac6f30956478a056c101029205040e88421015e071c2e781c500d60f5489c4055801214443948061095207946b04051804a00240078729109a00c401c8041101232a40468ba5175e2e9c5d68cc715322ed466c835d0be21dac2cb874528de01446b58b3d0a7e25ba028c00f0e5200c401c8025001221340208ca9175a33643b5801f0202152c072815b043a08ec4f28c9d0b11007e0128009001e1ca43a4919100a22dac40388091a1a027406a8040801f0094004800f00aa007c0eb80ad0a2214ac255856d15e22bbc5798cc9136e08e44058b93173a082c5628b3516a61d3c1e242398eae05240ab814320960744451825b0cfa08ac0d3c5fb237902b60eb807182ae050c01880c100810156007875702860154038904b13ce1c048de4071801201542888157004a12a4038842105e20742038c02500aa12a40048511001e055c426807119522ebc686856d0a362b6a038c1570286412c4f386fd26f501560128009001e050c4268031008220240568ca9011a21945d28baf174e2a645da89b700aa12bc66686f904162e74607918b0be220a4306872c80ab2784825400f82ae050c0128009001e14442968071003e075c02a84ab0ada2bc45778af31e96331c66489b709e2202c1058b93173a02fc3918b35078a1d0c3c686d9122e478c470882d0c2a20a205fc80b136e2e745c98ffd001221344b789711d3624dc72e8ead05d6445474688690bb62ce202ac07103ae003c29680090a22009442684a91e0a2bc45778af315ee3d2c67c8ccf1ffa2ed44db8923034e01540468cd310161be469985f080ab075c00f815722960744451825b045601b40e596311c521e4405e80bf00aa28141ab8237826635ca115c1710443055c0a1811f03b746740a341a7801e002428880251e0a2bc46638af300e2075c11081a683af055c0a189dd208d069e004884d001e14440128f0515e2331c4b8896f15e63ff466784a900e2007c0ab81432296277499488b704b605c40c9811f00da58c47148e5c832700244268cc712de24dc0128f4b124631b40758147073218ec01f83552071007e0ab814301f6038443f8145003e030c0a3805b00ba38d47e688350cf101c6007852d0012075c0078071007a279c068408b80121444426896f12e24e0c49c8ac11aa62c845d8800d01e2022a068c1432a2d031e10d860680e3003c29680090a2200940ab8143109a12a47828071058e02445788aef15e62bd437e885d10c23d2c6368cc71afe333c6748923142652b45908b0101a21c8c395878d0b562cd43a181b104e209b40638c570c2601d439c863881a3360c004884d12de24e44c380d101e22584115909481a30e6431d80d11be9003e012819301de278c0ba905d13c603bc018800f213e41aa0c9c031004a01040468009109a20246548ba5175e2e8c7a58c6d198e2a6450b8cc906ba02b429d88651ad636640c9892320320c741cc83c3058603c475488290c524e0a0c9c8650a760024426850b0a7e375c08b895f017e1d2c4cd411792c218ec4c096770b36315a056c025001221346548ba7136e2ed45d78a99174a2024018808d02ae050c072801f20a605140618147095e591437c820b1d5e069c01f8331231609041ad860d022d009611b8101004a027e09f8123044900960048193004a)) (q (ReplayFast.packedGroup 6 0x2ed44db835d0f2246ec757814f1231022634495f8808b0014085804513b2027c0dc82970b2639042a58955200101160008031095e00144038089007204441418865113a2e9c5da89b71d5e2464022808d03023d448dd844d029f165c75a41118062001404480390002201c25787491d2a3b2c5b58b6516c6237c5338b15136e2464022808d030207c422786be8113045407f810b13b60224399910302c5027e002810b0112276c15885930062000423c8ee109bd00ae4ab891680030004015809a803b0404345801c8137040404f404b927e239c53c400b82021a2400e4001805600140a4800103ee4cfa000c00500560004024800b10ca012c3d9889b00f6073a025c02b029200140a98101022a02e4094822d1aae066a024c299028644fa000c02b000a01240968293013607dc0519243013600ac0248031001614ac432804b0f66226c5d78d0d000a07dc05186f3100a2e9c4db848f097e15b45ce891709c2143446e8000814704b40a481bf00fe013c0a3833b0b9e01aa04dc02b009200143ab873300a708c40c6404b8292054c08a822e8093002c024852b0126002c01582990eae050c0d280c1053205240a18169023d0126005886500a608a437c80050056052c14b8b2d13b620143d9889b174e26dc0248bb50fd22eb466c8baf142e299c5d28f4b235e0f8c4a68745151a2a043558a5b14a2026c05195c706a6322c1e1804b00120be407887971f39028e48c86d52c75026e29882b680a7002c029852b02a600ac04d811101260a62029c1530056052414b8115017204a4051822d049e344c0d4402b800a00ac02989d10246053a029c053025a00ac091813f020605120a7c13f1b11045e4e8802e80a7014c08b800b0a761d243844117800a00ac091868f1d85033e08a81030155013605881fd02fa084c026402d8ada245c28680ce80032384402800b10ca1ecc44d8ba7176a2e8c6648baf142e2b040678a27161a1c64ab08c1d000217ba015c00b10ca00ac3d98053005a05fc0a7889b174e26dc5da8baf1a1a285c5d28c6d000a1ccc081812d0a763d6428381c303261d0c3a58e01028605c440292c30fa21e340e3938916161b6401f8b35022e165c35b93f3183a1f5c487419380a600ac00588650f6600b40bf814f11362ebc6868f590a0e236421e8ba7176a2e8c664853b2b7611a49c48d39161a20142528eb1120a30742cb8b3482ff1ecc4328749013a4bf4af9890511b1053e01684f0805700b4081812d0016219429d8153022a018c05c8125029e201444e8baf142e0f1c1a8802a829f054c016812d022a018c002800b00a614ec04389ed16a2585c59983af0c96123c27089a5069900b6005886500a6001401687b30326055c399817f0136053a0c9c74900c24bf20bfc02d0f66014c0058005054612b446c41698d12051c08785cf045622bc3d091ca805b014c00588650a7600b40b4874900c2562c098877325fa1fbc3fd8b6b16be1ee43ce8d0d199217fc5118eea82d3026c00281570e66053e4e9814e813712b404d402d80a6002c432853b010e1d24030958b0ee64bf40498b5f0fc21ee4664802c810f04540a98157010d056e155814302d104c603085ac813720142fe4053800a052c04d805313b23c5204dc14b000a026c26989d502c5026e005809b02861d24432803100721dcc5af8cc9268a14ec5b58a7b02b62d9458a8ce9142e08a4104814b11ba238440287e9112a1f843dc8a9b00561e7462b8351140e04c20adc1332b8904c609882f90795053e0a1904481bf1aec12e81ea80a706e41bb400b8466002c0028053050604040e4812703a2037c03d869500f652a43d9889b00c21fbc3fd813d0a8a264c3ce946f02721c942ff87750a0e344203dcbaf175a343466c807a827b01843d9877325fa2dac42e8c9f1a1a1e744d392a30c85037e0808159024e04b406f81f7028e013c77486ad184d04760d681ea814f00146eb867480a707243a4800b0f66049c029852d014e027403087730b5a4bf49bb8b6b091e124c24f885d1a1a15c42838de3230a050405881ae814f14b43a48b5125be040c0e886f3100a4dda029c1c90e92002c3d98005006200e411480ff180a1dcc4ea8b6b16ca20145338ce9162a1fa444a885b10ba2184053806d025246ecae980bd0b2e16648bc8c61148e315c0d681e900a61aea053c0ff01c2049c05c814705fe468c7688fd48017047408a8127184a3f143d283010016038413b80a71c6a0d9437540a782520d9c070812704ee3254053411d822a317c09381151f8a30943d28301023a04540968103041e0b4c0f1411d823a14b404981c8823b0474093813d01c23f545e084c502fd04f6093885b0432000c8d180e1185e04a47e08bc1184a51d43d2411d839200141418749006246bc11440f3872a03e416640cf91ba2b0408e8b0d0b323072065c1a1041d02fe53a891681130ac4a36402582ae04f2007c157001d007e0788355073100760ef814f1526072c08780aa801f1a2400e81df021e4d6a006c9231732002403a80f2801327e451980ce800b0094004884d001e1ca4002800d0a22014400f80550116032c24e84910326331c4b780890db61b9c59e4089801a0094065849d09220024426800f0e52144400f800500a2015404580fd02b6064c663896f1272375c5dd8b23158225c47a5892318da) (q (ReplayFast.packedGroup 6 0x7400080050952023403080330a56006495d85731dbe045c5788aef15e62bdc3a28f4b19f2333c7fe8bb519b207c40c087750e4a51bc62683330fee22fc0044033803a00140198045006f04fc07d887f1e8900ce070802d0056018400084a9001a00740028151022e07ec95d891d020204543b9877501721d0c39180bb01ba096402c95de801b00740028033001a1c0c0578036801b014c0808033003a096c0b8800513a205040248743127608c46ab85cd0e3635ba004c0610952016c00482eb05da0c8418d86bb03e238940ca93dd032e4064078839280130f0c1e48355001a0e14004405b89521434283805b0642385c35d405b87860f241aa838100130cac040807500110126000802b005a012429581d880a700040158019005900ce0248033005a00ac0008045084205fc0df4049806600b400e8005044e011404e819c808b00b43d98001005612a4030807b074223e444d8a13027a264c09c4033828200b4015801d0002018c254806102620524080811503be047c0a881cb0a5608b46b08723033500b6015801d00020014024852d005a00cc700920d15ea33a401181d680730d5c3e68398806700b40158005003a274c000802f00c620242548032805b001400e82a2805700740008005006205d44ea80411012023401587b319522e945d78ba3174e2eb47a58a671532285c6648bb519b20d7401680390fd206042f885ef01fe05942cb88652baa35ac022848f0b1a146c7a3955f001240640788397062e0f0a022c0010062007400289d5007205946b595d510ca0d743d9904d181e01143a28c4b1c4a07b2022c01d000a27540b28031007200043b5862f1d0e2914805402d93aa0ac40a195f88057010400e817500620014015803900022024002801d13aa042c83695d502c900ae08589d50562050c8358e371d06327200ec09f0202024c00e8045000a052409f806b020e07dc015874327c20a3c92e828902aa15840ae8479275500ae049809f020201ac083817d0002202c02986f3027e0524022801d0a5612ac095802b00b62464016856d15e22bcc57b8f4b1ffa33642d480a7057e4f0c45e806d1d1a212c3e6839c805b014c03586f300020114255880b003a024c04f8101020e05f4295812b0056016c48b88dd1232001428685072712375c5868b4d17762dac5b28d0d162a00b460e87990b2e2322015c12b0126027c080806b020e05f4000880b00a61bcc022801d0a5612ac00288df173a02fc0158bd710ce34342b6850d0a0e3e52095c093013e0404035810702fa000440580530de6011400e852b0956001421782eb11c2245c05f802b17ae219c4348a99065a0b0c4a541078002202c02986f3008a007429584ab011a51747178e851dbe1c9457987451ffa06ea035c093027e027c0a48101003a00040028107015e01fc0fb81c70b9e01ac0958795061e39fc23d93aa825704fc43b919c814f0114000801d095600140538eb506a61fac7ff410780a6027c0498101040604d43a28045000200742958e8515ee33645798ccf15de33245788f4b00c204fc0a484ab28ba25343918107158a2954095963b0322313406b81cb023e03ac0a3839d0726057c3e687eb06a6216c0d4412b808a014c000801d0a563a1457989b700c212ac002842b11c204ac0c48912826b01140298001003a14ac742871715ed041e0298725008a000400e852b1d0a2bcc4db80610956001428681cf11c204aca268913100206d475a4093808a0004255814f0039017603f80ad0229016e5eb8bd51a1a33642b68b4d2711007600e809f0202014c022809301f61bcc0ac8001095604fc43f80b703c2016c02e81351dee3b7a049c001003a202c02986f3013e056402284ab012605e46548baf174e2eb46868bb5136e336448b8b9d11c223740e081070ada4e245868b4d28de165c60e410780a6027c00e809303820004405804509561bcc0ac817919522e9c4db891711c22e745d68cd9175e2a642908991169a2a3456082bf27860cb403c810683830a4c08a81c102aa455470e401d83c603ec04f801c83c7027c0228001012602bc05681c1822a061a049c0530002201c022809f09560014030846d012604ac7828521071e01ec34a409f80a6011400081c123da2bdc66c8d4b013d06264008eb4813f00040228053013e12ac00c85ad0db2040c345821b0311073e00080450956143428380a68383014c022852d0002027c74c874909560db43798ede813f014c022852d00022d447424053800a055c04f8053040d069610b80d702a9014e04f81a5000a1ccc3ab80530286055c06041a5813e00143998157008a000400581a5084206de118819a834b0014399809f034906be0ab8777253d06960ac800b02ae297c1fa857b07b208840c9c61f0395027e002873302ae06940c98865013d06a60028e11166a2f344cb4193800a1ccc0ab8193034b1a3c4eb93c88327011400d80010a5a1ecc16341698dda165c61f86b70c7d053e40385fc822310b449f409f800201142968807095646fa022c005013e011407789d903720a5c0b18e412002115481a40458062027c01c8045000212bc00288070f66227c5d78ba715322ed44db8eaf12320104046818106ba053c8dd409f813e1a3c077800513b6362204fc0450f6600044038005006212bc0e0808d0df232a45d78ba71532) (ReplayFast.packedGroup 6 0x2342f78b19176a299c54c8ba701a632a2015c0010016216c0a1816f05321c3c89d401b80020114008c00102ae00444e787550286436a008c1570056004400d91ed15ea33a4034842100d7008c0e8406980020044015801b23da2bcc5da8ffd199e002c42f8143095a055c034914b138201ac36c937a80d700048f68af3136e3ff4667852910be218c40384ad1efa4a1c48c89171b7a2b4445b8a8314a22efc55b8081033e0b3c0f5845d036223b2034c8070df202340c08ab6803700040158011100e006c09b85bd00d21be40468201108101a6000813701c2050c3aa81570016216c11085fb2259016e55c844708923aaa008c00102ae1d540a1805b002214444e0949c8023055c0e4814300b61ecc015852925be2bd46748011113d003e00782cc80430ea407c8961033e0472008c001001607240ab802b0286016c3d98cdf22962704058852925be2bc47a5801f15e6333c5778d7f18da217c256885b0ff220ac010822b169e05ac08f80110db2049462b806f035a1d346c581ea80b704540474053898e008a025c00101ea3dba005c00b005700040a1802a807b05cc0f74039825204ec76c40338ab60732015c157010900a600082d305aa0b449ad888908e9002e000800b138200a4347805280530004014800b138200f4012c0011382012439981570eaa09943c7400b800200941598033004a00ac014800b0072012c210806b022a3eb201cc001004a0112019c025005600a40058123024e054c33488050a22225c5d28baf174e3d2c6868bb5136e007c019800100d61d741188735030655ba019c0010d0e201425686f90fd215b435a851d1bae378c5608bc91a8e020c2e1923c805b00043ae8299028600b40aa80951eb50096000802b0052002c01284ab006603d407d884d0a2214a42b68af115e63d2c6678ffd136e248c00f862b0df20234b1889f080670094015800b00662ebc6868038807f19ec01f806d02aa0cc40738198807f071c425806918c500a600080291382055c0444037800219b2016c14902ba0a3c0e28fc08053000401486ff05561a2401b402980021a2401f904b1396002c015802d0052108408a805a80f7146c00081490c0201c60e5811e80b71a240ab81490af6064c08f4029800215740ac8028807f00040ab802d0056002c01c8af519d200cc4e5914a807347b492a8150805b00b427840378eaa44b2016c00b024600b4012802b095a002c0a985110ada146c0a4802980021a24825875d035e46f2012c02b0016054c0918fdf024d00863348511003e12b40758147007200a401f945b10561b6462b800f802e00840f8400b800200ac01289c1139619a402d800b100a22545d78d0d006e003c025925500d60a6417281610f021e0c0d2406b800237cc0bd404b895620143348895175e343454c8ba51e96012c0468511003e35ac307851d0ad900de02d803680bf04240c5400b8016016e000802b004a272c007852913820244000802b004a272c007852900b620144e08669112a2ebc68692df02b5016e0008025139600ac007852902ae270434481df11b62ebc68692df0dfe02bc06780ab0a220754247856c801f000401289c1139619a4015800f100a22545d78d0d0392495400d4055800205642ae8129046a051c08a82ff24c20fac441837a80a7055c3998c3280930004399818e807b00ac3998048804b0094399803c8093201444e8ba7136e12b437c8ae6807b00044564025804a00f45ba802b00662ebc6869255000200ac57d8049022a07e4025c00100662e9c4db8bb5175e2a6440384ab0df202347a887e903021ad48269115059e0fcc91e4049800201163ae82990aba056494f403d804a00de14c81430449009678a802b006e00944058669112a2ebc6868045003614a4906803c808b00ac334880b094e225201bcf1500560724294866911362ebc68692df007900963448025001e362401585290d1200cc5d78d0d241a074a019c6691b2500963448025010e36247ef802a805b2bd467488da804b1a24012401982860062015c143000201c41588084803b00040a59146803300042a7875d139e0ac4018916700021c4c388805f19790026000854d01ca3902002ca5907520c12000c009000a0004006c1f70065000601580190a5600740048063005a003400080050e9200dc4338869008a2bc45778af71992336439f86db0dce39d45638d01158a186c4ff8bdf17622efc3f588030586290422e88c5022232da022c019006e21a4433802d0e920004015801d0012018c0068eeb2c2e06cc467850d0a0e03f46f189ff01aa1dcc6238180806f00b43a4802b003214ac000801d0012018c0068005006e3bac02a8aef15ee1c9467c8cc919b226744cd873f0db62cd45f18bc7168e0f0c1a9921a806f00b43a4802b003214ac000801d0012018c00680050a1a141c01b8aef15ee33e46648cd9133a266c39f86db0dce2cd40258bc706ae2d1c1e140378056007400480630a0e143401687490032000400696170366233c07e8b0d1bae00dc06a802b003214ac016800d0ee649a45b58b5f142e3324ab087d7133900de5e4802d0e9200ac00c852b000200740048063001a200c3fb831f0f3a0d5c1e18ab5156633645fd873f133a1b6c475403382924cfa00cc00100560074004800d005a001401b81fb0a850026016800d0056)))) (q (q (ReplayFast.packedGroup 6 0x6c25680610ede015c5b08b6b0a36147c292852903ce3d2c6638a671be2204c4b88351117222dcae58ac114fe0084007839a8043002c00481b9003612b400980610041006e00080090033320c09f92ae8013002c000801300c21ecc00c801b001203fc020880501b2227c9bb87290e4a2ebc5d38747003a299c54c89b7166a12bc48b8bc723b9002600580010036006400987b300c203fc01588071a061ca44e180088057006407f801d0056002c00987b300c202a2015c01b00322014114401b803201040058013003600643d9806110120234015803d005a2dac5b28a67153233a458a835d113206042f785f110c646d41d48b0d207a0c8a01ec00b000203fc3918729014900b60058809011a01840098d090f661db4a74802d1066165c47886ab11322ebc5338a99142e0d746258dd703d2098c268402d801620240468061002634243d980f101f200b444c885f11e217c448d8b190c262a6450b8b1d06ba10c44fc852f06a608da016c00b002603e4078808d00c22ebc5d38a6715322ed41ae80990be2312c73b81e88057000400c89c902c9006e00c814b003500660158019100a12b4403803d16d63434b0b802c807b002c0158019100e20143fa802d007a161a016c001028202c4070888d03b604ba00cc001001600ac00987b300321fc43fe84a9007e1d1c0238b6116d62d947a58c6d14ce3434674802d1e0a16ccb0b889b0a0e4e248ca89610575011e0058001003201843ba8723002600bca83403f8002002c254802b0ffa1fc440480130f6601843b981d925fa2d845b585250a523d2c6368a671a1a46540168f05103e20849c48b0112c20e5c1608892805f002c394851100a1006600580010056004c0308019005e381a01ec00b002601845d78bad1a1a33642d98eeb0ee64e243a380cc805f002c3d987290a221dd45b08b65198e33a44b8961d11361eac26c402b8016004c3d980610d2a340c9bb8baf175a1c943a38d0d19b2033435585b30055006600c80259aae0092015d38906fd009600095068033002c00987b300c21ca428887751a06258c5b58b650fde3434674837f067a1e72009c001001600940098e9901ed004e00c80130002270c085811501fe058c7208d572205004e0058025005612bc0308115005e004c01dc00b100e14a461582c71dbe46fc39287e10e8e3b3a009c141002500be005802b004a201c257801900c24aec04695eb0a3e149402d402b800200644de802f0056042c00d402b8002009425481150056050401d8b6b1a1a15ccb0b851b02a222340f78003039500ee000800b0056050400c8115004a26f403087750ee61c8c392874319122204721851b241a2bd467488f9007605447e280e125f21e92015c00b0002006401284a900c24aec48e851b0ee61d0c111401980161ca400c81b900c21dd4012802b008100b6005806100ea56c2015cb6519d2238a00cc00b004a12a400c80f500563a641838b6b1a1a068c783800b060e2d8c4db8b65162a2dac5338061011a202c43581f117261fa49438d3c805700640129621005d0066005802509521ca40308669003201443ba8d611a060544284850f16ca247428d8525022a375c67484b510b603840a08003233a00f2012c025005603fc00e402b8016009403080110a5200ac2568115005a517496f8edf0e4a2bd43a38b35024100b6000821080570004008802502a626f408a802b0162050405a8171020a0b4c37a834f074a4d347e3892512e900ae0058001004a26f46b48d57274d00960058729004a00ac0dc807d008100ae0088019027e00040088019190606f2014c0011119009600081530022006c00c89c5005d006e00080ff2081006600580010e5201843ba8b6519d22dac68686690a52226c6b085b311e60cfc431849f1bc6375c4ff8be512820e7a008c02902a603a41d7400b80020044347800b139650ca00bc08123b500460088031002e00640a1814900360094210816d03c1009600080170292050c3ae8011055604b408d81c5038d006e00080110016050c42d801702924284155801b005a0c9c2aa401b9ff201fa00bc011055600c400c85290286006c00b851101a2009425584210ada2bd4674806a804b004427880010022002c00c80d10286006c01880170a2219a415587550a5220144208ba5175e2e9c7a58cc71a1a2ed44db801f0ada1a1c25080250b324ca445a87230e561ef43c682c90db2243c2f885e7008e1b4462a40258cd236f45418dd706a603cc81d401b800227040244017802213c400086690022018c005801902b6054c403803109560aac0a187550a52217c4318ca9174a2ebc5d38c6d153234344db856d1726142428780170b3231dc45a86d90dc224443de878d23de1c8c19888490c6a01e40628dde802f217c6de90bd15060cc41968017059d00660088025002213c4000801b0392201c00880310956006428887b30016216c4208ba5175e3d2c54c8d0d0ada146c3aa814301c200fc09b401b8022034200cc01102a2056a008c0110032000400882990016216c00d8143029242842de802b00d201bc0e885cf0842051c058811e80df1ecc40286f910822e945d38f4b176a179c2f787e90b32023403b8dbd236a25845418aa680d30004005885b002205240a190a10eba0a6408a811f034e00440a18299018200aa022c8070df2) (ReplayFast.packedGroup 6 0x494c00440a79dd60022052d1ed001102865ed8008813f00140b3409da1b2002a04cc0051f15025e000875e812b00044de40938002320a048c0050389023e0028702811b00043b2408980021572043c0011b850216672800a810700140ae4081800a025203ec00502a901ee00089be80f310840044077800a085a03ac005043d01ce00280ae80e300047b3406f800226c2035c0091122002a034c55f00110196002812c80c30014081405f800203b202dce8500110166379800a80af1b9c00540558e4a002a029c6db001501463a3800a809f1494004404b8a3e0022024c0050341011e2558008808b1ca400540438aea0022020c571001100fe2948008807b001405040398ed6002a019c773001500b63b8800a80431444004401f800a000426b812d02920a4c007804f042a4a4c640401980021ecc9b387510b2e2d4c5ab8b0500322e947a58c6d198e007c31a967912dd006647991850d29005e00480050002018c00a8eeb15ea33a400b801924de0024210801d800a040c0e84019800a0024000801500c63bac57a8ce9002e008c00c40178016001401a86d900c604b401988f30d2a1dc40818747002e0504063401780161b9caca4015804200040058005006a1b6444680e100c61dc43a18747002e005400e81410206086c33e401d80161b9c59a802d001215d4467801c802f001409684d70206005c10f40358eea002a017cd57005d0036002800c8063000400282930aba05640c38151030a017c147402f800a003c06b8155020607dc10a9351097d008600280010d3500762b8849d0a3e2b0200bc0050206049c06590cf028d003e00280010b5d002601880058002001400489cd01de50f2004c00b0002003c00e84af00121d8c00282970a9e052414781ab00c2201c01087b3113e01045d78ba7011a299c54c8bb5136e07b400b835d066202642f78917033e11cc3ed86d1148e2ef44764021800200243b18005052e153c0a4828f0216045405c858900b211f40e6401d800200243b180050a9e0a5c0a4828d139208eca4d40058002003c010802f000a19b4005800100721c940078021003a12a400480610f66201c34a93772b2e2e9a002c00b000200e4392801d001205243b1800f09520184046880b000a04fc7b385bd2bc217bc9b38b190d9e51e2002c00b003a003c405808d004212a40308695006a4aec5d78ba70a0e14343c380048073002c000801d001205243b181010b625172010c0090292040408a8177007e1c8c0cd822d0042050403840218016000408a800902ee00fc392800f007a00742548045123a59fc74a401d801600f40078021001204042548061003a00e43d9842103a232a401a92bb175e2e9c283850d0a4600165338bb5000900e600580010e5226f40048038806b014c007402d99ae008a00ec03d00420024080800f003a144401a81d1084200b201ac0010042007428889bd001200d401cc13f190605bc6b49406804300240808115004200e401fc00b001e002408084a900c200d46b0814100f500f6000800902921d8c080855d253d00b6000802c80731c8c0db40358016003c030891d0ee900b66b48763005a044c2aa402d80022714a6240058016003c04684a900120014560402b800226fc07b4021827e012a00ec00b00a2003a00ac00101f64c1a007c0010012003c14b854f0296008400e801480430004086401d801600240078297003a19a40ee8228802b2734596400f8002002401084ad001e00b43b181490202026c00a8b6b16ca343467485730a3611bcaa68153022a04a405c40158002002c007800900c20084256802d0136052474a83070eea253439193670d9e1b34015850d006a148c9618aef15e62bd450e8ccf19d20bcc35d81eb1082161c4b080150fa900d6005850d095a01849c483e507522ebc53380de805704040a98115033600ac05c402d8002002c0078021095a0024030809b281215d45798af515ee333c4db8ce919b2161c4a683a9169e1d4436786cd0d7607ac48980150da900ae11681288043000401080350002002c01980210f6600240a48763020200ac0588141023e03ac0a3810f0b9e48943018677115e216c2ca870f0f7e08c438d898109fe1ca44bb402b8002002c0078021006600243b1806100722524015939b15ea2bdc6748cd90d2a1dd4391803c8057000400580090ec6003c0108033007225243d9802d0e461c9401e8695278e2ebc9b38d0d0d9e1b2c2ba85710a3a00aa01ec001137a443c6b492e48057002c24987b300c200ac6a98ac1174a2ebc5d38a471e96299c5da801f01061782016c00b00c21dd40168b6b0a3a343a01cc00b00c21ca43ba8b6b16ca3434674857527360cfc01540338002048c021402d801601843ba8b6519d223cc01580b31ac100ae47984930bfe01cc6f140218002054c00481490ec6040408a80650172025c094803900664f82009c001024e05642ae8101051a08b411d8054801f0004093800902b215743b1888d234637c4080814701c500260058009001e3a64009401b801621342d18923003e2812009c001190604fc453400f80020024091813f1906003c058825b02e2076c05a400f8002002c0078747002600240dc813f01da14444268729003643647278b610a3e14946639092801f00040058013001206e409f80ed0a2221343948c830246)) (q (ReplayFast.packedGroup 5 0x2014007810100321b3448b848f018201d2013c00f02020454013803f00860394060807680871d840a480cc807f04543b0810100fa08b407693e0805b05245b28ce9005a210401dc14100e602b40658091014500b65b28ce9001e040408a8027100a07fc0a64023802e0004011809d027e05240164023827e005c0a48b6116ca2d8c6368b15136e008c016c0730156032a011c001002e026c02387610292024c09f867b0c1601c42de8101016a016440589190bde22cc036808301a202ec31d8247109a01ec4be40178002005c07080290046004404e802d028201cc3a1867d0b9e032a008cb6519d2004401ac8410d2a05040398061100e0812008cb6519d20384008880701ba227a011c017003f03ec09f80e100c202dc029809e802f000400b8b6b16ca343467480a500ca00740a98061022a031c0b880b8803b029407e80a70166008403f801b827e017a00bc03f0002027400b801b0016161c5d78d0d00b6054c00e401b81ea01340678f06802f000400a8093013a00fc00e8123019e02945788aef1e96331c67c8017003e21344b78971126a22dc01186d90072025c0288085158e006c037806917be04cc27080f31ae5008e000809d00c201cc0a080f10c0d007e000809d006d005e0108036802b002c2c38baf1a1a02a405980fe800300545b08b6b1a1a2d94674800100c6007c00b808f004e02b406180f6802f018c00f8023007500067a580630002005c0308043028201cc0478034808703840308043027e03ec08c80b700a702040a3404381c21ecc02180230082037c075838c802f014c031400180c6029c0738021091e025400087b31136216c07c80ef1a0900560318015002e014e0108024806b03c404c401580a600d400a405380c600840064035803e1d8403180350282023c062802700f2024c07b80db201900d601a805700a6035c016403b82921d8409f80930cf601c401d861f00f900ee0a480cb00ce02ba004c03b00110016002805d0011040e0b4800881470014051404d800a0132045c005011502b60048005015901fe1f28008804f001403f40018002009a07fd389001103f616c800880171fd400540f980022dca07bc005124103ce000917281e3001410d40ef800235a2076c0052765018e002806281d3000446840e7ac2e0022072c00504fd038e00281f681bf00140fa40dd800a05e206cce050015035e000936681ab0b1c00440d3a5560022068c0051095033e74c800a819b001491040cb800a071a063c0050385031600281be81831c1400540bf800a063205dc005030502d6002817c81674b0c00440b180024eb2057c005267d02ae0008cfc8153) (q (ReplayFast.packedGroup 4 0x194039880b00b2011c01e817100da000400480dd00220354654800b01b2013c0258baf174e2f1c5608a99136e02c4226833280030014000800700ca01cc4058059008e00f40b8806d0056003c31780a1163217c2003c005001a000c0308013000e005400c8115002e05c2003c0070026004400580d90d56006c00e8af519d200d200ec0d301fa03fc6eb804b0081006e030811503e500660098019002b00545b58b651a1a33a400e401980c2004c08a811f017205040a98059008e0022009c061000604fc0a2801302e2032400bc04904b1004e002802b027e034401b800f800a001c00f801b014a2bdc66c8af3136e3ff45788c6d008e04fc015809300b2202c06c80331232245c3a180e90cf6182c1f7400780aa0002002c0450001000e39180018002005c08081490ec2003c0148089011a000c045801301ba038c0028ca9004201ac5d28007010d000e04480290ec20544018800300f9003e00b81490002008c013803b0002005c0138023005a201402c884100722ebc5d38a99176a003c036806500fa46ec2f78047017a166c36582410661003e0118001002e009c4208ba7136e2e94636802d00b200e440287b30292003c0238079122e205c366810301ad003e0008017004e00bc01080230002005c0138841174e26dc01680590072) (ReplayFast.packedGroup 0 0x280250006001c03e80010ec208b405f4001800e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700557 : (runProg 6 (evenMask 217) (s700557,get4 s700557 0) p700557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h14 h16 h24 h39 h40 h64 h94 h109 h116 h118
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u78 := (R Z3897 u14 14)
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700557 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2643,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z600,Z3325,Z600,Z600⟩,⟨Z1233,Z3893,Z1233,Z1233⟩,Z1866⟩,⟨⟨Z155,(R u103 Z2827 103),Z155,Z155⟩,⟨Z767,Z3495,Z767,Z767⟩,(R u89 Z1378 89),(R u103 Z2057 103)⟩,⟨⟨(R Z273 u14 14),Z3060,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z969,Z3639,Z969,Z969⟩,(R u89 Z1491 89),Z2268⟩,⟨⟨Z397,Z3222,Z397,Z397⟩,⟨Z1100,Z3783,Z1100,Z1100⟩,Z1649,Z2475⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 Z2694 49),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z618,Z3351,Z618,Z618⟩,Z1249,(R u103 Z1913 103)⟩,⟨⟨Z178,Z2874,Z178,Z178⟩,⟨Z811,Z3525,Z811,Z811⟩,Z1407,Z2074⟩,⟨⟨(R u78 Z293 78),Z3090,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z999,Z3668,Z999,Z999⟩,Z1557,(R u109 Z2326 109)⟩,⟨⟨(R u78 Z496 78),Z3243,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1124,Z3825,Z1124,Z1124⟩,Z1728,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2743,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u78 Z701 78),Z3395,(R u78 Z701 78),(R u78 Z701 78)⟩,(R u25 Z1291 25),Z1955⟩,⟨⟨(R u1 Z199 1),Z2963,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z895,Z3560,Z895,Z895⟩,Z1429,Z2143⟩,⟨⟨Z331,(R (R Z3131 u45 45) u57 57),Z331,Z331⟩,⟨Z1027,Z3724,Z1027,Z1027⟩,Z1582,(R u78 Z2375 78)⟩,⟨⟨(R Z536 u9 9),Z3293,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1169 u24 24),Z3853,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1774,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2792,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z741,Z3434,Z741,Z741⟩,Z1341,(R u103 Z2010 103)⟩,⟨⟨(R u65 Z233 65),Z3006,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z928,Z3602,Z928,Z928⟩,Z1447,Z2231⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3175,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1067 u17 17),Z3759,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1601,(R u109 (R u103 Z2423 103) 109)⟩,⟨⟨Z580,Z3309,Z580,Z580⟩,⟨Z1187,Z3870,Z1187,Z1187⟩,Z1833,(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z604,Z3330,Z604,Z604⟩,⟨Z1237,Z3902,Z1237,Z1237⟩,(R Z1870 u116 116)⟩,⟨⟨Z159,Z2831,Z159,Z159⟩,⟨Z772,Z3501,Z772,Z772⟩,(R u89 Z1382 89),(R u103 Z2061 103)⟩,⟨⟨(R u78 Z281 78),Z3067,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z979,Z3645,Z979,Z979⟩,Z1504,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z402,Z3226,Z402,Z402⟩,⟨Z1104,Z3794,Z1104,Z1104⟩,(R Z1653 u94 94),Z2481⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2705,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z641 u9 9) u14 14) u45 45),Z3363,(R (R (R Z641 u9 9) u14 14) u45 45),(R (R (R Z641 u9 9) u14 14) u45 45)⟩,Z1253,Z1933⟩,⟨⟨Z182,(R (R Z2888 u116 116) u118 118),Z182,Z182⟩,⟨(R u78 Z815 78),Z3533,(R u78 Z815 78),(R u78 Z815 78)⟩,Z1411,(R u41 Z2085 41)⟩,⟨⟨Z303,(R Z3099 u116 116),Z303,Z303⟩,⟨Z1009,Z3677,Z1009,Z1009⟩,Z1561,Z2343⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3250,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,⟨(R Z1144 u118 118),Z3829,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1732,(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2747,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u78 Z708 78),Z3413,(R u78 Z708 78),(R u78 Z708 78)⟩,(R u25 Z1295 25),(R Z1971 u118 118)⟩,⟨⟨(R u1 Z206 1),(R Z2971 u57 57),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z902,Z3572,Z902,Z902⟩,Z1433,(R u41 Z2174 41)⟩,⟨⟨(R u103 Z335 103),(R u109 Z3139 109),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1038 u116 116),Z3743,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1586,Z2392⟩,⟨⟨Z546,Z3297,Z546,Z546⟩,⟨(R Z1173 u24 24),Z3857,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1789 u33 33),(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2805,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z745 u16 16),Z3441,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u25 Z1345 25),(R u103 Z2016 103)⟩,⟨⟨Z244,(R Z3020 u57 57),Z244,Z244⟩,⟨Z936,Z3611,Z936,Z936⟩,(R u25 Z1454 25),Z2235⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z3179 u64 64),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1072,Z3763,Z1072,Z1072⟩,Z1607,Z2436⟩,⟨⟨(R Z587 u16 16),Z3313,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1193,Z3875,Z1193,Z1193⟩,(R Z1840 u40 40),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2652,Z35,Z35⟩,⟨Z608,Z3334,Z608,Z608⟩,⟨Z1241,Z3908,Z1241,Z1241⟩,(R (R (R Z1893 u33 33) u39 39) u45 45)⟩,⟨⟨Z163,Z2840,Z163,Z163⟩,⟨Z776,Z3509,Z776,Z776⟩,Z1399,(R u103 Z2065 103)⟩,⟨⟨Z285,(R Z3074 u64 64),Z285,Z285⟩,⟨(R Z986 u81 81),Z3653,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1515,(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z459,Z3230,Z459,Z459⟩,⟨Z1115,Z3803,Z1115,Z1115⟩,Z1657,Z2485⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2724 113),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u109 (R u78 Z648 78) 109),Z3384,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1943⟩,⟨⟨Z186,(R (R Z2892 u116 116) u118 118),Z186,Z186⟩,⟨(R u78 Z819 78),Z3539,(R u78 Z819 78),(R u78 Z819 78)⟩,Z1415,(R u41 Z2120 41)⟩,⟨⟨Z314,(R Z3103 u116 116),Z314,Z314⟩,⟨(R Z1014 u24 24),Z3701,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1568,(R u109 Z2357 109)⟩,⟨⟨Z519,Z3258,Z519,Z519⟩,⟨Z1148,Z3842,Z1148,Z1148⟩,Z1751,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2751,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u78 Z719 78),Z3420,(R u78 Z719 78),(R u78 Z719 78)⟩,Z1314,(R Z1975 u118 118)⟩,⟨⟨(R u1 Z213 1),Z2990,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z920,Z3579,Z920,Z920⟩,Z1437,(R u41 Z2184 41)⟩,⟨⟨(R u103 Z342 103),(R Z3153 u121 121),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1042,Z3749,Z1042,Z1042⟩,Z1593,(R (R Z2408 u39 39) u45 45)⟩,⟨⟨Z565,Z3301,Z565,Z565⟩,⟨Z1177,Z3861,Z1177,Z1177⟩,Z1801,(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z147,(R u103 Z2816 103),Z147,Z147⟩,⟨(R Z749 u16 16),Z3449,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u25 Z1355 25),(R u103 Z2021 103)⟩,⟨⟨Z257,Z3032,Z257,Z257⟩,⟨Z944,Z3615,Z944,Z944⟩,(R u25 Z1464 25),Z2239⟩,⟨⟨Z386,(R Z3184 u64 64),Z386,Z386⟩,⟨Z1082,Z3769,Z1082,Z1082⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z591 u16 16),Z3317,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1198,Z3879,Z1198,Z1198⟩,(R Z1844 u40 40),Z2635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2687 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z614,Z3340,Z614,Z614⟩,⟨Z1245,Z3915,Z1245,Z1245⟩,(R u103 Z1901 103)⟩,⟨⟨Z174,(R (R Z2863 u24 24) u40 40),Z174,Z174⟩,⟨(R u78 Z807 78),Z3515,(R u78 Z807 78),(R u78 Z807 78)⟩,Z1403,Z2070⟩,⟨⟨Z289,(R Z3078 u64 64),Z289,Z289⟩,⟨Z992,Z3660,Z992,Z992⟩,(R Z1525 u14 14),(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨(R (R Z480 u9 9) u14 14),(R Z3234 u64 64),(R (R Z480 u9 9) u14 14),(R (R Z480 u9 9) u14 14)⟩,⟨(R Z1119 u24 24),Z3821,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1724,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2736,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z658,Z3390,Z658,Z658⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1947 u40 40)⟩,⟨⟨Z190,Z2959,Z190,Z190⟩,⟨Z823,Z3553,Z823,Z823⟩,Z1425,(R u41 Z2124 41)⟩,⟨⟨(R Z326 u39 39),Z3109,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1018,Z3708,Z1018,Z1018⟩,Z1572,(R u109 (R u78 Z2365 78) 109)⟩,⟨⟨Z530,Z3262,Z530,Z530⟩,⟨Z1165,Z3848,Z1165,Z1165⟩,(R (R Z1762 u97 97) u106 106),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u78 Z723 78) u94 94),Z3428,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,(R u89 Z1322 89),(R u103 Z2006 103)⟩,⟨⟨(R u65 Z226 65),(R (R Z2997 u106 106) u121 121),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z924,Z3587,Z924,Z924⟩,Z1441,Z2223⟩,⟨⟨(R u103 Z346 103),Z3165,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1051,Z3755,Z1051,Z1051⟩,Z1597,(R u103 Z2416 103)⟩,⟨⟨Z573,Z3305,Z573,Z573⟩,⟨Z1183,Z3865,Z1183,Z1183⟩,Z1822,(R u49 Z2590 49)⟩⟩,⟨⟨⟨Z151,Z2820,Z151,Z151⟩,⟨Z761,Z3465,Z761,Z761⟩,(R u89 Z1368 89),(R u103 Z2026 103)⟩,⟨⟨Z266,(R (R Z3048 u107 107) u121 121),Z266,Z266⟩,⟨(R Z960 u17 17),Z3619,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u89 Z1484 89),Z2243⟩,⟨⟨Z392,(R (R Z3208 u94 94) u118 118),Z392,Z392⟩,⟨(R Z1091 u81 81),Z3775,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1639,Z2469⟩,⟨⟨Z595,Z3321,Z595,Z595⟩,⟨Z1229,Z3883,Z1229,Z1229⟩,Z1851,Z2639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z601,Z3326,Z601,Z601⟩,⟨Z1234,Z3896,Z1234,Z1234⟩,(R Z1867 u116 116)⟩,⟨⟨Z156,Z2828,Z156,Z156⟩,⟨Z768,Z3496,Z768,Z768⟩,(R u89 Z1379 89),(R u103 Z2058 103)⟩,⟨⟨(R u78 Z275 78),Z3061,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z970,Z3641,Z970,Z970⟩,(R u89 Z1492 89),Z2269⟩,⟨⟨Z398,Z3223,Z398,Z398⟩,⟨Z1101,Z3787,Z1101,Z1101⟩,Z1650,Z2478⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2698 49),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z632,Z3352,Z632,Z632⟩,Z1250,Z1924⟩,⟨⟨Z179,Z2875,Z179,Z179⟩,⟨Z812,Z3528,Z812,Z812⟩,Z1408,Z2075⟩,⟨⟨Z296,Z3091,Z296,Z296⟩,⟨Z1003,Z3670,Z1003,Z1003⟩,Z1558,Z2329⟩,⟨⟨(R u78 Z497 78),Z3244,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1127,Z3826,Z1127,Z1127⟩,Z1729,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2744,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u78 Z702 78),Z3397,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u25 Z1292 25),Z1957⟩,⟨⟨(R u1 Z200 1),Z2965,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z896,Z3561,Z896,Z896⟩,Z1430,(R u41 Z2171 41)⟩,⟨⟨Z332,Z3133,Z332,Z332⟩,⟨Z1032,Z3726,Z1032,Z1032⟩,Z1583,Z2382⟩,⟨⟨(R Z538 u9 9),Z3294,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R Z1170 u24 24),Z3854,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1775,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z742,Z3436,Z742,Z742⟩,(R u25 Z1342 25),(R u103 Z2011 103)⟩,⟨⟨(R u65 Z237 65),Z3007,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z929,Z3603,Z929,Z929⟩,(R u25 Z1448 25),Z2232⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3176,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1068 u17 17),Z3760,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1602,(R u109 Z2424 109)⟩,⟨⟨Z581,Z3310,Z581,Z581⟩,⟨Z1189,Z3871,Z1189,Z1189⟩,Z1834,(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2648,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z605,Z3331,Z605,Z605⟩,⟨Z1238,Z3903,Z1238,Z1238⟩,Z1871⟩,⟨⟨Z160,(R u103 Z2832 103),Z160,Z160⟩,⟨Z773,Z3503,Z773,Z773⟩,(R u89 Z1383 89),(R u103 Z2062 103)⟩,⟨⟨(R u78 Z282 78),Z3068,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z980,Z3647,Z980,Z980⟩,Z1509,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z403,Z3227,Z403,Z403⟩,⟨Z1105,Z3799,Z1105,Z1105⟩,(R Z1654 u94 94),Z2482⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2718 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z643 u9 9) u14 14) u45 45),Z3372,(R (R (R Z643 u9 9) u14 14) u45 45),(R (R (R Z643 u9 9) u14 14) u45 45)⟩,(R u25 Z1256 25),Z1934⟩,⟨⟨Z183,(R (R Z2889 u116 116) u118 118),Z183,Z183⟩,⟨(R u78 Z816 78),Z3534,(R u78 Z816 78),(R u78 Z816 78)⟩,Z1412,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z305,(R Z3100 u116 116),Z305,Z305⟩,⟨(R Z1010 u24 24),Z3679,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1562,Z2346⟩,⟨⟨Z512,Z3252,Z512,Z512⟩,⟨(R (R Z1145 u94 94) u118 118),Z3830,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,(R Z1736 u33 33),(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2748,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u78 Z712 78),Z3415,(R u78 Z712 78),(R u78 Z712 78)⟩,(R u25 Z1296 25),Z1972⟩,⟨⟨(R u1 Z207 1),Z2983,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z904 u17 17),Z3575,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1434,(R u41 Z2181 41)⟩,⟨⟨(R u103 Z336 103),(R u109 Z3141 109),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1039 u116 116),Z3745,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1587,Z2401⟩,⟨⟨Z555,Z3298,Z555,Z555⟩,⟨Z1174,Z3858,Z1174,Z1174⟩,(R (R Z1791 u33 33) u39 39),(R u49 Z2577 49)⟩⟩,⟨⟨⟨Z139,(R Z2808 u39 39),Z139,Z139⟩,⟨(R Z746 u16 16),Z3445,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u25 Z1352 25),(R u103 Z2017 103)⟩,⟨⟨Z247,(R Z3023 u57 57),Z247,Z247⟩,⟨Z941,Z3612,Z941,Z941⟩,(R u25 Z1458 25),Z2236⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z3180 u64 64),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1076,Z3764,Z1076,Z1076⟩,(R (R Z1627 u16 16) u24 24),(R (R Z2456 u40 40) u64 64)⟩,⟨⟨(R Z588 u16 16),Z3314,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1195,Z3876,Z1195,Z1195⟩,(R Z1841 u40 40),(R Z2626 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2681,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z610,Z3335,Z610,Z610⟩,⟨Z1242,Z3910,Z1242,Z1242⟩,(R (R (R Z1897 u33 33) u39 39) u45 45)⟩,⟨⟨Z165,Z2841,Z165,Z165⟩,⟨(R u78 Z804 78),Z3510,(R u78 Z804 78),(R u78 Z804 78)⟩,Z1400,(R u103 Z2066 103)⟩,⟨⟨Z286,(R Z3075 u64 64),Z286,Z286⟩,⟨(R Z988 u81 81),Z3654,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1518,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z473,Z3231,Z473,Z473⟩,⟨(R Z1116 u24 24),Z3806,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z1658 u94 94),Z2486⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2725 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u78 Z652 78),Z3385,(R u78 Z652 78),(R u78 Z652 78)⟩,(R u89 Z1272 89),Z1944⟩,⟨⟨Z187,Z2946,Z187,Z187⟩,⟨Z820,Z3540,Z820,Z820⟩,Z1416,(R u41 Z2121 41)⟩,⟨⟨Z317,(R Z3104 u116 116),Z317,Z317⟩,⟨(R Z1015 u24 24),Z3703,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1569,(R u109 Z2358 109)⟩,⟨⟨Z520,Z3259,Z520,Z520⟩,⟨Z1160,Z3843,Z1160,Z1160⟩,Z1754,(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2752,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u78 Z720 78) u94 94),Z3422,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,(R u89 Z1316 89),(R Z1976 u118 118)⟩,⟨⟨Z218,(R (R Z2993 u106 106) u121 121),Z218,Z218⟩,⟨Z921,Z3581,Z921,Z921⟩,Z1438,(R u41 Z2185 41)⟩,⟨⟨Z343,Z3158,Z343,Z343⟩,⟨Z1044,Z3752,Z1044,Z1044⟩,Z1594,(R u109 (R u103 Z2410 103) 109)⟩,⟨⟨Z567,Z3302,Z567,Z567⟩,⟨Z1178,Z3862,Z1178,Z1178⟩,(R (R Z1815 u97 97) u107 107),(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z148,Z2817,Z148,Z148⟩,⟨Z750,Z3460,Z750,Z750⟩,(R u25 Z1356 25),(R u103 Z2022 103)⟩,⟨⟨Z259,Z3034,Z259,Z259⟩,⟨Z953,Z3616,Z953,Z953⟩,(R u25 Z1465 25),Z2240⟩,⟨⟨Z387,Z3185,Z387,Z387⟩,⟨Z1083,Z3771,Z1083,Z1083⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z592,Z3318,Z592,Z592⟩,⟨Z1199,Z3880,Z1199,Z1199⟩,Z1845,Z2636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2688 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z615,Z3341,Z615,Z615⟩,⟨Z1246,Z3916,Z1246,Z1246⟩,(R u109 Z1905 109)⟩,⟨⟨Z175,(R (R (R Z2864 u24 24) u40 40) u64 64),Z175,Z175⟩,⟨Z808,Z3521,Z808,Z808⟩,Z1404,Z2071⟩,⟨⟨(R u78 Z290 78),Z3079,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z993,Z3663,Z993,Z993⟩,Z1553,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨(R (R Z481 u9 9) u14 14),(R Z3235 u64 64),(R (R Z481 u9 9) u14 14),(R (R Z481 u9 9) u14 14)⟩,⟨Z1120,Z3822,Z1120,Z1120⟩,Z1725,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u109 Z660 109),Z3392,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1288,(R Z1948 u40 40)⟩,⟨⟨Z191,Z2960,Z191,Z191⟩,⟨Z828,Z3555,Z828,Z828⟩,Z1426,(R u41 Z2125 41)⟩,⟨⟨Z328,Z3114,Z328,Z328⟩,⟨Z1020,Z3716,Z1020,Z1020⟩,Z1573,Z2369⟩,⟨⟨Z531,Z3263,Z531,Z531⟩,⟨Z1166,Z3849,Z1166,Z1166⟩,(R (R Z1763 u97 97) u106 106),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2787,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z724,Z3430,Z724,Z724⟩,(R u89 Z1323 89),(R u103 Z2007 103)⟩,⟨⟨(R u65 Z227 65),Z2999,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z925,Z3591,Z925,Z925⟩,Z1442,Z2228⟩,⟨⟨Z347,Z3166,Z347,Z347⟩,⟨Z1052,Z3756,Z1052,Z1052⟩,Z1598,(R u103 Z2417 103)⟩,⟨⟨Z574,Z3306,Z574,Z574⟩,⟨Z1184,Z3866,Z1184,Z1184⟩,Z1827,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z152,(R u103 Z2821 103),Z152,Z152⟩,⟨Z762,Z3467,Z762,Z762⟩,(R u89 Z1369 89),(R u103 Z2027 103)⟩,⟨⟨(R Z268 u14 14),(R (R Z3049 u107 107) u121 121),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z962 u17 17),Z3620,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u89 Z1485 89),Z2247⟩,⟨⟨Z393,(R (R Z3209 u94 94) u118 118),Z393,Z393⟩,⟨(R Z1093 u81 81),Z3776,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1640,Z2472⟩,⟨⟨Z596,Z3322,Z596,Z596⟩,⟨Z1230,Z3884,Z1230,Z1230⟩,Z1853,Z2640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z602,Z3327,Z602,Z602⟩,⟨Z1235,Z3898,Z1235,Z1235⟩,(R Z1868 u116 116)⟩,⟨⟨Z157,(R u103 Z2829 103),Z157,Z157⟩,⟨Z769,Z3498,Z769,Z769⟩,(R u89 Z1380 89),(R u103 Z2059 103)⟩,⟨⟨Z276,Z3062,Z276,Z276⟩,⟨Z971,Z3642,Z971,Z971⟩,(R Z1497 u94 94),(R (R Z2270 u106 106) u107 107)⟩,⟨⟨Z400,Z3224,Z400,Z400⟩,⟨Z1102,Z3792,Z1102,Z1102⟩,Z1651,Z2479⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u49 Z2699 49),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z639 u9 9) u14 14),Z3355,(R (R Z639 u9 9) u14 14),(R (R Z639 u9 9) u14 14)⟩,Z1251,Z1929⟩,⟨⟨Z180,Z2886,Z180,Z180⟩,⟨Z813,Z3530,Z813,Z813⟩,Z1409,Z2076⟩,⟨⟨Z300,Z3094,Z300,Z300⟩,⟨Z1004,Z3672,Z1004,Z1004⟩,Z1559,Z2340⟩,⟨⟨Z499,Z3246,Z499,Z499⟩,⟨(R Z1142 u94 94),Z3827,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1730,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2745,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u78 Z704 78),Z3399,(R u78 Z704 78),(R u78 Z704 78)⟩,(R u25 Z1293 25),Z1963⟩,⟨⟨(R u1 Z201 1),(R Z2969 u57 57),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z898,Z3564,Z898,Z898⟩,Z1431,(R u41 Z2172 41)⟩,⟨⟨(R u103 Z333 103),(R u109 Z3134 109),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1036,Z3729,Z1036,Z1036⟩,Z1584,Z2388⟩,⟨⟨Z543,Z3295,Z543,Z543⟩,⟨(R Z1171 u24 24),Z3855,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R Z1786 u33 33) u39 39),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2796,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z743,Z3437,Z743,Z743⟩,(R u25 Z1343 25),(R u103 Z2013 103)⟩,⟨⟨(R u65 Z238 65),Z3017,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z933 u81 81),Z3604,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u25 Z1452 25),Z2233⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3177,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1070,Z3761,Z1070,Z1070⟩,Z1605,(R u103 Z2428 103)⟩,⟨⟨Z585,Z3311,Z585,Z585⟩,⟨Z1191,Z3872,Z1191,Z1191⟩,Z1838,(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2650,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z606,Z3332,Z606,Z606⟩,⟨Z1239,Z3904,Z1239,Z1239⟩,Z1881⟩,⟨⟨Z161,(R u103 Z2833 103),Z161,Z161⟩,⟨Z774,Z3505,Z774,Z774⟩,Z1392,(R u103 Z2063 103)⟩,⟨⟨Z283,Z3072,Z283,Z283⟩,⟨Z981,Z3649,Z981,Z981⟩,Z1511,(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z404,Z3228,Z404,Z404⟩,⟨Z1112,Z3800,Z1112,Z1112⟩,(R Z1655 u94 94),Z2483⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2719 113),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u78 Z646 78),Z3375,(R u78 Z646 78),(R u78 Z646 78)⟩,(R u25 Z1257 25),Z1941⟩,⟨⟨Z184,(R Z2890 u118 118),Z184,Z184⟩,⟨(R u78 Z817 78),Z3536,(R u78 Z817 78),(R u78 Z817 78)⟩,Z1413,(R u41 Z2118 41)⟩,⟨⟨Z306,Z3101,Z306,Z306⟩,⟨(R Z1011 u24 24),Z3697,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1563,(R (R Z2352 u14 14) u45 45)⟩,⟨⟨Z517,Z3255,Z517,Z517⟩,⟨(R (R Z1146 u94 94) u118 118),Z3831,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R Z1737 u33 33),(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2749,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u78 Z715 78),Z3417,(R u78 Z715 78),(R u78 Z715 78)⟩,(R u25 Z1297 25),(R Z1973 u118 118)⟩,⟨⟨(R u1 Z211 1),Z2985,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z907 u17 17),Z3577,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1435,(R u41 Z2182 41)⟩,⟨⟨Z340,(R u109 Z3145 109),Z340,Z340⟩,⟨(R Z1040 u116 116),Z3746,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1588,(R (R Z2403 u39 39) u45 45)⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3299,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,⟨Z1175,Z3859,Z1175,Z1175⟩,(R u103 Z1797 103),(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z141,(R Z2813 u39 39),Z141,Z141⟩,⟨(R Z747 u16 16),Z3446,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u25 Z1353 25),(R u103 Z2019 103)⟩,⟨⟨Z250,(R Z3025 u57 57),Z250,Z250⟩,⟨Z942,Z3613,Z942,Z942⟩,(R u25 Z1459 25),Z2237⟩,⟨⟨Z382,(R Z3181 u64 64),Z382,Z382⟩,⟨Z1077,Z3765,Z1077,Z1077⟩,(R (R Z1628 u24 24) u64 64),(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z589,Z3315,Z589,Z589⟩,⟨Z1196,Z3877,Z1196,Z1196⟩,Z1842,Z2633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2682 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z612,Z3337,Z612,Z612⟩,⟨Z1243,Z3911,Z1243,Z1243⟩,(R u109 (R u103 Z1899 103) 109)⟩,⟨⟨Z172,(R (R Z2861 u40 40) u64 64),Z172,Z172⟩,⟨(R u78 Z805 78),Z3512,(R u78 Z805 78),(R u78 Z805 78)⟩,Z1401,Z2067⟩,⟨⟨(R u78 Z287 78),Z3076,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z989,Z3656,Z989,Z989⟩,(R Z1521 u14 14),(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z474,(R Z3232 u64 64),Z474,Z474⟩,⟨(R Z1117 u24 24),Z3813,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1712,Z2487⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2726 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u109 (R u78 Z653 78) 109),Z3386,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,(R u89 Z1273 89),(R Z1945 u40 40)⟩,⟨⟨Z188,Z2957,Z188,Z188⟩,⟨Z821,Z3542,Z821,Z821⟩,Z1417,(R u41 Z2122 41)⟩,⟨⟨(R Z322 u39 39),Z3105,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1016,Z3704,Z1016,Z1016⟩,Z1570,(R u109 (R u78 Z2359 78) 109)⟩,⟨⟨Z522,Z3260,Z522,Z522⟩,⟨Z1162,Z3845,Z1162,Z1162⟩,Z1757,(R u49 Z2529 49)⟩⟩,⟨⟨⟨Z113,Z2753,Z113,Z113⟩,⟨(R (R u78 Z721 78) u94 94),Z3424,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,(R u89 Z1317 89),(R u103 Z2004 103)⟩,⟨⟨(R u65 Z221 65),(R (R Z2995 u106 106) u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z922,Z3582,Z922,Z922⟩,Z1439,(R u41 Z2186 41)⟩,⟨⟨(R u103 Z344 103),Z3163,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1045,Z3753,Z1045,Z1045⟩,Z1595,(R u109 Z2411 109)⟩,⟨⟨Z568,Z3303,Z568,Z568⟩,⟨Z1179,Z3863,Z1179,Z1179⟩,Z1818,(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z149,Z2818,Z149,Z149⟩,⟨Z752,Z3463,Z752,Z752⟩,(R u25 Z1357 25),(R u103 Z2024 103)⟩,⟨⟨Z260,Z3043,Z260,Z260⟩,⟨Z954,Z3617,Z954,Z954⟩,(R u25 Z1466 25),Z2241⟩,⟨⟨Z390,(R (R Z3206 u94 94) u118 118),Z390,Z390⟩,⟨Z1084,Z3773,Z1084,Z1084⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z593,Z3319,Z593,Z593⟩,⟨Z1200,Z3881,Z1200,Z1200⟩,Z1846,Z2637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2692 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z616,Z3343,Z616,Z616⟩,Z1247,(R u109 (R u103 Z1911 103) 109)⟩,⟨⟨Z176,(R (R (R Z2865 u24 24) u40 40) u64 64),Z176,Z176⟩,⟨Z809,Z3522,Z809,Z809⟩,Z1405,Z2072⟩,⟨⟨(R u78 Z291 78),Z3081,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z997,Z3665,Z997,Z997⟩,Z1555,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨(R Z483 u9 9),(R Z3236 u64 64),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1121 u24 24),Z3823,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1726,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z87,Z2738,Z87,Z87⟩,⟨(R u78 Z698 78),Z3393,(R u78 Z698 78),(R u78 Z698 78)⟩,(R u25 Z1289 25),Z1949⟩,⟨⟨Z194,Z2961,Z194,Z194⟩,⟨Z883,Z3557,Z883,Z883⟩,Z1427,(R u41 Z2126 41)⟩,⟨⟨Z329,(R (R Z3126 u45 45) u57 57),Z329,Z329⟩,⟨Z1021,Z3719,Z1021,Z1021⟩,Z1579,(R u78 Z2370 78)⟩,⟨⟨(R Z533 u9 9),Z3291,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1167,Z3850,Z1167,Z1167⟩,Z1765,Z2548⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z739,Z3432,Z739,Z739⟩,(R u89 Z1324 89),(R u103 Z2008 103)⟩,⟨⟨(R u65 Z231 65),Z3004,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z926,Z3598,Z926,Z926⟩,Z1443,Z2229⟩,⟨⟨Z353,Z3167,Z353,Z353⟩,⟨Z1056,Z3757,Z1056,Z1056⟩,Z1599,Z2418⟩,⟨⟨Z575,Z3307,Z575,Z575⟩,⟨Z1185,Z3868,Z1185,Z1185⟩,Z1828,Z2600⟩⟩,⟨⟨⟨Z153,Z2822,Z153,Z153⟩,⟨Z763,Z3488,Z763,Z763⟩,(R u89 Z1370 89),(R u103 Z2028 103)⟩,⟨⟨(R Z269 u14 14),(R (R Z3051 u107 107) u121 121),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z967,Z3632,Z967,Z967⟩,(R u89 Z1486 89),Z2266⟩,⟨⟨Z395,(R (R Z3210 u94 94) u118 118),Z395,Z395⟩,⟨(R Z1094 u81 81),Z3778,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1641,Z2473⟩,⟨⟨Z598,Z3323,Z598,Z598⟩,⟨Z1231,Z3885,Z1231,Z1231⟩,Z1855,Z2641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2646,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z603,Z3328,Z603,Z603⟩,⟨Z1236,Z3901,Z1236,Z1236⟩,(R Z1869 u116 116)⟩,⟨⟨Z158,(R u103 Z2830 103),Z158,Z158⟩,⟨Z771,Z3500,Z771,Z771⟩,(R u89 Z1381 89),(R u103 Z2060 103)⟩,⟨⟨Z277,Z3066,Z277,Z277⟩,⟨Z972,Z3644,Z972,Z972⟩,Z1502,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z401,Z3225,Z401,Z401⟩,⟨Z1103,Z3793,Z1103,Z1103⟩,Z1652,Z2480⟩⟩,⟨⟨⟨Z61,(R u49 Z2700 49),Z61,Z61⟩,⟨(R (R (R Z640 u9 9) u14 14) u45 45),Z3357,(R (R (R Z640 u9 9) u14 14) u45 45),(R (R (R Z640 u9 9) u14 14) u45 45)⟩,Z1252,Z1932⟩,⟨⟨Z181,(R (R Z2887 u116 116) u118 118),Z181,Z181⟩,⟨(R u78 Z814 78),Z3531,(R u78 Z814 78),(R u78 Z814 78)⟩,Z1410,Z2082⟩,⟨⟨Z302,Z3097,Z302,Z302⟩,⟨Z1005,Z3675,Z1005,Z1005⟩,Z1560,Z2341⟩,⟨⟨(R u78 Z502 78),Z3249,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R Z1143 u94 94) u118 118),Z3828,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1731,Z2522⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2746,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u78 Z706 78),Z3412,(R u78 Z706 78),(R u78 Z706 78)⟩,(R u25 Z1294 25),Z1968⟩,⟨⟨(R u1 Z205 1),(R Z2970 u57 57),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z899,Z3570,Z899,Z899⟩,Z1432,(R u41 Z2173 41)⟩,⟨⟨Z334,Z3135,Z334,Z334⟩,⟨(R Z1037 u116 116),Z3732,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1585,Z2389⟩,⟨⟨Z544,Z3296,Z544,Z544⟩,⟨(R Z1172 u24 24),Z3856,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R Z1788 u33 33) u39 39),Z2575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2802,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z744,Z3439,Z744,Z744⟩,(R u25 Z1344 25),(R u103 Z2015 103)⟩,⟨⟨(R u65 Z239 65),Z3018,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z934 u81 81),Z3608,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u25 Z1453 25),Z2234⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3178,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1071,Z3762,Z1071,Z1071⟩,Z1606,Z2435⟩,⟨⟨(R Z586 u16 16),Z3312,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1192,Z3874,Z1192,Z1192⟩,(R Z1839 u40 40),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2651,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z607,Z3333,Z607,Z607⟩,⟨Z1240,Z3907,Z1240,Z1240⟩,(R (R (R Z1892 u33 33) u39 39) u45 45)⟩,⟨⟨Z162,Z2835,Z162,Z162⟩,⟨Z775,Z3506,Z775,Z775⟩,Z1394,(R u103 Z2064 103)⟩,⟨⟨(R u78 Z284 78),(R Z3073 u64 64),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z984 u81 81),Z3651,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1513,(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z405,Z3229,Z405,Z405⟩,⟨Z1114,Z3801,Z1114,Z1114⟩,(R Z1656 u94 94),Z2484⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2720 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u78 Z647 78),Z3380,(R u78 Z647 78),(R u78 Z647 78)⟩,(R u25 Z1261 25),Z1942⟩,⟨⟨Z185,(R Z2891 u116 116),Z185,Z185⟩,⟨(R u78 Z818 78),Z3538,(R u78 Z818 78),(R u78 Z818 78)⟩,Z1414,(R u41 Z2119 41)⟩,⟨⟨Z308,(R Z3102 u116 116),Z308,Z308⟩,⟨(R Z1012 u24 24),Z3699,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1567,(R (R Z2354 u14 14) u45 45)⟩,⟨⟨Z518,Z3256,Z518,Z518⟩,⟨(R (R Z1147 u94 94) u118 118),Z3832,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1750,(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2750,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u78 Z718 78) u94 94),Z3418,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,(R u25 Z1298 25),(R Z1974 u118 118)⟩,⟨⟨(R u1 Z212 1),Z2987,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z908 u17 17),Z3578,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1436,(R u41 Z2183 41)⟩,⟨⟨(R u103 Z341 103),(R u109 Z3147 109),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1041 u116 116),Z3747,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1589,(R (R Z2404 u39 39) u45 45)⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3300,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,⟨Z1176,Z3860,Z1176,Z1176⟩,(R u103 Z1798 103),(R u49 Z2579 49)⟩⟩,⟨⟨⟨Z146,Z2815,Z146,Z146⟩,⟨(R Z748 u16 16),Z3447,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u25 Z1354 25),(R u103 Z2020 103)⟩,⟨⟨Z251,Z3030,Z251,Z251⟩,⟨Z943,Z3614,Z943,Z943⟩,(R u25 Z1460 25),Z2238⟩,⟨⟨Z384,(R Z3182 u64 64),Z384,Z384⟩,⟨Z1078,Z3767,Z1078,Z1078⟩,(R (R Z1629 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R Z590 u16 16),Z3316,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1197,Z3878,Z1197,Z1197⟩,(R Z1843 u40 40),Z2634⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2686 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z613,Z3339,Z613,Z613⟩,⟨Z1244,Z3914,Z1244,Z1244⟩,(R u103 Z1900 103)⟩,⟨⟨Z173,(R (R Z2862 u24 24) u64 64),Z173,Z173⟩,⟨(R u78 Z806 78),Z3514,(R u78 Z806 78),(R u78 Z806 78)⟩,Z1402,Z2068⟩,⟨⟨(R u78 Z288 78),(R Z3077 u64 64),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z991,Z3658,Z991,Z991⟩,(R Z1523 u14 14),(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z475,(R Z3233 u64 64),Z475,Z475⟩,⟨(R Z1118 u24 24),Z3820,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1723,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2731 u118 118),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u109 (R u78 Z654 78) 109),Z3388,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R u89 Z1277 89),(R Z1946 u40 40)⟩,⟨⟨Z189,Z2958,Z189,Z189⟩,⟨Z822,Z3543,Z822,Z822⟩,Z1418,(R u41 Z2123 41)⟩,⟨⟨(R Z323 u39 39),Z3107,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1017,Z3706,Z1017,Z1017⟩,Z1571,(R u109 (R u78 Z2364 78) 109)⟩,⟨⟨Z529,Z3261,Z529,Z529⟩,⟨Z1164,Z3847,Z1164,Z1164⟩,(R (R Z1760 u97 97) u106 106),(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2754,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u78 Z722 78) u94 94),Z3427,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,(R u89 Z1318 89),(R u103 Z2005 103)⟩,⟨⟨(R u65 Z225 65),(R (R Z2996 u106 106) u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z923,Z3585,Z923,Z923⟩,Z1440,Z2195⟩,⟨⟨(R u103 Z345 103),Z3164,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1046,Z3754,Z1046,Z1046⟩,Z1596,(R u109 Z2412 109)⟩,⟨⟨Z569,Z3304,Z569,Z569⟩,⟨Z1180,Z3864,Z1180,Z1180⟩,Z1820,(R u49 Z2589 49)⟩⟩,⟨⟨⟨Z150,(R u103 Z2819 103),Z150,Z150⟩,⟨Z754,Z3464,Z754,Z754⟩,Z1366,(R u103 Z2025 103)⟩,⟨⟨Z263,(R (R Z3046 u107 107) u121 121),Z263,Z263⟩,⟨Z955,Z3618,Z955,Z955⟩,Z1471,Z2242⟩,⟨⟨Z391,(R Z3207 u94 94),Z391,Z391⟩,⟨(R Z1089 u81 81),Z3774,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1637,Z2467⟩,⟨⟨Z594,Z3320,Z594,Z594⟩,⟨Z1228,Z3882,Z1228,Z1228⟩,Z1848,Z2638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u49 Z2693 49),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z617,Z3347,Z617,Z617⟩,Z1248,(R u109 (R u103 Z1912 103) 109)⟩,⟨⟨Z177,(R (R (R Z2866 u24 24) u40 40) u64 64),Z177,Z177⟩,⟨Z810,Z3524,Z810,Z810⟩,Z1406,Z2073⟩,⟨⟨Z292,Z3082,Z292,Z292⟩,⟨Z998,Z3666,Z998,Z998⟩,Z1556,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨(R (R Z484 u9 9) u14 14),Z3237,(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,⟨Z1122,Z3824,Z1122,Z1122⟩,Z1727,(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z88,Z2742,Z88,Z88⟩,⟨(R u78 Z699 78),Z3394,(R u78 Z699 78),(R u78 Z699 78)⟩,(R u25 Z1290 25),(R Z1950 u40 40)⟩,⟨⟨(R u1 Z195 1),Z2962,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z894,Z3559,Z894,Z894⟩,Z1428,(R u41 Z2127 41)⟩,⟨⟨(R u103 Z330 103),(R (R Z3130 u45 45) u57 57),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1026,Z3722,Z1026,Z1026⟩,Z1581,(R u78 Z2371 78)⟩,⟨⟨(R Z534 u9 9),Z3292,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1168,Z3852,Z1168,Z1168⟩,Z1773,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2791,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z740,Z3433,Z740,Z740⟩,(R Z1340 u94 94),(R u103 Z2009 103)⟩,⟨⟨(R u65 Z232 65),Z3005,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z927,Z3601,Z927,Z927⟩,Z1444,Z2230⟩,⟨⟨Z354,Z3168,Z354,Z354⟩,⟨Z1058,Z3758,Z1058,Z1058⟩,Z1600,(R u109 (R u103 Z2422 103) 109)⟩,⟨⟨Z579,Z3308,Z579,Z579⟩,⟨Z1186,Z3869,Z1186,Z1186⟩,Z1832,(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z154,(R u103 Z2823 103),Z154,Z154⟩,⟨Z764,Z3493,Z764,Z764⟩,(R u89 Z1371 89),(R u103 Z2029 103)⟩,⟨⟨(R Z272 u14 14),Z3052,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z968,Z3637,Z968,Z968⟩,(R u89 Z1490 89),Z2267⟩,⟨⟨Z396,Z3211,Z396,Z396⟩,⟨Z1095,Z3782,Z1095,Z1095⟩,Z1642,Z2474⟩,⟨⟨Z599,Z3324,Z599,Z599⟩,⟨Z1232,Z3886,Z1232,Z1232⟩,(R Z1865 u116 116),Z2642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700557 ok700557)
