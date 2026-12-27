import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s700469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153045214564942032) (lf 57349) (lf 57349)) (node (lf 120956615032972) (lf 68727731888189) (lf 120956615032972) (lf 120956615032972)) (node (lf 7986405415) (lf 3375437) (lf 7986405415) (lf 7986405415)) (lf 14027432139)) (node (node (lf 9731907717) (lf 8255266859) (lf 9731907717) (lf 9731907717)) (node (lf 30239724199943) (lf 70926889525313) (lf 30239724199943) (lf 30239724199943)) (node (lf 68723570860077) (lf 3457387) (lf 68723570860077) (lf 68723570860077)) (lf 132506252353681)) (node (node (lf 25839664226311) (lf 140203773452495) (lf 25839664226311) (lf 25839664226311)) (node (lf 102816082649227) (lf 3490059) (lf 102816082649227) (lf 102816082649227)) (lf 1581121) (lf 66526963769417)) (node (node (lf 14295408773) (lf 136905775440087) (lf 14295408773) (lf 14295408773)) (node (lf 8781505959233624260750) (lf 3457325) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 127007486173319) (lf 16980386013))) (node (node (node (lf 9463472261) (lf 6778560549) (lf 9463472261) (lf 9463472261)) (node (lf 105014032031887) (lf 16980549853) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524279136297) (lf 3293523) (lf 66524279136297) (lf 66524279136297)) (lf 52232104501263)) (node (node (lf 2885804043) (lf 16980467917) (lf 2885804043) (lf 2885804043)) (node (lf 1035923583082487942) (lf 141304224751857) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 139101174472885) (lf 3162487) (lf 139101174472885) (lf 139101174472885)) (lf 5973385285)) (node (node (lf 87420906365067) (lf 17248952559) (lf 87420906365067) (lf 87420906365067)) (node (lf 1351112876580175884) (lf 3178773) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 869299194305118384) (lf 136904298930377)) (node (node (lf 12282159239) (lf 66528440164409) (lf 12282159239) (lf 12282159239)) (node (lf 132503030833297) (lf 3473717) (lf 132503030833297) (lf 132503030833297)) (lf 12101532535098123534404) (lf 69825364451407))) (node (node (node (lf 4764852231) (lf 7986798631) (lf 4764852231) (lf 4764852231)) (node (lf 158336117096464) (lf 115457138711704186634616894) (lf 158336117096464) (lf 158336117096464)) (node (lf 12416622761) (lf 3162463) (lf 12416622761) (lf 12416622761)) (lf 113813078204559)) (node (node (lf 7453250302387237781643) (lf 1135039063197843628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10920940888539839889416) (lf 3162371) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 35738356146207) (lf 3244411) (lf 35738356146207) (lf 35738356146207)) (lf 16443416773)) (node (node (lf 7600842263877932630150) (lf 68727329300565) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770743823) (lf 3326235) (lf 34637770743823) (lf 34637770743823)) (lf 11953868503918762827780) (lf 104576584825608357357895706)) (node (node (lf 101165137297544) (lf 141303956283577) (lf 101165137297544) (lf 101165137297544)) (node (lf 1532085) (lf 3211583) (lf 1532085) (lf 1532085)) (lf 50033081294923) (lf 140202833862863))) (node (node (node (lf 22541129293831) (lf 66528037642341) (lf 22541129293831) (lf 22541129293831)) (node (lf 125905692598437) (lf 9408965512754617893054) (lf 125905692598437) (lf 125905692598437)) (node (lf 8254873627) (lf 3260771) (lf 8254873627) (lf 8254873627)) (lf 114912858316945)) (node (node (lf 13758472331) (lf 69826438291535) (lf 13758472331) (lf 13758472331)) (node (lf 32438747504683) (lf 3482023) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691372703) (lf 3506559) (lf 106115691372703) (lf 106115691372703)) (lf 16577667287)) (node (node (lf 114910844559497) (lf 2023543) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221927) (lf 3309863) (lf 131403519221927) (lf 131403519221927)) (lf 56630151028807) (lf 53332555767885)) (node (node (lf 14698111115) (lf 69827243499579) (lf 14698111115) (lf 14698111115)) (node (lf 12416622741) (lf 3211591) (lf 12416622741) (lf 12416622741)) (lf 120410416439435) (lf 6510338141)))) (node (node (node (node (lf 1106053) (lf 876645) (lf 1106053) (lf 1106053)) (node (lf 120958896734348) (lf 14020102025499227619388) (lf 120958896734348) (lf 120958896734348)) (node (lf 12416639127) (lf 3490125) (lf 12416639127) (lf 12416639127)) (lf 14832771277)) (node (node (lf 13490004101) (lf 2056427) (lf 13490004101) (lf 13490004101)) (node (lf 10847144912192706764806) (lf 70926620958785) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 68723570810925) (lf 3375473) (lf 68723570810925) (lf 68723570810925)) (lf 8855446076609906933904)) (node (node (lf 43433863553039) (lf 9372026984762366017742) (lf 43433863553039) (lf 43433863553039)) (node (lf 1053937981860438154) (lf 3260685) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 4362575929) (lf 123709622509769)) (node (node (lf 14295670933) (lf 140204310323383) (lf 14295670933) (lf 14295670933)) (node (lf 132503030849709) (lf 3408175) (lf 132503030849709) (lf 132503030849709)) (lf 1035945575462789254) (lf 16980353229))) (node (node (node (lf 10000375941) (lf 1876133) (lf 10000375941) (lf 10000375941)) (node (lf 122606218043535) (lf 69827243729007) (lf 122606218043535) (lf 122606218043535)) (node (lf 66524816023593) (lf 3359063) (lf 66524816023593) (lf 66524816023593)) (lf 12322920480632667160590)) (node (node (lf 5033517067) (lf 16175112397) (lf 5033517067) (lf 5033517067)) (node (lf 31338833174565) (lf 141304224686273) (lf 31338833174565) (lf 31338833174565)) (node (lf 12685058221) (lf 3309943) (lf 12685058221) (lf 12685058221)) (lf 7852499029)) (node (node (lf 96216999387271) (lf 141303419363505) (lf 96216999387271) (lf 96216999387271)) (node (lf 12684992683) (lf 3293461) (lf 12684992683) (lf 12684992683)) (lf 1153027620096901296) (lf 9150593986187843240136)) (node (node (lf 118208171532423) (lf 66527500640313) (lf 118208171532423) (lf 118208171532423)) (node (lf 132504104607889) (lf 3473719) (lf 132504104607889) (lf 132504104607889)) (lf 12101532535098123517960) (lf 52232641437727))) (node (node (node (lf 9597689991) (lf 16040911047) (lf 9597689991) (lf 9597689991)) (node (lf 55528357437477) (lf 141304358985919) (lf 55528357437477) (lf 55528357437477)) (node (lf 136902151184553) (lf 3293535) (lf 136902151184553) (lf 136902151184553)) (lf 122609439662223)) (node (node (lf 42334217674763) (lf 69826572574827) (lf 42334217674763) (lf 42334217674763)) (node (lf 92919941079177) (lf 3227907) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216705583) (lf 3375485) (lf 69823216705583) (lf 69823216705583)) (lf 1761367)) (node (node (lf 1140973577) (lf 13724936101521842143284) (lf 1140973577) (lf 1140973577)) (node (lf 61027123585063) (lf 3244321) (lf 61027123585063) (lf 61027123585063)) (lf 125907840344261) (lf 14832853147)) (node (node (lf 118759605043336) (lf 1121531563521802424) (lf 118759605043336) (lf 118759605043336)) (node (lf 4094107701) (lf 3375425) (lf 4094107701) (lf 4094107701)) (lf 50032947060747) (lf 122610245034143))) (node (node (node (lf 40133315338245) (lf 66527500738601) (lf 40133315338245) (lf 40133315338245)) (node (lf 99517413499013) (lf 70927023841377) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685107355) (lf 3424613) (lf 12685107355) (lf 12685107355)) (lf 132506252353743)) (node (node (lf 11611021453) (lf 140203907735787) (lf 11611021453) (lf 11611021453)) (node (lf 58827831877675) (lf 3358983) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200686117023) (lf 1376296) (lf 140200686117023) (lf 140200686117023)) (lf 14967038103)) (node (node (lf 936845489248256136) (lf 66528440279127) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015105904807) (lf 3424553) (lf 105015105904807) (lf 105015105904807)) (lf 56630687948871) (lf 12839492374438441861204)) (node (node (lf 120409073901723) (lf 140204713140443) (lf 120409073901723) (lf 120409073901723)) (node (lf 16443220149) (lf 3342663) (lf 16443220149) (lf 16443220149)) (lf 1053962173263995018) (lf 123710025212121)))) (node (node (node (node (lf 1089541) (lf 1925351) (lf 1089541) (lf 1089541)) (node (lf 4228112399) (lf 17249050875) (lf 4228112399) (lf 4228112399)) (node (lf 16577454263) (lf 3440975) (lf 16577454263) (lf 16577454263)) (lf 8117504253868195217548)) (node (node (lf 110512261177481) (lf 16040943819) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005338443943) (lf 141304359002337) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557187757) (lf 3482023) (lf 106115557187757) (lf 106115557187757)) (lf 745559)) (node (node (lf 25840603750407) (lf 9372022478413690945710) (lf 25840603750407) (lf 25840603750407)) (node (lf 33538124898341) (lf 3244303) (lf 33538124898341) (lf 33538124898341)) (lf 141300197744829) (lf 14564384969)) (node (node (lf 1252030385236402182) (lf 1144050661371592886) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 106114751783057) (lf 3522863) (lf 106114751783057) (lf 106114751783057)) (lf 57729259987013) (lf 69825498701915))) (node (node (node (lf 13221666949) (lf 1892455) (lf 13221666949) (lf 13221666949)) (node (lf 999903581552459926) (lf 69827243663423) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526455) (lf 3211609) (lf 12953526455) (lf 12953526455)) (lf 114912858300559)) (node (node (lf 11476770955) (lf 16174915757) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999399) (lf 141303956119745) (lf 57728185999399) (lf 57728185999399)) (node (lf 9298023808194401697964) (lf 3424633) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 102762974726248130400518164)) (node (node (lf 113811198713999) (lf 16174948529) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686285) (lf 3277079) (lf 11879686285) (lf 11879686285)) (lf 42336097181701) (lf 8255152219)) (node (node (lf 12416376981) (lf 113643749955258445145505848) (lf 12416376981) (lf 12416376981)) (node (lf 8855301943827497320592) (lf 3309881) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 114912455598217) (lf 105785658228184424664186910))) (node (node (node (lf 10134610055) (lf 15503777959) (lf 10134610055) (lf 10134610055)) (node (lf 29140078338053) (lf 140204578824415) (lf 29140078338053) (lf 29140078338053)) (node (lf 1531963) (lf 3440993) (lf 1531963) (lf 1531963)) (lf 8191291231262545068174)) (node (node (lf 42334217674757) (lf 62129856897103) (lf 42334217674757) (lf 42334217674757)) (node (lf 101716168319113) (lf 3293443) (lf 101716168319113) (lf 101716168319113)) (node (lf 69823216672799) (lf 3473789) (lf 69823216672799) (lf 69823216672799)) (lf 6376054855)) (node (node (lf 97316511015053) (lf 136905641205941) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567594852390) (lf 3178789) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 125907571875973) (lf 16846119115)) (node (node (lf 1270046982769172490) (lf 69827377979499) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 4094074917) (lf 3506497) (lf 4094074917) (lf 4094074917)) (lf 12175256455500821782538) (lf 140202699579551))) (node (node (node (lf 9740205138888510980100) (lf 62129453998121) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1026919682631049348) (lf 70927023808577) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16845889723) (lf 3359079) (lf 16845889723) (lf 16845889723)) (lf 132505178579145)) (node (node (lf 13758472325) (lf 132507192058063) (lf 13758472325) (lf 13758472325)) (node (lf 10994520702001000833034) (lf 3490055) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 105015642808479) (lf 1638472) (lf 105015642808479) (lf 105015642808479)) (lf 9076798002144061472918)) (node (node (lf 151736094466052) (lf 69826975162423) (lf 151736094466052) (lf 151736094466052)) (node (lf 131404458746027) (lf 3195179) (lf 131404458746027) (lf 131404458746027)) (lf 12027736550504854511622) (lf 139103053766861)) (node (node (lf 14832328853) (lf 140204578660539) (lf 14832328853) (lf 14832328853)) (node (lf 9002857885867424645268) (lf 3457353) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 42336231399437) (lf 141302345490649)))) (node (node (node (node (lf 2483134469) (lf 7047258181) (lf 2483134469) (lf 2483134469)) (node (lf 86441664369572064459407374) (lf 16980598973) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076653869361651826838) (lf 3162451) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 43435743043599)) (node (node (lf 1006739467) (lf 15772246187) (lf 1006739467) (lf 1006739467)) (node (lf 100617059360903) (lf 141304358969537) (lf 100617059360903) (lf 100617059360903)) (node (lf 139100906021037) (lf 3228021) (lf 139100906021037) (lf 139100906021037)) (lf 1794263)) (node (node (lf 81604190059559036492267526) (lf 202317723713640) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11068316684945203691532) (lf 3440913) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 106115557171377) (lf 15101272277)) (node (node (lf 10256777044239291965446) (lf 66528440393833) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 97318390276241) (lf 3277107) (lf 97318390276241) (lf 97318390276241)) (lf 57729259986953) (lf 53332690001951))) (node (node (node (lf 1006706695) (lf 7047274535) (lf 1006706695) (lf 1006706695)) (node (lf 4362330129) (lf 69826975096895) (lf 4362330129) (lf 4362330129)) (node (lf 16711622839) (lf 3391835) (lf 16711622839) (lf 16711622839)) (lf 122609573945487)) (node (node (lf 13624270987) (lf 16980222125) (lf 13624270987) (lf 13624270987)) (node (lf 57727112224777) (lf 9482770506747171569856) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823350956091) (lf 3539321) (lf 69823350956091) (lf 69823350956091)) (lf 14564368533)) (node (node (lf 96217938911367) (lf 68727597867093) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 3195163) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 6376087579)) (node (node (lf 14564139159) (lf 141303956299993) (lf 14564139159) (lf 14564139159)) (node (lf 483381) (lf 3473723) (lf 483381) (lf 483381)) (lf 972888033719779464) (lf 123710025195679))) (node (node (node (lf 13355901063) (lf 62129454243881) (lf 13355901063) (lf 13355901063)) (node (lf 10773348927599102173188) (lf 9445881521099734106302) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4228341803) (lf 3539297) (lf 4228341803) (lf 4228341803)) (lf 8781650092016033906830)) (node (node (lf 9731940491) (lf 62129856700463) (lf 9731940491) (lf 9731940491)) (node (lf 828755251310133384) (lf 3375365) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 106115691405487) (lf 3383707) (lf 106115691405487) (lf 106115691405487)) (lf 7986667543)) (node (node (lf 114910844559503) (lf 1135043461982748884) (lf 114910844559503) (lf 114910844559503)) (node (lf 91277957943849737030778894) (lf 3326245) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1026937276696404100) (lf 1810525)) (node (node (lf 10671579275) (lf 68727732002875) (lf 10671579275) (lf 10671579275)) (node (lf 7852171285) (lf 3195205) (lf 7852171285) (lf 7852171285)) (lf 129206509478091) (lf 9371954918371161129118))) (node (node (node (lf 110510650499207) (lf 8255299691) (lf 110510650499207) (lf 110510650499207)) (node (lf 56628003282983) (lf 70926889590897) (lf 56628003282983) (lf 56628003282983)) (node (lf 9224227824150619963546) (lf 3539303) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 132505178579089)) (node (node (lf 17043571204107) (lf 132507191861423) (lf 17043571204107) (lf 17043571204107)) (node (lf 96218878664843) (lf 3260681) (lf 96218878664843) (lf 96218878664843)) (node (lf 9371810785588751548590) (lf 1966192) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 66526426882121)) (node (node (lf 1220741) (lf 13798732086115580952630) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715651750) (lf 3326251) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023060679) (lf 139103322218709)) (node (node (lf 12684796045) (lf 1144052309766652090) (lf 12684796045) (lf 12684796045)) (node (lf 7986421815) (lf 3244363) (lf 7986421815) (lf 7986421815)) (lf 12249052438445024641036) (lf 141302345474257))))) (node (node (node (node (node (lf 90117) (lf 1153045214564909264) (lf 90117) (lf 90117)) (node (lf 120958896783508) (lf 70926889361469) (lf 120958896783508) (lf 120958896783508)) (node (lf 93696104730989123407757334) (lf 3391821) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 13758980293)) (node (node (lf 92918464454789) (lf 7181262891) (lf 92918464454789) (lf 92918464454789)) (node (lf 56628540203047) (lf 70926889394241) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738221977645) (lf 3506539) (lf 35738221977645) (lf 35738221977645)) (lf 8855446076609906966728)) (node (node (lf 43431850270727) (lf 140203773452463) (lf 43431850270727) (lf 43431850270727)) (node (lf 129205167055019) (lf 3522827) (lf 129205167055019) (lf 129205167055019)) (lf 35738356260921) (lf 12691792317210438565960)) (node (node (lf 14295670933) (lf 136905775440055) (lf 14295670933) (lf 14295670933)) (node (lf 97318524526761) (lf 3506477) (lf 97318524526761) (lf 97318524526761)) (lf 127008023044231) (lf 139103053717709))) (node (node (node (lf 10000343173) (lf 13134604255219358924836) (lf 10000343173) (lf 10000343173)) (node (lf 122606218076303) (lf 16980549821) (lf 122606218076303) (lf 122606218076303)) (node (lf 35737953542185) (lf 3342675) (lf 35737953542185) (lf 35737953542185)) (lf 61029271330831)) (node (node (lf 5033287691) (lf 16980467885) (lf 5033287691) (lf 5033287691)) (node (lf 1035927981128999046) (lf 141304224751841) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12953559213) (lf 3211639) (lf 12953559213) (lf 12953559213)) (lf 7852466261)) (node (node (lf 96216999387275) (lf 16175194321) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686315) (lf 3195157) (lf 11879686315) (lf 11879686315)) (lf 1153027620231151800) (lf 15101272265)) (node (node (lf 14429642887) (lf 66528306077785) (lf 14429642887) (lf 14429642887)) (node (lf 106114751733905) (lf 3522869) (lf 106114751733905) (lf 106114751733905)) (lf 12101460469257547055112) (lf 52232909873183))) (node (node (node (lf 2617434119) (lf 6912794663) (lf 2617434119) (lf 2617434119)) (node (lf 1351717) (lf 115457138711704186097745982) (lf 1351717) (lf 1351717)) (node (lf 136901614280873) (lf 3211615) (lf 136901614280873) (lf 136901614280873)) (lf 122609439694991)) (node (node (lf 1155085) (lf 1135035764260307116) (lf 1155085) (lf 1155085)) (node (lf 10920940896786378440712) (lf 3187075) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 69823350956079) (lf 3277179) (lf 69823350956079) (lf 69823350956079)) (lf 14295802005)) (node (node (lf 7600842271574514024582) (lf 68727329300533) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61027123585067) (lf 3490079) (lf 61027123585067) (lf 61027123585067)) (lf 11953940565910847266820) (lf 14967087323)) (node (node (lf 118757323341960) (lf 1153058410315284696) (lf 118757323341960) (lf 118757323341960)) (node (lf 1532087) (lf 3244351) (lf 1532087) (lf 1532087)) (lf 58829174317131) (lf 123710025097375))) (node (node (node (lf 40133315338247) (lf 62129454227529) (lf 40133315338247) (lf 40133315338247)) (node (lf 99517145063557) (lf 2105473) (lf 99517145063557) (lf 99517145063557)) (node (lf 94905178124558541550600218) (lf 3309923) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 123709085573321)) (node (node (lf 9731940485) (lf 69826438291503) (lf 9731940485) (lf 9731940485)) (node (lf 25841543503883) (lf 3514795) (lf 25841543503883) (lf 25841543503883)) (node (lf 140200686117047) (lf 3539327) (lf 140200686117047) (lf 140200686117047)) (lf 14564384919)) (node (node (lf 792713258540826760) (lf 69827109511271) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015240155279) (lf 3326247) (lf 105015240155279) (lf 105015240155279)) (lf 43435608825863) (lf 68725987057749)) (node (node (lf 14698373275) (lf 13946297033705294348346) (lf 14698373275) (lf 14698373275)) (node (lf 16443187381) (lf 3227975) (lf 16443187381) (lf 16443187381)) (lf 129206509461643) (lf 6510338137)))) (node (node (node (node (lf 1138821) (lf 194620672491620) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 114852675792889672658288700) (lf 1302559) (lf 1302559)) (node (lf 16577405111) (lf 3539277) (lf 16577405111) (lf 16577405111)) (lf 14027432077)) (node (node (lf 110512261111941) (lf 1925323) (lf 110512261111941) (lf 110512261111941)) (node (lf 10847144912193109417990) (lf 70926084087873) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11658630518499585720364) (lf 3408241) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 8855446076609772716176)) (node (node (lf 25840603750411) (lf 9372026984762366017710) (lf 25840603750411) (lf 25840603750411)) (node (lf 1053944578930204810) (lf 3293453) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 8657575997) (lf 136904298930391)) (node (node (lf 117110136283269) (lf 140204310192311) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783081) (lf 3440943) (lf 106114751783081) (lf 106114751783081)) (lf 1035945575865442438) (lf 9298167940976811344076))) (node (node (node (lf 11074117765) (lf 16443547845) (lf 11074117765) (lf 11074117765)) (node (lf 122608365592727) (lf 69827243728991) (lf 122608365592727) (lf 122608365592727)) (node (lf 11511308769138242404404) (lf 3424599) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 12322920488879339945998)) (node (node (lf 80396297311661228071944203) (lf 16175112365) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 22542605918217) (lf 141304224555201) (lf 22542605918217) (lf 22542605918217)) (node (lf 139100905971885) (lf 3342711) (lf 139100905971885) (lf 139100905971885)) (lf 7852433477)) (node (node (lf 113809185431687) (lf 132507191877809) (lf 113809185431687) (lf 113809185431687)) (node (lf 11611234445) (lf 3326229) (lf 11611234445) (lf 11611234445)) (lf 1613893) (lf 1794139)) (node (node (lf 118209782210711) (lf 113643749955258445950943320) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084346957107568115856) (lf 3522871) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 110514274869385) (lf 69825364418591))) (node (node (node (lf 10134560903) (lf 16040911015) (lf 10134560903) (lf 10134560903)) (node (lf 29139809902597) (lf 141304358887647) (lf 29139809902597) (lf 29139809902597)) (node (lf 16711688377) (lf 3318163) (lf 16711688377) (lf 16711688377)) (lf 131405532684431)) (node (node (lf 24740152582149) (lf 62129856929871) (lf 24740152582149) (lf 24740152582149)) (node (lf 101716705222823) (lf 3252619) (lf 101716705222823) (lf 101716705222823)) (node (lf 69823216705567) (lf 3391869) (lf 69823216705567) (lf 69823216705567)) (lf 6376071255)) (node (node (lf 1140957193) (lf 139104933028069) (lf 1140957193) (lf 1140957193)) (node (lf 61026049777679) (lf 3277089) (lf 61026049777679) (lf 61026049777679)) (lf 112713432342661) (lf 14967070923)) (node (node (lf 1269787) (lf 1153058410315055288) (lf 1269787) (lf 1269787)) (node (lf 3825639461) (lf 3408193) (lf 3825639461) (lf 3825639461)) (lf 58829040082955) (lf 140202699612319))) (node (node (node (lf 40134925950981) (lf 57731139051561) (lf 40134925950981) (lf 40134925950981)) (node (lf 125905692565637) (lf 70927023841345) (lf 125905692565637) (lf 125905692565637)) (node (lf 16845873339) (lf 3457381) (lf 16845873339) (lf 16845873339)) (lf 123709085573265)) (node (node (lf 13758505101) (lf 132507192090831) (lf 13758505101) (lf 13758505101)) (node (lf 58826892337163) (lf 3383707) (lf 58826892337163) (lf 58826892337163)) (node (lf 105015911243935) (lf 1409068) (lf 105015911243935) (lf 105015911243935)) (lf 16577650887)) (node (node (lf 936845489248239752) (lf 66528440279095) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 96218744414351) (lf 3457321) (lf 96218744414351) (lf 96218744414351)) (lf 47834057990151) (lf 123709890977997)) (node (node (lf 981886983952621706) (lf 140204713140411) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12148056213) (lf 3375433) (lf 12148056213) (lf 12148056213)) (lf 1053962173398212746) (lf 123710025212113)))) (node (node (node (node (lf 2483101701) (lf 15705358564) (lf 2483101701) (lf 2483101701)) (node (lf 6375596047) (lf 16980599029) (lf 6375596047) (lf 6375596047)) (node (lf 12282290327) (lf 3457359) (lf 12282290327) (lf 12282290327)) (lf 1695823)) (node (node (lf 13490266249) (lf 16040943787) (lf 13490266249) (lf 13490266249)) (node (lf 100616656707719) (lf 141304359002305) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559227) (lf 3506545) (lf 12953559227) (lf 12953559227)) (lf 185823505596500)) (node (node (lf 43432789794823) (lf 1974385) (lf 43432789794823) (lf 43432789794823)) (node (lf 24741897609229) (lf 3293455) (lf 24741897609229) (lf 24741897609229)) (lf 106115691389105) (lf 16711885015)) (node (node (lf 1252047977422446598) (lf 1117028512710705334) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 132504104607919) (lf 3162419) (lf 132504104607919) (lf 132504104607919)) (lf 40136939708425) (lf 53332690034719))) (node (node (node (lf 13221798021) (lf 7449944167) (lf 13221798021) (lf 13221798021)) (node (lf 999903581552459918) (lf 69827243532351) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 136902151184567) (lf 3293529) (lf 136902151184567) (lf 136902151184567)) (lf 131405666967751)) (node (node (lf 13624254603) (lf 16980418765) (lf 13624254603) (lf 13624254603)) (node (lf 57727112241161) (lf 141303419248833) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564735) (lf 3449251) (lf 1564735) (lf 1564735)) (lf 14832836821)) (node (node (lf 96217938911371) (lf 1153054011731607728) (lf 96217938911371) (lf 96217938911371)) (node (lf 12684992677) (lf 3293463) (lf 12684992677) (lf 12684992677)) (lf 55531042054213) (lf 6241869851)) (node (node (lf 14563860629) (lf 113643749955257345633878072) (lf 14563860629) (lf 14563860629)) (node (lf 8855301943827497287824) (lf 3326265) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 972891882211819716) (lf 105785658223678075989245982))) (node (node (node (lf 11208351879) (lf 1108016365720617126) (lf 11208351879) (lf 11208351879)) (node (lf 55528894341157) (lf 140204578824383) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228358203) (lf 3473761) (lf 4228358203) (lf 4228358203)) (lf 8781587041621250719886)) (node (node (lf 9887652990688889487364) (lf 62129856897071) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6789194545579406164104) (lf 3318163) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 69823216607263) (lf 3506557) (lf 69823216607263) (lf 69823216607263)) (lf 7986733143)) (node (node (lf 114908697059469) (lf 136905641074869) (lf 114908697059469) (lf 114908697059469)) (node (lf 11142328842320922066958) (lf 3227941) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 117111747289221) (lf 14698504347)) (node (node (lf 1270064574955216906) (lf 69827377979483) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 7852236853) (lf 3522881) (lf 7852236853) (lf 7852236853)) (lf 12175328519691929477130) (lf 140202699514015))) (node (node (node (lf 9740205152082650513412) (lf 66527500509225) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1368103) (lf 70927023743073) (lf 1368103) (lf 1368103)) (node (lf 12550758555) (lf 3424615) (lf 12550758555) (lf 12550758555)) (lf 114912724066449)) (node (node (lf 13758734477) (lf 132507192058031) (lf 13758734477) (lf 13758734477)) (node (lf 10994736881380184383498) (lf 3522823) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 140200551833775) (lf 1671244) (lf 140200551833775) (lf 140200551833775)) (lf 1777753)) (node (node (lf 151738241949700) (lf 69826975031351) (lf 151738241949700) (lf 151738241949700)) (node (lf 131404458746023) (lf 3244331) (lf 131404458746023) (lf 131404458746023)) (lf 118211393167559) (lf 14832853197)) (node (node (lf 12684845197) (lf 1144052860663447770) (lf 12684845197) (lf 12684845197)) (node (lf 1499191) (lf 3490121) (lf 1499191) (lf 1499191)) (lf 51132458688525) (lf 141302345490641)))) (node (node (node (node (lf 4630618117) (lf 7047258149) (lf 4630618117) (lf 4630618117)) (node (lf 87421577519247) (lf 17249050869) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515577) (lf 3195219) (lf 1515577) (lf 1515577)) (lf 52232104534031)) (node (node (lf 1812045835) (lf 16980517099) (lf 1812045835) (lf 1812045835)) (node (lf 127005875364007) (lf 141304358904033) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091067) (lf 3277173) (lf 16980091067) (lf 16980091067)) (lf 14631485652)) (node (node (lf 81605370651179753903570950) (lf 202318730371182) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1351112876580225060) (lf 3457297) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 141300197728441) (lf 136903762026697)) (node (node (lf 10671546503) (lf 66528440393817) (lf 10671546503) (lf 10671546503)) (node (lf 132503030833321) (lf 3309875) (lf 132503030833321) (lf 132503030833321)) (lf 57730333745221) (lf 69825498701903))) (node (node (node (lf 2617319431) (lf 7986864231) (lf 2617319431) (lf 2617319431)) (node (lf 6509813777) (lf 69826438225983) (lf 6509813777) (lf 6509813777)) (node (lf 106115288703145) (lf 3473755) (lf 106115288703145) (lf 106115288703145)) (lf 131405666967695)) (node (node (lf 11476885643) (lf 1135039063198040268) (lf 11476885643) (lf 11476885643)) (node (lf 57728185999369) (lf 9482770506746634698944) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356211759) (lf 3162491) (lf 35738356211759) (lf 35738356211759)) (lf 14832804037)) (node (node (lf 113810124955783) (lf 68727597867061) (lf 113810124955783) (lf 113810124955783)) (node (lf 34637770743847) (lf 3244315) (lf 34637770743847) (lf 34637770743847)) (lf 46734412128261) (lf 8255135819)) (node (node (lf 12416360585) (lf 141303956299961) (lf 12416360585) (lf 12416360585)) (node (lf 483383) (lf 3522875) (lf 483383) (lf 483383)) (lf 972891882211819656) (lf 123710025162959))) (node (node (node (lf 13356032135) (lf 66527500755017) (lf 13356032135) (lf 13356032135)) (node (lf 10773348927599370608644) (lf 9445881521099733975230) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4228341787) (lf 3162467) (lf 4228341787) (lf 4228341787)) (lf 114912858317001)) (node (node (lf 95117487743115) (lf 69826438324303) (lf 95117487743115) (lf 95117487743115)) (node (lf 828759099802173576) (lf 3416479) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106115691405471) (lf 3408255) (lf 106115691405471) (lf 106115691405471)) (lf 103367511432038939215052822)) (node (node (lf 97316510998665) (lf 1135043461982748852) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524510351) (lf 3211559) (lf 97318524510351) (lf 97318524510351)) (lf 1026937276964839556) (lf 53332555817037)) (node (node (lf 12550660251) (lf 68727731871803) (lf 12550660251) (lf 12550660251)) (node (lf 93091568025198314593222676) (lf 3260741) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 113813212455051) (lf 9371954918370892693662))) (node (node (node (lf 11342520455) (lf 7449960523) (lf 11342520455) (lf 11342520455)) (node (lf 30239321546759) (lf 70926889590881) (lf 30239321546759) (lf 30239321546759)) (node (lf 1548349) (lf 3211625) (lf 1548349) (lf 1548349)) (lf 132506252353737)) (node (node (lf 25839664226315) (lf 140203773485263) (lf 25839664226315) (lf 25839664226315)) (node (lf 129204361732267) (lf 3293449) (lf 129204361732267) (lf 129204361732267)) (node (lf 9371810785588751483038) (lf 2031736) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 53332287332425)) (node (node (lf 1482901) (lf 140204444672231) (lf 1482901) (lf 1482901)) (node (lf 8781442908838841073806) (lf 3375405) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 118210990497927) (lf 15101305045)) (node (node (lf 14832279693) (lf 2072701) (lf 14832279693) (lf 14832279693)) (node (lf 4228309031) (lf 3260747) (lf 4228309031) (lf 4228309031)) (lf 1495237412451287052) (lf 141302345441489))))) (node (node (node (node (node (lf 90119) (lf 1153045214430691536) (lf 90119) (lf 90119)) (node (lf 120958896783500) (lf 68727329235005) (lf 120958896783500) (lf 120958896783500)) (node (lf 12819308727) (lf 3440973) (lf 12819308727) (lf 12819308727)) (lf 14832738507)) (node (node (lf 110510650499205) (lf 13355992209000575352874) (lf 110510650499205) (lf 110510650499205)) (node (lf 56628003266567) (lf 70926621089889) (lf 56628003266567) (lf 56628003266567)) (node (lf 68723839311925) (lf 3539307) (lf 68723839311925) (lf 68723839311925)) (lf 8855378520966094717072)) (node (node (lf 25840603766799) (lf 131407143362735) (lf 25840603766799) (lf 25840603766799)) (node (lf 129204361715851) (lf 3178765) (lf 129204361715851) (lf 129204361715851)) (lf 4362592317) (lf 12691900407449987498068)) (node (node (lf 12147925125) (lf 136905775308983) (lf 12147925125) (lf 12147925125)) (node (lf 106114751783085) (lf 3522861) (lf 106114751783085) (lf 106114751783085)) (lf 963883583378350214) (lf 14832804045))) (node (node (node (lf 11074084997) (lf 2007269) (lf 11074084997) (lf 11074084997)) (node (lf 122608365592731) (lf 9445872513900345000124) (lf 122608365592731) (lf 122608365592731)) (node (lf 66524816023605) (lf 3391829) (lf 66524816023605) (lf 66524816023605)) (lf 12322920488879339946054)) (node (node (lf 2885902347) (lf 15772262573) (lf 2885902347) (lf 2885902347)) (node (lf 1035927981531652230) (lf 141304224751809) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 139101174472877) (lf 3252619) (lf 139101174472877) (lf 139101174472877)) (lf 5973385237)) (node (node (lf 113809185431691) (lf 16175194289) (lf 113809185431691) (lf 113809185431691)) (node (lf 95119232770189) (lf 3227925) (lf 95119232770189) (lf 95119232770189)) (lf 1153027620231151792) (lf 16711950553)) (node (node (lf 14429905047) (lf 66528306077753) (lf 14429905047) (lf 14429905047)) (node (lf 132504104607913) (lf 3359031) (lf 132504104607913) (lf 132504104607913)) (lf 12101532526851584983048) (lf 69825364451359))) (node (node (node (lf 4765048839) (lf 108203214782563847118569510) (lf 4765048839) (lf 4765048839)) (node (lf 29140078370853) (lf 115457138711701987074490430) (lf 29140078370853) (lf 29140078370853)) (node (lf 16711622837) (lf 3244383) (lf 16711622837) (lf 16711622837)) (lf 131405532717199)) (node (node (lf 24740152582155) (lf 1135039062795190444) (lf 24740152582155) (lf 24740152582155)) (node (lf 10920940896786378424328) (lf 3195139) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 69823350956063) (lf 3309947) (lf 69823350956063) (lf 69823350956063)) (lf 16443416725)) (node (node (lf 1187857) (lf 68727329169461) (lf 1187857) (lf 1187857)) (node (lf 61026049810447) (lf 3522847) (lf 61026049810447) (lf 61026049810447)) (lf 11953940565911115702276) (lf 14832853195)) (node (node (lf 118759605059732) (lf 1153058410315284664) (lf 118759605059732) (lf 118759605059732)) (node (lf 12483739828) (lf 3277119) (lf 12483739828) (lf 12483739828)) (lf 43435877294091) (lf 140202833862815))) (node (node (node (lf 40134925950983) (lf 62129454227497) (lf 40134925950983) (lf 40134925950983)) (node (lf 125906229469349) (lf 70927023841401) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819341499) (lf 3342691) (lf 12819341499) (lf 12819341499)) (lf 132505178595529)) (node (node (lf 95117487743109) (lf 61029808201775) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827026571307) (lf 3522821) (lf 58827026571307) (lf 58827026571307)) (node (lf 106115691307167) (lf 1179664) (lf 106115691307167) (lf 106115691307167)) (lf 14967038151)) (node (node (lf 936828446616682632) (lf 69827109511255) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131404458762415) (lf 3375401) (lf 131404458762415) (lf 131404458762415)) (lf 47833655336967) (lf 68725987057741)) (node (node (lf 102815008776331) (lf 13946306040904549089338) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685058213) (lf 3260743) (lf 12685058213) (lf 12685058213)) (lf 1053962173398221003) (lf 6510321753)))) (node (node (node (node (lf 1138823) (lf 1892581) (lf 1138823) (lf 1138823)) (node (lf 4228112411) (lf 14020102025499227422780) (lf 4228112411) (lf 4228112411)) (node (lf 12819292327) (lf 3359055) (lf 12819292327) (lf 12819292327)) (lf 14832738501)) (node (node (lf 11342585993) (lf 1925291) (lf 11342585993) (lf 11342585993)) (node (lf 100617059377319) (lf 141304359002361) (lf 100617059377319) (lf 100617059377319)) (node (lf 11658900736126696767540) (lf 3441009) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 712789)) (node (node (lf 43432789794827) (lf 8855513644349823500462) (lf 43432789794827) (lf 43432789794827)) (node (lf 1053944579064422538) (lf 3326221) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 11806492703664705601592) (lf 15101272279)) (node (node (lf 1237015) (lf 135805189939383) (lf 1237015) (lf 1237015)) (node (lf 97318524493969) (lf 3457327) (lf 97318524493969) (lf 97318524493969)) (lf 1646665) (lf 1826911))) (node (node (node (lf 13221601413) (lf 16443547813) (lf 13221601413) (lf 13221601413)) (node (lf 855771350710796430) (lf 69827243728959) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11511308765289750364200) (lf 3490135) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 12322920488879339913230)) (node (node (lf 9597722763) (lf 16980517069) (lf 9597722763) (lf 9597722763)) (node (lf 57727112241189) (lf 141303956250849) (lf 57727112241189) (lf 57727112241189)) (node (lf 16980091061) (lf 3375481) (lf 16980091061) (lf 16980091061)) (lf 5704818709)) (node (node (lf 96217938927759) (lf 17248952529) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390243469) (lf 3211543) (lf 97318390243469) (lf 97318390243469)) (lf 46734412161093) (lf 6376104027)) (node (node (lf 963870386419851398) (lf 113643749955258445950943288) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8855301943827497320616) (lf 3178809) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 114912455614601) (lf 69825364353055))) (node (node (node (lf 11208302727) (lf 16577781959) (lf 11208302727) (lf 11208302727)) (node (lf 55528894308389) (lf 140204578889967) (lf 55528894308389) (lf 55528894308389)) (node (lf 16711622825) (lf 3375457) (lf 16711622825) (lf 16711622825)) (lf 131406606491791)) (node (node (lf 42332338626565) (lf 62129856929839) (lf 42332338626565) (lf 42332338626565)) (node (lf 97318121824393) (lf 3260675) (lf 97318121824393) (lf 97318121824393)) (node (lf 34638307647519) (lf 3416479) (lf 34638307647519) (lf 34638307647519)) (lf 5973401671)) (node (node (lf 1224988445433233416) (lf 139104933028053) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 61027123585039) (lf 3293473) (lf 61027123585039) (lf 61027123585039)) (lf 125908377215173) (lf 16846151899)) (node (node (lf 50029859659787) (lf 1153058410180837560) (lf 50029859659787) (lf 50029859659787)) (node (lf 3825639445) (lf 3440961) (lf 3825639445) (lf 3825639445)) (lf 58829979639883) (lf 140202699579599))) (node (node (node (lf 40134926016521) (lf 66528037642313) (lf 40134926016521) (lf 40134926016521)) (node (lf 1026915284316102788) (lf 70927023808625) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12819325099) (lf 3506533) (lf 12819325099) (lf 12819325099)) (lf 132505178595473)) (node (node (lf 112711552868493) (lf 132507192090799) (lf 112711552868493) (lf 112711552868493)) (node (lf 32438747488267) (lf 3408135) (lf 32438747488267) (lf 32438747488267)) (node (lf 140200551866543) (lf 1425454) (lf 140200551866543) (lf 140200551866543)) (lf 14430036119)) (node (node (lf 1220629) (lf 66528440148023) (lf 1220629) (lf 1220629)) (node (lf 131403384971431) (lf 3506473) (lf 131403384971431) (lf 131403384971431)) (lf 56630151012359) (lf 139103322218715)) (node (node (lf 10403094669) (lf 139105067032763) (lf 10403094669) (lf 10403094669)) (node (lf 16443154597) (lf 3408201) (lf 16443154597) (lf 16443154597)) (lf 1679437) (lf 141302345490653)))) (node (node (node (node (lf 4630585349) (lf 1876069) (lf 4630585349) (lf 4630585349)) (node (lf 6375858207) (lf 139105067245789) (lf 6375858207) (lf 6375858207)) (node (lf 16577388711) (lf 3490127) (lf 16577388711) (lf 16577388711)) (lf 52232104534087)) (node (node (lf 7379454313395251101828) (lf 16846250187) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 141304358969585) (lf 127005875314855) (lf 127005875314855)) (node (lf 139101174472891) (lf 3539313) (lf 139101174472891) (lf 139101174472891)) (lf 1761493)) (node (node (lf 43433863536647) (lf 1657395039200723048) (lf 43433863536647) (lf 43433863536647)) (node (lf 33538124898317) (lf 3375377) (lf 33538124898317) (lf 33538124898317)) (lf 141300197744825) (lf 123709622493385)) (node (node (lf 1252047979033116695) (lf 1144050110474928310) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 132503030849681) (lf 3195187) (lf 132503030849681) (lf 132503030849681)) (lf 57730333745223) (lf 53332690001999))) (node (node (node (lf 7231862348606289805445) (lf 7986815079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 999903581552427150) (lf 69826975227999) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12416639145) (lf 3342681) (lf 12416639145) (lf 12416639145)) (lf 114912858267791)) (node (node (lf 10403045515) (lf 16980418733) (lf 10403045515) (lf 10403045515)) (node (lf 31338833158153) (lf 9482770506747171700960) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356244527) (lf 3473785) (lf 35738356244527) (lf 35738356244527)) (lf 14564368581)) (node (node (lf 113810124955787) (lf 2007157) (lf 113810124955787) (lf 113810124955787)) (node (lf 11611185293) (lf 3326231) (lf 11611185293) (lf 11611185293)) (lf 46734143692805) (lf 6376087627)) (node (node (lf 12416376969) (lf 136905775554777) (lf 12416376969) (lf 12416376969)) (node (lf 8855301943827363070096) (lf 3359035) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7969930299079227113608) (lf 123710025195727))) (node (node (node (lf 13355835527) (lf 66528037642343) (lf 13355835527) (lf 13355835527)) (node (lf 55528357404677) (lf 140204310257855) (lf 55528357404677) (lf 55528357404677)) (node (lf 4094124075) (lf 3490145) (lf 4094124075) (lf 4094124075)) (lf 8781650092566125297806)) (node (node (lf 9887797105876965343236) (lf 69826572574799) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 828759099802173604) (lf 3326211) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 96114251527134608856891422) (lf 3539325) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 6376054807)) (node (node (lf 97316511015049) (lf 139104664461493) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567594852366) (lf 3260709) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1026937276964864197) (lf 16846119067)) (node (node (lf 1270064576834289691) (lf 69827377979451) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 3557072917) (lf 3547567) (lf 3557072917) (lf 3557072917)) (lf 12175328519692063694858) (lf 9371954918371161194702))) (node (node (node (lf 9731907719) (lf 108807751456828358694338600) (lf 9731907719) (lf 9731907719)) (node (lf 30239724216359) (lf 70927023743041) (lf 30239724216359) (lf 30239724216359)) (node (lf 16845856939) (lf 3457383) (lf 16845856939) (lf 16845856939)) (lf 132506252353741)) (node (node (lf 7527046280383705464964) (lf 140203907735759) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994736881380318601226) (lf 3178761) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 140200551833759) (lf 1687630) (lf 140200551833759) (lf 140200551833759)) (lf 53332287348809)) (node (node (lf 151738242203669) (lf 13798732086666477617206) (lf 151738242203669) (lf 151738242203669)) (node (lf 131403384938639) (lf 3260715) (lf 131403384938639) (lf 131403384938639)) (lf 127007486189767) (lf 16980353243)) (node (node (lf 14832328845) (lf 1144052860663447738) (lf 14832328845) (lf 14832328845)) (node (lf 4228325431) (lf 3539273) (lf 4228325431) (lf 4228325431)) (lf 51132458639373) (lf 123709890961617)))) (node (node (node (node (lf 4630814725) (lf 7852564549) (lf 4630814725) (lf 4630814725)) (node (lf 105014032031895) (lf 17249050845) (lf 105014032031895) (lf 105014032031895)) (node (lf 35737953558569) (lf 3227987) (lf 35737953558569) (lf 35737953558569)) (lf 61028197556239)) (node (node (lf 2885787659) (lf 16175161549) (lf 2885787659) (lf 2885787659)) (node (lf 819750800968704134) (lf 141304358904001) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 106115557138605) (lf 3309941) (lf 106115557138605) (lf 106115557138605)) (lf 1744981)) (node (node (lf 81605370723237347941498886) (lf 1657395039200723048) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1351104630041640972) (lf 3490065) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 141300197728433) (lf 14564368585)) (node (node (lf 12282224791) (lf 66528440393785) (lf 12282224791) (lf 12282224791)) (node (lf 106114751766673) (lf 3326259) (lf 106114751766673) (lf 106114751766673)) (lf 48933166948361) (lf 53332689936415))) (node (node (node (lf 4764803079) (lf 7449927719) (lf 4764803079) (lf 4764803079)) (node (lf 6510092319) (lf 115457138711704186634747998) (lf 6510092319) (lf 6510092319)) (node (lf 12953526453) (lf 3490139) (lf 12953526453) (lf 12953526453)) (lf 122609439695047)) (node (node (lf 13624369291) (lf 1135039063198040236) (lf 13624369291) (lf 13624369291)) (node (lf 10920724715757726105608) (lf 9482770504547611443392) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 35738356211743) (lf 3187075) (lf 35738356211743) (lf 35738356211743)) (lf 16443482325)) (node (node (lf 113811198697607) (lf 66528306045013) (lf 113811198697607) (lf 113811198697607)) (node (lf 25841409253391) (lf 3277083) (lf 25841409253391) (lf 25841409253391)) (lf 55530505150469) (lf 6107521051)) (node (node (lf 14563844233) (lf 136905775325369) (lf 14563844233) (lf 14563844233)) (node (lf 168229171806260) (lf 3178813) (lf 168229171806260) (lf 168229171806260)) (lf 972891882211803272) (lf 140202833862871))) (node (node (node (lf 7305658333200028598407) (lf 66527500754985) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 9445881521099197104318) (lf 99517413531813) (lf 99517413531813)) (node (lf 3959775259) (lf 3195235) (lf 3959775259) (lf 3959775259)) (lf 123709085573325)) (node (node (lf 112709673787531) (lf 69826438324271) (lf 112709673787531) (lf 112709673787531)) (node (lf 828759099802157192) (lf 3424517) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 140200686117051) (lf 3441023) (lf 140200686117051) (lf 140200686117051)) (lf 14967054551)) (node (node (lf 114908697043081) (lf 1117027413064843444) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015240155303) (lf 3227943) (lf 105015240155303) (lf 105015240155303)) (lf 1630279) (lf 68725987057755)) (node (node (lf 14698143899) (lf 69827243630683) (lf 14698143899) (lf 14698143899)) (node (lf 12685090997) (lf 3293509) (lf 12685090997) (lf 12685090997)) (lf 120410282221707) (lf 9371950412022486253726))) (node (node (node (lf 13490004103) (lf 7449960491) (lf 13490004103) (lf 13490004103)) (node (lf 56628540153895) (lf 70926889590849) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738222026797) (lf 3359083) (lf 35738222026797) (lf 35738222026797)) (lf 123709085524113)) (node (node (lf 43431850270731) (lf 140203773485231) (lf 43431850270731) (lf 43431850270731)) (node (lf 102815948431499) (lf 3326217) (lf 102815948431499) (lf 102815948431499)) (node (lf 9371810785588483047582) (lf 2064508) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 66526963769429)) (node (node (lf 1745045) (lf 140204444672215) (lf 1745045) (lf 1745045)) (node (lf 8781505959783715651726) (lf 3391789) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 127007083520135) (lf 139103322218701)) (node (node (lf 14832607381) (lf 68727732084829) (lf 14832607381) (lf 14832607381)) (node (lf 7986470967) (lf 3293515) (lf 7986470967) (lf 7986470967)) (lf 1495245658989871116) (lf 1013431976714764496))))) (node (node (node (node (node (lf 141837671120900) (lf 843877) (lf 141837671120900) (lf 141837671120900)) (node (lf 990895282450497676) (lf 14020102025499227619420) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12416639143) (lf 3457357) (lf 12416639143) (lf 12416639143)) (lf 13758980237)) (node (node (lf 11342520453) (lf 1958123) (lf 11342520453) (lf 11342520453)) (node (lf 10846928735012546469894) (lf 70926621089857) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 68723839311917) (lf 3285391) (lf 68723839311917) (lf 68723839311917)) (lf 8855446076609906966672)) (node (node (lf 43432789811215) (lf 140203773255855) (lf 43432789811215) (lf 43432789811215)) (node (lf 1053944579064430763) (lf 3244301) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4362592313) (lf 12691900403601495457864)) (node (node (lf 14295408773) (lf 140204310323415) (lf 14295408773) (lf 14295408773)) (node (lf 97318524526737) (lf 3359023) (lf 97318524526737) (lf 97318524526737)) (lf 1035941177416278150) (lf 16980353237))) (node (node (node (lf 13221568645) (lf 1876165) (lf 13221568645) (lf 13221568645)) (node (lf 105014031999119) (lf 2089087) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524279119913) (lf 3424597) (lf 66524279119913) (lf 66524279119913)) (lf 12322848423038629232654)) (node (node (lf 5033385995) (lf 16980517093) (lf 5033385995) (lf 5033385995)) (node (lf 1384489) (lf 141304224686305) (lf 1384489) (lf 1384489)) (node (lf 16980123837) (lf 3277175) (lf 16980123837) (lf 16980123837)) (lf 6241820741)) (node (node (lf 87420906365063) (lf 141303419363537) (lf 87420906365063) (lf 87420906365063)) (node (lf 11611234469) (lf 3277077) (lf 11611234469) (lf 11611234469)) (lf 1153027620231119024) (lf 16711885001)) (node (node (lf 100615985488007) (lf 66528305946681) (lf 100615985488007) (lf 100615985488007)) (node (lf 132503030800529) (lf 3424567) (lf 132503030800529) (lf 132503030800529)) (lf 12101532535098123534344) (lf 69825364418639))) (node (node (node (lf 79187223900077411688054791) (lf 16577847527) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 24741763391493) (lf 141304358985951) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953526441) (lf 3277151) (lf 12953526441) (lf 12953526441)) (lf 131406606491847)) (node (node (lf 42332338626571) (lf 1957999) (lf 42332338626571) (lf 42332338626571)) (node (lf 97318121824421) (lf 3219847) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638576082975) (lf 3342715) (lf 34638576082975) (lf 34638576082975)) (lf 9003002018649834291348)) (node (node (lf 1140973581) (lf 13724918087123332661300) (lf 1140973581) (lf 1140973581)) (node (lf 34637770711055) (lf 3211553) (lf 34637770711055) (lf 34637770711055)) (lf 117111747322053) (lf 16846135515)) (node (node (lf 118759605059720) (lf 9445854497302812229816) (lf 118759605059720) (lf 118759605059720)) (node (lf 1482805) (lf 3350935) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 140202699612367))) (node (node (node (lf 22541129293829) (lf 66527500738633) (lf 22541129293829) (lf 22541129293829)) (node (lf 125905424130181) (lf 70927023841393) (lf 125905424130181) (lf 125905424130181)) (node (lf 12685107371) (lf 3391845) (lf 12685107371) (lf 12685107371)) (lf 114912858284177)) (node (node (lf 112709673787525) (lf 69826438094895) (lf 112709673787525) (lf 112709673787525)) (node (lf 32438613270539) (lf 3547567) (lf 32438613270539) (lf 32438613270539)) (node (lf 140200686117039) (lf 1294366) (lf 140200686117039) (lf 140200686117039)) (lf 16577716439)) (node (node (lf 936845489248256140) (lf 69827109511223) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403519221903) (lf 3408169) (lf 131403519221903) (lf 131403519221903)) (lf 56629748359175) (lf 68725718556749)) (node (node (lf 120407194820747) (lf 140204713140459) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058197) (lf 3293511) (lf 12685058197) (lf 12685058197)) (lf 1053955576194228362) (lf 12987084341976450695256)))) (node (node (node (node (lf 9262121092) (lf 1925349) (lf 9262121092) (lf 9262121092)) (node (lf 6375596059) (lf 14020102025498824769596) (lf 6375596059) (lf 6375596059)) (node (lf 12819292311) (lf 3408207) (lf 12819292311) (lf 12819292311)) (lf 13758931085)) (node (node (lf 13490069641) (lf 16846282987) (lf 13490069641) (lf 13490069641)) (node (lf 96218610196615) (lf 141304359002353) (lf 96218610196615) (lf 96218610196615)) (node (lf 11658900734477227950124) (lf 3457393) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 745557)) (node (node (lf 43433863536651) (lf 9372026984762365821102) (lf 43433863536651) (lf 43433863536651)) (node (lf 1417261) (lf 3211535) (lf 1417261) (lf 1417261)) (lf 106115691421873) (lf 136903762043081)) (node (node (lf 47832446984199) (lf 1144050661371723990) (lf 47832446984199) (lf 47832446984199)) (node (lf 132503030849705) (lf 3506479) (lf 132503030849705) (lf 132503030849705)) (lf 48933166964805) (lf 53332690034767))) (node (node (node (lf 11074183301) (lf 15369543845) (lf 11074183301) (lf 11074183301)) (node (lf 999886538786652302) (lf 69827243663455) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719529) (lf 3178841) (lf 106115288719529) (lf 106115288719529)) (lf 131405666967755)) (node (node (lf 10403029131) (lf 16980517037) (lf 10403029131) (lf 10403029131)) (node (lf 31338833174537) (lf 141303956250817) (lf 31338833174537) (lf 31338833174537)) (node (lf 16980091053) (lf 3408249) (lf 16980091053) (lf 16980091053)) (lf 7852433429)) (node (node (lf 113810124972175) (lf 17248952497) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685025453) (lf 3227927) (lf 12685025453) (lf 12685025453)) (lf 55530505183301) (lf 6241869899)) (node (node (lf 10134659209) (lf 113643749955258445950812216) (lf 10134659209) (lf 10134659209)) (node (lf 8855234388183685070992) (lf 3211577) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013061) (lf 105784551419033653416149022))) (node (node (node (lf 13355786375) (lf 16577781927) (lf 13355786375) (lf 13355786375)) (node (lf 55528088969221) (lf 140204578889951) (lf 55528088969221) (lf 55528088969221)) (node (lf 9150449853405433594024) (lf 3408225) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8781650092566125297862)) (node (node (lf 42334217707533) (lf 69826572574823) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121808009) (lf 3285391) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823216672815) (lf 3441021) (lf 69823216672815) (lf 69823216672815)) (lf 7986683991)) (node (node (lf 79724190736521) (lf 139104933028021) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142112669538808283150) (lf 3326241) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 117111478853765) (lf 14967070875)) (node (node (lf 50031738740763) (lf 2056315) (lf 50031738740763) (lf 50031738740763)) (node (lf 7852204085) (lf 3473729) (lf 7852204085) (lf 7852204085)) (lf 58829174300683) (lf 122609976598687))) (node (node (node (lf 9740061023700435124228) (lf 66528037642281) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026919682362613892) (lf 70927023808609) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12819325083) (lf 3539301) (lf 12819325083) (lf 12819325083)) (lf 123709085556937)) (node (node (lf 11610988677) (lf 140203907735783) (lf 11610988677) (lf 11610988677)) (node (lf 58827026554891) (lf 3424519) (lf 58827026554891) (lf 58827026554891)) (node (lf 140200551866527) (lf 1572928) (lf 140200551866527) (lf 140200551866527)) (lf 16577650839)) (node (node (lf 46732801122309) (lf 69826975162455) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015105904783) (lf 3522857) (lf 105015105904783) (lf 105015105904783)) (lf 12027736550504451858438) (lf 15101305051)) (node (node (lf 12684845205) (lf 140204578791611) (lf 12684845205) (lf 12684845205)) (node (lf 16443154581) (lf 3424585) (lf 16443154581) (lf 16443154581)) (lf 51132458688581) (lf 123710025179345)))) (node (node (node (node (lf 1409392645) (lf 7852597349) (lf 1409392645) (lf 1409392645)) (node (lf 34636696870927) (lf 16980599005) (lf 34636696870927) (lf 34636696870927)) (node (lf 16577388695) (lf 3539279) (lf 16577388695) (lf 16577388695)) (lf 61028197556295)) (node (node (lf 1138699) (lf 16846250155) (lf 1138699) (lf 1138699)) (node (lf 127004935774343) (lf 141304358969569) (lf 127004935774343) (lf 127004935774343)) (node (lf 12685107373) (lf 3178869) (lf 12685107373) (lf 12685107373)) (lf 1794261)) (node (node (lf 43433863667727) (lf 1657395039200723048) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538124849165) (lf 3408145) (lf 33538124849165) (lf 33538124849165)) (lf 141300197744817) (lf 136904298930389)) (node (node (lf 1252047979033059334) (lf 2039929) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 106114751766697) (lf 3227955) (lf 106114751766697) (lf 106114751766697)) (lf 48933166964745) (lf 69825498701911))) (node (node (node (lf 1105927) (lf 7047274567) (lf 1105927) (lf 1105927)) (node (lf 8191210140077751713934) (lf 69826975227967) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 136901614297257) (lf 3359067) (lf 136901614297257) (lf 136901614297257)) (lf 131406606508239)) (node (node (lf 11476787339) (lf 15369609389) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999397) (lf 9482770506747171700928) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356244511) (lf 3506553) (lf 35738356244511) (lf 35738356244511)) (lf 16443449557)) (node (node (lf 113811198697611) (lf 68727597867109) (lf 113811198697611) (lf 113811198697611)) (node (lf 6936768500368374268044) (lf 3162395) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 55530236715013) (lf 8255168603)) (node (node (lf 14563860617) (lf 136905775554745) (lf 14563860617) (lf 14563860617)) (node (lf 450613) (lf 3391803) (lf 450613) (lf 450613)) (lf 936859236700815496) (lf 140202833862875))) (node (node (node (lf 11208417415) (lf 62129454243913) (lf 11208417415) (lf 11208417415)) (node (lf 55528894275589) (lf 9445881521099734106334) (lf 55528894275589) (lf 55528894275589)) (node (lf 8254890043) (lf 3514795) (lf 8254890043) (lf 8254890043)) (lf 8781650092566125265038)) (node (node (lf 9887797121270128132100) (lf 69826572574767) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 792726454291169416) (lf 3350935) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 96114251522628260181950494) (lf 3359103) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 7986667591)) (node (node (lf 114908697059465) (lf 139104664330421) (lf 114908697059465) (lf 114908697059465)) (node (lf 11142328850567594819598) (lf 3309861) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1026932878649892996) (lf 9224371956933029609626)) (node (node (lf 1270064576834265098) (lf 68727732002907) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 7852171301) (lf 3178821) (lf 7852171301) (lf 7852171301)) (lf 120410416455883) (lf 8265145767599913156766))) (node (node (node (lf 92918464454791) (lf 1925227) (lf 92918464454791) (lf 92918464454791)) (node (lf 25841275035655) (lf 70927023611969) (lf 25841275035655) (lf 25841275035655)) (node (lf 16845856923) (lf 3506535) (lf 16845856923) (lf 16845856923)) (lf 123709085556881)) (node (node (lf 1171471) (lf 140203907735727) (lf 1171471) (lf 1171471)) (node (lf 102816082665643) (lf 3211529) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551768223) (lf 1835104) (lf 140200551768223) (lf 140200551768223)) (lf 66526963769431)) (node (node (lf 1243039680132456452) (lf 13798705064517816729654) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 7010555477762724118670) (lf 3309867) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 113812943986823) (lf 123709890928845)) (node (node (lf 14832607387) (lf 1135045110511911098) (lf 14832607387) (lf 14832607387)) (node (lf 3825655847) (lf 3195211) (lf 3825655847) (lf 3825655847)) (lf 1495245658989871172) (lf 141302345474265)))) (node (node (node (node (lf 78582687194285503361908741) (lf 7852564517) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 122606218076311) (lf 17249050813) (lf 122606218076311) (lf 122606218076311)) (node (lf 66524816023607) (lf 3277139) (lf 66524816023607) (lf 66524816023607)) (lf 61029271330887)) (node (node (lf 5033271307) (lf 16175161517) (lf 5033271307) (lf 5033271307)) (node (lf 1035927981531660455) (lf 141304358772929) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12953559221) (lf 3342709) (lf 12953559221) (lf 12953559221)) (lf 6241853525)) (node (node (lf 81605370723245044522893318) (lf 202318730371176) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1351112876580225036) (lf 3522833) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 141300197695665) (lf 16711885013)) (node (node (lf 14429708439) (lf 66528440295513) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607917) (lf 3424565) (lf 132504104607917) (lf 132504104607917)) (lf 57729259970569) (lf 69825498701855))) (node (node (node (lf 2617368583) (lf 7986798663) (lf 2617368583) (lf 2617368583)) (node (lf 6510092305) (lf 115457138711704186634747966) (lf 6510092305) (lf 6510092305)) (node (lf 136902151184565) (lf 3244381) (lf 136902151184565) (lf 136902151184565)) (lf 131405532717255)) (node (node (lf 13624500363) (lf 1080992568731861164) (lf 13624500363) (lf 13624500363)) (node (lf 10920940896786378440740) (lf 9482761497348356702400) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 69823350956087) (lf 3219847) (lf 69823350956087) (lf 69823350956087)) (lf 14832803989)) (node (node (lf 113811198828687) (lf 66528306044981) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026049810471) (lf 3293467) (lf 61026049810471) (lf 61026049810471)) (lf 55531042021381) (lf 8255135771)) (node (node (lf 14564139157) (lf 141303956283609) (lf 14564139157) (lf 14564139157)) (node (lf 1499317) (lf 3244349) (lf 1499317) (lf 1499317)) (lf 1663051) (lf 123710025162911))) (node (node (node (lf 1122313) (lf 57731273269289) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 9445881518900173848766) (lf 95119098552453) (lf 95119098552453)) (node (lf 8254873643) (lf 3228003) (lf 8254873643) (lf 8254873643)) (lf 132505178595533)) (node (node (lf 11610988683) (lf 61030076637231) (lf 11610988683) (lf 11610988683)) (node (lf 1400875) (lf 3449251) (lf 1400875) (lf 1400875)) (node (lf 106115691372719) (lf 3473791) (lf 106115691372719) (lf 106115691372719)) (lf 14564384967)) (node (node (lf 114910844559501) (lf 1135041811574325428) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524477583) (lf 3260711) (lf 97318524477583) (lf 97318524477583)) (lf 47834058006599) (lf 68725718605901)) (node (node (lf 12550627467) (lf 69827243630651) (lf 12550627467) (lf 12550627467)) (node (lf 12416622757) (lf 3342661) (lf 12416622757) (lf 12416622757)) (lf 129207314800843) (lf 1843297))) (node (node (node (lf 110512261111943) (lf 8255266891) (lf 110512261111943) (lf 110512261111943)) (node (lf 56627600613383) (lf 70926889525345) (lf 56627600613383) (lf 56627600613383)) (node (lf 68723839311931) (lf 3391851) (lf 68723839311931) (lf 68723839311931)) (lf 132505178546321)) (node (node (lf 17043571204103) (lf 131407411798191) (lf 17043571204103) (lf 17043571204103)) (node (lf 129204227498123) (lf 3391755) (lf 129204227498123) (lf 129204227498123)) (node (lf 9371806279240076607646) (lf 2080894) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 66526426865737)) (node (node (lf 12147925125) (lf 140204444672183) (lf 12147925125) (lf 12147925125)) (node (lf 8781505959783715618958) (lf 3440941) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 127008023109831) (lf 15101305037)) (node (node (lf 103364428988556) (lf 68727732084797) (lf 103364428988556) (lf 103364428988556)) (node (lf 3691307031) (lf 3342667) (lf 3691307031) (lf 3691307031)) (lf 1495245658989821964) (lf 1153045214564942040))))))
set_option maxRecDepth 524288 in
private def p700469 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b4090812f000e33b40078cf501020c6c28687e70bee130c19d83430c2a33fc48d804719f2116c67d89b3135e20d44bc445b952a296c4bd858b054a116c4de872719e2019467483a705b5116e0e4844d19d20194678867f0b75083618785ed19ee2a0c4fd850108f61d6459b8ca103a2074c1dd845108c2116c348872b0e7212c4506878b07ba0fa46648ccb0d6607245758adb011e023466b8c4f191633c467487e71b321c0467c8cfb139a2a5467f81cf9482290c41d897682ef05b406181cb03fe11ec100875902ee33ec53e81cf084a24ec1068da115b6332c5074da182da030c0e582010ef61dbc34d8ce70f7e07fc23d8bcb0a1a067c2598230841b0834507850d199633345e541cf802e36840e7801702e205b406181cb040205dc67d8a7d03fe11ec3ac809b16422b0c59b81d108c236bc5e58adb1b63332c5064daf81362c845618b3703a2116c673816d0186072c100877b0ede1a6c0ff847b0a1a1c340cf8da7883607120e7c17719f629f40b680c3039608043bd876f0d361b244fd850103fe11ec3ac809b002e083411c817119ca034c3868b21061e2b0c59b8b931832073c0eb869308a2117423086a50d5a12c450683dd199633440e48adb15c2017c047808d17962fb45c08cf119d2143418d82b70b51073e53e873f039e28341de8ccb083e2b6c6cecbcb0a1905de0b680c3039608043bf8cf30ef61dbc34d81ff1ac236740bb8a6b150233fc67c87bd10061a046728239019e339c675819f0952125c11881c51b3f10141e241779b3e005c0bb8da1960e2b2c592cb2502e105de6d08ac317262cdc6cf8d9d02da030c0e582010ede35843bd869b13f607fc23d87591b4e1cfc5068ccb15b62f2c0bb820d0472073c67283bd0a1a36b620d841d039236ae0468ce882ef36740b680c3039608043b78d610ef61a6c67387bf100636845618b370136074422d83bb13f6369c39f873d0e721a3c00b8ac1000e367c0ff847b181e05dc67c86810cd219ec6728cf519e2051c6d4c5630c4d05de66d89970d92005c0bb850d19fe106c4be89ca9b4f14040b680c3039607fc04d801703a6075c11c845101a60c3c25883dd07d2071437789c69b43367c00b8da09b3f36740b680c3039608043b78d610ef61a6c4fd850103fe026c00b83b9078e36946d38d9f061e29ac2588cff08d611946bf4da5960a2c1c5618acb166e2c940eb868f02e5367e6cf8cf907b20f341e38d9d02da030c0e582010ede35843bf8cf30ef61a6c0ff847b0eb2369c0678ce5141e1a04665880315b61efc5e58da519cd369e0b680c3039607fc04d801719d6034c24b8239078a339c0d584390389367e1ec816d0186072c10081ff08f61d645408a0f19962b6c5e58d9e9b4b08342864b09959e2c226cfc3cd02da030c0e582010ef61dbc34d81ff08f61434259820d19ce1efc6cf4d9d932e05b406181cb04021dec3b7869b0d9207fc23d87590136005c5318aad152e1fb467c8cff1b3633246658aeb15b6335c5e58d9d079a05b406181cb03fe11ec28684b3098a368e6738d9f833e08c26cec09b002e36741dd84b913aa05dc3478d9f1586368659081709b3f2cdc65081d3041e367a0bbc17716422b0c60c8ca10d261ce46cfca431482233c4bb4d9d82da030c0e581ff08f6005c0b8809b16422b0c59b8b9303ae07441de873913a6131452083f90a19366e5068a0f13aa274c1ec86af03ae05dc59b8cbd16413666438891e9b2f12cc2628ce7025a08d26cac54b0b79364e6b089ca9b2329d45408cff19fa1ef46c04d8f8ef61a6a6c6cd8d100620043b68d609b1b1ee43df8d611b0220126c5c7c1120e04c433586569b130cdc6754d65918e23546b2837c9b0f25344a7894b0d360f146ad87bd12fa13cc52f4d85944a253c6bc8d6d89da35b26c1c7bd1acd35de4f48d769b031de43b6869a9aff1ef44be8a5a9af3252c6bc8d5b12fa296268ac67d0f0234526bec67d0e4216ea6bdc7c1120e297245ac8b519d535e64a6894b0d36356c6bbc7b714b935d6256849b078935ce4a589c49ae323f44f38a589adf35843f789e914b535863858d609adb13cc1e24d6b83c208026b4c5310a5a34d60038d350d25359e4be86f09acb04c467a4d639002201436e87b71ac31c5c34d4d5f8252048c0074d29874e34a26aec8a71136204a6adc8fd1206204a6acc9371365355e6488b809aab16f42dd85490a96204c2be800e9aa7283c4d98ccb199a32ba6a8c035001d353e424881289cf139c6764d4d989e352e6668c029a930d4c155831c9a8f092418e4d4593aa2832456ccfd115a33ca6a1ccf911ee24ca6a0c2df063d34fe631880a9a7b0b841aa4d3b8ed61a6a697cd2f126534e640f83209a6f001c5698ad09a6b307c699cc87159934c652b8cfe914333cc4508cfc9a5f221c16e82db1052212c4094d2d885e10ec1e24d2b999a313a694c89b114e204c693c8ef126534964768cec9a4727344e5894f13060f12690c443086e0f1268ec86d1a39347e543886f1365347654389b29a371c2438a869a9a3322a46794d178d52252268ac72115462012689c417033e264a688c6c507de2572687c0931a153436436870113550a46674829119d9342e20d842905b30b646744d0990da1c042d04d07817217aa682c64f0cae02e42f44d03936626ac1fc89789a0316a42d0803d0ae1) (ReplayFast.packedGroup 6 0x30667178165074e0e340978cf919da33d446c8e368d4b00dc2f68dc919fa33ac67d8cef0a0e2ca45698c9d16462b1c5d78b2115862e4c23d8cff19ce1d641e6841b19ee05b47188e2b0f161cac3a187450e8e1a941dd8dad083a1bcc3938ce9011a070460c812d02b2089c52d897b054a0b6a60cccf10bda2ca45698c9d16422b0c65d8c5b19fe339c67b823302c613dc1d38ced19f21a0c30986af0d1a159460c8c4195b6332c5068a0f13ca20244a34c1997da322c2d185a7123614bc42b88cd10151abe6208c190d261ecc3578deb0fcd1a965918ac7175e2c845618b9319ce0f3420d816d077a10b471380f7025a04bc0ab8ced19ea07241708e050de61a945c3879515d631343f34e2799f62ca45698c9d16422b0c67f8ce7046613dc67682e10d4a1a3471d8b8715d62dec6648e269c7709dc01b8e0506a204544638cf514ae199c32c897b0b111a966208c190d261a943578a0f1992332c5758adb170e313c70287e7022a1eca71cca0d08c6332466c8bb49c6300dc67e85ed19de141c3ac841b02da38ac3c587430e8e38bc71883f7083a33a404683a7071a07040b28cf919da089c07b8a5d118e38de1ab891b1c672e1c66c8c889c6333ac67d8cef0a0e11ec1e6841b077a10b422883c507d238cc7188adb16fa332c5068a0f08be251c40f831a9c632e247184e358aca169a719cceb0d5e283c6648aeb170e38c671880f7025a33b41708e049c6308bc0b281b7139938be0b3816b1c5b04842304e2b99f6106c714c6b30d7a2732713c31b141e389612489469c1f28346648ccb15d62b6c5da8c8b08c636641708e0f19f1388e1c883a9074633b467c8ce91c43235c70fc86f122d38766b084331b5d3846700898b1c2136862708da0943f287c67e4e1b9b8233aa454c89d115123b667688ed12652cfe6258b3e9c332b5c64f4e17939e283270ac67b19e1384e23283c49b3f0f742328d9e9c231ef452d846b1b79383e1ca8cec9c1b2bac58a4e0b994625da6fbc1d71bee1a4a704c4191c0f33a41468cec9c0b09dc1a74e039592001a50ac7870eea285434d4e0189ba138c1e24dff8b52168c41b857091d723ac47888129bfb124c24f83c496832b5c5a0448f977a123a6fdcca5183937e647b8d6d06f135ce6068cd917d522a64548812942b25f420d8d731396271436e8a1514ae23a647788e89bef30746528b3a91eb23d44994df5997a32ea6f9cb0501a937c662b8bd08cff19fc6784def915e33aa6f6cb93077937ae5658a0e9bd334cc0034b4395c62d0a6f3c7cd11ea193a476c8f311da22ac4094de5838610240e44de3997a2e4a6f0c8f311da204a049c09319d1377e65f8c429bbb289c3ea4ddb8dde1b9c1184dd9938a1b844e64dd798a637566488b1a97a72b9c5e94dd399222daa6e8c9cb19f5373e5618c190d2523a647488129387270c67d4dcd939a33ea6e5ccd9170d020e041800e9b931a5434c878a9b8f2ce448f4dc59922323a6e1ccf511ea33e26e0c4a9092e0f126d2c1c50392012c0d64a95952a33ea0bbcc5718a9026e0e5816d018608040ff817719de128c6758da5013608ec067877f99ee1dfc679409b82da030c0e581ff02ee33bc24f8493078a080404d876f0ef6366c34d4dbd8f7a296c52f888f13ed36e66b08dae9b6f2b9c5b74daf930a272a6cdc431034a083a583ca0d148626f666483d599b2335a107c70d0389026e6728da5041e05b406181cb03fe05dc677849f09260f142538cfd08f608043ac809b002e33dc21883d501aa36bc583816d039608043ac81ff08f6129c67e849f09260f1467b8daf0bda10c46db81c503821bcc359808f0f161a644de872919fe25fc6cd4db782da072c100875903fe11ec2538cfd093e124c1e28cf71b5e17b421881a5082e366c67d8db71b72149c6de81c902d61acc394878b0cfe1f9c3a1874719f22ad46298a6115c2231c6dfcc8f123536f6047808d19e233a44de8cff0fce2a746298cf91b772b846478d989b730ea41d18cf919d221bc6954db78de61c040e4808f19e1366e2f68cf719fa1d646cd86f30d661e2c3a18747137a33fc54c8a5a9b3733f43ac816d0392272c047808d155e2a646788ce919f233fc6cc8d9b1b6b322c6d9cccd199536be218816d081e138c0e28cff0de626f653489bc9b4b05b406181cb03fe05dc677849f09260f14100873919cd36863b7877b0d3606ac3df8230810b02146784d2b923e1f9c59ccc8f1922314a59bc9cf164b296c67f4b0794c629fc29383a919f12b2e6958cca937b366c6658adb189e1f9a41ac78d0f3608cc0978cf48e7313840ce843104620714356c7430d661b7434d417782da030c0e581ff040205dc67e87810f0e35d43ba8cf70d3608f411f8ce719ca0f660ce83d900ea049c0e186dd045d0f660ce83d90dba08c4117840502420704230c081001d0f660ce81c503861014040822d0242003a106c41b085236ac0e041778136005c0bb8cf7047a08fc10683d5960e369456583b9164908366728ce719ee2a0c4fd850102da030c0e581ff08f608043ac809b002e035406985ed061e08345618b2102e205cc1db83b9078e0f341ec83d50d1a1a7435286ad03a212c4507878b16722cec1e1846b08ca33246658cd10d321d0c5638acb04622bac56d8ae10466328c564818d00a22ba45e58c4f191632bc5c08c0701ee)) (q (ReplayFast.packedGroup 6 0x2acc11c8cee9d3b1f0c3fe4e9b8b82170c728c6931016394460f4a158a5617bc50a86c69d331f1452e4e9791b2246274aca5d19fd3a4e42188390b4d296e6738cf914b633ba498c93119f13a4624483209d1f09d426783569d1b1d9c2ff4e8b85c213241aa4e8985c60d52743cadb180617f2742c491093a0f12741c5c10b8a35a42ff4e819cfe128424a83c51a5a39c273fc5290a4a136c6964e7998c225245678c9a9ceb31844054e6b87260e941cf8ced19d233ac08488e710e6033c0a68b1516322bac56f8c0d17de18b43158e750b51368627084330a4d317e62f880a9b371f0c67a4a5b9cd633f46cd86990f721dbc3ff88010e4a33ec5328cff09d236843aa8a5d14b623bc49589930862149a6d0c72519f6299467f84e90f7236840ce81b91bfa148a73bc55f0c59368611884e109b613a41e28cff087a299467d8725038a0fbc4e64d9b9cd633f473b8e790d361c340cf87ff1cf6366c0bd81f11b420f126cdcd9b041e39f621e83c49cf7136c0ed82309cf339ac67e8e770e321dec3ff4e778f7e1f1434d8cff0e32299467d844b139a254c36281c5033a08ac1e284930a4539d62b1855f0b8217146b44e7189c2149a735ce6b1b0239c440288010e321ee434d4e719ce210f421883c5092a136c49885249ce709cc4294e718cd239ac7368e710e321fbc34d8e75033a0f142508e729ceb39b473a81c11cee0f9c7394e77878a13840ee82309ceb39b473984a1078a13842938231046a0e4c0f38049028139ce49885289ce336043ff87b90d3639bc736819d04560f1425085229cdf05f40e24e6d892a136c2914e6b8e1a1efc3c087fe9cd3059c0b5812101052b0e48d891f141e28344198879102e2b0a3b8c7830ee21a6a733c07d0112003a00bccf719de08fc00b4b2995a62ca2732c571000e2f8465f8ac4973b2e743498ad71845398e5cc83bc9cc3001c08f8ac5197e2c3a52fca5f19fd34ce69983bc8137048404d4e5f91fe33b25a2cae716892b560038ad715a939764058ad718c924064808cfe9cb72b1c5f04e5989e20f1272bc8d9123539561de8e5390162e64728cc8718c1393e09787c90ca9393665d80d49c3338641de4c8f991e2e1a70ccb9d1c32251a725cae117e12b0e4a3880b1586325a724c4f70fa608d2699c0071a662e621bec37d19d9391e0ec82009b7f2b846df4e4591b22472046c08d1c870e3471c4a5994b233fa720c6611c752b465688c4b18c536ee6dd8c529c7f1c7c4a686c69c7b1c7c4a689cc9c5732446094017802e38ac67b4e3b825e059271cc12d02c538c66288e2f99662fba716c737141938ae6778ce5083605b406182010412383c11e8ce69c1f11a40ec81dd08c207240e0819b033e0674007869b078a1ad41f28034851b0e0c1bf837d051a0bdc1e24de390da247a32fc65f19e925f64be8cfe975b1e6c522442d885a0ef46f18bac802f005c7078cee917322e46754e2787aa2f22620ccf3188233aa707c23f19ed37ae1de8ad7173936b622883c49a1f33646064cbb800e2c1465e8ac0991f33645e44c41916233e24e5c41713952ce659c891a98332b84647891e9727235448e4b239c5e01d40b542fb85f633b2561ccbd18b5285649a8a0e8b5f194467a401799ee33bc11e801688c301d423043d99832369200bccf719de005c5458a83151229dc67c8cfd19f6285467f401799ca339c20d8cef02da030c1ec801703fe07643a48c410b5e33ea3c2c27306ad0f3646b891a8137049c007408380ee020a00bca270eb20f34677809b002e05b4061847b03ee1e14214841f188205c467487430eea0834590808d19fa06745618dad1b822e4c0968ceb077a33b425c89d505c238e23c2ccf719f607dc3ac83cd0836005c0b6817116422c8c5618ac715822e4c5d787850e861d143b9877519e633f465d819d038208bc03a8e2c99770f3404d801702da030c6e08ceb0192001c01b8cfb08f6289c20d8cef0a0e32ec379872719e2343c674842d011a0fe40e08dad025a04bc1138ced19ea20d447387e7148a0f546264dad8466058c232838d09f1343e20e83bd13aa38e470782e119da04b411781b702c532ee20d81c91b5a02041de800f13aa38e409082df01811e163528e290d350f666738cef02da030c1ec81ff0e9231043c28cfa9883106c2148ce9041a02340cf81c918331acc34d478582da07fc3a481d9083616be352869b0d6607140e4819b08c106ae27a87d1035608c222dc78519e50f660fb8cff19ce0f3420d801702da05c422d83d9033a13d40e282310d661f2c34d445b96422b0c5c981f719fe339c1e6841b19de05b40618dc108b6265c1068429083e066c0cf8ce9077a023422881c9078a1acc39483e50d361d0c3a287470d5e089c27b81650b5e00d4687800f054a030440883068d5f296c52e88471a25116e6e08d7503ee339c20d816d19f6116c67987850ee61a6c352c713033e071222dccfb19d633f4677850716462b1c5d78b2115862b0423d8cff19ce1d641e6841b002e05b406185ed0192372400380370d4a017c01c803b0382072437986b30e4e1e2c678872b0e861d1c0328ce9085a0eec60c86af025a04bc113845b0d051abe6788b2915a632745908ac31976316c67f8ce719ee08cc0b184f7074e33b467c86830c261abc3468c411712322c1a78357123e21f446988631015) (ReplayFast.packedGroup 6 0x8c40e38235016a399a1c5cce9071633b279dc7190e1a1a6a79cc06d0e4633c279bc803100a1eec6c04f358efa1c8c4024e0d82123a2a569ce0d0c592b3e21f84330789095e53289fd13aa26b44b289671be21a4c4118c1f18422b3c5698acd1736001c12b83bc9d6f25944b1856f0d263adc5f04b9394da2e4a799c44102f60722798c939126e37c2797caa71b022002328c0f7020e33d42eb86509e5b09e413b8ad09e57176c3284f29922e2b6c64a8e8f15cf2b9c5c848a5914a33aa793c5730ca13c966498f2398ae2c7256dc91719162b6c6658f21941a283c78fc9d513a63c7649c893b17393a960568ea49a771ddc69d4f1b8cde2004401876b1a353c660b580e7013605a2512ca25116625725cecb9d07793c5e71983549e2b0bdc26c83789e27012405b800e9e230b6c16a802504e11f6e0bc81c10e72008410047d98fb21a643ed437f90220a6c1bc837f016e0c2a787c31f06420b8417282450492395273ec4311cf92c8e5918ce69e1b12cc2608f0b845a339a714ce2919f536c656d89cf1b613b6612e83f095c333445708c070bfd1f0e3e18cec8a4b3b64696849109ba1492591c46101b62c8a6efc5291bbe149a784caad1399328665e8ca09e0f1e94782cc1f0d253c0e45588e912650cde19b88ab1e030f7c137422f845e339a77fc23119cd3bf655988029df7299474f41898ef6062277cc12102cd3bde05c800e9deb2c8c6734ac7958e2b145ca800704960ef2779c9350d8d3bc65068eef980e32446684bf393a2274c7284ae395c62fca776c9a5134e16a2774ce711dd137063348dc094b729f452d4eeb8986290a774ce851cfd39c62178e709bbf138474247b18d261ec46ef8c1a9dcf158442d85a69dcb14bc2ff4ee38c5a35cc2d34e878ac2157c76e8e9b1d0e303a770cd4b17d93b7e6d98bec9dbb18ac575862c9db73b64218843d1d0a38042924ed98a52149c24e8e009daf17142e0855f1a693b565128cfc9da721242d94ed186fe33b2560cac1000d323e64783549d9f002c00680949cb305f410148af99da13ac72c45cd8a4a33ba1c4c439088a0f120c4c1890712008400780f30b9a1c640be807d115e1b1a766c14d163f2b9c58f4ecb8abe1be44b285a51d6a26c233dcc91196913c62788cec87130e2433a867b0b9a1c640be86c7004e22ba762cbeb0b453b0e1cd89328117022c03f800e86f70dec67648918ca2195c44885e89b830e6c458c933115623aa1c4c17d0e3206242e686c7004e003c03e838887030e0467643898312173438c86c7004e003c026804b0d3a1a5c10481c51d8620143fe847b1b8212bc251841b080a10e474e8a6315361e3467e8cef19f633d467f88b119da0e2476248b18986239c71388151162155a75fc0e91d7d3b261398ec792c21062762c92106520de2761c2010412125c0f5418981be06242d549cb926e283a2d5c17d0401062606f81df0b5637041e28189041116ae06f88b1016a3afc34b89cb0b56003400584350129272e45880df016a3afc34b8ec30b57346c4e5867b0d2e346c05e80b50b9a05f440286c70b5624843294ec3801a002c2e680950e3205f40e2839b0d8e104c2ab826105a93afe34083a102cd272e0ec85cd0d2e1a5475f8a9b0fba05f436389cb0ff93afe2e68ebf1d8305f43634ebf900a272e005867b115f22ac2ab45cd8d6e1b142e682091b8222bc21c8aad1396071275ecacf1ce9389e713850c9a9f24cc44f8d4e915f0fa44574eb98d262cb475bccbf18352b464058ad1000d389e7138e9e9d631e343fe4ead8ebe274c5054b6387da09ba56bcad716c5397672e8b3483330ef40cc8ea9972a32fc5964e9f948629144e889d31be325944b18e5095d7157c74d47c385ee0dda2e6c02101be003c024804d009603a467280f319e6030c36286b700be01ec03e8cf11d4e17346e081f3094610141168ea919dd17361f1841b19d2003c01b86c5126a1a7410181cb1be2298c5598aad154e2a6c6778cfb089e33f44ad8cff10e60fcc20288151d3e08d43c687c319ea17340a6810919da0e241bf8377118e0b7c5754df18d8a080c34b8df119ce07ac11c846f19de0e7c2924df18d8a080c1f181db078a10e445745cd963a37c42e648af915e22ac4ad4aeb95d63ab42e28eb895d721cc75b8c370d26306c60f8ac7159e2d6c6308eb115d6303463e8ebd1d36258c2b089ad1d6a169275ec6250ac2202c75dc9d111093ac65b28cad058626b4420828a986f17043af8eb10bf230dc66c8c009d733adc75685c11ad13ade2af86f91366169c75ace4b19693ab67568eb11d6603f46b4855f0df218944d98c0d19b232b2759c62b1c1b05347068c0c9d63274c3af87409d5b30dc61c8aeb15b632b460789b315bf163c31245cd94e221cc58a8b1915d62b7c5c38c0d19ae2da465882c3058a26cc4d688410df23ab428684c3097228dc1458b5b158e2b145ca8c1b18ba0ef4349824d0496202c00385cd01fa18aa756c50507a23ab408488e706aa18ac22a83110152220c757c3bd05e62e5c6528b729d5b33b41458b5b158e2e541de847d08ae33ac52188c711aa0dfc755c38919f13aa6672823919cd3a7e4cb83e30d7a1adc34b86951d3e2014553882512b53a9e0e281c900963a96010800e9d47106c2148ce903923a8603d8087001d3a7e5138ce70d0219a467287dd0ffe))) (q (q (ReplayFast.packedGroup 6 0xd6c67642ff85fe33aa17ccceb05f233b2180c30119d90c161828cec85fb0bf4675430986720c3c184430d86720c321bac37519d90dce1b98cec86d70dac676436d86da33b21b4c36919d90b261648ce8851f33b41478ce885470a9c15142c7858e33a21afc35f19d90d861b08cec852f0a5c674435d86ba33b2152c33905490a6e14d8cec852b0a546744293852633a214cc29919d90a8619c82a705410b361668ce885970b2c67444ff8672082c51384fe853f0a9c19c829e853b0ce4153829c9327265c4c941ad841606b26b6ccff1ada33b2227c997054e1404227449999fa1264675449199d6124467742f799da0bdc675449599fa125467749f193e233fa4f6c9ed19f907a60f48ce689c733bc2718cfe844b089467345138a2633ba287c50f19dd13b667f84ed19d90dbe1b78cec89bb33bc26e8cfe86c70d8c67644d999da136467744df99de137c67644fb8672082c513850109f508ae1158ce6844f089c67342218442339a28bc51719dd145628a8cee89fb0ce41058a270a0213f227cc3390a02289c27c44f799fe339c27b8cec89e313c467344ef99fe13bc67344eb99ce13ac67644e999de339c2748cfe89cf33bc2738cfe89cb33bc67384e519d9138667784e119cd136e67784db19cd360e67d8cff1b0633da327c64f19e9195e32b8cf48cb3196467a4d8b99ee33fc6728ced1b1633d22a4ccf30a9233c2307c60f19e5151e679854719e1154e2a98cf28aab16342f685548a9f153c678454b99e6152c678454d8a9a33c22a8c55119e116c62d88cf0956b27ec4cb87df144e244c55a4abd932e244c3ef8a270a022af26b2cce51aca33b216ec2dd19d1271e4e38cfa9a5f33a46978cf88a43148467745278a4e33ba4e4c9c919f527164e28cfa8b7316e46784d2399f6348c67e45b78b6e33c22dec5bd19e116ee2dd8cf09afb33ec6788ce51afa33da2d9c5b319e124ce4998cf89b0b33ec67f8ced19fa361467b48b5916a33f2294c52919dd148e2918cee8d0b184c489858d0bda051434246838fbe184c2f689130b1a1a0a344c7df028a184c489858d0d111a2e3ef89130b1a17b40a2868a80ff33c403f8ce8812333c4672809119d1053e0a78ce482bb0574672415782ae3392168c2d119d102260448cf0811f33c40478ce4810b0214672408181023392043c08719d1056e0ad8ce4859f0b3c6744093812633c203bcce500ee33a20b0c16119c90ebe19c8913028a0a9c18783ae875b0a9c2808339061e244c1d6426f854e09ba136c2a7061e09b2318c63119e9178e2f18cf48bcf184c2f685e68bd317b42f445eb8c2617aa2eec5dd19e5180e3018cf28bc3178467a46078c0e33ca2f2c6130bda17922edccf30bb633d2300c60119e502560a2858d054e025207ac30f0bda051407a41418672184c0a2814082c7058c67242338466339a11bc23719cd08d611a8ce682cb0594672416982d2339232ac65519e9156e2f6855a8ab316342ac470f99e21c3c67d470b99ee1c2c67d41a98352339a0cfc19f19cd22e667988b919f90cb61968cea86530ca467544a399de128c67544a9895233aa257cceb095e33f2252ccfd19de129467540ef81de33aa076ccf319ca03b4675439999d633a41cc8ce4870733b4675838319d10e7e6758cef073e33e21ceccef19ca0e74675438599d633bc1c28cec81cb33940728cea870f33ac672838719d91f763098a2704161f720a1c3390c26082c0a143b18672244c2808145061e0ec21d5c3390a020a9c0a2830f07550ece19c82a7028a244c28083b282cf059c672416b82d63392304c60919e503c60788cf28cc333cc672866119e919766798cf70cba33d2305c60b19e5037667980dd19c9039e67980e719c9346668c8cf88ce733c4672867319e519de6798cf70cee3392456c8ad19f119c667c8cf10ce233ca33accf319f219d467b467999f2339433c8cf29ac333ec6b08cf68c0b1814679460d8c1a33ca3bcccf70ef233f23c3c78719f91e0667e878119ed360667e8d8119ed1fd63fa8cf68ed733cc3b58cf68f0733cc3c18cfc8eef33cc3bb8cf68fdb1fb467b4a1d943a33f23fcc7f919ed1df66798cf70efa33f23bac77519f91dce3b98cf28f1727ec3ef85ed0f151f3667f87cd19e91eee67a87bb19ed1ef667f87bd19ed1f4667f87d119cd1ede67f87b719ed1fa63f48cf68fd71fac67b47ef8fde33da3ebc7df0416184c3eb47d98c261f7c513820b0fb1366e3ef86131bb91f2667387c919e91f3e67387cf19e91f4e67a8cff0fa6339a3e5ccff0f96339a114c22919cd1f1667b8cff0f8a339a6c6ccf71b36339a3dfcce70f7e33da3dccce70f7233da402c80519ed1ff63fe8cf69007200c67b44b18a0227ec18784b0957727ec3ef85011226289c55d4ab793f6265c2808a2712262ada55cc9fb144e14043ef899715712ac66738cfb19fa363467b439399da33bc1c98cf887170e2c677439199de33941c88cec953333ec67f8a9919dd23fe6778cfb156233da1d2ccef19f20e9467443a999f233941d48cee8fab23fc4828812845b08d4116874f0fa93d0e413855681d333940748cea9e8312b40bd83c10d2e1e1c4ab820304121b1c057854f1cce003c0f5819b03852736546894f13993cfe5078a0d127627541de4f3d98a229766598cb094af29742088a568f1333f43c48cf28463) (ReplayFast.packedGroup 6 0x113667d844d19d110fe67d843f19dd10ce67d843319dd112e67d844b19dd12ae67e84ab19d51276675849d19dd128667e84a119dd35d66ba8cfc894f33f42538cee8a3314646774497892e33aa24dc49b19f9124e2498cee9a2b33ec6788cfd19ca345467b472799e21c9c67d426b84d633aa130cceb04c233a2133c26719d109961328ce884d309a467545b58b6a33c216ac2d519d10b5e16b8ce885a70b4c674425d99d20974675425f99d6097c67442db85b633a2131c26319d110ee674843b19dd10be677842f19d134b66748d2d19dd348667d8d2119d136ae6d58ce4889333ec674844919dd349e67c8d2719fd34a667c8cff19ca33a46948cfc8af715ec678457d8afa33c22c0c58119e901e6678807919c901f603e8cf080f701ec674407580ea33920f2c1e519cd079e0f38ce683b30764673436786ce33b2320c64119e9088e1118ce68c93192467a464d8c9a33d2091cced02463392094cced02523392095ccf502563392092ccf5024a339231dc63b19e904f667a813d19d904de676813719e90486672812119cd04ce676813319cd04e6676813919cd049e672812719cd04ee67a813b19cd04d6673813519e904b66738ced025a33923bdc77b19ed253667d894d19f91c7638e8cf08e3f1c7c67d47198e3233da2c2c6130b1a16124c8c997144e26423e0ccf719fe1f0467a457399ea15cc67845df8bbe33d22ecccf50bb233ca31fc63f19e918f631e8cf48c87190c67a46458c8a33d2317c62f19e915de678857719e904c667a8ced02623392478ccf511e233e26e1cdc319fd23e667a8cf911f233b209fccf519da04fc673412f99ea33940978ce691ef33fc67688f719f105660ac8ce486cb0d94676415582aa33921c6cced19d20e3467243a199d633941d08cf8872f33ac677839719d137766758eab19d90e3e6768cf9071e33a21d3ccf919d20e9c6724929925233e21cacced19f20e5467243a399de33941d18ce8873733ac67c839b19d1147e28f8cee8a3b1474677476f8ede33da2ebccf30bae33d23e3ccff0f8e33d23daccf50f6a33da308c61119e5358e67f8cfb1ac633da6b3ccfb1ace33fa3ffc7ff19ed20064008cf68e4733c43918cf68e231c4467847138e2633ea386c70d19ed1c2667b870919e1346e6788d1b19ed1c9667d872519ed1c6e67d871b19e11c5e67b871719f51c5667b871519e11c866788cf70e4233ea394c7df0b1a265c39449bf937e33ea4dcc9b919f522ce67988b319f922de67588b719e522964528cf2865f0cbc6754a21944233f250bca1719f9288e5118cfc9433286467e4a13942633f2451cceb114633f2193c32719d50cce1998cea913b33e444e8cf2913733e444d8cfc914f33e44538cfc924b249467c4923924633e2455ccf9115633aa44fccf9113e33aa079ccf301e633aa075ccf301d633920a9c15319c90cae1958cea864b0c946754335866a33aa198c33119d5037e06f8cea81b733ac06d8ce482bf057c67240e381c633920a8c15119c9036606c8ce481c30384679476d99fa1db467b4d5f99f237bc67e46358c6a33d2495c92b19f1199e6788ce50cce33d2331ccf719ea198c67845ad8b5a33c231bc63719e918e631c8cf48cb733cc678865b19e919be6798cf70cde33c233eccf719e219f4672491399ee385467c466599f233c43328cf48cbf33e432f8cf28cd333e467b866919e91a0667c8cf70d023392335ccf719ea19ac672467f99f219fc672466d99f233943368cf48d0f1f7c0a285ed0c26244c3434a47948e33fa3f8c7f119ed29265248cfe9423284467e4921924233e2288c51119dd1fce3f98cf68ff71fec67b492d925a33e2493c92719f11fde3fb8cf68a37146c6774a4b949633fa54accf9152a33fa54bccfb19ee2a5c67f4aa399f633f45518cf69437286c67e4a9199fe33dc5488cfc955f33ec67c8aaf19dd2ab667c8cfb155a33da550ccf919f62a8467e4a8d99fe33ec5468cfc954b33ec67e8aa519dd2a4e6778cff152633f2547ccf919fe2a3c67e49c1938233ea4ddc9bb19f52aa667c8cfd155233ba54eccf919fe2a746774a9b99f233fc54d8cf6954f33e467b8aa719f92aae6778cfd155633da559ccef19ee2acc67c4a9f99de33dc54f8cfe925f24bc67c495b93f6265c4ad4d11932e34424c7c997144e263a4acc9fb132e256255fc99713f6244c28087df157d09c61878270932b33b46af8ce4876b0c3c1538145122614041da49098c26244c5138908921b289c4ca45898b1a16222c5c6130b15161e309858d0b0d0ce619c89130c262432485c3391226289c4854d5d99f2357467e4d5b99fe356c67648c5861e27ec48985ed118922ee4fd89130bda22ea461c9fb061e17b446148bd93f60c3c48988bc92bf27ec4af45578bda16342ab495d932e2572329c65319e935de67e8cff1aee33da1bcc37919d935566788d5519e534162f68d0519e922fe18785ed122622fa4fbc9fb13ed27ce4fd8a2713e5341e3098d0692230ce43098a271221243e19c8613144e244c48749f593f6289c4fa49f9944e27e2460c9fb0bda0c3c48988c094c3298467f4d7f99f633fc6bf8cf69af733fc6768cf51af633da6b8cced19fa35c467f4d6f99f633f467f8d6f19ed0c0e1818cec86170c3c185430786720c3c18342fb85f633aa191c32319d50dc61b88cec86b7)) (q (ReplayFast.packedGroup 6 0x3dae058800e9ed32b9c6714b1d963a0c8462b8b829ecf1c040494f65841202bc1014f6383b2080a678c71d19e13d8602b82a49ebf349c6ae4f538406077467b45558aaa3d4c256823908821e040bd8203041207640ee8cf71d4d3d763c687fe9eb70a447a84f59809a0a927abc7871eab1dd434d4f53847e15566d585549ea30f741f282d49e9f0f8c1f682d49e9b229c6f045558aaa3c527a5c16901c6026a7a3c78d0f361e7c09786548aab15547a38f499266212c6ae4f47954e15546ae8297047a3cec2804f458d321b746824f438de61c042dd4f418f1a1e6c32b4f3b81b23ce6071800e9dd7239c7754f3787c60fb41694f3587ba0f941694f3387ca0b722aacdab0aaa0364071800f1e2a0a5c6ae4f2f88823cae0bd81c08aab19fc6d586790aaa0f841f582dc8aab058c1df8d75078207fc1048749016a07ac78a83bf1aea39040b1809b024e098c0c28035054a082440687870aa93c9e35c82089e3707641194f1992f6357278ac2d707be0b6a788c3e107d60b52784c0e513293c0e17c80db1b113c0604582dc9dfb15dc32b4ef994e2258c5224c75992231d44224ea98abe189273cc5ff0a5a289a67fce791015301e6488c0699fb26c451f8cb1996232cc66e4cfb90b626c267ac963147933b60618162972b32fc5ca83bc99cf3aa41de4a278bfe17f42978e9a8fbf097438dc29105a91c3e387871b0d351f5606180cf0f120812309c5cd0a52136469645ed99ea1f54676422d944e184c3ef822d19cd16362f6858d1e8533c66788f4119f9273667d8cfd139a33fa52bca5719fd08c6678823119cd33de79d8cf69deb3ce467b4cf399ea33f479b8cf699df33cc67e8cf71e6a33c2567ccfb159e33ba674cf3319d133e667c8cf71e5e33f2328c65119e52d8e6798f2b19e90a9e1538b6299d70a9c780418999f233ac0c48cf69cd733bc7358cf89bc333e46f08cec87130e2467d4ebf99f233ec7848cf69b4333ec6738da119dd3ac667c8cef1dfa33da045ccf1011633a2740ccef19d233f47408ce69cf73ac467b4ce599de39ec6734a5b99ee33ac6728ebf19f1289667a8f2719e123ae67a88eb19f105160a28a5b19ed224667a85ed112123a667f88e919f1265e6798997144a33f2457c8af19cd3b666748ed919d53ba66768cef1e2a33aa3e1c7c319d53a166778e8519d5353e67c8d4f19d514966778cff19d214946754b2399ca2c8c6754edb99d633bc6738ee919d122c667c8ceb116233d26e0ccf919d633a467a8dc119ed3a6667f8cf91e0633aa1bfcce719ee3a6467f430f99da0c3c1bf4ec399f233ac7618ce8866f33e467582a7066d1f6e67387db19dd3b4e6738ef919c9377e6758cef1bbe339a738ccef19ce39c46744e7f99de339c73f8ce89ccf399c6784ecf861e3c446744e6d99de33f47368ce69d57339c6798f1919c939f673e8cee9d433a846744e9d99d633bc76d8cfe9cd333dc6738e9d19e9397e7698cf09a7733cc69d8cf69c3b0a9c2c681451d9d383e6798cf71e3633c21eccce71c1e3392105c20b07b136e667d8db919ed384667d8cf71c3a33ba4fdccff13f633bc7088cf69c7f33ec71f8cfc851b33ac676828d19d1392667a8cff19da3924673408399ca020c674446188c23392723ce4719cd14066728ce91cd2339a00bc7df0a02005a0d5cce7035633fa357ccff132e1abc6734e4f99ca339c7278cf49c7b33ec71e8cfc9c873bd4672408d99da33a4672808d19cd38ee6728ce71c7633d2720cce919da33947218ce69c7333946768e3919cd388e6798cf519ca390467346a599f61a946734e1599de388c672477199e61dc467e409b99ca026c6734d8f9b1e33da6d2c20b1b49379e67c8cff1bce33d2454ccf9115233ca39ccce70e7233ba6caccf31b2a33c2700ccef1c0233fa6fecdfd19dd36f667f89fb1b7a33da6edcddb19cd350e67f8d4319d923b667c88ed19d536be6d78cfa91eb33e467f88f519e9364e67d8d9319ed37666ec8cfa841f083c67b4d9799da365c672483599ca20d46734df999f233b46fc8cfe9b23364467b4dc98fbe17b44fd8dc8841b08346724901920233d2482ccf5120a33b2481ccff120633b2477ccf911de33fa479ccf911e633b26f7ce5f19e923ee67a88fb19fd23f667688fd19fd34966928cf893df27bc67f4a5194a233fa529ca5319fd279e67e89e719fd29365268cfe9303260467d4987930e33fa527ca4f19fd26264c48cfe9307260c67d497b99fe25ec67d41db83b6339a0eec1dd19cd26d64da8cfa936f26dc67d495192a233ea4aac95519f9252e67d894b19f9086e10d8ce6843f087c673421d843a339a1bbc37719d9262e4c58cfe930b261467d497f99f625fc67f41a7834e339a256c4ad19f9253e67d894f19f9255e4ab8cfc92a7254c67d449f893e33ba0f5c20b03d5344e67389971a25066e0cd8ce6833b06746734435886a33a2325c64b19e9191e3238cf48c6718cc67a45798af233c22baccf10aea33d22bfc57f19e925f64be8cfa9af333fc67e8cfb19ee35e467649e999fe27a467e490799ea33b44838cfe9b0f33ec67f8ced19ee361c67e4a5594aa33fa4f5ccff13d633f227accff09ea339a279ccff09e633b2218c43119dd111e677844719d110de67d843719d110e621c8cfa888733ec2218ce8887b10f46774441888233a2222c44519f5) (ReplayFast.packedGroup 6 0x3562509c96114b126d65578a13136a0e7c44f88ab1026112c83c507d8bfa17fc2e185c50a5e14c4568507b82d636240128336a0f341e42944ff390423fca83cce85093a260c6e889c50d6e257a83bc4a30a5141d62ea907393a2281a838c9611ba141be26c85cca0db14a429384df1d0941ae27285269f1f3e3c16e50699ea23b3a833c4df1bf941964af89c2936b2abc4da839320b9418e33488f9126541866058b8597aa2e1282fcf89162d417621984d909be2b3c6fe8528a0b70924435900ca0b31d2c81fc74f1f4f18441008da1806215624dac9b51f4e112c557903f1b413e9e4da87250896284c557903f08664104294846509fe127c20784111f4d40fe39289312006200c81f8dd0a0af09e416150558092050a806d00d06413e1e7c38354a0a7413c6b0876f20a31ee4400504f900a200c826c77b0ede412e3df869aa0930b0c13c8e78a08f410c6b090458ede1ed44005043900a200c3bd876f0f761a6a820c43309c638046fe843f0a513a463ac87430bfe1a6c296852f0f7e045c7434a0396fa300c66f8a028867149c2e684331bf9280e81d810911ce2b4c75985610abe158c2e085c51cf21d9c74d86931842307c6258c8717362b3400382551d220c841de8a031402133c521503f8e861dec373869aa07b0f2c748503b890240e6170831ea06f0914748503597360ef2819c5b30b7a013c2c55031824a04ac0078f3b02d6008c0ff502f95aa2ffa6d0c5291b4237f24daca13155e112c4da85290a4e127c6fe8411081e3e9c813c71f1fe3408c4e24fa7938e07140be9022936b112c7f888a9204e284c5578925074a0ea449889b50e3e05f46e68dd1038a254c8158417121926d6067844b0eca1a6c4da90231b9a1bcc4e2902b14d2243420884171f4e375c11d87c920593e9e02f8fa6a05b077477f502b9c0225fc510cdfd0a4526d622583c1077e127c0bd852314421c9c0369029136a27141f8890d105213a41368009004a06b40e049b58de6033c3b288251186222444589b51a6229a427f8dd70caa193c09d85889baf04243cd814d1bae1f9a814c7430e9e080a510c44b1ba23694510502794262abc34a8713089637346e888250dde257c812c17b0389408e412895ea04310446e850138ae616ca7f8ca131022203446190131fe22034557844b0e261c7c34d8773204227144c18dfd0a52148c1d4901f040605ec1e2823b09b5407e237901ea043257c1f783c1077e127c1018523203f13fc0ee4ff1901a2044557897b11de3fc480e869b0ee6112c4e2895f07de127c10187550e9e34c280ec6990dba406a7f8c97b101a2abc35986b70d72271421f8acf1fe2124c23b8202a03734c452f847113ed40662db8ea50c21404e5098811101a230c55790132031397e3388e5ea0332abc2258dcca02f0814070860b061224cc2898478a02b078c1025013901a112c6e8897b1302260c6fe852320260f040bd895309fe1a6c0ee87730405404e1e2895f09b640463628da49d0f3a1c316500f989e314c6668c9118062fc42d385610abe39e2806c2c51fff2df46668b669bdb32f46f64ac1997a2b027aac5bf0ead1c3e30185d70e1e16ca6fdc6931bf62fe2510c90d09d1284e5578d5d08963ffc5098a1714423d52509caaf1aba112c7ff8a130a51402e17285d49f0f0d5c1728f86a013071c01181c4a00f1c9c7f7884d1ba1401609a865494270ea44988aaf142608ec801c725100940063da869a9cbf397c4994ff789b63fda7ffca23092a12844e2898307893ff625385289ff7072c3ab4e6d8a52368473684a10789284e2258aaf094e284c2918e6d09c20f147fcc94f1eab3b546ec8e291ea93fde27083c49fdf16cc7f785ba9feb17f42ff8e9b04923fce40c82c49fe32abc474897b1c0229627f7c0270ab53fb62bf87cf0c9d3f9e2bc85b29427112c50b8a191fce284c6ae889b138a260c291847113f20f143aa8fe89fd724c467c4fe982f6080a7f3cd5d114e23a44bd8fe71daa29644a78e009fcf284c4f58fe5959e27127f1c89708ea0c1a7f0c41b05b53f7e6598b689fbb0a5c16d4fdb99222e327ecc1ef1dfd3f5e02f843505b53f566af876518813f4e3b280f29fa31d2c3294371851e0bdc1b88d2d05aa097413083c51f62204a7e7c6251f9b17bc2d14fcb87da20b41384fc789b23f1a7e4c6570ca61d2c2f44fc789be0f127e2c4e71da13f0e1bd8ed108da0c2a7e0c75503d53efe06f80ef001d0c9617b83251a5a0b4a7dec55b0b713a960248ea49f773b3c41682d49f73349444b8378854f20b41534eb99d72065a7dbca3d13fa26ba7dac6f10d353c4e1bc8f131da13ece024800e9f63211c16d804b809610627d7c95f13913eb624f84931a5a3b3a7d5c3bd13c62e5c6528cc09f53041c3154fa780da1c9c0e34fa58e4e16ea7d1c4f707013e8642582a29f3f10fc4a78aa51b99359646b8d649f3b15dc2dd4f9b903a283a7cccd1911d224ca7cbc5b70b761ad42ad4f959b86195a7c9c9d314193e4602c85ae9f1f090c1904f8d8fa619527c5c91d16d232cc6464f89999a2df27c3c2e31e593e1655089329f071d544fc4f818de61c042de4f4b847e08f47a5816a9eff1ee467b4f7d8dd236027bdc23f047a3dc603a8f709ef31bcc4024f778e4a37327bac1d903fd3dce29585fe9ee33cec7214f6f82f63d8a7b6c0f1001d)))) (q (q (q (ReplayFast.packedGroup 6 0x43b468c90f721f643d423080dd02ce1dfc85450f79cbe26d445690ed1a32053c87c90fb0e021e7c87a84d314ca36ac230887301ba059c07b8125217a239c87b90d994ca1f9c6278c53189a31546668c9119b2315c6658c1319ae32dc3158a4514861cec79890d9141d43e672f90ed136a1c044568a651a3222a449090f921f703ac0b550f98f3e43d4269846101ba059c07b812521361f9c87bc759215143d687880e701ba2654879c46102d143c60b5816702461182876c8a9011e05ac87680e701ba15f400750ef848600d2876c16b21d7183c2db50e992c2157437850a98092439c0a1800f0046009c10086110ea642a2873c0b9016a18447d386c30401439634b87dca1c72004308874b0bd543864538de1126542b627390ad14b23b4405b84750615437e78e8a08a1bb0a4416a82db1d9e098c7894a03819e053458b8b1b199a32445014f358392070479a86e3051e06b286bc5391d6d431e8338e7d09b2124c2e650c389be136473e83c5094214a27acc801100a1edc67b4f49837e082272fd0c7020e053c4da8e5f019e3d2454e8933118e23bc47488f71aba205441388291eb208ec86d806d029a2c5c58c8ccd1966300c5f78e8d0f1a1ea440088030eb21bcc7738e789e93431c72f814f019e041c3d68f491aba430c49988c7110e230c4888815104e20a486b823b21b601b4746c14d15a63acc58b85610abe158c2e285c1199a35a474d8c031d19436e391880320661b942d950d7888e0b541b985269e93431c3d68e5f029e033c08389b5101a42945548f491266435c4638849047643140368873029a2b4c7598b171632157c2b185c50b8233346598d6918062fbc2ff85a90eb23de2862c723100a1de47f74e5f9152397c693ca9d1a4d397e0a790c5115220c468c88ad218e041c4da87ad14ca239c86189331096397c86b806d10e608ec3bf8801100a1bcc38c8cf71dc61cac3a7874b0abe3e9c061814d162e2c6c58a8ccd192233645be8cb5170e40ec7478f1d1e1e43664d9847b083614a2597cca5165d435e22382d51d9e0f942944e5f9152430c11d87231cbe43263068804a137239c84d50c5915223cc86250c7a18e432286ac4670615434e821904519ed43463b78800a18f431c0a790d1020a134c86980cf218624cc46388eb11e2205445388291eb201b40a68b17162a333466c8b7d170e40ec81b8e8f06aa0d5c1de82e504f2394a7acc4471a5e149c16a840d1eb1434e45488f12189434647c90c4a19f04dc00750cd80f60a3c16d50cb8d2e1ca2864ca9d11e9431e862892111d6209c11d87231006191c2d950c59266430e11d8ab2a18324dc12488690642208c5bf8cb318d142fe23d8204867f0924434831d058209cc19f885312c2291285ec2e513a223745218f6906a942ee21383bca17316dc2ed8e66a16f152c2db50b585ca170c18f85fd1402221272dc80b0ade396c62e50b384f209d472a50b189a6239c7448f2ca0cf14a48338526a15f15742db50ad89ce0de25edcc8717b542ae7478f0ea153080410486110926176c0f5430f9bfa124c26f830ea05f041c07f902f0ba9429e004800d01ea0822852c811101a230a739c9611ce5428e49c8bf2a143124c0f542579d4a07fa0a7c39f04ae053c6ef892d16472c8c84b504b8f72412a84bc169212e05aa84fc079010a026c00780db02cd42762808d4f212f039404d414f84ae227c45588131abe0e7c4da90971d3a41b453284d3029e248c340867f0cda3f543cf870111ce045c3f3909b98b2314c6268bd5192233645c88c1319ae42563168a450aba25843c28852a0f741ec2308169212a05aa84cc0e5001d41ee06d812502cd3b0e610869286df24ec50743358f82195a0a7c89f04ae425c0a7839f094603a429485cd02ce41ec236836f016e0c320a7d09704ae227c4558813073e3b0c42590991a5a12446a785cd08da053c0b5833505ad053e168814f1b11426616a83330a51425e12b88ab073e24b425180e902d6059c6d5808108c202dc05a8d8903fe0fac137509581ca04ac00750938bfa17142e18ad0a123273c5214d4f82d2059c06d808284af0e7c12b8ddf1a9e2a726efcddf1cfa124426d85cc9a9f26d46af8257113e22ac620839f1a9e2aca847cff70a41353e2518d4f066a0cac7df8e9183363a4473e851503b6339423c874d13e53a4629084db09c20f140bd83f1038a1adc4ac4d4f9a9e39f428a81db040a07fc6e4817d03621a6c3a18efe9a9f148426d84e1078a05ec10481ff1b921d2410e869b0d660712606c17903fd095e1cf8257066f2a7474e425784762acc455839f094641dc2e684471cfa11bc837825700be01b44898d4f0b75095e11d84a315660e7c83b85cd1cfa11bc837906d088e106c620833709a604144da8d5f14ca227c4558813106230344898669029a21cc3d688e7162e2c6c5698eb3199a32442af85630b8a17042e18c0318ce337c65a907d1ad2290c3b38256981b04145599043100a200c3d688e70eb21dec0a68ad3162e2c542ae8ccd19b2300c60685ff1d2214ac2d9506f99ee06fc3b78202866f2acc1cf80c3094641dc2e684471cfa11bc2368336a0db41b473e849120dd423649c8542866f07fc0bc8336a117111c16d50898afa16da843c1ff1b921d24105508593ca281a841cd8903fe42060ec830ca0ff1e5c6b4507990d2) (ReplayFast.packedGroup 6 0x91c6f882c113560d1c74f4bf189ca04fc187837d0ca6081405f81db06152eee4188a7b0186032c06290f70e0221cc893913101ee04fc09a813b001e05e4104820108f637f40e5822307e6193c2df8b6b8cf61f843c8879716d63c842138cd519a22f546488bbb17e23204897912b0b52300c2998e548cf721cc3808a7b0cf61f9c6278c53199a32446658bf1141e283479f85a7127239d233dc7630cf544c64398701018a032c061883114f6195c7a086530f921f3c2df869b0d3a05f4104820108f637f418781cb07e6051c33d87e7189e314c6668c9119962fc45068f3f0b4e39d64e9912c8cf721cc3808a7b0eba19ec4b286931842312c5cd8b6b084e44bc1de8c91177244aa5b5cb6b19222ee465a912b1e3a26ca33dc8730cf6109c8978c9119be2ee465a912b13560ef449b89fd173228f464388dd1ce944be5c08b8d17e2169c89683bd05c2132418d82a9069d44b65cc8b9b190e312c5668c21000e1594349512b93aa0b8426484628cf726c433d8b6aa24f16042bf9127026a1904007861102f2154c100912983ba1a6a893d1270c2219543e4869b02fa154c723800ea24f176c31e800f02f208242888dfd224b067411a511f89ca04fc76850f78aea42e43298611026a04ec2a5800ea1b722a44788d190fd2053c8628fdd888e0a5c07080f11d423f7400750c58c0a3fb622d87731fda1a6a14bd0c5052e0a546fe90c9841208140bc81d9001d43162238fad1d9e42c60bd82089ee704d40074ebb88f637f41f98f0e9d3f27f45204e8d83ba175c7d34c6b88f637f41f98f2096d72dac5c68c81180631ac4058f2d18c20af46438313048a2e641a784c9077931ae6358b6b126e21a41248ff3104539ae5b58b8d05860af440d8313101623741a94c0385ca237475d4a0385223b423f4ca03074a0ea44978931223e1fa402f806d1dea16ec2de880510061b9435d8bef8e861a6a3f4d11f14060ea40a78e9f019e0e4c0828931125e26d43f488a71aba20c4513814d162e33346018bef0de61c8c67b870d0eda33e47ac878d1cd52fbe513880510061d646c086c90dca39e48624a27a06233cc3b68cf68fd3447c50183a9029e3a7c0678393020a24c449783a5124a26d485287e9029a2c5c58c8ccd1966300c5f78a271d1a21cc77385a70ac641f43ac8f590f5a39aa746d0f71ee6436a513c14d162e333460186f3100a200c3ac878d0bfe14ac35090db0df214bc51388e51d191fa681890430e4633dc38687e90e8a195432780550b11416613a82c29d3f280c498892f07520e944928393029e26d445688a91a32447c82c8e9f00be01b477a90c90b793a7e8918105224a1bcc3918cf710e61dac0a68f59162e2c6c58a8b1909a6299447387ad199a324466c8cb3217a2b4c5be8cdf170e2da45f7855d067e0d5c2d48e9f0a6a42c2892c77f1009448e8188d3b0e1a1eec40151218f7a261c80d505981861dfc40288010e461c6482c8cf6a23f280c11d83a8a23b2fe42e950b98c0642e2882c6031bce441288dc9eb1da9446682190451a35445e4fb898914b1444e123831ca20f09dc6f44d4d9da202dc1854a03940635344969106a1fb43ec88a84a11c0110ee87e843a9407280c6ae88a71a9a24b449189b5222a430c88986810cfe19b43cf8701022e29bc88a90c309663ff42538e7d08e211bc84d90ed0eb21f9a889ca031a9a24b44539113136944562e68527092a39f2889c4a70a52173473e847108de43b411d8780a21f09c416b510d880a0814104846f07c20f1286cc6c90d35280e4da8d4d125a44348878a030d0219b43b290c714ca1c043cf87e7189a336466b8c531922304c6278ccd1996134c08b88e7148618b452289d10abe259c86c8f2110e611ec22385289407443c8868d4d125a053c863823b020a19a43d68a0300be01b422385290a4e0b6c2068dfca21f443c6a65111a0ce184c2178dfca21f19d411d8678a21b3534489823b0cfd442e36f85b696e332fc5b85109894212541e24d4d9a9a2a74883d0b51bfa43ea882c64f0f8e1a6a87dc5290b9a10f470050b5886243ea854cdf1136140c64028801201f1ed467b4d4d9a4e397c4da900f2152229c7fe84a71cfa17342378471216a05a40b580c31e7600dc02890ed0eb21e1c3ba878103f61a6c53781c30d9240c43cf86f30e223a0c6a687e6a1db3b546888202a16b01d479d90eca153403c863814f1cbe349c85290b502d205ac79d90a9025543de3ac876521af1c8c40250b580ea118479d90f702cd403e6938e5f029e26d45318ab315521e7c3b29105201e05a40b580f701863cec01b81290256015426988e71e861f9c6278c5918a631346668bd5192233645be8c0318fe2e446098cd70bfa17fc31690b5148a170429790d6a01f1d943cf805f00ea11840478f3b10e61c040b390f10fce03dc09284d3189e3164473900f199a2f547718ccb1722157c1aa8e8f062a3c82882cdab02d244140b54ae18a5e2b844e550b58eca1e7c07b81290256134c47390b506ae3a7c2ff853b2161441679d80e300a60b5c78a882904e1440e1018fc11da910ee29485cd08763802880c5630b4d43fe2ff8ee10b5143f66fe842f21f7138c29350f990061dec3b787bd0d353a0e74185fca1ef0494854c91112653c865328f209223221c4884d27915242a469350ed8a5206ec0ff50a99cbe)) (q (ReplayFast.packedGroup 6 0x1a646de4e0d91ce383275dc91b0cd13a467d684a29af32a346bc4d85951a36126b7ca8d1add0516531814487b307bc1ec4e6da1864452735c0a3205d394e84f90968fbf0e0c3ef4e498dc24072711caa51cd9365e0368fd699db033c6764cef8cde33ba41ac79f106936463808f789b073d3c7dd4d7f8986365a6bbc79b1cf534365428d0c9a3f10a468f4a279556289a6b1c65d2245353e33191189a532a4c87e4cd787164442309c38b0c25334e1cc909c99970e646a74c63870a41b2630c8ff20b9315654c904098432a5474c4525872e1492558caa31561307e1cb8eda982703ac7114bbb827e39225d0c67112652e6e1c28ee897332a5c6b14b918e16360a5c6ca911aed23b66ee88ec970f2a3c6944b81870e3c0a5bec0d91c8d2dbe54b8d7e96d33dec7a54b1b95163642566c4e506f90cfe3f4833f075219e4565ceab1c860374230498d840218440ee8d06867f1fa419f892d0b0724c4501433f91521fa419f89251242211c425867b1bfa15fe21884e121710cfe2bf8583072624bc4c6879b067d26363f4889d115222b427489890a46263473e8f3f1593076c4cfc7d11b4526266fe84931312296452f874d13ed26363f484e90a4639f458d81db13e2080c0be81b10d361f44672433f936a22b4454857f0b060e941c9810914f6053c473833f0eb2183479f8b6b0d922b3219fc583072615fc47389b50fd222b4454889d074a24bc08488311a32053c19f847b0a3237f42878acb07e606740618b690d92263486d8273133e2b245c68b90959320c438881c502da2b224cfca7b133d2da6061822d171a2e0219fc9b50fd222b4454889d1a32053c19f86950d3225644f98b1b0a46136c27083c502f608241f880f104d92c6e3f4889d029e39f40ed9016867f239c084883114f62eec06180e101e20534569800f162e2c6c58a8b190aba33346488cd919662df466f8b8716d240ec7478f0f09120ef45cc8c8718c22dbc25990bd067e202a5b7c19b0a4608b421880531322214a501c67b1bfa10c427085268cf7173429484db1cf9160e0a7867b0afe26d44568a7b113a346445487e912662a743cd85830eb218343b98f3f13e61b24501810911ce2dac566c70110e6375c3f38ee301960314627909b0ac6333426784c9000e332c5668f21190e12247314b6b8af22daa501c19f09ca0c3c2908e7d03b6339478584791bb61b941b588528b0720c450181090b06030c07080f115960c241368e91001d160e2c18b6f0a3614446fe819d171a08b45c8c2351e161b740f781c4971b439c7ee81410c22002402485590d6a071a5b7c205226207740ec85ea8b071e6c08488e70b0620c453d8f4108f6146c2888dfd07e606745658b810d921c444c681c510a605b41398ac9133f1d744e98f2119aa33246698bd519b2315c5b78b9119ae31541a98a3d0fce0c4c4cf82c0970308b47ee86110a8e1a6c39581dd159205b41004acb829a417c75d4ac982121e6c53d80cb018a2e044b28ac90ec61bf43f38acb1e412b265648693192230746108ba1177232946258b3b1736074c8958f1d077a109c12283da9703031406588e702121e6c53d8b81171a1f9c6278c53199a32446658ac90d1a3c825c6c8e70f3629ec3b18ac91922337c65a8a3d1f6e27544e889fd084e26ac1de88691ca52b264738c13171a2b24316862b000e15ac13b869306a630741728ca522392e0606280cb0dee1bf43498c21183e312c6438c6317362b3400382770fca3c8466a8cd117aa32445c88e6b1d1642ea564cacd190e2e645648ca517f2239c5c08c13171a18ac74585d3077a0b94122831a9fbb341c3a5902c9e8308145dd81d90e22300e7338d548b071574426885115a6030c5f88209040a2eec0bc81d90b06003a5f8c51b0a2242e46fe4bbb841208140be91289407139418785211cfa076c101820502f206c40708f0b0fb704e4007467b8afe26d44568d1911521fa40a78933153a19ec3cd8a7b088e3f743ac860d1e7e1b240cf87db14062dac38087e7189e426c66684b3099e332c290847b1e412dae38885b29407214436f90251d9d1f6e27290dc8cf703dc08484e5140515fe44e8d19115222b43f4814f136a23c45dd8393074a24bc862857f0fb619ec5f847db8c0e038407891330ca519ee2bf867b0ca6193c89881350276088c11485191bfa1f6c007467b9062175c897847b1bfa124c28783f3033a445c2df88730e0229ec60180cb018a19ec07b86431dfe072c5b5467b818a032c7a08f0b0396051c33d512f8bb644bc10487cf02f2195c899c13b001d15fe42688510aea16042bf8f3f21b644bc8988f6d81c23db2898c2090c2236860be8da0a25f3cfc30385d7225b0824893c17d0d35436e28c8dfd0a1e42e60ce8418a03311dc24982049777053c86d88a911e226d4456889d0fd224cc54e90c517753cfe22d87730d352fc687b90b90ca6183c80c4bbb9776181c07080f1001e04ec2c0865297772eec41890f7224e2fc460186530c9e04d409d8223001e39d60bc8200980716fc2ed85d7180603dc09d814d001e2c5c0bc8ccd04122df475d4c0390e61c0453d86571e821f3c34d869d02fa0824100847b1bfa3aec0e583f316f62df466c8ccd176a31f466b8b1716ce2fb46278caf2256300c0a685a70b521f9c07d875d1cea44b41de8427048a403273ac8730a6e) (ReplayFast.packedGroup 6 0x464e2238f6d033601ec0e081c718da1ae48c986dd0e51467635c8728a327111c03d819b232607028cdcaa91d0146661728352a32f2074774519597b63c128c9c1ed045d464614781391da1463e3cb8791173946360ed83c4a31708d48c4c46f045d461e0f881c0a30b14ac2d451839cc62d5412c5181847e349a8bfc00715822f845eb8571100e258c77489aaa2fb001c5ad517b82f60f128bcc55f1ca145de866800ea2eb08ec69351718bb619528b1c6d712f144e6521916314893aae7558079010a037404d81669da73b4c69d870b0f7e200a769c80510021ee46b04d2781d644e433c8d271d563b4c0b3809b025e321c0119170a2e72b9c7c351718efe22744c6516f85ba097c04d516d88e60c2a89cd1390cf2349c755805f067d1c1e6188706a2d71d747c9516991c23be289fcd951329349e69391690cf244fa8b4c6791a4e023c0b55167899645964ea8a42a2c737c4440831ea2c305ac0b380851329457e5d08d191bc145764f18197166a331a8adc1d722b315bc5f28b3ca2af152c7bd5155915a22a455c88f11741454e3bf8f99a08620043da8d609a4f349c7cc867922a603ac3bf816b02ce118404080b90c2234648508558a2a719e48a580e701ba3dec8a75151990e18428a7c07502d133ee6258df119f634fa8a6c9b31e6226c28a5c16b02ce45260408f7aa28f002400581429a4f19e45b48d26a28b11840b551439bd21d8c3ae8f049dfb370c3e98efca2832e8447788a8a27f037403c90899152183c844513d848e0c82887cf15221d44ee1728ad0a27319e45b44f99915223bc33c8f99153624ca89bc5530d3539ce1618e7313613e6633c8b691f3144d625b84bd225f37ac6558978a23309d488c512b825e3e32894c4870f11448e4728356a24321e4506511984f225e288bc16b02ce048c0415111848e0b1287ecd3b0f7a439e3868802a1bb0b841728e54a18b2f6c7314f99953a19e47cc50c394f2246a85dc7bd0f6e1a6a85cca9f1eb1428634a86970d6a1f743fe509f97fa2dda67acd37213a34fc4e98cf4a13b2b545ff85d2a137316c2b68c56a12f25fc6e8506d8de616d282fc86f1725417640288010e963582820c05300a21062025c04d009540be14882d6a03b21b42d44c878092321a80bc37706fa212c48450158ae6289436e85b4a00f234c4668d3e81bb039c06e800e9fbb24647878fd7970a32527ddc9e90d3523ee48088fb10253ede6258ca912ed3ec602f816a9f5b0d5c1618fdf171531f61248c7c9ef704ac092800e9ef334dc56a8d3f13ba1a4a774c6ab0a893b0e7918c93123d380e4be87cd1a6133be43188571d793366466891a999b068c0d0869b197f37f480a83c4997b37f4104820502f632ce0ef83c4994b08248508200994323fc6b08c9099331ed42eb85ae992320146378802990f009c0074c8582ce05ac0958125190702140074c8182ce05ac092808298ff29e449b8c7d922e30746464c798836072263bca631bc623fa639c965136131c66258f051a7e093c6f44c6f8f7634ea636c05305b531a638e87110d35319e370869a98cb151c38e85b498bf25e46508bd6931320444c44371870a0dc24fdca9f13f531764088ee8828b29e40a243d983e60f625e3caab19dd2ece5e38bb2969f2f1c5a74b0d978e2c3257ecbc715f92cae5e38b2a96b32f1c5ac4b79978e2de259acbc71669312e6258ec29893312c6244c33989630ca5fecc4b17f92f9e6258be697bb312c5ee4b4d98962d32589cc4b16252c2e6258b0a95f7312c57d4b3398962cca5fdcc8717f52f966438be496ab321c5aa4af9990e2be25bacc8716e92d7e6438b5e98b7329462f4ba5994a2e921decca50779315e6528e029837329464c4be3994a2f8a5a9cca516a52d766528b5c97ef32fc60d4ba3997e2e8a003ccbf000d2f6665f8bf697ab32fc5ec4bb9997a2ee2201cbd508050f6e5ea83da81572f54055404797aa011a00fcbd5003d1d0662b87408db7315c36d4af198ae2bc2576cc5715d9302662b8c08982b315c60a4c3b992230ea614ccb3185130766598c1c975732cc5d54ba799662e9a580ccb316012bce6598af295d332cc5744ac599662b12442cccd1109208e6668822976f33345db46b1999a1ac2231cccd08c52bbe6668aee985b33646164c2799b2309a5d4ccd917512e5e66c8b9695ff336457f4ae599b22b92442cc7f110930f66418884987732044424c39990a2212616cc7d1109211663b8844985731e44224c2998e62112613cc711089208e6338822984b31b44114c2398de208a60ecc691045202e632880a983731744054bb998b6202a3a0cc3d0e812ede61c8740976b30ec3a046db985a1b6a5d5cc2b0db52ea661486da8d6330943584ba7984e1ac2349cc230d252e9660e86929747306c3494463976e118a5cfcbb908c52e5e5da846288072eac2014b039752100a580cba708052bfe5d2840287b72e8c1ed4af3973e0f6a1decb97077902ae58180aa95e32c040554aef95fe02aa023caf3008d2bb6578804695d32bbc0234ae595d2011a56ecaed008d007e572801e95b32b6400f4ac595ba007a003cac5000d389e5358e269e9729947db4f41901a401a4c4c989094d3c0e40690dc86e3224c1b84db98d3236e2708c6991c2130de3d08c3693f70efc4fd4ee98d3244826c3ca8d1b0d3b6e14a8fb09b7b))) (q (q (ReplayFast.packedGroup 6 0xa5c62051318e46024c2dd510f8d864912187c30f041141466f6827b15812b1e5638b5a9cbf1fc48284d2780b2070a4adc00705da2e52307c21f0401118e72f8e68852f0a5c33a8d270c1e118c54d8e8d0efe42e2307c2970cea349c3078e8d218d183e14b86751a4e2acc5568aa704721dfc87192350ffa05f444e8d191242183c1008e4703b6088c112830b06f9183e0be860f01c23a9c36383e312b5438e3bf8cf721c607740998139001e3db473a50e38efe1fc467b81dd045e06cc0cd90699eda0802828c6551cbf175c67b4463852e19d469384631d1a397c2c04ecf8efe391c8714e8d847239fe921904e9ce3414467b4e0f9ce237f473f45818cea490c91f44639a4e383c14b867514c62acc5568aa70472130c243877f11523464490883124b6160408488e708c6017c031806902963a3420d850d17962f347c48a5d24b13a3616d82dd04e6090c1ab83210c0f3e245c4446391ce042424384c30c0e030c06280cb08c614345e48dcb06ae09cc7678441086a0f140ed820102f206ec887446391ce121c261841b084a107c74685bf1d9e09cc1ab8b89171e3054314862b0ac61e8469b8de9206a2cf417081d308c53b3e76782da9d1b106c47391310c2214ac834827306ae2e245c58b8f1b6638bc60a8eed141227544e989d1077a40d45fc8d370ba6158c3144607829a2c5c58a8dd51f12372c5e7832106ae1434121827308360b522c0cd8d1d1a181c7b685810c9d496e3bf8487098608e40368873085214345e58bc9179a3e246e58fdf14ba0b0c16282751e1e496c0a3831311ce0d5292ecbd30a193b3e767807b1ea2432292dce690de633dc4d889b30e56175c4b28f311e3a493446e8e8aa4b340ec190831f04860b8c17282dd1a6e37a469f841b10ce24dc12989ad12ce398a92bc209040211a42584e8d9b1a1dfc3fe8cf70e323a3292ac1dd1f4d494e69f8d5990ce3562928c5631bd1493e0078ea104ce0b72926c0f7020a363432a524b85ca2744442524985ae0b7420382a4a48f1844327855320014916104830f0401490e67b876b20a149064e88a0ca47f2acc33a8eb1100a1efc69d4e0f852e19d46938e0f04721dfc391923da46a151c0be85bd247701f473392399eda391a91bd169101548d682587fca4672744521517da2fa0a22800c7bb2001457e2d986110bae346a707c2970cea349c5598e5f1c1d45063bf90d69c1f383c3df87b91a76346c4025105812e2b52187c46903d50a5e693830f052e450411f8a9c9aab1ecc5d28c44974322a42ba86710a8e4412187cc41052e19c45d08d27047e08ec8af88a9113a0cfc187805f1aa948c61be805306f1433e09e90cea45f127c21e922d82f60fc28afc92122bd42be02f90aea457274c51e52299be226b25d0cba1188148062b5896524024272231c4c913aa118a845c093211548966db8c58a20f489424483151cc6441c1a95227884e0ad4731831905c637a2912ca6f0fce1bdc7478f20a433133c2649219139624ec67a8e630ad23af267ac8e71b96343c1ea862d0c56396c67a827905c60d4a911c4d31489488675e8bf31cc6259c5204f699f0e3da477d521f858a0b0c90ec2491e59486e49d8e54a433282c51689aaa42f091c1228d32a423091c69b4ba19a4e2e8411f89b4a2ab03dc08291af0cad2e8669382970ce222b4454889d1a3220c48aa921117422ae419f8e5f00be052c6aa847b0a3637f41f9819d038e1bcc634872b242a0a54748521591ce04243cd8a6f00c23c3c5bd8b7f1706343c1ea8a5d02ee1f9c3168763211f3adc7a58a3d057627f44d54d55a11e16f46aa860f0c1a484e0ec8204a423349c11f8921052e19c46938e5f1405455645482970ce2349c8aa88f10aea0cfc72f805f0b6e183c30690f6a11f31a43b981dd040605ec0df908ea41f0ad44d7520d837206d42de520b85ca0d42904d1a70579481e3e78a24a40b176c045520381ee041c457837c851b22bc14651f5a3ea0822900c9d1147947fe11d8ddea3fb3db486451fb8836271214bcd27047e0a5a8fcc5610ac634fc12482c505820fdc14551f784920b028fac6a51e7d47ce457813306f947c61198f0b033e366a8f7c8151bc147b60bd81fea3d73a840078179039147a62b18ae4a3cf3cfc86451e5833a35d214bc2971369478e2698356a3c310342088d8313891f0e3e183c4a3bf25945204cbb89de13d41e240d79976035a8eec4b31c02239c52251639362458c2d351dba2fa0a2a8ecc2c523af3f7c58c51d596b22f7a8e9c25f05b9474626784c91cc5473e0078179038147362b085a0a39710d48e4c19d0381471e1028d7509ea067477f51c58392070437181aca38714840ff91c183b639f28dcc93b2371450e2af8563228542c628890b11fed46fe56a8249101546f627284470a4237f47038ed105b604cc75051ad89ca066c8d651bb8f36239c70687e71d1e1d748cf8f1d1bd646e621389b2a3030b9475e42979a4e460414b91b780da0cfa8dac7391bf946ce0cf87cf046946c60cd800ea35f1f243e7869aa35b04e48d5cf0b03b607cc8d4ce7d0a41469e19e831ca34b2aa48d1d1150cf613848844297852e31028c9c93b22eb27544e88e54852f46048ba88a9067e346402f9193088e0b6c14a8dfd052e148479f84db033e3cbc1e251a183b23a8288fc8f9223d467e3b1875d0d25) (ReplayFast.packedGroup 6 0x160445489250fd213a48838989040a470429151379d2a1b9c52c42b3852e0acc87bd2b307293e960ed838885670acc4564679811e3e922e8c1150a8309dc1ab42b38a820acc33c829707420ea42e88581047a46ec98191f1113a34644c6816508c24bc45be81d921ed263604d8179040226340ee9136a3e31a640cf871325da0594230807516fa0764864817b25f647c2981c29705660ea411e8541074e19e494385811e7e067c38992ed02ca01d498488a9124a1b943738dd110a610e414e52ed82aa4bd404d51bb8cf21604047872725da05928dac249057d150614b82b30752130c53b83a707421744473879b0a821c048ccc8ad10e610a4243850d179a297483c927b1c4d150614b82b3074e19e41d083a90ba216044568429098629dc473879b090e14345e58bc9179a372c1ea8fdf14ba3bac9739169148a274c4e889671e6215044348e27101637ac047824515e605940b780f71f0d1506522896513661bf47828efb17b6092441182c5002a1502159c2b31159436e23e9034a17f39f429142b3847e0acc4da470f82f6127c104433f92be3732159c5d1052e0acc11f87010212239c3cd839f074a01b44398ee30abe0cfc0a68b15163237546e58a5d18a646ea19fc8730e020424473879b00da3b8c2af8a69018a032c8a191990e1d0ace11f88a9052e1744620867114d216041d2833f0fd2017c03091070296436c2dd85b71e8631a4295872b03ba42fc100816d0565436e2be884d10a2436c86451079e7e18345b54fed83b60812387ca690f36052c06291068cbf46d40ff45d18b020a5c32f8fed26060ea44548d19124a1744387823d22af304c23085db03b2391c87bc17d1f4d1c3e2ba870f0c22455c32945d1852e22b498183a90742121c26183a714d210a42868bcb179a3e246d98a5d22d643dc439870118e649ec8a68f052496499c5fd809f0ba143de14b892511523fb498183a90cbe160411e90f6a60746dc7f6823f052e2494454865f0b021fa487b51898f9e04bc1c4819f231246ca7f6d303052e0ea432f88a9124a181411e8feca61709241625309833e1184983c1d9045d4c163ac8f20990701e464153018cbe0a5c45489250c0a183498053038cbe0a5c45489250c0a183498091b7847e0a5c8db83a4a60315d432786ad0b65428e4d790a3147d4bfe5fe8d3ea5fb0e2480452fb88ca12c297cc179013533d64358cf4a5ef06340e152f582f2070a979ce1b03fd4bc65be85dd224d4bbe04d819b045d4bb66ca809aa5d7023c7a152e9835208d28aac10922a92e764ea89d317394b964e98a40a11f24dc84751078196042447392e518b2335467192e7220e133c13a8faca20f4b845b28dcb220d4b9e2649164a5cb04244738db715ce0b141618e0d1d1e4b7a8ccc10911ce109c21092dd15ce4b94706885d10d20ac473191991d794b762108c5919c61f9c37e89a125ba132452252e5819604244738db715ce38347318de904ee0b04971c31306a54b8616282c325bf09dc90b52dd884e26846f58a3d13a61a4a96dc939140d4b662b08ad2a5af258c4b3828aa5ab274450452d3929a412a968c2e121654b3e4be8dd0a59b3af465352cb973234ec3de92c98e16200a963c0691a6d4b1611c87e8a58734dc6628d3f13ca24dc50450898f7a1edc68d90328b0303ac94390890cea3a3494390890fd21602739cfdf14ba39ca960c675250e450295fc245084e0b1295ec10101f637a295dc2791f6d4ae60d4805ca113422407552b78aba169295acd4107014ace11f8392a56326cc4d7885b12f14abe0f681c0a55b1c7c34d52ab92fa25fc34d895307894aa60cd81c0a11308fc844505988424162953cff7078a067411652a5a212148a951c54517ae4a866e7856515814a7e2ae864ea53b15842af8e0aa37729ec08491baa1130a5c1d291b721114a6e0ed8202a5331c7c38991af0d36077411750898ce242247b652978fa21a6a94ac7cb03ba40b40288232a52725bc5685291838637940d6508980fa4222947c7cb20594a3611a8f0b0f9607b463481c2a51702b40a0528994ba26c2943c92f052d4a165af828aa507274446d8a42a50301f4388857b0b7549fe93e822d18d222bc0ee8fe8a4fb070c116817b115d31ce37c8c72a4f724e437f89b2a4f322bc7855277882a0a8a93ac55f12ca18b45228c1519c149ce4b18d3ea4b7496c81a50a99ab242a2938cefb24df238c69f526d989633144f1521986320cf415f52158336070a847c86919eb092441142b391ce1e6c08490c119ea1f9c6278c5918a631346288f891b6649845738b1f1c562974933926d029a18ac3168067213a486417182b306a533d686088e70f3604243b1926d0992133c9378067211e3e249338df1244e33d44d8885d242933d63b181090f36239c937908f1f12499c0338cb5195a38ac67a862d0ad24852847cc0f195e336c847862ca4df05345698b17162a2c6475b8f8907aa29747a58a3d13fa0c8415b89aaa4db3da477d8067048e2b661ea8ad8a4d708b436e8234a4d33cbc65d526785ca0c7a925c8dd24953a7e74f89aaa4cb26ac931ccb11481498649c86b0a4bf0924190525b85c634da92cc607069d49169228f8711c6237451a8a2f1a7e282c69b8ccf05c629741a789ab056226ba922cb89171636cc52e8a0b145626ac15d89aea4870b0442e8ebc852f)) (q (ReplayFast.packedGroup 6 0xbec1b683c5102625548574325870a0c941bb471b870a12946c488b511460bdc4098d2d0e354b76148838505ad47460998139001e0e1427284a51f7e05e48e151ab95561732857c28d1a5a3b6232fcdc9214a263c067875914de197c3cd88e7021242bc3f386f320661aec4138fef0ab600242c5465fa14a372432f86db266a19548028093088e422c63691eb054a138496e46db8e8646bc63486bb0d7e1b6c2de85b323a21ce40ff86490a4206d48d5465f8e8a222c34d8c690bd21afc36d80b30cbd4cd63278655200a0154733800f054205e45f8933525ba145411381c0a66b05e436d85bd005a07fa999c7431b354cc620d844710e626c2997c7450bd14cb67509186a65721cc03685a8a653128c77f90f703623462993c7910f2e312a323c64702994c8e3598728a633067c97a53078dfa34d296ecc690e861d248168739037214823edc1330fb54b0609a9306a50f02b49459245801203d27b4cefb1ed2338c0338ecc8e7337f40fe8738a15f313c62c8c531a962c7c71585ff029a18b429590aea487066c02e520f894614847fb817b03fe037c75351d980ce091c8ec814ca413374c5814f3d8fce3cf483c4b01960240d28e8c5150456071282ed05925c135265158a0696032f742a147178e2e0d2c1a2831d16fe2e0c7ef8177057a0b044d487e68e2f2c043f386f70e2e0d1c1a0831d16fe2e147ef92dd05791c5e58087e70dee3bec1598cdb19c6274c7c48db31b6e1c5c5034b01989e31347c483d5063a0d0477d4a359602238c46e8ebd23a22c0447188dd1d7a28d43f38c4f18a23e2457f903b1cc528d647188dd1d7a491451a8a2f0902281c7318cd5084209d42014b019602132426790351a6e0b8c82e87e7189e31647c48ae71a91428e1558352a0bb28e45198a0719aa333c5c28a5d241e0c72580cf8717122e2c5c78f891b66297457f81772076281c73187e713a22c0281fc1b31a333efc0ff464b918e2c5c58a8f891a96372c81b903b0bfe3a3c6f5852b0b66192c11984b306ae0d5413c82e5101532b66fe8520960328ac75e885d13552bfe210827512ce2c02323cb17162a37547c48d4b1b66372c6299037207617fc74787e7206a1e5c6258f1d0a76281c5198f868a9b1f248d7864718d215342d94717934e4822159c58105661bf4210827512ce3bec5808cdc8ceb1bdc33a46db83ea07dc0f881db238639f410e81c48ceb25943cb86db19c229122c0c2b3084209d44b38b0315fe2c046e98cad19ba416442e90a285670acc24090351cc6485c69b8c4b0a7617fc6058b851b6e0c74172833d24850ace7908cd5170a0c8481d9216852f4b0468c82b30cea0a5c55693190b022004402905d0e2e40fc6b051998e4220126c9c70b10061b9c6c9489da482202a14bc2b30cea4a1c98c8f5926464a1c96082b30cea227498c8d91052e0e9c1d48395074229c426188e723321e3440053258f822002991c2b30cea4a1c98c9030a64333dc40152c185664b02961d26720760c7c17192c2a63f413c400871520954c763a587dca6370f544e78eeaa5bf1bcc6bb4e8d80a2003a44ec89d056619d49438e8ca01f20048078c90a47f214416c510f878e0f12873ccf70ffa1eec887869a9ee71efc8734ecf82763dca1b1ceff06c608ba44ec7e925be4c641598ab30cea160491f880120961ad435c889d1d9d4c66159877ea5bf0acc5598d62a36f05940bc8f7a915b0b0c1628279049234fa159c2b31159310604382d896d712ec13a835691530674884457d93d642fa159c57d0566160414b892f126222a444e8d19124a46dc1d48c4112f64c6c11e8b6b1e7e1c4c92ac7d10ce24c42620c297236e0e9c1ca83a91152249468c889d126224bc620857d0566160498e823d085221cc380848715064c645b58961130e26c44c68cb902ca36dc5e9805f08c2143416182c5012e12d425d92de96d72dac80d87d1131a1a6c0b2817d1c8e11825b5c69716d6495298ec297236e0ea4492889d115224c449782b3263708f4895812f0fa6175c32b884d203546de8db857ca63310a44398701090e2a0c3ac8f3f0d92067c3e8931101ee026c97680110dc24c6498d87e7189e31646298c511b662f4c7258a5d139614344d989b1096a12ec49d8ded172a2f5c6518545239a25e298dc42910e61c042438a830f1e1a4c6258dcf165632a45eb8173263614345e58bc9179a36cc6e58e2f139615147c3861f0b414c6e2148487096a12ec78e8deb256209141ed8cb8a63324e493d8caf197236cc5e98a0b0a1a273c2598a60a62f32ec52f531587120712989c46b1fd94c469848164a5f7067c11752f18df6312a87bc19b1dfd3f9e38992ce974324e4681457d852e43dc2be88ac931310142274671833e4bb22bec989052e4bec5d086710566160449788a9113a24942be4b6b8e964bc22becfe70afa152c11e93028afb023c0b2861116d616dc68385dd131a15f40a1530f811e1c9c2de530d91ca3af2885d10b0b794c0e04d9301811e059297dc23f13114bc63a88d309fcf183479f8e491fcd48162548cbaa3e3076473381c28357067c0d58eff1c3647b465d51bb99d232ec77f4ba1856646ec6e186710b0222a45d093010aea18442db85db190546ee15989891b8619c42c08297188222a45d09301075615d430892050b6d441e4fb8a6093130a5c1598a9d0ce2) (q (ReplayFast.packedGroup 6 0x3c07281628c0f08f42118429083a0abc15a806d00ca01ac02f8606a4f304b471c8f0b01b603948d84b7b8382071c35c87130d35181e20d860726e64e1c34d872b03ba4e1493c938d0eea1d0c9c4850716f60e840b1809b02f207049c7c1ff033a386a9c6c41b03ba49e49c6938f0a0e2dea9c7c3a101d2080497c816296f72a0c243925b06362dec5c18dcb02ee0d441a787e70f1a188c9c4866d1c754e360ee91c727024e2c53b878d235e1f9c62c8ae709864df293cc395025a38e479d819b1e5649e29bec8e724b60d42303c2970eb21d949b993870d3607749c091c7271646bc9be80c31e76049c0cd8f2b1e1612cc45788e724b60d44303831ca6fb1d649c08201040a05e423d8d75013606740b18f0b072a12cc473925b26fa0d429c5d389040208140bc8d750136067411751c783ba1f2c8e393899e76038c977525b85c2496a94fc0eb0bae1984308852b104e168447d929ea70b1bd49c2538782fa1c7c0e453858de61bec0e381c90d2605ec0bc8ad51bd6025c2289383801e06841e2538181d212bc102537f869e4df65c48f8906354dee1e1840f12fe068479d9379a6f21d1c3a18b24a6f308046b58fc10e9e2c929bbca0d26eb355c66853738e26071c0e48de7834606949b848959a6222546f3537182f605e49b7c3c5001e114404b8d32a6db1d64695536b88c20484075936b197605ec7238f3f0fa24c229b5c1d904663c2c3e881af1e7e391a9b4c72d0d4e1a4a9b3c67726cb2a447ac52e98fa24ba29aac8830baa427c17a50398eb61a4a50ccf631d4d10267ab8d7503e607e42538a19081240e49aa81c4a6c7231c1c050399aea07cc0fc84a71eae2864204903926ab08e40ce4cf98cd233e286ac0f91bd140e60e08ea5047e08e46b8cf7f045d102620484051ae23a940e182391dfe08fc7bf4d7184723c2a692ca8f1ae128666ba83f3095e129c0fc81f3093611ec06180d901c63cec23081a10386070420d8389080e102c21a840514324d9481c89951e163494437891d191632547c48bd3063e143416f823d098a0ddc548815f1eb134964ca935f072a349486a8376a43308442865039a6ca00dc06193631e1a0174785850d17962f347c48fdf26aa045c085857710e6486481c9216a6cb298c5438a8914e21a047ac5363818603dc04d815326aa298c5448a711eb14d56260850d17962f247c48dcb06ae09e47874a198de611ec06188c726aa4d8c5478a1914b14d8e463935526be29c447184c30a1a2f2c9b0cf891e1d4d7e4ca83951da14d564638a8710de4d7c9aa88d91e1e3dec7c48f0d1b394d564ca8381123e0b7c9aa8c8aa6bf2a1c41d89b1183232d29aec8a5116e204a9adc8d711aa04fa9acc37726af3e246a053559f120c7a9a9c4e50722149a0c5c4a703154d465b091f8a69f053416282c3007e03f490b83fb12ce29129a4cd810ffd48ee3aa8ed48317062c2728aab0a461e0491d533d929226b291dc4e51cfa0d8e0ed83250405062e69684e50316148c73e81db064a080c0ff87870eea1a6c0cf8f0b06c604e40998ea50dba4bd4007432582f206c43ed8f0a831734b428f8a93064a0e441c5933d26922a1443784e503161e1c3ba869b123e067c64a8b1f247607c40e281c10dba017c9a3c235254f03dc0a6523b833e0d8c78586dd027204cc804800e831713949a3923b0316080c014817d02f603d409980b104663c2c37491af0d364a9c3a684788317076c0ec81dd03da03d4010802b0382067c0ce869b03160f1291dd34709ca03847b680f10272066c11a8f0b03b607b40e08ea72476013436e87290d6e4d2c2bf83c507e24d36414826ca697263c423881122da0e029a3c4e5268e08129a4c4e50186033c3ea8789268f076c0ee90c904121c3c09c819b02fa0f1411a869b05321b9c2bf5345827e08d29a1c865123d4d06464891aa67f105442786e712194cf6272933b954a4cd299ccd8d04654cde34283ff9b1a1ffa0ccc3ff0086066299ac44b0a454b7637386ef04694a5e3e59296a3870f0c1e0800d02660c048f98fa106ed470662b8b10a353235448d506d9e46324c48d418b92ae062c1f84d9b8b1616e2696cd2d09ca47042904d2d89ca34b41198f0b0dd214842e68a93235606c46cd91af0f0e080a6cdd0291b3534b627285cd154a4b745498a63064a34b48d580f7027e04e4099879b20be23540078c951912324c8d48b1f1a1e05dc316855d03b605e48e18f6d04061f54752802d0d0e1d640a687e700da41b296ec4e51e73111c2904d2d89ca148422384e50b9a2a4c290812d23560c946968f391da2224c8b682331e1646a4272812d1da2224c18090f308c2066c0dc863702c6003c48480e7005a212434185b89e7334b427283250a4204b420392dd054620448b68f0b1cfa06d41808f3902c545b605d916ca5bb003402b8f0b08e64746446830a9a5b13942e68a930a4204b41bb8acd080e212c1518057009a08d40b48637110e405a192c38509ca12948d491d1070a34b456684e5064a0ddc42584a507820f0c1518009235a42be6c488b504dd34b61c284a509ca0bdc8d4471b81462b521b8ca1d04110c968e8838509ca0c9438d82f9001e0dc48c8471b870a13941bb8acd052234b2192c38504be1c6c01092dd064a2b34696c887116a204a192c4e504be1c6c01083251c0e4b7401484a505ee) (ReplayFast.packedGroup 6 0x32546448c9315ce0f540bb817b1c023fdc46b879f06ae0d443f38a430142045c17082e50e6234dc3308cc50eca278a6dac6071bfa017c20d806d0c0e0abc15d87ef23c64eac2878159073a0e446da8a7f094d36d615d939107e601b4303841b00be071c37981c10fde0aec15a806500d64ee433093b31b6a36629dcc8d9123a32246498d0f02ee11ec25381ef1e160c6c3ce811705c618b49dbd1430fcd4ece23d831b24b6129c1e78765141d4eb656083cf160a11ec2538321141e1d9406a53ab838214a42938bb107ce12cc23281631c020f1407b8a7309be235c9bec3571c6624728f1c7ef00da181c157805f08360a5c1d485290a4e12cc23290450cda478c0e081c717620f9c37981631c023fdc1e280f70f3e137c4738357171e3ff40bb876514d21f9a8f1c41b0a52127c9b7504580da149c294805f1f6205a45d8936f081e089c02883e723892ec60fc81c08fdf01b430382bb055e017c20d8bb10382071c3928421084e478c3f7868107523ec40fc85288fdf017c03681c1038e478c3f7839d20ed1fbe02f806d0382071c8f18cf70e4a019403590450cd61fbc9dd8c9515ce4df49df84e9251d4df633593ab26a64df4259902ca08b478c67b872500da019403593b9275a4ecc64a839115ce496c46b904506a60d449de80f709663dfc11a51e399ee1c94036806500d6298c55987fb0fe22a7c8f193b30722145c70a925b11ae3254573835109a640b29d9d1e300da0194035805f1f6205a401489951ef6026c9de8e331725478e036805f073a41ec7d8816916462e4c46a80e501ee32544ca90d195ce478a5d8c06d0c0e0aec15782b500be106c5d8872519ee06cc210842721a2298c55987f70ff62a7c9d9839d1f6205a407280db1d194ece036806500d64ecc9db83911c2a496c46b84d3192a2b9c1a853b780da017c7d8816900a23cea9d9c06d00be4ecc096839102d14ece46b891719163e249da847b03ba080a868c1b319ee1c9438693b3033a3dfc67b90d10fea07746fe8202a76701b424e818d00ca01ac02f93b727664ee433593bb192a2b9c9dfd3bd0722139c29353bda4b6045c46c8352a777247c74b8a791cdb0e4473653b98ede3d629dbc6810752149c0b4840f00a247129d9c06d00ca01ac9d593ad191632247c4904511aa1eb49d193b31a762004814847b276b01b4032806b06420c6c061925b07223ec29d9d3b31b0220042539028a7671cac9d9847b205243429d9ca6d06422b6c06493b18ece34d29d6ca6d123d12761ce8529093a4dba9d5d3ab20cf0e448334bb180be106c0e4817917612fbe4028bef10054eae46b84d3275a19aa9b7c5290a4e119420783c4976301b4303805f08360724032806b1762026c0bd819b001e067420d8ff7078a0794119904b0d8a4dbc47f8f76a6df1084213936e976301b4303805f0836072415d82af27562ec41e3842711fe4ec440288030d7e2fbe3748beea76323fc340866b276212cc700840f11aa0f1426c93ad822e4eb29d8c5231bfa4ebe20b8dd0a75701b4303805f0836072415d83f3084223fc0bd83c509264eaa9d6c9191c660d5a9d5c5290a460e441d48e012756201440190430ede1ba43ee53ab91ae19ac08b8e8f1c6624625d8c05f083607240bd8bb0a75314a429184ff07214e9e55587ff0e9a3b525d8c06d0c0e017c20d81c900ca01ac0be8de70d361dbc9c193a51762129c5558205100a057c7fe53a58f6e2a7c3ff4bb180be01ac032806d056a0aec303841b039205f46f3869b27061dbc39593a514ce4e9c0d08f3b001e081404b847b1a6e2b546cc8bb1206a322c6448c8d085627542658db307aa29745048a0d134e267449c8e9f0f561a4a9d3cdfd26e20f14102805700a2114406180e9206a34dc6cc8c8b1f120c7416f82e3072213641bb53a580da1a041d48ab31f6207ec40253a38df2157c4b28ba8a6df06740cd936ea743067c34d539d938e1bbc34d87490e9e1ffa9a4caa326914e666048c929efb1c9455190031efa200a9cac4c5098604b29b9caa30efa400a303c06d0836181c02f84290e4a071c0e4817b02f201ac032841d08464dcc9c3869b27061dbc9cf939d272a0aec15a93a127314e0e0f081e327054e8606180e9123e322c7c4850906414e7e3408aad10094e66392939f0ede0814395939d27314e7e3b786770ffa1d2c7d3c611104e3e9a9ccc47b0e4a247c6458c891f12352c6d983d527324e0470d84170342003c04b8d371bd22b545608c9d206a2ffc58284b701a6374454b89d5141a28243b389471e0a202429787ab0bf6290c46a85d4a73b298c53a939b8f6e1ffa9ccc47b0642032469b903508a20f14258841715463742303c4230852107415d82b500da0194035805f083608f43038a8b26e64e1c34d81dd27324e6c0e0819d03363cec0ff820108f635d470d8759123e322c7c48db3272f0c8418d8a0d01924e5a9cdc05f00d601949b993870d360774036817b02f24e5404d81c71e164a64457868302ca05a41d680e8a733106c02f806b00ca1074211842926e64e1c34d823d03ba181c54582bb055e01b479f80eb182608040bd81790136141c9c988d50f36247464a8c8915ce0f5452193951e1622bc1ab8351021e4e5e22f8d32a72b06740cd9370a7271f2c65d8232a7233e24645891ea71b0e1c71c509981b642629c2c19b0436)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4eb60e481c71d1b02b40148e8ca72f259c78e4c3b93a2170c46d8c3a80f305a40b380791e75478e6428f3b00f204ac0b451ad91ba3bea8c9c47b1bfa0fcc7eb510382ce036487950d1824a3dec07191449faf272c5069193141d3ec63b284a69eab1a544864db5939e3d523f7c1171f0d181e6e4932288a7132c81a43378e4a374215dc39f066d054620d805f00d6019403682b50c0e1fbc0a88a6305760a5c55483a9153a2abc3b284210e02109c22987e7189e314c6268f891a9636cc71583d51fae3ec43368db5272e12047318de90b8a03242fe4fb180da017c7d84fd7852e4f0426a8bc38cda41ea26ac8e725ce398c6f4810f0b8a18aa229c79f0f3619b41fac12f02d10aee0a88a630fde181c15d82af056a01b4032806b23c646b41fa839d123e322c64a8c891f1236cc57383d508a62a4c54c8421084e4f0492d8661063623649de848106a213541de8bc288a7298c46b910308a6109c92d835106a613247318de901320c72229ca6311ae440c55293ad1fae0c6c1a883530792114c04c8d329faf496c17193bf15821d946f943f5a35a054453187ef00da181c15d82af00d6017c9d9816301ee3f5c48e937d192a32246498ae71a1e05dc1a983f5154a2a64269812f0f3618ac31680a90b2e4eda1fad1ad055e3f5c02f806d0c0e4ecc0b180f702a2298c15d891d192a2b9c1a9937d07ea106c868806500d6109c92d93b49faf106c02f806d055e0aec303815114c646b49d9816321a2478c15a806500d6235c46c8a93153219842108427276a247c7eb93c0a1a303dc259937d11ae236470084e321a14ed62518520a76701b407480c3235a054453187ef0c0e0aec15782b500da0194035891f191632546448f8915ce0f549d68421084e496c18e53ad94c62a6446b9103063a0c841e4925aa7234e4474251ad8836017c036860700d60ad415d87ef02a2478c8d68db4a723039406d8bb10342003a822c995025241126dac391094603a429081631c72137c4ca81291b6946b61c88a6300be106c91386830262247c0b18c8b1912324c0618f3b1f120f540bb831d235a0c8416f847b0a4212cc27384df09b21e7c1e28f2b02f6015c0e4837b0de6231c2f687e71486291440a87650ec21d6c4408df11549489e1c880eb0cc2058c71c80f7132a04a4091879d02f207240e091c50de61b8c207936d0a42329423d84a70d2e1ca448f8c551916322464988d51f12343c0bb862d0c560c843f3809f2285478e036860700be478c1c88fb19f6205a48f3c0e31329478e036860723c60e740748fb0a3c7054453187ef00da181c15d82af056a0194035805f0836478c5498a990842109c48f925b191632547c48ae7276a4f0423d80eb02ca03dc1a988d91ef605e40e481c104121b8c99151e382a2298c3f7806d0c0e0aec157806500d6017c46b891d191632546448f8915ce0f5488191e3154a109c92d835106a6132407b83bd02ca2efc061848d244d478e035806500da0abc3f7815114c6235c15d891d192a2b9c64483d52206322c6d98f89056a2ad48f183c9277e0c6c19087652775478e30382b508564ed45d784811729440e1fa83f91d1e0d445d693c3148943460978f7b025641160bf91c49153148c4548234893b1d1432a415180da181c20d849d208a0e741c891e30fde0aec15782b500ca01ac02f815101d605949c880f721a2236448e8c8b192a3e246d98ae706ae0d4c25983f505c6496c9d68522a1a303dc0758c13024a3dec0958179039207048e286e30786105c2078f3f194a247c9bc8c9511ae43420a8c06d0c0e106c24e9045073a0e448f187ef05760abc15a806500d6017c9d985232206054453f87651b32322c6468f891a9636cc9df93c107e60fe49e280c3063a17fc17182e50a5e164c69b8d3f200e30a2881c4b311b23a5c64a8ae706ae03dc08b81651fee419e79d819b1e550546303841b00da478c24e9045073a0e449d9852309661fbc15a806500d6017c0a881c11e5605e47008ff71ef629cc46b879f02ca36640618c8b19123e241ea8321063a29141e483f924b50546207906702a2036479d819b00b2068c7ab91e70392080c23781eb078a440c34b8729129d479e7ab817d02f61a6c1e284711daa209445f85df110e194a833c1651c7601447bd8db582f2471224ec06d0c0e106c833841b00da181c6da849d23c61fbc15d82af056a0194035805f23ce19849d985230a52103c0af8159278a4f1c7008ff7078a29cc3cf846f08da366410281ff19161d647ab936d02f2352c0d1859d001e17dc9e4c5bf01814f1e0bd870f03921b8c7ab53c589664ecc3f7806d0c0e0abc15a806500d6106c53f87651b32322c64a8c891f1236cc57383d5277e4f041fc908711ae3a3c5228351278702843cf8007161e046a843c4e91c0205ec843870ea783496c18d831d0902032469953bf879e0f2450753b38fde181c15a806500d6129c6fe8a7f07e636646458f891b664eca8f3c49d0d0623640759391123e322c64a8f8915ce479c291847b06420c6c9ddc2e31c99479e259840f06ae37f408b819f0336479a9d5c4a70f12148c102870f081e11bc1e2539194e629fc25387890a461c3c7004db5a3c61fbc036860705760abc032806b00be106c0e081c70de64eac1c8839d1b6a148c9c88a731e5638029dcc5ff1dc216829c8c4b3123e) (ReplayFast.packedGroup 6 0x3fdc28791ec8c8f46cc785869b033a05f42c0cdfd03fd0ace042823b1d9e08fc2d58665240e0acc634869b282207642c08f0b033a37f4a0585230d7648322c0c23b0cca02141598c692822076404b8ecf240e1a6c0be869d0b56249411f8fef280a0a5c3b28a03019e12cc28984e909c23fdc28781c503920f1ca05818d0456017c71486bd0caa16bc4c883f1118e23ac2ae8243102a16043c88f6902021c5a159c23b0cca021476792070b56249411f8fef280a0a5c3b28a03019e1cac3e481dd045e08cc32a85af031a066c0ce84b30a2613a47fb88c711d623c42ae800f121a0f1c0bd8815012e160437987270cea0acc033806102922b5451a89390d250ace3b280cf0566191a2c0c8c70eca08ec0678dd1039219d402f82b30c960532159c765019e040415987e30b013fbe0428ecf0cca129c7f792071eae502c3e481dd0466080c0bd8ff6a81731a434d940b28213fbe0428665052e197c6349411001a07640598d5d114e43240ff85750d7e3fba32fc5e10ea61d1407a82048b57197c49788f90cca02149ea8ecf052e505444685ab1f9300342bb8fc88b57199404293d511f25054767800f282602ec05f8655235e2da436d85aaa82b3b3c5b48acca82702c405991f306f6194c1df85750545502e0be8f62a7f706bc50c538f8eca17fa32fd3d5010a199414b89210cbe003c2bb813b27f53d1604783f49def3cec0b3465f801a4f5409a866512423d1432985750542197c8d787cf1dee24bc5b48aaf03b205f436d898f17e2080a7a2d3d50cbe1f2449789250cca18f42f18b69052e2aa4461882718d216ca32fd3d5026a3bdc490892f124a02143328297200a195c2f185e1017a02cc2b9857510261a6c6ae8827104a2da4557822f18d24c0c2de865f035e1b1a77bc92f0cca2da454e4925810a19944928dc3271e4f549f087d31dfa15d47ca8ef70c9d24960a7940b0cca249445889211e8950460078f9d9cce3e727a2c6651162357c55c8f44a817199449288b1155e2da4556538f9b863d1277ec13b1df93c6e09a8f1a924b0e7c1d0823f12494ace0d7938e924b24947a251c98f6a1dbc3fe50db9b1a200a7d9c9650daa29127a2c0850cca0a5c9f088ab0aea3d1468d85bb03123fba7a2c6970f6a3f442ad864f01723ecc2db4e4f84364bca042cf450aea02149f0455180123efc7ab84af040a08240ee81870d3502167a285750cca502c042808b1ab9127624190da87570e948cd40858012021479d8e3a81170eac0458e4f281605e424e8551047e47222a8c66518d21f242a8902d0372067411f8cac8aa30a5c63481dd0e4e08fc5018a9d0a22080c490865e893b502c0058e671e8a15d42b980090cca23e409f85510b7a31a43e481dd0caa08bc119888b081e0a8c7e143ab9c9e4acc04583ab093a1bcc8e4540f9e0a2f6c2a151c9a8163d142ba857300161994733817923911276a05808b07563d142ba8573001619947338179093a47262de8de525ea00b42a88dfd237b086c0ff449d9c9e501414b8765237a352c62787e70f1a022c0bc800b1cce502c1d5866518d224940ee892f04ce3fdc28785131e56080c113849ca37b393c14b87650116033c0058e6728160eac33285ff0bfa14ac2df85bd18d21f244928655125e099c7fb82270a263caa133d02d03720674510408b9c9e3d142ba800b0012022c8de88f911d6099c924940f074d46f6005808b0cca393ca058f450aea00248e48f3b0056503c9248b6923794726005808b0cca393ca058f450aea0024a06940f16d2422c0bc91bd088e4724152540f847e0e92a06c3a70a01502e9ea8e4ea813312c6625407875205a22a8c6650aa2153c47588130d3646bc2ef8654a80b29ec54189b4a80732749ed4e4f9c9e24846a75401a7fe1ff43b7869a9c9f3d142b986650e46393c34d854f011216f29ffc77b0ff9393e39186650f6a3ac472787230cca002c73385bd006200b411c93fd8ede07741004e4f8e4619947a285750ae6002404285bd0aa2153c01888130d36177c9488e4e9e8b19949fa8f450e454fe65598d4e840f1d4c1034f458cca3d14475855127f14fee3298fd1111617a27a2c6651e8a4fe604485b69e8b19949fc864f1e8a15444458812a7f319949fa8c6927aa1f227a2c665011216dc2a7829727ea20444788f450d3600b4018800b27f246bc327932f0ea608029fcd3d527f13f467e88656a7f3199439193f4a05f0e3c81753f7895e08227d8c7591f6208229fac5bb004e16ca9f9ca5d179921e643c89e2a7e3002479d8e74a7df05e4005800908c23cec8e2820903fe0f0c3a481eaa7db3cec0b24e0b972a382a9f5c6fb0dea4fa65ce8a0ca203019488053e78c4a18ac020856ea7cb0a6c1be82f7078946de04785770ae64a4479d91b6a7c73dec0b253e1913e22ac40953df98964f7666289e4a7b740dc69c8946a7b3030c0b253d7a06a485c69b80d106412f0e1d08bc2a7ab08f43f453d3890a40d29e8c4851a654f3e0638d36a5cb24ec4d94e6b9dca03e407f85ff0bfa14b42988efb1a6e21ec69f8e6b12c64b929e6c17b1f8d4f2e70382daa78b137c29053c3953a0e9421d4df785860af440d82451ca91176052845d1bed114e2688452a1ab03fc86a470797461c1a9dec701265520be417855aa6ab02a49aa53bb87521bcc380808f0cfe4ede0b593b382d2)) (q (ReplayFast.packedGroup 6 0x247464a8ae706aa323452e8c8907aa343c9be82391cf608ec40494810f5a510c52180a929071cec84e5481900e09cc32e8a27126e51fc171917d12ce0fdc4d6547f888e4ebaa3ed0010ff951ee5558d4ea8f32284a3bc8b3102551d68e49473a24e4a42a38c17d03913e2e13b82751a6e37a47318b77084e0bcc7c5921ea8df1eb4a2f5449a892337aa36c4a3040951ae49d89aca877322448d53af872e0b6a9ccc78d0f5a19744005159a046272284fc6c51b9938461df81831b4900a611d915927321dbc34d823911fe00a47088dfc8053134c08288d704764e643bf802914ce246c64a8ae706aa32241ea8b1f1916352c8ac876f0d361d643928e7b11fe112c7088dd10a4613fc4b086ef08a2291451f81c70f4a1eb4440805f1a9e053406780c7213e50f49d3c52f0bed4e6611d84d30052235c11c8a670e4a23fc22587ff1ba21e344b0943aa2b305f43bd872522b208e447f844b1bfa4ebc0e251598412080c0578ea70472112a014c23b0e4a1e0455187ff005208e422594689b37030c06793f6805308ec3c0872515461ffc8728029047251b2014c23b0f021c9455187ff21ca1d3c11c84a71b3640a401482049b371e043928aa30ffe1d3c34c90030896129c29493a7040a252c305833101ea1a142ad88bf075e003440880931b3539ee11d88d7020a004411c8e7b273245645318a6d14ce112ca3490e528d651b6225872528421a6aa35c44b28d21e0480184a70a521c943c6874f274e08144a580c30c160cc42ad8ad30d0a0ebc2ae80930b71439634a90e4a8d31ed43dd94679c7a1a6a8acd3990f1a39ec11c823b09a60414a33915928d13ae62698c9519122d1457383d506aa0d5c5218a4513a610044b28eb908ba0862a34c8d700063f2c86b8aab11fe246c6458c9519122c7c57383d5029a0d541ab8a43148a4b9c065801b0032517c44089d31e620bcc5b98c5b10c2208aa33c10511ae08ec73d946527321e3411c84d328ce2474436887111fe112c6e88961148a338c58f814d01960e5c83b5467a7321e3473d800311ae134c0828c8b192a322458f8ae707aa05341aa83571486291406680cb00360064a2f888108be100445c82f316e60ef462d88631286208aa32c6f30e4a51a439153999cf608ec46b810527325194a3386f30e4a51a6436891d192a323458f8e2f029a006c80e5467820a235c11d8e7b273251947e5823909a61ff43ff8aab11fe21b448e8c951912323458f83d51c5e0534066801b0032197480e8c7f0f5a1bfc77d546594c629b453394638e4a51829ccc23b0e464e645318a6728c31e043ff539984761c8c73d88d7020a45643fe8fcb9f961dfa792cf250299456673d823b11ae04143378fcb819a3a46836814c9cf708e4000823b11ae134c082805f0296019c0348015088e1c8c0e381c902fa39ec74886631f9645643ff87590f02299c9b7c91b273217fa8acc7ad14c62aac47f891b191632246a58d0f07aa17ec2ff9377148a1cbc3b38eb69f97041411d823902960054034872300be019c22381c7039205f473d8e9119d200443f9936f072e45645368f771ba23f2c99f82d8a2b3041411d80030472017c0338069002a39ec223872319d2071c0a581c902fa3a443f9936f072e1ba434d872b0cc61eb40c6800111ae134c48d8c9519122d145738d0f07aa08641ab8e0d26ee29140eb945f0dae4562748c18d11ae134c5f78a63155623fc48d8c8b192a32246a58b4515ce0f542fd85ff06aa1cbc3ac87670ffa1e3410c8a4512ca117273dc723088e07240be81c70efe19bc40287fd0dd21a6c3a787b50b760a5602c8f6d035a162c1028295101a147474847158ffa400434e87151cf63bea84fc88305e6427c2ea46d98db2065aa2fc83910822474522945d87aa3222a2dc473017607aaa2bc69b19ee515aa2ccc150c59515e0d281c6a8ab2584530545380ba003aa28c75303d5476e2b1856123b5513e84b83c4a89b2a5c965544b979e51266e28916a8872354a214af593da1a6a039cac115ea01caa23c861122d511625b84bd1cc5510e3d68fa8a4a349442d2544190da422aa1fc86d1229465653c8ada9dd324e48ca8ee89dc71ea42af8ee293f727ec34d543d86aa0d5c1798b7318b60a1462b543b948a36fe6df8cdea8731b2479054378126422c3918413038d50d65ba8e62a8671e94349543196b60a22a17ca7910da3912a16c27305a5306660c8cd0a857175c30854299896509e6548978a84b3f7c52e82c325ae26b2a11c5a50b4e15163508544985736dc61554218dce3742a0fc7210cde23fc22588051a761dac6c9541d870a0bdc6c4541b90de3c744d6541992c630aaa0bc385088e09747e38520a23b26b449c870290fb0d3c1ab887d05e5426e84d911ca82b112c7f35413820e0414483540b9296270a9d0cb551cc5399642180451cc9159e14b886d1e0a312c5ed8de9195215142b3881d1a054dde46a87ad0c5948362148724a2f32e8c61887049fdf1f143ff4f698ac245e26a4c6d31076394251ac233046a07749d0499194f61bdc3f348eb843a3d5c101471790e60aca33accb519a235244d5464b93aa12049bb903a8bbf46bc32a86570bbe191e2b9869a8b5746bc115818303890ace49285ab010a199414b823b047e3b3c50182b30c8e1f243a9865f0a1e08ca323cecf18d250440ec80b30c8e) (ReplayFast.packedGroup 6 0x534a2193770196426aa48c23b0e461a6ca3681070472363c9d280291cce0784049805f202a52447b2817b03763f1c291814d156623fc7918c9320bd524611c823b1b1e399c34d81e1202a1c8ca368107274a017c253814d1e46324c9b192c5291e46a2a36c66323914d8e53191a91565405606180cf28d9363e3b78d8e8a3740542958e670126017c11d872304724c749b180b11d4a524c40290b90ffa2acc0149495200205f47b28dfd0a3a146c28894910389524e04993631d4a399c05880c300be08ec39182390cc6244c0839495029a2a7ca468b150ffe1a6c687878d02fa3ea47b288c711b237f427384310702104c0e253639cce024c02f823b0e4608e465e870f0862524c3318913020e525454f90b5291a38043ff85230d361e34251817d019e0ebc10081c51d66516c05a841326c552560838239047600a4a2187ad11aa343c7598c89019e417c47f8c62a92708e465e84310e1e08ec40290b90ffa298c55988ff005221bc7e3891f1912343ca2191c9026e40040be82090402071428e945b2923104c1bb531d8e4619bc07090b90ffa184498e85daa02b14ac733823b0b7e40543bf866f01c2184280ace6704761c8c11c85f10bde16d480a84a70f023d940bd817d03761a6c29193a500523f1a80ac23b0be217bc2da8d4f020e017c962814d162e36cc11c9015291f1c8c5338a790896523434d817d212e3692a46c76f274940566a785f11cce017c39190150d361dbc9d290d71226235474845b58126017c11c823b14c62acc47f8aab10de247c6458c951a9636cc58f814d01ee041c3918663239217fc2fe852b0b7e16d473390152002289434d50158ef605f450a847b1ec916d639186630b6a40542bb9474a91717ec2fe86a70a8552264e88a3ea90f1eb446d85c31f514b6603692d8958b091c2988ac4a90b1aac2a152ffa5fe1752937c5310a5a3e1c625926ea9073e1c76e880b158a05bc6f5547b8dfe4982a2cd459171d51be33490d2a86724e4507526f91ba49ba9a0c35711ba1752914c52f0bf5447612983d724511cce12182d4839b0734399873d1a6e14c42fc48399072210c2d24f078d561a844d54eb9998e278a014c029258930d637285ba88bb16ec006845c905f1c8c04991310a8315dc22ec57328e900a622e802914da08ec46b882f0a8230d43314541905e08ec22e802914da235c26981050a8230d648d88d709a6041464a8c8915ce343c1ab804526ed150601b8723186a1ff448d87bb192a51d45738541012530d639191c90ef61a6c48d8573192a2b9c1ab8277226120be11d845d0e4608e40148a6d11ae134c0828c35012e20bc48e8c8b192a32246a58ae71a1e0d54054809d2886198ca3d8e7b0ffa1e34800869d1d7139ee3ac85fd0efd379e0e381c902fa05e434d81a3001d20be733872310de111c8f581c70392002402c805702fa44c42dc82d9105e19ba61ac02914da235c26981051c6e39ec6f48d37047200a453688d709a604141398de7186a21bc43094411a7e0e5c1728f17268130d673d8de91bce2b5461a8be908ba08e40148a6d0476235c2698105123a322c64a8c89191a37146d98b4515ce343c1ea8a5d06aa4ebc2b7937728f63c1c4b383f7223a51fa783c4d311ae00a453693af1cf63c1c8be53af92ca1eac5224f079cf6001c5968c5716762b545f48de91a6e08ec22e8723047200a453688d709a604140cb856f26ee198ca3d8f0714864b9c10c89d303ad3c1e5bb8a6d0f1a1e943fe8f050eb224e450386751102117c3508d3f18fa0bca6f3c23b08ba1c8c11c802914da39ec46b84d3107209e44b1946f28be0a0c48e8093088e198ca3d878d0f561e946458c8d038e07248e487fd1e0a36cc52e817d0eb224e434d89ad277e379a22ec239005229b473d88d709a60414436937d123a322c64a8c89191a352c57383d51c5e29741aa845d2866052c031806d29064ebc6f48f0722fa517c3d587a51e0a35a437f85a09e0f259c1fb947f148a31cc37f8f06a75f111c02f827305c64ebaa41c86d14da210c2c9859728fe45f405485faa8ff259c1fb89b0a8671174269810511ae00a4536886d123a32545738355191a38bc64483d51a1e2c7c9be82391cf608ec0a680c7019e51fc69b8ad516ee2fa4a418843290a34fc179852f08be407452186ff0d9a50caa42ca6d11062204a218a3f12ca15c2a41cad514da21b448e8c8d1c5e32241ea85a50b4e14bc29686f90d261e94521945f1ef151fe25180c311ae29b4436891d192a2b9c1aa82df191a38bc6458db326fa09dc02282850502111c1cb85a520ee362429785f5155609847eb88bb08aa21dca1e445d89a6041446b802914da21b448e8c9515ce0d5464483d51a1e2c7c11c8e7b047651fc0a6845d26ee158ca41445d89a6235c536886d123a32545738355013a1dfc6468e2f19120f545a2937d0cba289ca428a43148a517c4b38965290e274c73280430b4e086437f845ca90f027406b82e105ca3e2c8be54858f1a1eac3fe8e6529031bcc2d3547f84761dfc269810511ae00a4536886d123a32545738355191a297464483d51a1e4df413982391cf6017c031806d2902520c32e8a2728fe0b8c17082e51a6e34fc4b1945f05061e343d587a51e3a1ff437989aaa9071eb4a218a430152220ca41548180da018c02f84d3020a235c0148a6d10da))) (q (q (ReplayFast.packedGroup 6 0x8ec54f89fb1cfa124c87d8519052a112c439841b00da49cc8a087590efe363c364848b020e1a141c982bb019e053458b8b191a963f7c824448ba28208ec3bf823913f639f469989ef265e273c93987eb1b1e1e043ac8a9f0a320a54225887309ba114420d806d0cd229e448f8c8b192a36cc58f8db7141a0b0c16283d1149a297c375865901ee05349fc80c7019e41445de848a949b08ec11c92730cd2146414a89fb089621cc73e84930f0229e448f8c95163e34cc23b87eb1b1e01b4a098a4d0c66053437880c3036207fa699c23b047249cc3f58d8f0f021dfc54f89fb1cfa124c87d8519052a112c43984dd08a2106c0368b25226e2584463941312561a1453c8d7b1d763f2c64a8c8d163e36dc52e814d05860b1482c89ad018e09dc1eb8d32a28308e411d8a9f13f639f42499273291a1ffc3e087bd0d3605f4104829504721fa4342860aa14f29e448f49fb8a3208ec11c948d153e0a548538e1d1f5227ec3bd817d1d4e32924fdcdfd291a2a7c34d87bd0ffe27ec3c04fa98a46137470081eb02f63b0e75381fe8a3308ec11c948d153e0a5466b85252786111c08290a700be146434d87bd1fce1ffc436877f0f02033c53c851b9d86053228cc23b0472111c8538ea1012e2a7c02f93c319ae04142929273052a1a5434e877b02fa1ffc7b281c51b4a1e343e084a7031a0fcc20b88d90d0a37440708a79218608046458c951912072c6d98b1f168a343c0a682191f5218b406584c70ac6157c69b8ad5206a1a4c49d872f0e76281a14ac23904761c8c28d8295214e111c11c829504762a7c391851b214e39f424990fb08a2112c20d9273122645046a78107291a14641d792911b1e1a6c0be833104114a4643786c90f7a1ffc3c08a79123e32546468b1f1b6e29749fc92db018e052c161905904ee09e40038d37194640d44bc946aa14f523454f81c902f605f4a2b8e011441146611d82390e460a54a468a9f0a36139c28c81c90a4605f4a2b8dfc8a3308ec11c87e9052a2a7c6319141019e431c6a781070e46523428d841b1cfa1464225845110de476496d8d8f0d3605f48539290a5b721bc36487bd0ffe1d643c08a79123e322c64a8d4b1b662c7c73d814d0b8a170c2e080611a6e2b54662869313ca4b6a939ca9f21f220128a0c23904760a5454f9140852b146c11c823b00521fa49ac82951a9e318c08388d5279a106c73e844b08a229b4437905f191632546448f89163e36dc68783d528864ddc93991418cde4502939c7ad020e00a406793f9290e17142e0934f263a018469b8cc516ee278c17a8a3d1a8e49ca9e6c23b047200a43f4851b26b20a546a788d50f5a041c6318723038e07240bd817d02f23f1c5f785230cde129c6fe8a670342105c48d800f1ba2322c64a8c89012e3e2458f8d0f07aa4c749bb53598e460e2c2238ce91f8e50dc6564295852a08ec11c80290fd2146c47f8a2511aa1eb40838aab14c61c8c437905f191632546448c8d1f122c7c6db8d0f07aa2974a21948726ee17142e0931d26b24fe4a0a8061008a0b0c20d81c9279a4b12a0ac0071a6e2f8469f856f126e259436689aaa7f30334033814ca6b323543d689630ad2291425984d109964b1420d941aa63b033c0a6903700ce01840038d3717c2114c9d78a4512c615ba14ac23b0a361c8c3bf866f0ffa30d411d866f0e46146c14a85ba9f3b134490b4295847619bc391877f0ffa08e428d88ff144a1f743a781070fd215749bb8d0f1912417c2238295038d2896391845d8cc611742da8f9d28e916d633185b488bb198c391845c8b6b15cc2dd451b847208ec733851b0d2a4c743ac877f26b200a43f493f91a9e198c8008573026e16d432b8a250186033c2f680bf09460e144148d88a7f3041c9ac802904764c743c0877f0a361b24733809300be08e453388d5292a246c2e18c9519122c7c6db8d0f029a4ddc06180cf0be2318c251838505f223fc6c4886f04860b0463f93c59086011472d535984764c743c0877f0eb2146c73380930e4608e454f87bd1a9e200c0838913282a2a7c04b805f10de29e448f8c8b192a36cc58f8db715ce053406180cf019a318c25188d920b24d642918e7d03764e960ef81fea6b312cc70085d106aa0f1c69b903508be1154506531d8a361a54733809300be08ec3918239178e4c743378913274a4d6454f87bd0ffd4d6608382390052417c9ac8f24a74b23fc22594210ffd4d6606180cf197a128c1c2843127894c7611d87230a361a545e381070d92399c04b809300be08e440290b90ffa298c55988ff155600a437386e911aa21bc82f8c9519122c7c6db8d0f029a510c9bb80c30b7e32f41f9843109be106413982c100324b140678249062e184456d85490e5e22f443b909aa58b128c1c28520978f198ca3e451b9cce024c11d87230472363c28d817d1eca11ec2518dfd086207142078413178e033c9628d4f27f2298c47f8a9f0a3a21bc014891f026e4d6464552c58472399c11d8d8f0a3605f47b284a3094e2f1c0678dfd0e4610c40e284170126017c083814d1e46324c98e8a9f258a523c48f886f1ba14c7687293630ffd2f1e6c785472639146e11d8d8f0a36399c04b809300be1c8c11c869b0e564e940f0946d020e524414b8bc701c24c7453388d5283e08142a4891b094622f46458c95191221dc8478b1f1a1e) (ReplayFast.packedGroup 6 0xa43d688d526ee510c2b180071a6e2d6c22991f910fe290a32fc48b052a01b4082823b029a041c108821320021ff432e8ac51cd643543b3875f1e09182e11c810500523f1c09e85230a32122c14a823b15662aac63b8c8907aa325458f8c8b1a96323447f852514c601b434b872b0c16081410180c302da05e40a68107042203e407f82132002472432e8ac50cbe39ac56a87570ece273c8ef86928c17078430581790ca33a9c104460b83c60f140f086992706003c0e3804b053201249a54519891608e414a823b156631dc6468e2f192a2c7c47f886d0a4a01b43798cf70fe21fec99585a70a56157428c87530c16053406180cf0c21182e07b81070b5d146614a823904762acc2458c77191a38bc47f886d00da1bcc2d3855d0ff61fc467b8c95163e14941028203018605e40a680f7020e194432f85ae827b08e411d8e7d027a33dc0f1906e827b08e4225829500da08ec09e80c30a322acc555860b18ee084c792451981860a54439806d020a00a411c90c7072614643a88997820e3c945c9475184761ffc2458d6320021eec3da817d1eca03d4004802128e5182e0828239089629b414a88730836122c036891f192a32246468b1f1b6e0f5452e814d058a49ec10880f901fe09241238efb1a6e233c4648d3e8a330414536829510e601b411d87590efe14643c0413d852a08e42258873020a00a47e3848b00da08ec09e90c7072629b430587590efe1e040678519923e322c64a8c891a962c7c1ea85188c17041411c844b00523f1c09e90c7072629b414a88731cfa1144218841b091601b411d9019041232f440287ff02fa05e4007878d200200dc08388d517261a1464a8c89191a265c58f8db707aa29740a682c524f60314124860a827b0a5411c844b10e639f422884310836122c0368105005208ec5318ab31556147c63b8c951912323458f8db707aa297416182c524f609cc1248525040a082465e847302f2003c9188377006e231c07b813d029a1eb4062860b9f3a3bea292c48b04720a5411d8ab3155631dc64483d5192a2c7c6458d4b14c601b408287590efe033c28cc14d0422084c735448b820a00a414a82390476318c2518385156623fc555886d0a321dec292806d18ee32546db860b1f8e1484245841b1cfa030c16282432839182e11c8105005208ec63188ff155614643fb877b0a4a363c3b784a3052a0f0421e817b038a07240d18e1d1f7e07ac0ff4525870a128c22394170a423f1c917882512b1146611c823b020a00a4631838509460a5415d80c301be3efc24585151f8e05ec28c8ea1051e3cdc76c45198472041401482bb01be08ec14a84a318c62acc061848b09b23f1c0bd820328a2145475387fb0fe21bcc47f886d00da31dc64a8c8d163e38bc0a685a701ee041c2ae85ae8917318c47f8ab310da0e14290841b088e39f403682f718ee325458f8db7029a0b0c07b827306ed0aee1c284a30e1e08247e381790a42111c73e941d105233aa082c295047208ec54f848b19ee1dbc7ac81050a32149415d868501e61c3c1048e01037e148a292c23904762a7c082848b19ee1dbc7ac82951af6146411d8239153e122c67b876f1eb21c6439282970a4a27a44cb860b0e1d149614a823b09161c944368239153e1464082810719ee1dbc3798a79123e32546468b1f15ce2974292814d0ea2030c7a485228a4b29e4036806300d2335c22388d90a4612cc700835706aa0f1c17182e524b634dc1fb828324a514660828107047608e454f848b19ee1dbc7ac872b0e4a1bcc14a847b0946129c6fe83f3216a146414b886d14f2247c6458c95191232347c48db3163e343c7178a5d0a4a335c46c89fb0296018c0349267063e4b0c1718561213a18a24fdc10504720a5424586f304761c9454f8cf70ede3d64083847b0946129c6fe83f3216a146414b872b14f221b448f8c95163e32347178a5d0a4a335c46c814d203a3b9c2d38ee328ca03142b18567000e24e46518d028a4b0a5c436806d22024cac0a68ee70b4e006c062855f000e159c65189791e0d146634280cf07264f0c036814d162e2c647c48e2f1dce3c3a082c23b04722a7c2458cf70ede3d643db870d0e4a1bcc14a86691ac621b428c8cd70a4a041406789fb191632546468f89163e29740a6806300d2293423d84a71bfa0c7c53c83f324b640f49724a4d891608ec11c8a9f19ee1dbc7ac86690a32335c0828d630a4a033c392870d0f6e0a5443689fb192a2c7c0a6805f088e148c70084e302f61c3c7b29245238927ee48f891914f2231c25389e914ae34c476a8993104a204445f4519847208ec54f848b19ee1dbc7ac8669052a1c944368519123e246453c88c71a522e342738e01075e0cc43874519847608e454f848b19ee1dbc7ac8669052a01b4392886d1ac61edc3798c95191a2c7c71785a70aba1d4428c9413029a033c80a84a303c642fa28cc5191d291d4611d848b19ee1dbc11c84e71c02041438780c3029914663aa8751202a4a9c32c448b847208ec54f8295291a49cc28c806d13f6106c73e843108961374439848b001a3874a3987bd1d761ffc3348d63149a1d643c08d3314f2297c4e789ef123e1bbc6458c95038636cc58f8db7141a0b0c16283d11182318c082905904ee4fe49b84ebb847208ec54f9273052a1ef43ff877f1af71a143f4448b8472)) (q (ReplayFast.packedGroup 6 0x3e7e32e86109f3b0a9416c4f9190960b627a9c8490b113cd609a85e11ea608ca317c63b1b1a363c79b81dd1e9206740cd83c51e6a3b8c0d981dd1b1a39a48f5862f1e363d4e23887569e930704960822f02f244ca79bccf728e21a6a79ac46b08ca1d5c32282329e0f27b43ab463b833e1c340e341e99b1a01b402f8435078a3cd431d8ecf1e6e05e40e1870d19ee07a47838efe9e6f36340cf81b928013cd66c6918b037206c46c6805f0386067c0ed82331e0f1194771cd8f04053a7e6c6813f1d3e39aa75dc37d05960e0274fc06d00be11047958d8d027e017c036819f03363a7c771871908823aec007826306ca28d275dc05f00da36340cf819b1d3e3b8c0d98cf7088204fc0f3823306ca0f9413285ed0caa1fd410143659d760d9432c4ee3888204fc0e48ec307d6060c75d869b0cb2079c1b282329d3f067c036844100be3a7c0e48ec30306178434d4e9f8b7e066c0cf806d08820f1c09f8d8d00be1c9467b85e10bae1d4c007823304c612cc27284f71d7629c41b286570cd23a7c1c182dc9d3f04fc036806300d2017c6f180cf191632547c48d4b17a648a474f84870a1a0c7c190841f04b22d4476ccac105ce37b21b2c37306ca0b4a761c1c9038e05fc8d84ebb8b120a4416c4e9f9b1a1e046bd8e6b19d212b47a94e6b915e08d4119819d231935ee0bd817d115e35068d78a349a6726c44d78861243533ae44388ba98ef28f44b189650add173e6f485cf1d792b6e48689c8949b258c4b389650ae22f845f38007172a14dc69f88c913be290a4fdc31d063e0f4412c4997872e0b723a8c80b0cbf259c6f5465185ea2de4405460b88f20b7c16c8243063914966e692ab1ba1146638992ac891737347f38dd10d3625fc808429595323e7c6e88e0112fe4a9211dc4df020a3f1a0b6c86d17ce34dc29885a5203a1be42b8413d877e0f9c79a410784860b72082d0cd05ba0fac8e240ff81260b7207cc23b04720a540828029091603e466b844714c62acc47f886d123e322c7c4813d01fe017c0b68fc719d21fdc3fd81070a3103fe07f813d047208ec082802901f2335c559829511fe21b42458a631556247c64483d5192a2c7c6458d4b1f120e2c223814d132e03dc10882131cd61d642928dfd195a3f1c0bd870f1eca3a8475387fb0a3114961c584df1c0e14841bb847b1a8103fe09e82390476041401480f919ae2acc14a88ff10da122c531891f191a38bc6458f8907161dfc083865d0a32017c75080e1197a381c07f451999ae111c0b684d909be14447e3817b19d23cac7b28203238a1fc402894511f21041e09e82390476041401480f919ae2acc14a88ff10da122c531891f192a2d146458f89088e041c3d6899700be05b425985111f8e05ec7958203031a114e0e5821882db0e2c2908cad08f6381c190824305a504f611c823b020a00a407c8cd715660a5447f886d0916298c555891f191a38bc6448d0f191636cc1c58447018603140a58147019e032c3bf870f1f8e1484656847b07e6381c07f88d526ee510c2af8adb0ac61cbc56a909d0d2621fc49c8a0881ff1dfc32e80ff0de633dc80e85d70a56184207fc70f1f8e47243fe900102fa329410080bb026e0dda07cc48b052a08e411d813d1bfa146422988ff0a4a03e406180cf0ea219748e4816d1bca387465240f9847208ec2298ab3052a21c42458a63027a129c48f8c8907aa325458f8c8b1f12147408280291bfa137c1f9847b00da0c8418f814d05be03dc10880f901fe084c1be9217118e4592229c239027a37f41f984a708f6122c14a806d020a00a4863839310e2299c48f8c8b192a32247c48b1f07aa114c92f8321063e0534123821101f203fc1098d37242e27541748a43119e34fa229c239020a00a48638393052a21c4245813d094e299c48f8c8907aa343c64a8db71bfa0fcc036823b018a051c06780cb0efe358c9cc88d526ee510c2b191db000e34dc16182c116b647e41e5887f08a6290a28cc239027a37f41f984a708f6122c14a806d020a08ec379872519ee21cc532872b0ede146406280cf01960a5c48f8c89191a343c1ea8e2f2656169c3058d63273223542b1944324022b6c6f486a71e09182e379829504761c942458519019e0a5c4398239027a129c0828a65123e3234717932b0a56030c67b876f0ff61d44a154519847633dc3958239027a129c082872514ca0a5443986f3005237f426f847b091601b428c8ab30ff614744cb8c77191632546448c8d1f122c7c1ea8e2f063e053499585a705be03dc10880f901fe15741be8c99118e4ebc6b44519847633dc3958239027a129c082872514ca0a5443986f300da00a48638393132e247c6b18c8b192a32246468d4b163e0f547178a5d029a4cac10880f901fe084c6b48e6b12ca3a7a09ec48b052a01b40828029047208ec09e83bf087a05ec305872519ee1464439876f218e1c3c7b283930186265c6b180f5001200848e2460b827a05ec11c843d077e0f0414a8da503921a6470e81eb1d8504f60828029047208ec7e3813d0a4623fc29285190c1605b47b2865082db122c11c829504762acc5558c7719120f5464a8b1f1916352c64688ff0a4a298c0b6817d0d361b2432f80cf0ea2400432e87fc8ea3122c0658147018a0a5411c823b11fe2acc436806d18ee32546db92bf19120f546878a63020a) (q (ReplayFast.packedGroup 6 0x173e2df879f01ee235443886830ac2157c2b18ec9132a00440bc92271bca092437985cf0fce1d8c7824ec98fb21e7c2698ec9148606340d289cf04323cfc7fd869aa2cf03dc46a879f010236ac0478461132a21c404b84d320424df46458c95191209e413a8db315ce343c1ea92ad22d60d5431590d5175a220c4bb85d317fa32a25d7c43315321fa480f88d511fe112c586852108f61e7c5528a632576246c6458c95191236cc6db8ae71a1e0f548b58cad0946440c1f992cb02c6017c047846110e21a0c98e8ec926b209cc16082c3048a10ac5d7916717294d6620c8ed106ee260c44989089d93134c08b8bad1d920d5a9a5c27308314c761f988d5035e06942098f3f040235ac05d869b06ee1a7426992a517594b2e290815d22954aee2908dab2575407e2258b0d0a4210cc54c88ff0f3e2a943f48a63203e36ac96588d71236324c0bb92bb0256049486891eb0cc24b9637992db8eca1f9a965cdab0a4204c495dc16322972ec465681a11e75407e21988ff203e112c586852108f62a643cf8aa50fd2298c438914b22b61d94251891f1916324c7c48db302ee45ac9208a0d0fce275465686f50df60fcc6258b9d16ee091481b831b013a0bd2956c76510e21e7c48f8c8b192a32246498db31b6e0f540bb8a0d141e4ab43f388cf0dea1bec9f5894317e5456e33090f4a29710cc47f901f08962c34290847b15322a943f48a6309a6235c8108c8b192a32246498f891b6636dc1ea8177195a128c1f9915b22964ab63cf8a4522d621c43b287e7141e4fac37a86fb07ae0f3c7db945f057d456e3cf80c301d640dc3b293eb0fcd407e2258727011e456a586c43315322a9447f87e914c6112c2598fc7161a1c9c04781c7031a103c1e284510e7a407c8adc6672766321280fc79f014d1cf6393844b2556422a053c11711ae246c64a8c89168a2b9c68783d504320d5c2e893770c562914053873d04f21b5c8ad4b0d88662a643f48fc711ae144425988ff0f3e2a94531844b203e408464a8c8919262b9c68783d502ee291452189d3161a045c74792a50df61d8c3f34b0d8f3e235c8108c9302ee4fbc64483d5148627444e98a45192a2b9c6458d4b1f124ab47bd84612206025c33087650fce1bd437d8693174a2c345fc85d50bfa17dc00d852f1ad2034c088926ea55b4ab43cf93ef1ef6440c0b1866101861d943f390371dca1bd437d8b9d12e22fca956d3ef01d23dec0b1501f88663f1c80f8aa5089636ac0e3840f05b64aae02b82a5035a203442786951f5d407e47f8a990fd2235c3cf8a630de6407c8f0cb390fcd4086438891ca03f146439588ff15321fa446b851109661e7c5528a6308961d643b1876522664fbc0758461228a003c10281630cc2407c02983f305b621c448e8c891a1e0f549528a448867112c219852909663f1c700846509fe0fcc3f488d720421bcc39287270a321e7c539872b1ffa246c6448c931a1e0f540bb8a450fce1d8c3b280eb23c24a948a5c66122954a96438811721aa4aec9be5291822e18aa8f0c44b0a52128c8f08432a04310cc7e3844b0a521194700902109fd494e1df83c1089634a48848aa52751491619090610bfd48c60be817b197628d2897c27504f244ba8fcc949189632728efc47b03fe081435f81b1037608bc0b18165235e477c1d086830c11477e0dd816502c644a43418930a3970c5c15f45e58f121dd42f2518d939a513a8c1c2b70796460a8b2c75b0b8217f28a0c5c311be18aa899c1e101b2081288ec9810e26374211bc58b00aa016411b50b59aea3b52854cbb905d237b281ec589009e016c16c477191421dc44bd94768ee31dc44f4851921511dc654689c3207a2a344e28d9f1daa1c4c3b8503d951a42d481e89c29a9b35341bc50bf8cee4b2a85ad03d151a42d488e90bea16b126c85a511d93d2146285aca8d071227127f2d03d151a42d424a8fe4a1ab23642af87950c5942d686a90b4a1f70b041a8824724b5435681e8a8d1fca27ac26e90bf9daa2c9436e8770a16b40f4854ca8d138540f64bd94789de71f1498b499784ba265a318c3cb223907a60f4805f0c623a7e31d81dd1e6d30e64268a608c6307a40368435231907a661c8e9f1b1a01b402f90a91b1e07a467b86311dfe3d2421a8e1320dd18c60ce819b037206cc1e2820304023cd42498e1b001e0ec4317c02b05b907a602f90a91b1e30e40f48d8d00da50043ff903d033a0f14318823308ca3b8c0d8862e8c63066c0ce8a63026a3b3c113863123d605e420d8447089a080c100886d1aea11ac0168ab71bc629843ab8c8d12c21a6c52e8ef3135942a66c690a89873363402f8c392153067c386903d845e405697a8ece98733a7c03686691b1a018c0349401187206fc3174c398cd23634a008cf71b1e51bc54d8aad154e298c80a805f04064ff461c846523960f1261cc0c308f61cac37984c3052e017c119902d01ee04ec767819d03723efc01583c508a211ac3ab85bf05b209cc1528831207a1d9c85a8c0b197248a42fd859f217e42a417289d111ba30e285fc41f084a398c92d8b5504b24dfa85acb8517a60c7c286841f2093109492d503d8bfa40666058c0717a63344286841f1fad405655984471fee40461d285268c5f363402f863b1b1e3cdc7a48179033a066c0078f35078907a6036805f03d218ba7e5c8871215) (ReplayFast.packedGroup 6 0x24746468c931c5e05dc2d387e70aba1e342d752cd81d64b329acccef12391dc614b8a81150e252c3b85301923a4c042d0531d90da342448e930195c6324a966c5d70d32198479f92bb8c22221c4138812a55b209c2ac52a5989632747828b7513aa27445f9885905ea245c6458f891b660c6c50783d7128d4a7e44089e4a0af216482b4e8587860e7474282fd1b1126f650689bd14794a4e4e4851f138549b61518380a4a709dc7968ad513ae1a4a913c7931a9147769668978a2ef092418d51679896401a8adcc4b19512bc65788b829fa337ac66345759fa219542bb85750e9e003c409888d018143ae33090eb22b64c02875c08f0cc203742bb90ea996332c4522515b811e19847bd854b0b6e15cc7bd80e70a9619843208f3f0c212e8669f8ebd1896329c5d0509590de245c6458c951b662b9c4e58f86a0e307048e2841305a53fee1c3813102c53fe642b8d3e9d930e34719cdab02c5385e451881281cb036c07291769b770fbc4af433f889a4e1c67481c71ba21bbc20b890d101a0cfa5d9c27904ea25da215c23d014d068637a8692814f112c105839d07460ea41c881a114c623fc552851d15321e7c26988d727de029c4389021191632546448c8d19263e245a28db715ce343c1ea8e2f02ee4b9c5228a4313a62ebc2158b350d1a1bd44b986d7254a1f9c2d3876500be03ac80f4b35a33e1a4c37d87e688572ecc36c810b15aa091c03582c1058a09d419e842b09120c6a36ccb41166a134c747835505c6075c36c8218975f044413b937c814f082c0d0851d08964fbc1d4839d153223fc531839107461c9c04781c7031a029c3338f7b02ca0364a0840a791ae134c3cf8117014e246c7198e8a866f030c07b8164852b03ac9d541a18416112c0d082950a320cdc4f48baf0a1e3fe47004baf8896243e2538522866f0a5428c872b04160e8c1d4872710e21bcc19b81a107220e74225879f14e6134c46b891b192a32246468c9315ce343c1ea8e2f02ee129c9f7936d2446290c3f385232266273c230800f1daa253c4a5890f10ee20444508761197e33345d781b32706080a666c3bb12e649b265fc40d053d243e46b84d3117e204c075901f022e243c84a4baf806e235c2698a7310e221dc4508761254a3dec02e855d0b4214bc2988f8702164a4c6b4429584160ea4225833703420e4414a879f14e6235c48d8c8907aa41c491144338dde374219bc1a104160e442258725086605840af866b038e0cdc37784171b0244240d687ff0a46295427f90e50782333219bc44b066d10ce392878110090686225843303421c9c6e88cbf08961c9c04781c71ba21bbc5d74cbf88960684393808f038e1bbc20b81ad001a002421983c508a2082c1d48a7f031a0e441d1902b0f3e134c053866728210686219820b07220ea41d1844b10e236ec53f891f19120f547648ffb0a321bcc10583a3075221c46dd8a7f123e324c0bb8c8907aa343c64a8ae7168a322c6d984330896385c3ac876501d632fc3b285190e561bcc0d081bd0366456a70bc7e70f1a1e7c7008523164a11ec70b515b87e6082c1d48a7f07220e74225876302f203ac80f879d022e236486a862b0c5a3c142b08bfb1f6e452c8ee934b06a5452e44182e30ba5407e33093e28343082c1d48a7f0896407c3b2875901d60f0c1c882091ad60804287846103964de40e0879f09a606340d0821901ee045c33093eca03f0f0c105844b0fce1e7c700937926f6148c0ad8bb09ff7082c1d183a910e236ec53f891f19120f54219839108963744764cec90f3e40aa764c96114fe40ac26988d7148936ee219820b08961c945d78dd10dde1b9c0e3816110052ebe392820b0896363c402816102be071c9c38dd1199a105c0d64433889610cc39ec49f0a4510ce1df83c104160e44225850f09fe10cc0b0815b08c21cf48438cbd0ee6122e28c848a8e7b112c392880510061ef43a18e110d3510ce225873d0e4a10ca39ec20b07220efc1e084ff0a1e0ea41d1844b14fe05ec79591c50392068c02c80510de61c9c28c88712052247c6458c8d1926352c71781770b9e1f9c3ce873d210e030c0af85fd161b16fc2d7473d9e7e4a7a2e7c7590eca03ac387443383920fbc6e6420b889610cc2e78433077e112c656820b08660efc2258a99078213fc822816311fe2a643cf8a6304161fa42199253089605ec7958f3b01d6072402b87650de61c9c16d8dbb0fcd082e3f4843324a60f1c1df83c10896017c6d5808f08c221c439e8a6311fe2a643cf891f192a32246498db707aa05dc6568dfd02f6036465e84b309fe07fc3ac81e10fce082c37a86fb1b92456c46a8bad14862e7420083f905851cf622584330b9f127c294443388962c34290847b08662a6455288ff0fd2298c80f8baf22ce173c8a5816a8b9f10cc53187e911fe2a9454c844b161a148423d901f175e459c07b88d50f3e173c39e8683123632546448b4515ce343c1ea862b0b7e32b49c38ec927951cf62198a630fd223fc5528a9908962c34290847b203e2ebc8b38727038e072484582dd082600bc39e89948b9f10cc53187e911fe2a9454c844b161a148423d901f175e459c07b88d50fb21e7c48d8c8b192a32246498db3168a2b9c68783d502ee45ac9bb862b0b7e32b425193870b9e1c9c33981c703921d940d281ef03fa283434d89cf0ead))))) (q (q (q (ReplayFast.packedGroup 6 0x3cfc289851f08ee44da2edc9cb141e425449c91668baf00c414b8a7f21d60a5c6cc80328ab33dec8758297006200cc43880270cc2407c0b3805f0bae320400685db0ca615743728f3f0b121844408880d0a5615642d286c31c5e0824646832f123e22f454584a68c0b091c2ecc01b0641175e7bd80270cc219142ec4031804e198407580310f8219142eb8c128bb31dc400745d782f200c4330877f0f82200454f864501d600cc14b82090bae176432081310c9205ac1d6832e8bb319843bf80310f821ff40758027025e4ff432b86df0d35175e075877f0412080423480090cc200c43e087fd0c8a2d8c01390eb052e1a5434b86b503d63e7c0978ef70bb2195c197876b0b1100c6018860520021dfc075866121a605f42eb4c8188c2407a302c0eb004e1984322860518273dec007901f0ee3013c32b46058c0a191482180eb0066198414b864102621924637816a8c931dfc643802319323e7a320c6450efe03ac013866102ca19540118c988c0b19843bf87fd1002009c0978e5e8baf287c10440318efe03ac0138661052e00c40978d8d18261dc40b386450cae20043fe804f1ac2003c55b80230a3a0822018c0eb004e19846488f7b0062192432186408063324409581251ef61dfc075802721d6198414b87fd0bae193c7cf86df104e321c018858902d6320410445d78cc21dfc3fe8801192204c4269829711ae3dec008812501ee299c07580330bae176464c8d6100462adc0b5839d0c0a22f464a881522e532463bf80eb004e19840b28c910c8a195432b8c99009e3286011800e9923198407581651922118264cc209040211a4a284c918f76400433080eb02ce1dfc01390eb052e00342ed817d0ca63e7c1048589104e32061978887902222f23b5c80d117918168758297006621c40138661122e1dac7bd813111ae1f0454f8c91100234ec30286df0c811dae330876b004e059c70a87c1153e221c32a4c6f875a22e25b1c7c100ed00ce019866101d6116a019c033047a36ac60949c182620e340b44783998e1dde49b89cb058f282439889e480ef2a443be8800806703ac019866119020e6401390eb052e055404180770bb6191432990010f761ddc2c486111022203436186b5117a324450f8f6480671984640802721d6059480f89c10c8219243c18033058e214481e86df0efe1ff24e0c6610bae190c3bf8cf70ff919069238c6f0c9d00ce3308165203e190432487830efe184401982d88f071dfc3fe8cf727e2110421a81e307891dc62eb87b50ca91bae13982d88db3218c7fc46c1881a0b6a326c85105ad19160138661024a45c2073c72d1c59009e07582970cc243ac322802710e2039c6d5816481cf43ac14b864d0c8a009c4388661025e3dec073823d08b5193687582970c8a009c438886d0dd6212440688110cc21b043268d6119323dec07386d91901193687582970c8a009c438886d0dd6211c326844d139119363308c910d8243ac14b8645004e21c4375880d10221dc43fe864d117a332a3b8d0eb052e1914013886d13821b0443886eb1092212c40686610eee1fb44af83ed1e9e3e440aa8b6301051b6645e83988d8343ac14b8645004e21b465046458dd6240433082971fca1dc45338a750f6a4dfa013c6450efe03ac37588490c8a009c40688110cc20a5c81888bd143e08240bc817d1ef6407c80091568c8b1bac424884b0cc219140978acb0d8203740ad92428d8319843228acb025e0a5c46386eb120a43ac48e8c8d1c5e009c42488471c76017c6d58461075a176c5b191af0db2184429586b50d8216a438092928db320344088297117a1e0a322c297118e1bac48290eb123a324c0bb8c8d1c5e32241ea8c951b6e009c480880d10221984269879f0856291452187010fce08f439880eb08b62ebc322816500be118480e92bf0b4e025c526464589a62b9c5a288c7052e03dc74583550db20b9445e8eb888b70e8c64040278cc241ec33080ed0dd6212422d915302ca049432280ed275219843bf802721ce18428a9c6eb109203b422d866102aa11842ed8b6320021ddc8a98610a75319840978d8d1c76455e5b1846088b71bac330939901da212440690eb047a04bc71d846116c6116c8ab5399873a41ea821c77f01d6198455584a726fe410c10486b92001454e3619152804f1dfc07586610bae32647cf8f7b004e00c40b59153865e0822650c6611546454a3b5cca111fe1ed43b58800a6ff1df45558800a6f745242b893798da21b5c5225149808a01041ab46eb8dd64524609537188962dea992c7010896066c5bd514981d64522966c279057d46061ab835504f246028a4d37121d64524380829710da4c9496687710dd6231c330816b203e05941ce83910746004407b8645123a4aec64a8c930eb22b9c0bb87e70f3e085447d88151f0d4dc60539325847a4526375866101d61dfc0b2864525751dc614b8fe5229229d43b888faa293298c3308297194229e4536877d26491dc614b8a750ee13f2e1458ad710151bae03a86eb0bb61182443c60510011bae06e805f0cc24aec8a48dab0efe43ac14b88710cc2037495d8759118e3f940b393710de61c0437585af08b60e440538fcb0fa5116e11e845b235d1bae14b85890dd6221c9ae88131166209494989c3075a2aec4834fe5852e2a1453f8a7315163f944a588faa6e3) (ReplayFast.packedGroup 6 0x9e45d98fb7194617044ee93a717ed42d655d8dd0a15f386c0fe819d0389425664a8bd3191636cc135846103b2020404d80db00ea023c07290c91c8e4e0423d8e1b035e0fcc7868f0b0a1a13d421193eaa0872c8c3ac832f2191400e11e8f7c9f1b35b41be4f53a3661f4c11980bd1f1a3d4c2d74f9f952e1f14401487d84ee21f27bec39d04162c8a58dca8b0e4a2c6a72bc38721e1361613584610712036c0dd8ce69637298c54590031636200a673c4972749324604d8f0a96133e841be426b99220e2413583a11612125c07481db02c64be40ff4b099922112c11e826b01d2397a458c3a10cda22c45918671a7aa2ab2135cf9f04d619ac7848d85004e32442258a810e4a03941c48451083603a424b90d31c76059454b84c501ee3dec09588d7002205e4a3a81c303fe0824364818d0dda072c3ac93f510e236645d7937d1916325413a8d4b168a2b9c5e9821906aa14343d284851bd6398c3498de90a5a027405485f884d732442258d8515023e7c39280e50712114420d867104d603b433b8b990ffa3c240b288d50f1a130c07b8497041208140bc81cb03b6077c0f187dd001e1b2401b928110e240849be8c9504ea2d145e982190a1a065c2428ce684d719c4648844b1b0a2a047cf80e50712114420d80e9092e0824102910d02fa076c0f184770d362dbc36488d5098a1eb448d8c95191236dc5738bd307aa09ac2868a45022e12145b583571bd632ac5d946719cae3e7c3bf8d851b1e1b2407487591922112c540872501ca0e2422884450836322c64a8c891a9636dc5738bd31a1e09ac46c8f7d02ca05ac07b867116d61304584850d0ba20d5c24282791bd62fa42b79377152e1ef44014f7d9b1e1b243bf84970eb2114433e87eb1efa2c240cf918a9613130408b850d0ba20d545b584851d06398c04e8b751612034c17985312063170c2fb4f7d81d203dc0ac8f7d013613041aa82df203f3624414826e9efb451c98c426b892e03a41c382f71e12058c6c4867d132a090c135802f10e20afc67581ff04e611bc1bc4e579922112c6c28a811f3e039472b8f091b3219f2784c38721e23c240b44d859f3e1c94551946101d232441c484991f3e2a8c39280e5089610e43c6901f001240c40e186e91efa36040d6867d0cd636149c6904b0f8a21c44a68a751daa24744e78c8907aa3baa818c179203d361646a88d913d6361280fd01f02fa324480f81b101d20e2424c8f9f154603942258445209640043c08d15040a400c886887103be078c23b8473001e1a6c5b790af0dca131453a88d5070e056402e811704e64df280fc0e919220e2424c8f9f0e4a070c3748d8104113e7e0748f9e9fcb199c71d4835939e11dc238883514853e7e648844b047a3f9464883891f3e12640ed81ff040a06fc0d881790d7e3d5c3c4809b02ca462c34186e51ff322d47de4fe599220e247cf8499089608f40ed91891eae08127cfcc9108962a2c7f28c910712125c074844b192a2f4c7cf841b047a076c0ff8205036205e435f809b02ca462c78687430a1a1e2c8ef86729fcb32442258a8b01ca247c48d887101d23f940748667047a38ea7f2c8d91f3f08f49c64f999d7a330a7a7c7c71a6122c61d0866d11613ae647b88f31219397e1d0868102d5385e28c869b1c2b060c0e44dd98fa632ec8928d2f99760f1423482328bcf222c2f34cf3884640d2557caaf1bbd332e0bf81c0992303a4648839d199605e40e481c10a321c9411e819d03ba4bca665cc91065e03a4665816519220e846978cf31bb24324102819b03ba2dea6ecd3871b7e146439386ad0e921dcc3418f49036607fa6dfc1c9038e05ec0f8819b033e0674007869b078a1d1417e80c09a5f4e1c39281c7196608146c787f9086532ce0e4817b2706379ca2b8cb299e7324411e839c999732441c3839d074203a40ac809b199608f47bd88d901364e1c39281c7039201447be817b02862a0405b80b5040a1dbc6c794571b260f1454b891b0f5a13f4644931b08f1332e1978c9181d2058c665809b014e324402881c7047a1c92648cccb01d2058c0078c91016a05ec25481fe999703a40b18179039207043928ccb1c36067411e84a2999705e49f791bc992303a40b1800f016e03a40b1809b014e26547bd816b270e32446658a6308561c945518a9720461eb432489611391332e07280a7192203a4665826f1b1212bc4af823d1eed332e406882526ba3ddc6e686830e4d324611e8680990f2ab43408d2e81cb03a464380e5089a36ac1cc8163013610ac39281c700a20b6c16e841304ba0a940d692ab15464472643c44d1b560e648e940e5889a36ac1cc80e502c6474c4ca40e5889a0e640724c818416388a609c83f0dae39423b8c8b51c2d1dae7cc8cf30eda358235ac0270d6a112c55289c51bb210444868811101a22fa361ced5111222fa35ac94f014e3fda330ca730f3e192646b8dbf244519167ab90b48ab314bc29691668063126c88d402781d619842ac8027010238ea013c031047a15648758031004e1e242eb4641909a1622013d0eb006200cc2ac80270eb2175e00581790102029c1048ca51bfa1a6434b87291bc900ce38080a6804f175c6498177191636cc018829714fe1564008800b0066009c33087e7042a084c3cf87990f2645140bc9399014e0e442ed847b03fe08249f7874903d6)) (q (ReplayFast.packedGroup 6 0x49027c1c86f28813df63d393a295ff133c57f4f458eea471a77ec77d26cd3b4e38092ea9d8f19748074eab82124932754c1092405118e32e84629d3b29a48b54e97898a44d2742d0fd1eb12c6e5438b1a99cf037c6734b638cba2d8a705ca97217d36e606d8e849037206c8c14d7b827e35ea6c9c4912839361675293ac9ad7199c8f14d238cce3d12642c4eb2385308633b8ed2970319f486b4aaf80124bba39cc1f70e7122c654f8e9c8dcf08fc8ff46718726447a2c6c6651df912ae1c691168857199c64244138ce63aaa1f5cd9f2219051653d814485ff29fca0242a7817a514214ec4771f0509ae23b8fc0841714bc43585a881cb3614105829d01ca09ac0408461074219c417f88ed05f226549f0892306fa0dec206884f1c3627141538b8085ff082c1d088b11b0a0bfc39286811ba23084499884712210bfe215829d84d6023c10588b10742361423080db00ea02040728b2301360bfc14e82fd83b21b9a14ec92d155e0a7417e901f08ca12ac1e242fd85fa02ec1e2819d082208bc6e886ad037a080214ec3c1077e0a7427c892327c225ec7f3858510a50bfe10583a116461a041358081013622c46c2846100ea039417c82ff115e0fac49193e1125a0dec42789c487d70a9c1f48b8085ff0df41bb892711ee3e8420a841324d63742105c1e10856077c135808f03c20fac341820b05fe05840728d8508c2036c04b805f0b1a2aec9b54c81918e2364586c2f906f9163653f88711532235448e8c951912324c68783d502ee128c3cd852109663fdc2728a43078e4b9c50d89d313a209d481a8deb17fa2cd42e98ea887d7082c17f81e104d6077c0ab81611b0a118406d83eb0b1a128c0ec81ff037a483a50dcae71b6e0b041a8824305be36222c6cabb0fa6076450d43eb88560782105c1e104d6077c0b0820b047a09ac04781e108c2077c0b0820b07d60be405d82fd02ae036c2c68a1b161a1a0c13581df02c2082c0ab8d8508c2036c95981ff26d63c2c0de8dd1082213e2586d1af02fa07fa50dd2b3045d1636135846103be058410583eb0176055c6c280db1c364acc219822f0822374428c81bd0d5a35aa105c20b1bbd0fae072826b1b0a077c0f083eb02ae118406d8e1b047a12ae0ce81d9086608bc06084110e9614646e84433833a076478543eb82c2118406d8081203e362429483eb08c2036c0ff823d03b10bfe25582ff03c209ac0ef81611b0a03940ab846101b602042198519036e10ac0f380c10e9608ba255c2ff03c209ac0ef81611b0a0394047846101b602042158a1f203e362445c858d142228741f586831c7e1a9434d91af03ce17843ab42ff83c209ac0ef81611b0a32040ab846105f20bf405d82ff151a10ac2578b0d09f20efc0ce822f143612ac28c81bd20512c3623080db0dcf4acc78544ab83c209ac0ef8d8508c210ac05d82fd02ae0f140ce8f0b0822272217fc26b08c202ec17e81df1b0a07840ab84ab078a1b9c17f89c70822105c2158f0a85ff1b9c135846105fa0bfc6c2894b1a46204a373c4af04d606f423080bb01b607fa255c26b08c202ec6c280db09561b9c0de81fe83c309ac6c2872503c24252219c6e708663732373c94f1b99179611a837d06ee06747d041e183be19ac135815702c2023c0728d8508c2036c04081e1014d10ce511901e83c31c940f081a502f605f4219847b1c3607f425783f31502366464a8c8915ce2f4c68783d50bca36e426286e7018216fc540850d08462c3408b8d930c4a15842af8a43148a27547054db9952e425a586c6e7018216fc586862b1b27231c46a8f8c8dcf1e343734b0d91b242bc31586e78ffe1eb454b45e585be0be446c84c1022e0d52219c205203e1fe46c782fd1b720f120f0c0bb03c205ec0f7901e83c302ec0e5872510e207140c681e108663d9470d840f08260ddc74b8117192a2d14260821888671fe43bd81f7273a0a9c6c441e18e4a1e343d68a970ffe10cc6c741df84d6023c07288711b0a118406d8f7d1cae1794392909509822c340e581df03c202f405a81670dce07140c68ec71b1e1ba46c986ed152e16bc74b81170f5a32545a282189d8f0cbc7b246e789821c9458d817b02fa07c40d783c50d362e643fe87bb0dce235c27d811726964df2586cf7d04d6118406d80e51cae36142f28725212a130458d808f10e202040d2817b035e2c3407b81551ef602dc46c901f20424df470d849703fa32241398b991aee0f5427d8ec7148906960e281ff0402386c0d28d8e961b1c94438809700be05f40d790af10061ff454b8aa30eb2363c3bf88d70d9240845d78c8b191232346a58d0f07aa38bc85a90e70f4a35a42d285f70aba2c32873c6c911ae1924521896113a61bc46b492b6a16b045c3d6937721d21922857c78d2002236408b9021192a32245738d0f06aa18ac16f93c8a12b118406d80810136076495981c5045e400e0be904a8bcb3614135846101b60204801809b03b217949599299038a410e117817d235d1796135846120060764040809b01b617943c6879b046648c427a92f28bcb09ac0478f7d01ca2c6c23080db1cae23648108c9302ee32241ea8c9515ce322c6a5900303b2020404d8d8500ea410c3f386f30dea1bec84a90af03fe05ec0d78f0d1e1632ec5d68eeb12c242d43c485e504ea439a2f2c35105be030445185e4a1cf) (ReplayFast.packedGroup 6 0x30c3568b1f029a017c673438583b6136c1e183851e16067c0cd8f570aa232f4007438589b61244191852103b64ca43c6844b088e21bc2e68a631a5a34a446b891d19120f546878c9515ce2c7c22880f7070a11e416f835304ee471c901ca1d0409471e07b80c31f7e03cc0a6813b27f201b4316862b228217042e28c57000e33045f089e318ed0e1626d8491064628442e6432383b6136c19183851dfe43dc0cf91c71f7e3d5c98951c783b6136c1c290f71dfe0c8c24891931f7e07fc989817d0e8e1e2a8c9c19f1e7e471a1c2d193070a0c8c3a684db0922076c1e18fbf03fe32f40be869b133e480450b4cbd9f7e32f2900c88913e5474e5318a852669464e1c2849103b6003c8c6cfbf18190e16191874d0f1a273c1c28397073e12440ed84db006e066c78580f7009204ec9b888d910de2a1448e8c9519122c7c68783d50c5a18ac8c6874d0f1a273c9898203018603cc0be814d27f2171434d806d15aa267c5f48c76a31b066c785813b01ee1e340249371150a24746448d0f0c5618b4649817707aa322c6d980370eb21ab43f381c3264a1bf40be869b133e28f44cd8eb70b82281c3c443238922076c26d832308f145ce2de86350b7142be04a8049046942ae1d7818aa13f399c63481c89d9b01240a04d639d9a235c5558523096640443798cf70e4a1c8c77a872b14da21bc8108c951912323458f83d51c5e05342d485a7021203ec0808d6326f235a2808caab28c13c9638c87790ffd3b36555904b0f723dfc3bc880522e639f4758c9f9231a148a748cf7f0f7e412c23d8d8f02fa28641044bef93aa274417a4a219442017c14b8ab31d2206740da81b717de3b3429385231d6206241c9847b22121e343e2810911ce05345698eb3162e2c542e28f891b9640ec81b8e8f215615b49eb4e9194422acc77f8f7f209d288651089131d223bfc785904b0fd63c942238ecc9e4b0124752809503020802748ca21156606d449885269443017c5108a9f11fe1fcc1198eff01ee3a44792905e9443017c5108eff1e16412c3e28f7f01ee40442238093038a1b140a68dcd1e4621b46498b92a023017c0a68f231926417c225909f038928860ce81b514413b3655990109d23024c0db805f088e06740cf86851a76474c76691931fde23640848a671d213b363f990af0466325407b8ecc9c2b1a6c67b8e14a3ff0f140f28ea11d3d478e08488d910da12cc2748ff714da2e4c1e3937d192a323458f8ae714ba05341aa947f00d2018c92d51df9e563fda8e3c19d033637f48fe51c3888e071c0ce91c70392066c8018ce91d3e37f48e190c8a3a72aac88487ff0456148a8e3c4470c76363a8e1cff71b0a08ca8c9c4e50716111c293511190de44428b9c4951556136c2e6904b0ef21f143dc893103160ebc1989172985f1c0c6e78c2ea307412c3bc84a72306076c72c5183894e412c3bc87c50f722aac4fc9183231b255c7fb5183955639f44875173840a08240ed86c513f33b5444489f8a2e324040148904a2d7080c7b2826aa2cf0c4c2ff515f85c212d41aa5157989647e46548245259a25e28a9c19f033a066c7ab8d751e764322813d3f1040232440cd8f3a9297252c6e64e5384f2217416146e78b8617f2199c3a10cfe394a14dc29b078e0a5c07283330dce0e7c813915328de357c11c9053122624ac8ab87ff209605f40c48ce71bca0f128abc06d090a042421183c70eb2363c77984c311ce14345e58bc9179e36cc6e58dd506aa0d5c0a693f9013a4904796886b0a5e250c12688229de725f477951538dce0e7c11f80e4a04f0394429c23f0e491b9e0728853204e1b9a429c7e91bbd1b9e07286e710a526063518a0e90a703941e388530472357c65d8fef0f8a363c5b7897d1b7a067c23b8efe90a7214c4c0829aa04719a486d498181ca00a4491905290a7039414d8333078e26d49f08d5f0846121442983891302270c49a902322a61b9c11c8ef2a2a700a4261850d179636cc5078fd50312339a4c0c0e5053625ec4c08029092e076c3738ee3229b05f489acd8f20961ffa832c8e71759339e24b81db02fa070c0ff8a6583363efa429cd5f27c226d46e88dcd10a6260c49a902309860f1434b86c50a1a2f2c6d98a0f1faa06246738de68667039414d83c707361134532802927c2357c8328dd11b9a213c81182d505b61af436283331ec63a82832c39b01ca409e373872494cb1134429d3e11abe25ec8138dd08b0b1ffc11981dd1ac10a6e476892301ca299447689131bba418c1e388ab27c2357c07c88af0b0a04e47df829a8b0b4f94768429b827204cc007829b05ee0dac1e2898310a6161434a870b20c90a6e457837905360f1470d81db1b1200bc0ff40ff889a03fa532cddd0dce0392462ca6725492306532920089fb231440788c089f713ec1e184fc9e5321bc79451258a5e49ba2b3c58f0acd447e5329220931b3cfc4c64d3394f234ca88eca7928353d4e09a8f52a2372a8ca34467594ca19d288bd193094d3f5e5328fd69e7b29ec79e510d8f4e49d287ec43d278d43ae92a8e42a1d329948a650e78cba457a636c04918d92b160358ac4a17f2a1498e50afa6c62a7a774c81d1dd106ae3e881aaa1432a1c6f15089a1121f0263fc86118fd425635d90a0a01f23648104c87874e321a7e0ca8d2319384634a8e109f43033c9ec4f8d94ce))) (q (q (ReplayFast.packedGroup 6 0x136c15c43858de607221adc49526750ae68c98eff1e161f3c8d786430c7204ec7678f3f0aa63db430841b58646076c26d8451078637f41c281b504663bfc87b818d033e0ae409f8f1b1d9e00440bc81ff04063a94016802b07560d6c20d844b037229ec31a8a0313e22b3454e89ef0d0d27c607b80cf10de247c64a8b1f029a27be03691728c6b0e1426d8323078637f40ed81b504660ae409f8ecf02f2080c87b8eff033e3c6c0ff8ea500560eac1ad844b14f6106c008818d01ee033c228851f075e2b344f7892b0cca18d40368701029a1a1c58c8a5f1ce6344a4f7c13f075e3b3c0c68a511b861abc52f89f113de344c4268d0494a30ebc566801108a229443434acd90e60212528c3af24851a1e904924d238d0d6e290835b0a450eae1e18dfd088e47ac359869b0e8e11e418488111f390ae60ed84db036a3bfc0cf90f704660f0c6fe83230572111c290838b250e050410281ff016e05f423c87470d350ae60ed84db036a43dc77f8233078637f419182b902f206c400785210a4604cc1adc3af125d0ae60ed84db036a3bfc0cf90f704660f0c6fe81ff04064a2c15c81b90d66148434d835b0e8e11e215cc1db078637f40ff832309b606d411980ad01ea00b400890f725163a941018eff033e063407b83850eca033c6c2841b089629ec1d58a510f360ae4343814d162e2c5458c8dd51a963f7c62985ff0bfa26447f98e9b0aa209fc2b68ae48d0f1e6c3b280cf00c201b433886f70aa21c5c2ae85b88ce31e6c53d87650fce3cf46278c511a96297437391652126217487442b98f3629ec3b280cf0d3a1a3c37e869b0fce1d1c6278c5918a211e47c48d4b163e297416f86e7029a43a415c831c8757033c4378687123e1e546458c95191a352c58f8a5d0bfe17f40a680610fc6154435589b2836b0e141e18dfd0646076c26d84510f1a34b41d591a5040640a4356869b0d3a1aec0da867126664a1c785819b15ea111c566844a95eb148c7538a4715e92b360848765019e1b6c02f806100ce01b40e4841b0b7215742c588310e2e170c2e285511a6e1bdc79e8d3e8e2f17f465e86268db704243b280cf029a2c5c58c8dd51f12352c7ef8c53206e45944c886931bd610847298ff48ce30c8c0da84db03b60f0c6fe8385075634b48d290290d361a7410186ad0f1a1d9422887d314d219c44f98acd08361c5c5018ab50db601b4439870124aa1f9c91290588db7280c33286daa4ab033c8e38b6716ca2db49268f891a960f54791824727f217fc18e8345068214f477d51c7819e495238bc4db06460f0c6fe838503b634b41d591a504061ab40da87d3205219c44f98acd0836033c22883af238e03d400880210386063492187172412493492ac2c3257e4b8416280fb049205348598b170b96492a926c0cf16ce2db47c48f23206e0534923d2bd1cc5482613a8967099e482482c524380da0212910c489206e48069ba8a0ea38f02c490084789e87352c6d985ff140e24dc2a14defa1660b0a566c5211d4e07241d78e1d056527ce22385210a462ad41d24671878637f4101869b0d7a136c22585211d4e02c423c929313e6204448641b5878637f40ed84db06460e1469683ab234a080c3569029036a04fc3e98f0b033619c422585211d4e0e2c058847913e62044447926c8ce30c8c3c681b5070a1f4c534867109b6076c09f8f0b03360f0c6fe83ab1a5a4694814869b0d3a080c3b280cf08a22b34437891f26da322c64486f70e023e246a583d5206e17fc2fe8f430546471c16f8479070237bc4f951c7863a351c123854317ae37b46e789670b8e1cec51e88cf17713d0e418881113e611e416f831d1a8e091c2a18bd71b9e171c5dc467189b6076c09f8f0b03360e141e18dfd06460e4c3388521088e429415141b5878637f40ed84db06460e1469683ab234a080c814869b0d761ab43c69333036a03d47538021088e112c53d868714a30e4c54e8a028d0f1a1c4378f8126d906d626d81db06460f0c6fe8385075634b48d2820326661e3400680ad01623c2c23c8a4714a2148c33d93350c263e8c0da839314f621bc15188510d0e3d0c9b651a582fa05e434d80f50e9a2bd60588478875734b40cf86dd0f9e37247858203250e0c946c24385878637f419180cf03b6136c228933b241e1e341c283ab234a2aa41c98523238e48840be8179037e06ec8d78af5040a1d647ab86c9133e1b9453788e724862c5c58a8dd51a96343c1ea8c530dce18b431587e70b821c0437e8c4b198a16e44f1855b147a20546095243829a01b449885baa4434884907438589b6076c19183c31bfa483c99d91d303160e14910c1ff04063d5c0cf87cf250e3c2a1c2d1c7241e1e34067817d02f246bc46c891b191632546448c931a962c7c6878177029a18b4315803d15ea08143ac8f570bfe1f9c364801507092bd694380f51e1602c40cf8af508f1483e1198eff033e3d5c101820502f202b407a51c781ee042411991b3235e3d5c72c4acd888e136c1c5906b0a422ad42338a4b1599449e09f88f915990c8e191814e9a5b08140ff87431b92449a65ecd0f180115462e085c51a6912463b28c891926343c0bb862b0fce26441c2c5c10b8a4c1a191c4db09220c8c2e68a630a42112c22381db10de0e1455a899f2652291c3e987cb08f21a6c17b817d021239140ff8203192a) (ReplayFast.packedGroup 6 0x38473e8f0b094e2b342908635078a05f40bc91af09c2177435686dd037a0814945904100a6263c4068331215619ee13882d88bbb038473e84a71e162b341e2852101ee05645548a93154a071c6c2805f040a05347ab8f231bb6324c2bf905f059913860ac84a70186480a0acc0e11cfa056448744db8eaa1d3477f439f9446228445989c51306204a0acd1a31fee143c0ac834583ba05ec3ba820282b3468c2878ff701c239f40bd8183038a05646344183833e23aa0acc0e11cfa12847fb91a30a1e079c02f817b09ca13a425981590de614640c18a6f09b61d647ab87890d921b7c1a288d710da247464a8c8d19262c7c5738e2f02ee16a42d387e70a6214b48a487911e0a35a495e80c702990d167ab86c90f121d642748a6f00be3fdc1e3850f09ca12cc1cf83a5019e387401081ff04420d14080814d162a2c646ea8dcb1c5e314c99587e70f2244921a2c873019e1d642ee8b1f170a36dc270814d11ba238c1a5834501f60b046a3824715a117764398a6f17ea316465c932b0b4e082c3f3852d0f361e4478291f917ca26ac4b1857089c321cc0678759163e36dc573814d20b2042407d8891125619642df932f10ee1384298852f24b63cb41a844e1a77a3b842fc4021804203d226dc4a109d2146453780e11cfa468c28781831fee079c02f817b02b23ac41048f630d363a940108ea10dbe136c14b80f5073d136e06184e509d2235c81090ab192a03cc58f868b11220fbe084814c83cf05ec79581c9033e087428c8c692646080a0c1c6dd0d5a3ac434d415981c239f4487839d0746038473e84e91fee143c0ac86970306255c75883f10d660724040934c82b3038473e9353075213a42508ff709660e8c0ac81e71ead0c1e1138ccb0135079e3ac88d714e61a640cf88a9011e11840aa90211912324c1ea817703ce0c1c3e792c0860f1e6c5d687e712c21bcc38089c683cf067c1f781c50d5a4c220acc0e11cfa13a42878ff702b21a640cf89f907de07140e086dd02aa4c220acc15901c239f49a983a909d2235c2508a730a1e3fdc259839d07461a6c18384db011e11840aa815b2042079c64483d509c208ac3a68af50389138646b8a7314a21e6c52189cf1daa1d5c4aa85dd111622fa26dc8d714e63b0c0e4800d02420fbc0b28ed501ba02cc44489cf0d86246c4068c8912160f547a38a42860f1a6c0708e7d26a613a4250850f1fee136c047830722a60704270817f01350c1e115874d1819056633d816102be05640708e7d26a60ea427488d7094229cc7fb839d0eb222a434c87490e8a246c64981770d6a3b0c060888d060d1ad61d48a73073a1bcc3f3879b0cce1ca435a48a98d36067c795467b9fee057c38744db8752235c539850f09660e741d190210e5232244a786b507aa3b543cd90908943128455591a289432aac0708e7d0942136c825867b02b2057c0b088a90c763fdc6c0870e89c3070411783ef2475136e2508aab01c239f434b87190ef23fbc4028eb1221213840ce911502c2071a250d183155619ec26d80e11cfa129c2918ff70942404467b87f513e62b9410e8755181b070457ac3ef1da92b9638689f1045d29462f080c11fc61d5a4f9cea1036e079c11744db8942136c39180932385136e2508aab183e3a041c583a501c239f425385231fee088452884db026a19ec342877d0ffe1bcc8f187248cf73dcc6c0880089b7089c7fb80e11cfa3a8476181c10de61c94391817f23c63b3a250caab01c239f425084e9121d128625384a11556038473e85230cf63fdc27289f3044229446b184db02fe3fac31d8f730092025448944db841e07140e08cf909b61c8a566c17b0c69294606191ec89432aac0708e7d11523fdc27284a10cf627cc5288d6301861e043874a519fd6291e0bd820e93e72aac7fb84a1033e08746c087ff13e306cc77148a981c239f445449ef9a7619dc3fe4181a09608a4090809b08c206040e147d58d9a1e9c31644db9c3a3b32070c0e109b60f0c6fe81db0c723394119819f1b1e3b8c74682048c73412c3df86388d0f182c04d8c910466067c825863982fa3b8a070c4db078603846fe81db0c16026c64882330336454c79d8d2d2325182e0718c0c83cb026c00781e50465112e17289e487570c7c18d80c321dd0d6e0b18081203d0c8e2b4862c836b2a6499a40e18c160eac0da82970646076c26d83c31bfa464c8e98eff1e1603841ad8639156a112c6568635075e190e0bc87da8c73464c78582970a4619ec1d78139064a3db40ff435b933e1f2c79f8e590d35038626d91931e1603dc77f878d078637f414b8451031642ac3c487d506b623646568d29040a21bc20d905f01c23db48ec8c8b192a322401b8f89163e2b9c68783d5029a3a3c316806d0c7211e44e78c7717c22e54003824505c60c72305c1b50646076c26d83c3088e37f48c98cad1dfe3c2c1c5863502fa182c3c4820501c2361436e869b13da11e431cc8a10611182e0ed8447078637f40da919309b63c2c31a817d052e0eac656838b11b23bfc8e983231236322c7c48639038e1ab436e82050d36030c7b6874d00a6182a31cc78d11b203dc48d8c891a1e18b41ea8c95163e111c291805f1d42024c0a68097016e43542b18561019611e46f489cf148e329c51e8a4313e60ff44bb463583fe3a940e0435b89b60d6a1d5c1b503b6)) (q (ReplayFast.packedGroup 6 0x3b94747852d0b823a1c81a87a71895177e5599023052e046c0678159136a05140708e7d0f1a412c748869d0bbe244c40286bf038a0724115821f1441177e03692d915c23acc5758ad28b070ad414b81590eca2acc2c1904e856b0a5c0ac82b50eb21d947bf8cf7156607741338a031fee143c7f442b582360a5c0678159136a051432582b51566177c49d92208bbf1c8c14b86f3019e3bd443990ff0a5a14c467b872b1efe1a1c5fa8c0b0b4e17f42ae85bf0bbe053407b81090cd216ba2efc87316323f7c82c90351896157ca3742b5852e051406786f30b9618645c28ae70d1601840338297019e40dc37981490566239c3388e8f056a4f02045d1af0cca0a5c2ef808b1d9e19547e485e1001d177e33285df010a3b3a345cb1f029a04241594619852e1bcc2e58c590fce1e6c15945cb819e192c439806d21fe14c42e58b1716ce053482c92bf248d172e067806d10e643fc298852f0c963e246a590370bfa172c3438c590fce1e4430c4687963e36dc0a69059248d1866296806d10e61e5c9938d69206a040482c91d70299172e06780fb05c6172c0a690b3162a37546e58c53069e0d4c51d87e68b031a648654565962e2fb4627814d0b461f9c08080fb20fd14a65348765012e02b432c855d0a522c5c5f68c4f029a168c3f3810120fd14a66a58db30bfa3b94503887f25fd147639284a58ffe400c0e244a1a3ee251a08dc0e11cfa046c7fb817b093e1284795846101b23dd2250c19b043a3cec0ff411b8236038473e84a50942067c0ce819b078a3cec0bd81ff03ba07642308e168943046c0708e7d060e07042b293708237046c250808108c2026c18380d903b210cc0d78580899318842d344a18a5212840ac811b01c239f42648523156a145c0cf819d03360f1479d817b0e1e07240ff932303ba31a228bc1c1251e05f40bc869b01361f4451a44c9823612960708e7d094a37f2250c11b0c32132408d80e11cfa128428e8e9f0d0d12860708e7d099218ec08d85231d3e363c2508dfc899301d4264819f036e145c345815b209e1474485cd8f21911a2e7b885178236058430c44c982360c1e04084c908c1046e08d851702be143c0b083071fee038473e817b0e1e079c3a481fe860f046c28b815f02c23fdc0708e7d0c76363c387411b81c239f47fb83070236419c0b1411b8a2e3fdc1e384e50a5213a446b84b302b229e402f808f1b5617748108c951912324c6db83d502ee416408d80270cee1e6c5d68a4325ce25944e98deb1669046e28b815d1fee046c50187f90e1d046e27284e902b214a453c8ab50236377a28bc68b0a2e038473e8ff7060e0f1c272852909d2235c259815914f20e748618c8919260f540bb890b004e1e6c5d68a4325ce25944b38deb173a467c37e87e6921729e408d906702c9145e345851711d73dcc6c786b59ce22012345c0e11cfa3fdc881830782421184183452981c239f41d486b509d23fdc272868b0d02390c2948ea5060d14a67fb80e11cfa2acc1d4852907ce1a04721940721e602bc4758d71038923ae11581b710051ad61d486188d17038473e93bb07520a5c0ac814f0c3212cc7fb83c7066204bc336910286631d94534879b11ce1f9c6278c5918a631346a58db315ce38ac1ea92e7175a290c198896512c6259c4e885ff1cc62e7429c8ebc8c33038473e8521195a129639c83d9094306749f88c9086630344473879b0eca29a45d6896512ce3c84244831509aa0d5401f835082b3038473e84a102b2298c5548aa51526062c19886b5094a046c34591df0c3122fe43f85d49153028c74448918f221cec521475590fe278a30cc4a102b2298c5548aa51526062c19886b5094a046c0708e7d0382071c35c85650d361b7497c82348acb05e40ee8c9089930764648411b91ae246c6498177191a38bc64a8ae71b6e322402f808f08c236ac2ee92bf20b21c0404b85a90b4e082c298852d0236132481a8deb1a6e4c9c2b290390fcd046e8a48f8718ae496c588835102363a4c796855f0c323de461644a58d6a0cc40ac8aa903162a4c5528a630942038473e839d1646129429084b31fee454c074817b1e563ec446b805f011e11846d585dd02ba1c043418097204232546468c93143638bc0bb85a90b4e1f9c29887971cc91ad6198802702b22a4c25080e11cfa129c8a980eb0f1242c410290c903ba0764093807524d6379a198c3310d17067488480e1078a066c0cf817b068a3d5c34d8f632192255c0078635805648ba2eec86f10da024a198c3311fee0f1c0ac851109662aa40c58a9311ae2a9453184a101c239f40bd83451e56071402f86f318d221b448e8c951912323458f8db715ce343c1ea8e2f14ba169c2d4914904420dc411281d91d4213843c490b1018603cc0a691e301f617745268a448bbb45243c8879722fe091c29a82c1174609e45f0937a89c3157446b868b0a6214b4448879b02123b5c3154371845e1ab4101422184422b32198c1591552062c0708e7d066208d477f80b5094e40b409d8ecf02f207047528370827705047668f2b0382071c1e2817d18ce4102078cecf027603c4864433189c21d3c11180e11cfa129c0ec85210662012e0e281c7201205f40bd800f0d360f1496e804a8663129c0ac8aa901c239f435686dd0d361ae40e082091d4242ac19844e182b22aa40c58a93154a) (q (ReplayFast.packedGroup 6 0x18b431583d51b6e02b41188097075e280c1b8869b0e561f2c55a82a112c228f44e8909d213609dc43291f68543089408d8087075e280c0ac80e11cfa0a821b8c2250236021c0708e7d20120cc400781c502f60f142198133075e280c3438049015a08c40ec817d209605644cf8ddb156a0a861508bf086631a1c00685aa8463038473e852102f60f140be8225010e046c864800f03e21d0c219869b0266376c1d782cd0afd01260e282351dfe361402481ef03e24322112c11b01c239f425182250a420e5c19884e10d0e0dc42e581c5201205f482590af0461172e0cf819b121513867bf8cf70e1a40b40ee89f08663128c0708e7d044a148c5318521072e4b1408d8087066206d446b84e10e4e1464036902103ba325458f85cb033640fa2e5c1dd1e1640b407b86ad029a030c10244e1844a038473e868709c200340cd85ab8092012e02581dd1e1513860708e7d044a0dc434384a3066206d42908397258a056486485ab001e076417e81ff25663bfc5668ecf02fa0f1499989850afe0a86150880d1f5d0cc625180e11cfa0894291808702b22ad4198868706e2138486485ab001e07644cf92b31dfe34b479f45ab81c239f4112837109464324343918d201200940ee819f033a1a6c1e285658d7a48ba270c687001a066c94a804900950dc606f8fbf1b0a3a9c0cd81ed1e150cc604384a301c239f41128521072e21bc2918159156a298c3798331078a067494783711f7e3f4c294891f0d36324c35c817703821f9c752878d09c10dc611280870946038473e852302b22ad419883c5033a4a3c63483710a524c8c793869a8a53262c82092e886e3089404384a301c239f42918159156a0cc41e2819d251e31a42908397258a046c86486ad2646138477f898b03b215fc09d82a1102224048834331810e128c0708e7d044a148c0ac8ab502f60cc4634929503ba3462198c4a3044a021c0708e7d0a46056455a833109c205ec290839702360dc47958ea500923874104800f0d66181c134922f116e25621b8c19f03364c8c1b843318f960cc2270c235146a066c35983719f7e4322198c4a301c239f411285210fa21ab434d870f0d6e0cb491742258946038473e8ff702f6079c11081c506e2077428c8cf7010e139427488d702b2299c08d84a31fee05ec11080e11cfa07140e085dd123a324c0bb8c8d1c5e32246878c9515ce36dc6e281e70566307c379805f096607740ec822518d24ef42d3914909c203cc38787591e7e1f9c36487910f360cc477486748663007429a82c11e0a09e45f285708567038473e81c5010e05641b881dd19ee2ad428c4087810e053a110c19b043a34620f3c2270441021e0708e7d010e13941c985210566017c6fe81e7033a04cc09c91ce85670a5c0ac80e11cfa021c1c9906b15661d9454e84e50a42046c06789b5028a37f40ce81e701ee04fc0998139029a1e6c0078dd52012314c37987e683cf021c1c980e11cfa13942908dfd033a0a5c0ac906b15661d9454e847b0236033c4da81451e1608d421981dd03de1e3484f804b0e0249ac3f3912726ae313a043c297023605644da814501c239f404384e9153a148c29383a505661d940f3849f08f6033c1e283f30662053458b8f891a9636cc81d903724ce17f45068deb0e76144666389e4866303dc0848dd886471ae40f7899f0e51079e0708e7d010e13a454e8527074a046c02f806d03ce0f140ce8687056b4a3c63442b3810e2a740f387c501c239f42748523078a067439c928f19ee1ffa0f3c087153a038473e84e90e79021e15983a5010e2acc501408b8202018c0a64087852e05643b282b3074a046c4da8145010e1bcc28887e7189e314c6d98e2b011606f4750809303b20ad4303849f0405022e08d829702b226d40a28765010e1bcc15985110fce314c7158c4f1b660e9450180e11cfa079c15a83bf078e3cbc656822b09660cc404542b580160a5c0ac8765023626d40a280e11cfa3fdc1e28521056a0fcc23d911701ee3b3c79088e30645079e1d280e11cfa079c79581c11fee05e4290800f03de31b47854511874a280c0708e7d0f1a1e6c294808b03ce3cac0e08f491fee07bc29041e7874a26d40708e7d033a066c1e28dfd195a003c0f382630b023c02045c9b5023605640708e7d1e363fdc28881e70d2e1604490808a8a5306dc9608ea0810f0acc1d28a0302360a5c0ac89b5028a033c3b2864b01c239f4343805f1d42021c0498f67012e07646eb8ecf056a12cc7fb85ab0a220f1c0bd81ff0b9602cc3c885df127214b42ff90ff1a96216c2b285290aba249c2d745df8f2e1e449938ba5174640d45fc8be10bbe0404140814d162e2c546a58dcb268217f22efcd690bfe3b846ff45cb8eca033c3f38c4f18b231346a58b1f07aa17fc772814d0a6214b40808d370b0746b493842b581c239f42198cac8567056408d8297136a05142c185df0b96033c32582b501c239f430c86fd0fc60acc343805f0db518660ac811b052e26d40a285830bbe172c30c82b38566046a343c1c9038e05ec338c19d07891866067810911ce1e6c3f38c4f18b2314c6268f89163e2b9c71583d5206e05349fc8e8f00c213522e5c7010b95177e08d829702b226d40a280cf0b06192c15a8ab32046042447385df1006244c036814d162e2c547c48d4b1b96343c81b85ff0bfa) (ReplayFast.packedGroup 6 0x21a0f3ca791b3106d67be81031a6905660e38ec30ce104ee37d8f04823f001c5d186f901e1046e0038ad51a6e2c3c405900711a2047a078c069003a16a2070c2dd015b33dc7bf8ea1026a27ca043c087023605640708e7d044a08c437981e701e204ec53381b504ce1d94136851903ba0c8c0ce81b3078a37f481481ff015a148c07a89bf0c690c8e0ee8f0b205a4d6c3c691e084db299c436891f1916324c6d98177156a1f9c291879718d5099e0f3823109c20e5c0ce8dfc836b021c0ac813b14ce03c40f382310de61c8c3938c690eca2ad4133878d0f921f9c46a8b38827703c40f38231044a021c08d815901c239f409d819d033606cc0db83c51bfa32b40da826d18d21c740ee87cb040607fc51a80ad0e8e03d4015922f12b220346898a6106ce0ebc7ce426d83ce038473e81590236021c112823101e204ec0ce8dfd036a06cc16783c50336067c303872921923d8c35b863501e904ee06786f3072e4a3c53f87650a3231a4436891f191632546498d4b163e05dc2fe85ff0a521f9c296878d0e6a15349a340f183ce046c11886f3010e08940ac80e11cfa464c1cb826d14fe4a3c28c8c6910da247c649817706461484291813b0eba1f9c3c6878f046a3bfc78d8bbb01e20ebc996413b872e29fc947851918d221b448f8c95163e14a46498177191a29746458db30de6159434e868d0ec624e493d869b0fce283c50389ab0792267c3e886e10902273c1fc81d9046a298481a8367189204ec3d94565a51e1464634886d123e323452e8e2f192a2c7c6458f89072e1bcc2a685a90aca0a842d34565a51e004400e80cb063a053416f80f71e1608d40ec86dd0fa6292c007869b02123e8c35c804d03811536634805f00d2018c0e08ad50d7243643494529a51e31a404b80c50a9a053402f806d1e5e07041e281790d72003c294869a8a9b03ec07e8bba86470e5c53f928f0a3231a4436891f192605dc6468a5d1c5e325458f8c8b1b663e24379847b0646070402f85a70b520acc15c8539054203140a680a1063d14e600e853885731a9ca1942b38eba38b43f342a18ace4a8436b8bd7232e3432136c23103ce464c1cb811b0de6021c112815901c239f4533826d078a0fcc150847b056610cc9358f0b046a4a640ee81ef235e31a40e0869d10da017c750891f191632546468f891b662c7c6db8e2f14ba3a7495f85a70b520ae40a680cb018a4a845eb9197141226ac1b8c96517390ae60a3925f06420c7c00e80a125450ace150873901c209b41e2823103ce464c1cb8225010e046c0ac8e7d0566149c1b882b9027e04d40f783af1d4207021b8c54d14ce4d6c48d8c891a1e03dc1cb879b0c5616fc1b881dd03b207bc63481c10d1245421b8ca6726b6246c6448d0f01ee0e5c3cd862b0b7e153477f82010dba1ae41b8454d9d4a2ec21b8ca6726b6246c64981770de61f9c3b18c891a1e03dc315862d08f6322c6d98e9d07aa32545738f89040205e40de854d06e21c9a2a6c3f30a9a003c82080530272263c1d7880d0cf515369ad80f7012e04cc1d78e8b0a9a2fe48a5831b06a6090c375454d877a2e9446082510a73032c19043979efe40b467b42b385421ce4070826d078a464c0f38231010e046c0ac8e7d156a1c9c28c871f13720774816904105721d2c7b683708543038413683c52326079c11880870236056473e85210a46138455a8519137207743b9857f1e160ae4102805325160d7a136d19303ce08c4043815901c239f424f817b1e56148c2708ab505663a948fa41e7844a021c08d80e11cfa13a47fb84e5093e05ec0f382a104da464c79582b31d420ebc501426d84623fdc24f817b059e056404384e914ce139446b891b192605dc37987650fce1e6c13642cf99ee1c340ee8ee284db089408d80cf0462056404384e914ce139446b891b192605dc64a8ae7191636cc6a58f891b8a3fdc25986f30eca1f9c2fe85ff0f221e5c454826c854308c40ac8225010e13a453384e511ae246c649817719120f546458db31a963e246e280e11cfa3fdc24f81e702f612cc379800d012e07647b281ff0eb21ab40618f6d0bfa08bc2ff819f1dc61f9c448879b0f2e09b613689350d5648bc5d2824317f2402c18e426d94ce1bcc50389d10baa2fe45d2852d0a721c9c62d88550ce908c608d8087044a05640708e7d0d0e017c11884b309d23fdc2728a6711ae127c0bd81c5033e464c10e80cf040607fc771891b0eb200846458c951912025c7c48d4b1b662c7c6db83d50bfe17f40a68891021204041368243003a48bc56a893517fe41d2136c05f063a0b9419e85d517f2315c298853d0126316c42c82c08463038473e8687044a021c08d8231033e06740cd9193035e0f146fe8cad0a460a841cb800b03b23d9405681ff0d7a08a4058922f059e0ebc70e826d101e203415183811496242431b854c872f089408d8021001e43240128564815b07640ff80ad04650a8634d81dd205207fc51a80ad004108c60708e7d0d0e017c08d8087044a05640e2900902f605f41e28049209646bc53f8331001e076421980ad01ee04cc05c823111b21ce448d8c95163e053406782a101260dc63448fa68543089408d808701c239f40e2817b078a4024198800f086603dc0be86870092412c02f815914fe46bc09988d91236325458f814d0196033c3c68c891a1e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c1ea817724464ebc52187e712c6259c3988759270208140758f3b0ec200dc3498ba515ae3304144920b13c508960f1800d010e177c6d583a300ae129c29086c109fd05fe2ef8dab010e029c0e081c702fe46747e383c50dc238220f5d0cd01b9078e2ef81e31b560e4402b8087094e08ec29041e3810e00342ef8e6d15561e7c3f48a630722015c053886f094e14842598fc709be0f1c0f1808f037641140b181690186199c46a80e902f63cac06c8f3b0392427c0c68915006e1bcc3958775191632546448c9304063e245a283d502ee072c5d693af14861f9c10c89670ec204343498ad51bd6091c22b832083c7177c7368aab010e015c1c884a70a423f1c3f480a710de078c006879f14c6177c0438033014e4db40bd870f04063d940f585811d4d078e24a84d90a41015e2ef8e7d088e10c402b808108c201d40f1839109b226541808b0906ed078e2ef805708c2025c04380a7088e023c439805f1cfa114420d800d044a29b446b9021192a36dc82e82c5048636e20ddc67321e905862ef866b144d015e223800d010e177c05380570f023d5c3f48a850f3e21bc9b686f302c23cec0fd81a30385058604380570f021fa42ef80a7150a111c0b0886f123e32241ea8d0f192a2b9c6db8b45001a1e7c9b686fd00661bcc7ab86c90f1239f424a8451083606ec1c8851309a6235c41a81e301ee045c118c66702c9078e1aa82df08f2072c0f892f7043106ee215816311aa03dc9bb862b0b82170c5d18ba517c233044f18a43147a31dc2688963007a01146fb4161888e021c2ef80a700ae1fa44378e7d092a10f4006839d01d2058c07b81610c16407c4ca8f7b05be134c46b8f17172505862ef839d08de287488a40579cfa125421e84470bbe021c0b081bb28b6078c28f805701d23624104802f203d015e04381e30fd22aac0b081bb28b6177c0068e7d08de147c6b28a63088e029c437891d1912343c24a8451083608c402b80ea8463177c043820902c605e40be81bf036226547bd869b0fb242d202bd45b1aca21bc48e8c9302ee323452e8c951b6e1e7c0e580c31e76038c0f68037046226541bb827300ae0afc0e1824504921bcc63487e7136631cc3b0875b23f108c6437891d19120f5464a8ae71b6e2d146458f890f3e134c33093af12ce08c41aa821905c606340cb905d03862cb4634806b000d08c60859217234e0afa0f1ce7d037611dc2378495087a111c20d800d010e177c05391151cda3b541d488d7126a2094536886f122e34444ae8c8d04121adc52e8f3b02be18d44d980591da620120ddce7d092a021c2ef80a70376145423886188377177c73e8495040a080c0df8447001a021c05381bb1422445473683a902be134c46b8a6d10de2014a2488348377177c73e8495040a030c9c08451088e106c0068087014e186423c8a630fd22aac16f886f123e322c6468f8914ba0c746a3831f048a12345df8c1b077a259c4d889ad0dfa25220b0ce7d092a1144223800d010e177c053872b13da078c10293810186186453187e915561454437879f08f2247c16f8c8b19123e241ea831d063e09142468bbf177a0ef46fa84d112ce290443c8a44801b177c14a84a7001a1dd4899867108c2080c0e481e31cf9003604385df014e34a41d4850f150a129c14a83a310de0e441ce8a9304623d5c3c38789123e323452e816102f605e40f88e010a46106c73e81bb13d611e489b88930612003405b93ed054e2c943e686e506721a0c4068fbc854f021c2ef80a7150a25844c389b1067200cc33341618bbe34a41d48087014e143c54283a310de0e7448f8c951b6e0a541c881610386071402f8461083639f404b845120b905861188f57094e2a4c2ef86e90dde068c79d81ff02c215f459241618bbe08c47ab81a31e761bb43748d290752021c053850f150a0e8c437891f192605dc3ac84dd1c0207ac15390fd016a023c0b080330b5e1e743f34231810e177c0538d290752143c54284a7052a0e8c4378a93123e323452e867122d608247b286351daa3cec7d489350346106c28989ad046225845924671810e177c05384a7152605ec70085231cfa00c431bc8251a2118d62ef820902b6070a118c5df1a520ea404380a70a1e2a141d1886f094e247c6468a5d052a2a4c34d87d702fa08c48b585231daa106c49a8825135a23ec509450f894e0a5454985df1a521e04a4692730ffe057c3de912c852b0a5436e86ad1526021c2ef80a7094e143c34d89e90e9e186676a882521d9143e35b817d22d63b5214ac6f30bbe34a41d48087014e0e8c4378a93052a279c4f589e91cfa33dc54284a70a463804529817b22d63d5c3c4936d0dc61b7c3ce81c102c2341214ac619052a177c69485130a1e380427184dd0752021c05383a310de2a4c0bd86350f0242e40af82088c6b1bcc54286350dc61b7c0e0846102aa056c0b08f6503fe4db4153879d0b5d18d632286b70e510a562ef8d290a26143c70084e31526021c04787110e3a4fbc3228f571e5605ec4aa8209052a06b40af855b00b216da30cc5df010e029c5498b251d2a1b8442389930862243a2efc0f9010d16ae17288cd06a915fe3878f651d4d159e27392c48acb3b4405b83788a9b0e2c2238ce91f8e14a69e58cac8647200c3de8d8084db091c8df4267a1660b02118c0871c02144c70842258fd2) (ReplayFast.packedGroup 6 0x29c03880570216045c26988d50f5a29e491193af12c6259c0838c171a1e2d145738c8904623af44058b3115ae2de41848197051208641ac80a505e50c2600689d1010e177c053807111aa1eb453c922312c6041c6878c890462202c5bc8c1715ce275402b811709a60e7400282f3044b0d641398f831229041e04385df014e01c446a87ad001a29e4911896712c6134c9d789d113aa015c08581170c5a18ac08383091b9632241128231287e396a083c00d13a6021c2ef80a713a201c446a87ad14f2488c798896309a64ebc02b810b1b56111c1ce8be910161a4c4308231191608942b78533020e208a184cad716f208ec1ac8045051108ee05482f2846329e4a2342258bbe021c053800d00e2015c0858dab088e0e7401b8563213205ac33e8217956a41da085c11709a623543d68a7910de2ebc9be891f04f209d464a8c8915ce343c1ea83550c5a18ac97393af148621fc05482f316e62f8c1de8c5718b615bc125853718fd015e03888d5010e1eb400685df014e29e408584d3022e246c32490bd19163254644896512c6259c7c48ae71a1e0f541aa83571d1618b43158a4322921cec78f821700ae089481b84890be63ca210bc27305c6003404385df014e111c1d18dab05a60a248be824316b62f645fb914b0a7a31fa085c10b0223177c1c890f123ce440a085c5df072200340388087014e042c088841b1cfa114410b8ab5218d085e46a8a7910de24546468a5d19120f546878c9319161eb433e867718e649ec0f18efb046213442448deb173a1a4c3af85c10c56085c3a0411180e2235400680870bbe029c53c810b10de2454645839102222ad43fd867d0ff219dc0f1823108f614847e3817b0afd08c646a8a7910de245464483d5191636cc3d68231148a4ebc77d8967047508c646a8a7910de24546458db30f5a132c26882310d1a08ee3b38f208463235453c886f122a323452e8c8907aa322c6d982310ebe08ec51e8a0912ca3c7211dc9fd145a26b44d584270df22e72118c8d514f221bc48a8c8d14ba38bc6458db3141a3e3479089d31ed21be463981510b4d04462ef8391218d042e66b85df1b56003404380a7156a1fec2a64071801a021c2ef80a700e236ac08589c10cd62ad466b410b8bbe01c46d583a3088e003404380a714f2134c46b891b192a324c57381770462116c0b480f71ef60d5c015942c80e3003404385df014e29e443780712732371c1184071810e177c053886f001a009c53c891f191632546448c8d19262b9c1ea8e2f02ee08c408884d311ae4ebc5d7807104761d643b287670ebe3c146258be503c6160c8c0878d02161ff46b48de90de601ac6ff41e38a5e423a038ca7910de009c48f8c8907aa235c26993af192605dc64a8ae719163e24047807103c63e843cf82a70cc240dc521829592ce2e7211dc4d310de29e446b8baf123e32241ea93af191a297464a8ae7191636cc6a58dc504761e9414a8a07141e19d451584890dfe26b42108b9c852b24dc49c8f052302042c6b48de901a217fa11dc4d310de29e446b8baf123e32241ea93af191a38bc6458db324464b9c521896312ce3c8424482251cc62e740858be51bd21bfc29a8d008463177c013800d010e199c33580330f3e4b6a088c5df02620e448814071804e21bc0478a7909a6235c48b8c8b192a32247c48db715ce0f540f181651f4240dc81d82250222042c0388351063a09d490b40719f1240dc047833d0462001c92d8af700e24162118c723048e0b0415f80150836423c0e481fb0e29089653c886f11ae245c64a8ae719160d541ab8e8f0b5609dc859925b0a7a423a0f1c8d710de03dc7bd835506ae16ac745801105c609dc7c5800715ee01c20b7c5df088e0e8c9db405785c6485c8a5909d17f20ef45d28489084e05bc1ed400d810e177c053800d03c6089411d839d0752015c0b0c1170f5a21bc46b8a6d09a62ebc48e937d192a322413c8ae71a1e0f541aa85ab1d1618ac9d78a4305c61cec14a4057844a021c2ef80a704760ea443781e3001a235c536839d09a6009c0b0879f123619245d78c8b192a3224649896512c63e2457383d502ee290c02b82a71e0a08c40858e88846308c46f4888101a2444a153c6fd0ec21f9a118c29505c2115c18f83510636034490e40578bbe08ec0f1800d0752235c04380a714da0584013891b192605dc64483d51916352c253805727de3dec3cf84d30eb622443f385fd0066030c0478230852b21bc4f18cc118ae316c5d2893d0a7e31f211dc225001a021c0f184d300ae177c0538ffd14c61fa455588d710de1e7c48e8baf192a32246468c93168a2b9c68783d51c5e05dc91193af12c6259c11d80271ad600cc3f387610eb63c145f28d010a5e35a475e810b05de0d5211dc4d30f3e290c08b83550c5602a422f88910eaa33046628b2f167e065c0eb8218844b015c2ef83a3044a445450f8520844b08ec11285df1b560e8c0f18057001a021c2538d6b0fb20a540e38c69054e13fc206908a854f1dd4899846f08e208143ab85e701d50a5625380570bbe021c9f783a31ffa08ec1128dab03c6003420784ff05ba0f04237829504e2422c4068f60852b28749c0423b8bbe0e8c02b8aab1ff908962ef83a3001a021c0f184d300ae029c3f48a850f3e00cc46b886d044a114424a852108de245464a8c891926)) (q (ReplayFast.packedGroup 6 0x26448a085c1174a330415d89371d360c244d1835a861313342638f1c8577281c507848113c905be0388107001a021c2ef80a714f2050c46c891b192605dc6468a5d1c5e32246878c8b1b66045c02b886d06120d640b784cd098e3c741ce878d0f3a2a7c33b82bb07521bcc37f87ff0d261d646f58489141d0ea678e89b3237205446f585a90a5a1a4a1cec087001a177c0538a79020e050c46c8117123632246878c9302ee0c241ac816f098e133478e886d191a297402b862d0ac20e7401987e71a061d8c8ad439d8286041c043811711b201c400685df014e29e448d8c891a1e18b42b0862b06b2324c0bb830910da323452e8c8b00ae2a7c33b82bb2282078c74d86ff17410d663d48e768613177c04387a30c561704397867700661f9a0b7c071020e003404385df014e29e40a188d9123632545738c8b022e015c0b780330dfe2a7c33b8f050576078c8c0416f80e2021c0a18117020e00342ef80a714f2236448d8c9515ce0d5417082e310da4df42d58c9302ee323452e8c891a1e322c02b816f153e19dc15d91b903c642ca15dc5df074610ea0b7c79d0d061f9c31585d30ec637ea0a1c10700e2003402b80870bbe029c53c80270cce0a8c33587650066247c6458c95191a324c6a58db315ce38bc52e81770fce1e4c3cc8213042a16ac184835b174224dc772852f13960c5c411410780e2003402b80870bbe029c53c8143020e009c3b2816f0546247c6458c95191a324c5738e2f14ba05dc3f387930f32084c10a85ab05760c241ac83a303c62e841adc8d310864df21acc5df21a2440a184c5a71a1214b400a85590a5e1a4c9be8f8715fa00ec03742bb810e00342ef80a714f201c4083816f00ae050c01387650546247c64981770fce085410987990f26322c6d9808f1ad60e8c15d8577236e4fb479d8c691ef600440bc85db08f608243a4860a8577003404385df014e29e402b80710286041c151891f192a2b9c0b780270eca324c0bb87e7042608546b583a3191a29748dc83090f1a0aec32743098b56231c47d937d06aa205496842bb8bbe041c0478087001a029c53c80570286009c3b282a3123e322c6a585bf0bee14ac2db42a3810e177c053886f10da0e8c6b5416f80ae050c2ef8087014e1bcc01991b71da5041e02b814300e2003404385df014e29e446c81170f3a246c6448d0f0c5a18ac2ae810707463b4c0b7422590fe1cec728416f90de16fc46c8a791236324c0bb8c8d14ba322c3f3936d0eca1d743b180eb0c2214ac413908f117a21dc60989ab13622814210816f013e174c5fc8c5b0ad22e920b7c86f11b229e448d8c8b1f1240ec7ee85691e39041e043805702861e7446c8117001a177c0538a7912363224687862b0b7e324c0bb8c8d1c5e041c07592e502dd041e02b8143010e177c053816b00be023c2ee810682df177c881808700ae050c3ce88d9022e01c400680a714f2246c6448d0f0c5632546db8c8b1a963e240618f3b1d4a03ac6c2903b006e014c0b787650b8a124420d8f830bfe005482e4143a4e642e43868d8e820f003404385df014e29e43ce803326da16a43f3852b0eca1842038c0570bbe021c1ce8071020e4e640749103228a451c15141078bbe0e7402b84a3020e111c6d58521132e3802083c4a30bbe015c1ce88b1010e041c339803300e2009c46c879d01da00340538a792042324c0bb87e70eb2173c2eb82051c02407c29084731cf9041e03880570bbe0e74458800d010e029c53c8765020e089415d841b088e247c6468c93028629740bb88d9119a199c019927b0fce4cc483c92268577177c07484a3073a22c4006852109c6421a112c5df073a015c04380a710de111c16e825d1c024ed20a1c08700e2177c1128667022e015c1ce88b10f3a041c0068765014e29e464a8c8919262b9c6878177228218b431587e713220a9c2e086f30d262e8c0748b7917c2058c8a382a3028600dc028856f038e210c73e845104760d4a151c5df01d2128c1ce80b5016e07fc0bd8e01203e3ce2112c107001a015c2ef839d1162021c0538683094603a40b18f7b025646342eb87491b92181ca39410780ae177c1ce88b1001a1d940388087014e29e402f808f08c236ac2ee80330d06025c6cc8c8d192638bc0bb85a90b4e1f9c29887930f32084c10a85591cca4df2038c0570bbe0e7445884e7044a041c040808f08c2265406d8c8121e21a0c03841078bbe03a4083422589ce241c11241078bbe0e740b581070bbe0e7402b800d0ace128c0748e7d088e10c421e8d9305ee20a41ad8d5b117604a45cd823190220a8a112c5df073a04c41be82f705f239f4230852127223fea10bc96d136101c60388c531b8a021c2ef80a7073a06ec436800d14f22452083c5df01da182415d40718bbe015c1ce88b1010e06ec01980270f3a03b400680a714f21f9c3ac82ba80af021c2ef80a7001a015c0388c63156a0e7405287f901d20aea052d0f11e12036c230407180ae01c446a80870f5a00342ef80a714f2134c08b810b014a290c66f8e2b1b8a18b42ae8107122a21b433e9130820f01c400680870bbe029c02b810b088e0e7410b40a5810e177c053800d00e223540528cdf1b8a08c43d681171c5618ac3168ce315ce27444ea84d300ae0e7453c810704760892083cb7318b620dc48a40a5801a27444ea80870bbe) (ReplayFast.packedGroup 6 0x2e143268321018638e47219387054624b47f8464d9b56049c67683208c6b08fc0064607827e363473545e7a66e1ad22efc3c70e4a0e3c5568ebf053637446c18291082a47fc6ed890c8bbb14bc41145db9a7e3da4614862d007e0a1a2ecc55f0d96169a2ebc297019e053458b8d4b0b823acc39685fc8b9f158c2d24363915e0d8a2d7c725273d16060688ac48aff290c41d8a408afb199404294108adb343ca1d456789862eb22acc00904be1934924454d81d6059229fc67f072a01e229ec0cd279d14de465891a8a6b23641aa4533972a2f0426b452988fe12146f5452391a2232c75e451f9a9617f42fb851f0a43352c6d985f7103a281a28fc0cd0a85147623f93d28a2b0eec25f851393c628fa247cded091d081e2f4932f040d143e6a585f689ff02442de44e381a244f226ececf235e16ba26cc9eb1eae13643e88b2489b326dc4be864489a313a429144cd907e3eda265c6250c5a028c2e944c7813e174a1edca9909d20f6a253c8d1119634fa24ac04d24ed124e8b2940f0bfd124607e8e830ebe35a2246d04f263e1c246c744818b86274461d8c3d19a230547eb8a070c5611fc3d08f1c84af3bfc1178d9f04ad11e6470872f1be2216c2b08c4b174a33145fc85d30be617bc23b85a517ea2fac7258b1f1b6e0f546138cb508f20fbc240848982060532240cc4b16c229c42a8828708524fe416289ad0c36092c8fc8f1f147911e6538872f077612fc20f8a3f135a27f43aa447780c601a42a84471852e17bc2e28f690df211c42d185a108ea216c69f44718d9200345388df1052e17cc2e2838f17d6392c7be8cb5031a11c455385550ed222bc61f839718b644d442d817d1b4e31ca238ce4b196a2fac7be83d517ea2c7c3d384710c3a238469f814d08eb018c96344718df229c47d985071e95116e37c8f7d1d89112e3128c0f1822352c2fd8d690df22eaa223ca7d0b86274422386f90abe25945d58cdd1479111e4e8848714fa35a42fd8c01180e0f546168cd11df60ba450484bf1e3910f65698eb30b863da221dc38f155a1134392851d085637443ff819f033a08a4115933f1d723b42218c297021210c424380cf047e2ab422687251eee10ac6e8893514d6239c261833f12c2017c0a68b17162a36cc1ea8a0f148a1d647ae4431889a10c47df819b00f6214c0e34431873608fc556844d0e4a3ddc6e8842b067e3a8403d818903b20a8c0d282d51e2209844af442b8e4a3f9c6c78fee884f2f745bb442190de429a207c0d1019234da1cec3b907390f6e29190971bf90e761228489141a112c18d43918fa63c6a184c45714850a8e20a884f05490a864468d8883770d5c22c835282ff455c1db91f882df220c48d862b02873054649411181d619cc0b541078efe184484a92ac814f23fc8cc4087898e34f2038c5c10f4618aa02bcd8f0e1230d4401403381c6451c0b2400d810e1fa4019839d0066015c2ef81070722431c54f8111010e1e74006868305420c22006c00d010e177c0538a7902de21bc03881070222247c6498177192a36dc6458d4b0066050c086811300ae0e448638a9f0f3a03dc273808f0376058c3b282a701864b2c4c886930bfe106c56a8015222100ce08380570bbe0e448638a9f001a021c0538a790e561e4c3ae82a302de21bc48f8c8b1926352c0bb87e70de600cc04781bb22ca030c0b18129132a048ca3981791b9232920b7c0570bbe041c1c890c7153e0444273816f0d0605fa151c0570bbe041c1c890c7153e00343ae80870f2604440538a790cce0a8c0198d2a8287050c1cec0570bbe041c0988391120e3f1413990c7153e021c08886670066139c1be800d004e1d941518071014e29e448f8c8b192a32346498db31b6e29740bb87e70f1a1e641ce89390d26103c22383db2661103e02b85df020e0e448638a9f001a009c3b280870222199c01980a714f2324c0bb87e70f1a322c6d98131120e3f142738521195a11ec20a8a0d139e29821edc961133a2984161889708ea0194035910506150e7653c8a071a1a0d6e4e794548287041c08880570bbe0e448638a9f09ce00340388087014e29e43ce814306121d94341816f10de247c6458c89192636cc687817713220a9c5d28cc10576232c2e1862a8613021c02b85df020e0e448638a9f0f3a139c00680a714f206ec436803302fe247c6468c931c5e29740bb8d0d13661f9c1fc81510ec63b9c2d3855f285105fe2ef80eb072206ec0bf80868287021c02b85df020e0e448638a9f0f3a050c150417f888e36ac2a68ec90a42265424985d702fe1b8c79f42a18bbe015c0838391218e2a7c04381bb0066029c43680eb001a24e40388a79123e4db46458c8d1926175c7c48e2f14ba05dc4ca87e702c6281402f84610b52169c04b82a1003a17620a1c0870bbe029c0068939126e015c0838391218e2a7c3ce811109ce01c453c87650d0605bc437891f1916324c6a581771322373c0a18bd70bfa17dc068854282df177c0478391088e14a20a1c5df00ae041c1c890c7153e0444341808f001a1d9404380a7127224dc3ce807114f23a6c42a88d1122a32546448c931b6e343c0bb862d0fce15b442186f3134e15442a68247057d041e006807100ae021c2ef80a714f2041c0a188d9022e246c6458c89192636cc687817702de19cc33e87650f3a0a9c3f3862d0c56))) (q (q (ReplayFast.packedGroup 6 0x32246878c8b1f12121c0758739070a025c171871108c2058c04d87e302f246141d54385852e003454084870e7203ac1d68acb0cee21c448f8c9517a619ec01388d9191a38bc5738db719163e2439e936b02c603dc04d915f002205e4970872d08360e14880473d90e22a0448f8c9517a6121c33d88d9192605dc64483d51a1e2b9c6db8c8b1b663e24261879b1d3a174428692e70846485c6f582c106362cd419ec33d21a91ce6075800d052e21c448f8c9517a619ec1d6802711b22b9c6458f8900be0544032806b02c6143407b84b50e5a0b8c851831a8e5b485c5608df306411c562a2812d0e2a1c9438d4729858a0b0c286824707f6476a38dc6770efe153491a846102fa2df238ac54501ca1814384c4f7025a4dac37487d1252e3cfc0be93871f4a409a374ca351cd611149c3460390e2247c6458f8901321c3c6d98c9302ee0acc6448d0f0fce1c44313876311963e242c98f6919ea092469c809d063503567c48027052e001c5608de918ae2c3c5828cc316e6046406a831f08b20bd430188cb0fc205ba302c297001a21c4540891f192605dc6468e2f1912343c6458db31f12121c01388d50f363a7438886e90e2a16a488087e70c0a1c2238ac00d052e2a042438871123e32546458db31d3a1e6c46a8c891a1e36dc37a86fb0fca2e946258f8d17f24d4426546e980ca01ac37487090fcd1c46387862b0133028404c831e8e1f027c054831e8e13001c8a18b0f023218b2374c6f50b2e2cd4316871b0c4915162a286350e4a01b414b800d150221c43bf865d11b204248078c95163e36dc57383ef16d61bbc26186e90ba216ac29a80c50196487c211925a8ddf1c9437646e9852e0034540900f191a38bc64a8ae71b6e236443884c30ba214d404e80d70032006c16286e30b51151631a87250efe1ba432e85450ddb2a5c7f74545852e01b400688711502247c64a8b1f018a32347178db7191636cc7c484870a8a16a42d391010a722b0469b8bd726a2465c96a4545852e00344388a81123e32347178c9517a636dc24386e3058a0b0c2868247048a092425f84b91cc6476c5ed85450b49197632e8e688dd31c94079877f0dd2125c70d83890d0e06742788e1d20120cc400746e98e4a432410285cb0412076c0bd8389115e0cc2371ca8110e2235448e8c8d1c5e32241ea8c8b1b66107421185070a121b8c2ec86cf14891b8e46a86e30d3e1c145ce8c3114861e845d146e393024fa236dc1bd036606fc7a445538aa61b1a360c5611d79062e07c818a8d7f2e346bc89eb1b0d1af66c69344818b031407e814c8d6f324c0bb8c8b1b661f9c506878d166d18fe0798205041207742f58611116e3682306c05f047218ea1f6c3ed105a257a301cf891b660c7c50682f524824a7a26ec0270c1a137431f86030c6a439a26ec65b004e184495d85470a9621248b884dc8c1b009c30686350cb634ec38490128d6723244678ebc8347068c03d805c8d5b1f346b346a792f625f42c446998f9a1f1c34d8a63001a2a2428c894d0d32293c4e1469994c600345458a890f8e14643e6869b129a1a646e18f1914b11a6652a89c28d170e247e04689928a2e9233dc4bb083a14322efcaa71ee6360435a442b94c63dcc35a8d8114d629f43928f9e879f2a8c1e786a528cd0f3e34c87250f724d221e4ca770986419211fcecf246104d60068101047a04040068423084a0f2c1e783c9078e106c3928135047e36ac2158a97034b37444be81a51e6d10ae3928dab0392071c072938702f232cc6d58a810856322c6448f891b66343c18d8321141e0b7c06185f30eb2081425884650bbe1984338866b28f919c63d692908cc3265476445df91ae0e346b2442b923646a446b866b138108fe07c810083cb1f043ff92cf1b1d06966c7939a826b04040068423084a106c07c811a820300342118425083608fc080811b0e4a2ab481183c7085629ac21888af0bbd046e6d58c86820308fc0068423083604046d5863b02361ee479b411b878e00340808425047e1c9420d84231b56071c0ce83c501ca0724540866507960f2409a83211f12355c6458cd1023504d606185cb02f211940f24101801a2a0420d8423084a08fc3928665078e040406180cf23d619c40ec864d034a04d448d8c8b1b664efc3ac87fd2192125c70d8687033a024c34292c0826b235c46c8135246104060068a81047e108c21283cb079e0f241e3866106422e0c7c48f231916246c08087c523523632330c00d150208fc21283c70ce2198458b8f231b66324c08dd3bf0236246a338c00d1502106c2118425047e1c9433287c51b1a412c46a891b191636cc9df875923d63efc0be8e468cc30034540841b0846109411f87250cca0f3c1e483c70202246c6458db3277e1d64330864c8ccb01ec0cd81c68cc347ac7df90c9092e386c343819d00be0fbc960464d9cd60a8e09c866082032a0408d8a0f0202306208dc7250eb21ffc54b88d511ae181a080c8331502283c6688c070bfe17f440c887b17ee31ec43a859f0a620534051861d02360404303423f801a108c21283cb079e0f241e3841b0eca2a0c1518a0f19aa33445c28dc5047e1932330c13323d519366d580e50642246c061808d270e235c46c91af197604bc51a42a3801a2a0c3b28423084a0f2c1e783c9078e106c31a8dab01ca0e9c16d8a0f19aa) (ReplayFast.packedGroup 6 0x5f494b40d5804600340258429052e2a1c438806d01aa132431a877d0c062d8c8078c95191a36dc5e98e2f14ba0b14161850d096a181437981988c0b169c4d989b10abe0f5c897460391ae130c06b902089930a5c00680d5009610a454384c909b711ec1d9806d10e2403c0848c950a0a2c7c6db8ae70a6a0fbc16282df0622030c1218d88899311ec01186350efa0e166c6865d19ee0b3c0ee86da81ab008c006804b08520a5c54388710c6a1df406a87c5152213dc0cc86f319ee2e344f488c7164a24744b092891919035614b8871001a012c214806d01aa132431a8023150e417c64a8c8d163e36dc5e98e2f058a0b0c28683fb09720e1495f9111018a09246f5872917be508a1c2c77d095e0e12264c6350e85035614b800d00962a1c01186350e861df423d842901aa1b8c1c280c31eda11f409c84c90f8a2a4427b8f2514691326036887120be235464a8c89191a2c7c6db83d51c5e4d3c264814c81ab0a5c438800d00962a1c011806d0c6a1d0c3be847b08521bcc0cc905f192a36dc16283d10dc60e14061847d01a90e1607986e283332a447f740d58df21bfc036887120be235464a8c89163e36dc1ea814d018a4d3c16191110f4206640da4023801a012c2148297150e21c4011838501aa247c26080d7a4ba325206ac0d701aa19dc26d80ed1cad136e1c2802301ae009c006804b08520a5c54388710842322c64a8c89191a3e246db8bd31a1e38bc2869219042a12f426d82c5058609243ae87110e5218b226dc00d070a012c2148297150e008c2108c9517a6143425b84bd042a48646468a5d1912343c6458f8901ae009c438806500d61cb4388870f11a2189c2cb855f136246e474b438581aa00341c282970046012c543842901ae21c448f8c9517a6143426187c5096a323452e867b09b517665078a0d0e763c722a9c6f90b2e18b431487350f61136e33b877f04821ff45a386f323722e521c2c0d701aa0d6e3bf812d0cee1ad4871871a81ab003411e8297001a012c06b802700461c042148a8710e2035448f8c95191232346db8bd31a1e38bc52e867b0a1a44048dc9079136212d426183851bd6398c655835b00d6394c8b1435b96aa21c46f4825b021e0afc86a912e81ab0a5c006804b150e035c0138701004610a443880eb0e82322c64a8c8d192636cc6db8bd31c5e29740bb850d136612cc07382b301aa40742d391110abe3ba206ac29710e2003402580d700461c04543802701d610a43a08c9517a6143425980e7191a29744d88961157e181435b87e1191636cc6498177056638bc880806b0c060352073c12d271a0bf4230402381ae009c006804b08520a5c543887108f6121c23f848501da039c11e86770efe082410281cb0046045c48f84c111b24df464a8c89191a2ebc13a8b451a1e29745ca903506b249ec5968c4b032e1e8c10c4023870e05ac0b380231329039e06b800d090e03b423d802701ce19dc3bf820503b2229431f40e7801a121423f848701ae009c0258429052e2a1c438870101ce247c64a8c8d192636dc52e817724f641e44d989b1140a1f9c3cd878f0f2a373c8978b5105860afc035825a81cf003406b848701da11ec1c38e571c7201d430490c881af03e4036800d009610a414b8a8710e21ce431a835b08c650bc08488d9191632546448c8d1b662c7c6db8bd31a1e38bc52e814d058a0b0c82c850d24f6006413b84b50986039c315809f25c2035a231c77f052e118c6c68ec70cba2adc67b81dd0eae292426d9295036641a21adc297001a012c39c86350efe01b42148a8710e21d046458c95191232346d98b1f1b6e2f4c68783d51c5e297416282c30a1a49ec25983fb0e861d2c3e2835b01ce1d2407b9231146a39ac11a82330e32066c0ec8f6d2192003c1f4855281cf176407387b086b700340258429052e2a1c43888c70eba24dc4d6835b14111d7641e829711963f2c69f80010ac62f74a11474b87f610a4543887118e612e43a587a1147244723a5c8d510e231cc036874901fa040c3a58ac725ad1d2e915911c8e930534315862d0032027c8ed47438efe3b1c871865c8e83108414b4739801a0a5c0258a8708f6121c07986350efe081410481dd02f605e467b86e30cba0ecc084900f203e141464a82df15ce14d2371c209219205f40bd81390a8b412c735404b852e003402585450dc62a0438a46e38a8a012c00686e30e2b08f4384c67726e51b8e2a2802700960a5c00688710e1208f470584c511aa1eb448e8c95191232345e983d51c5e14345228a43083a108c0a886e313aa2e5494e85a68e131514006848701c91afe6b68d5b0d7d151607c804a867b2a046cc404b852e00342a287390e122a2c072802722a61e24075804b0e7a0eb446c900f08f635d46458c9519120fcc21c8f891b6e2b9c5e98d0f07aa0f649c5820127e205f404d929702c63c341e4805f08c21744286809708460cf4170835105520c6a19ec871172a485c65182c106360cf45d94267a42e099a384caa31841012e096802722a61e2407587090e2a1cf46ba849b087213c4219926b00951cf6864820500ea07740ed838916f51ce62a286350e2b2a8c392877d0ffe412c0be83cf0e2a10e46ba47158412080c7b681dd03b6066c28c93148a8b15140728715070b003414b83ad159619dc01388d910e22a0448f8c8d1c5e)) (q (ReplayFast.packedGroup 6 0x60633b8dab0e4a197431d80dd13de06040b243e7852e2a040f58051004e236448d8c9302ee32241ea8d0f191636cc14980231b561134231879b15763a741e483e71dd60cfc431885713a21bcc69f87e717fa1d8c60984ca88c703ac9c38463197605ec79591f5043a18241004463a52e03ac28b8a35033e086c04d8f3f1ce90f9e01180511b560a5c54083e703d6009c46c891b19120f5464a8bd30526130c3cd8abb07921434973833f07f203ac21686f30a320f1c9b681dd010608049f884b10366119464843e780a203921c2c39922de058a0f5c02300a20e34046844d03d503ce2af85a081973364677405180a2003205cc97f1add014631a874101e60a5c149802307ce2a1c4368051095e35d41f987570986235c48e8c9519122c7c5738bd31a1e143421280b90212383429a85ab206a0b8c5fe847507de032c39485630c5218b439a84c681731dfc50f8ec680a303cc3a0863507ce1dfc01184630e861f143ab80b90882367c14c8d2f08d23bfc02881b120d102e614b87571c360ec43e2877f070a47fc65d84b11a5e267c77f846b18da05047b680b90e96391a3abc7c5086a067427a8eff072e012474f4743852e18d4079874107ce118ca178c8d1c5e32246878c9517a62b9c58f88d9021221b45438293098644349be83550a1a0fdc21287431c1a0b8c8ca90351bd611d40a680cb0e52158c2d293690c591d0e14b829301e61d0431a83e7150e118ca178c9517a6130c286841b1c3606743a1904b1efe39ba3a1c0f3092e1d0431a83e7052e0a4c5438463285e32545e984c30a1a109446c8ae702120d54436937d07ee2adc6448d0f0efe008c3ff8cf703ba1d0c2df86290ac2158c1448b5b12b601a4a3247438eae22944fa43e78efe008c392865d089a3db48f581d91c8e0f9c0be904b0e722a8c3a184b108ca11ac1198eff0172067c3a5c1af0eae3cda3a1ce4702fa0f9c0ec8023089a386c0ce8eff08224562264c19d09ea4a3c5bd8519038a1324024438582f60e14799474181e6008c31a877f0e861d04871866523d63db472383e702fa412c32647498f8a48c23a1c77f0882367c14c8469064a08047b6819b01a91d063bf86db1eda07e403d92a88db71b6c7508e4702660f9c0be85448db73a7c31d82011e6e0f9c0be87b9115e44d40d98efe8c133cfc0fe86a4870b01ec91c8ea081e71b6c31a86090f120a5c1498023070a18048fe8109018603cc01b865d150e21b47228c95163e2b9c5e983ef00d21ca425984c309c20662394ca8711b20d5c286853507ee4122304c2970c121b6c1d886350efe2a041498023070a18048fe810911b2030c32e807b0336430c6458c951f122b9c5e9832104861c6c25984c309c21f1435b91ba8e370d5c286827308360b4a36dc63500461dfc8fe807b03363cbc36d4609804603cc31a877f0c0308140ec8ea10e350a4e006872908f6008c3009129010703ac10281d90106076c0ee820923fa0d4c0be829902b2049c149869b0dbe068a300c0eb19a60e6430081630106076430482048c0318041cc8cd301d6026c090825f1b120a843048fed061918061cc8cd301d604b40b1808303b20be430080c08e531ca400644d19532134239cc7250ffd1cb60ee82048a6f235423f8529173a398c34987a11486337c6e2853726b11ca631a877f052e11ec011838523fa00dc03d819b1e5e1974543886d0db6042446c8e45192a32246468b1f15ce343c52e871b018603cc0a684830a121414034937d0a6a16ac171925b08ea2b5414184011a7e26c44d6893d0df2165c2a986930f4218b238dc20506a610d474f46db83361b8c45780d509c21ade0f681c28cbb11343928664870b1dfc1c2435b83ba35c21a9c2050412076c8bd4299886a11041e240d5915e04e47854077919a234c405404b95c63382011c29710e200340258429004601dc14c80d5004e08f43be867726ca035e54384c501ae2e4a183ca911d090a6603b8023001a012c14b887108f60354013823d0efa19dc1838b9311aa322468780eb053208243388179020f16fc083430781aa003403b823d00463bf214cc0d5001a01dc013823d0cee008c3be847b01d6082410281791dfa26540838165017a118206ac0f900ef008c006804b08520a5c54380d505320c1c30183530cee01da1a9c00d009610a414b8a8701aa009c14c900f192a2f4c183850d096a12cc33d8603191a29747178c891a1e2b9c6db8c8b1f12236401188710e0244044d880eb26d60d6c25783ad02c603dc04d90d500220d4c122863f857e0cec18d4353a25e496c1a9435b81d61e2486481270c7d0c1e14b80d5001a0a6401183070cee31bc565430781aa11ec14b8027001a012c5438299201e323452e8c8907aa008c21488710e0226cc49a83070f1203ac10490c902f6049c65d863e860f0a5c46c8a8709861e6c55e8a43139e1e2476a429981aa0d6c06a8299025a009c011800d009610a414b88710e021e240759153060e13dc9b580e70c7e3c2c28b8d750936076420391d1070222cc6ad4307a2a62a1c5c98abd192a32345e98a5d0a1a26cc2598d7f126a0c1c785926b0e9e076c0e181ef13f10a6606a80230532003203bc7c500ed0a6623d812d117244a4075915304120814864817d02f607740ed80750d3639ac1e286e50532017231fc78901d6454c10482350993) (ReplayFast.packedGroup 6 0x151c16883830bd609746c482a105f222ec412844105ba0b541f8828f194117ae1c1828d0fb6097c6c482f706d60ca614c82d485a30ca42548383115e0b441bc45d38706044416a82d19c0e386a0d3c00f1092069c76d82d100b915d642d8ee71d6a26ca2b2caad11d9151e9f0854727c20a444558de1070622bc2b28379064e3a84817454d93fe28fa2a5c0190b86274461644818032236c2404549803214bc4338d59126e208c657454788821f7a209c019073e168c5f68beb1b66343c7eb85f30c510e7e00c85f10bea18a47908db3181d0cbe25c8a37146237ac49d89af14ba333c5044307a896143214bcf9913c5048e139838081d7148ca2240239906008a06ec9630ea102f618f832104aa1942053c9ad14522822019c9691361009e364930480330c1c075800d00661dfc00c854b17021524019877f003219bc14b8027014e1ef43db8a910d36151c3a188bd101a4222053c0270066152c06e8413014e0a5c55b80bd075a287c1cf40bd81ba00cc2a5877f0245009e019854b004e15243bf80190cde029c14b88b9156e1ef43db869b0a8e1d0c30885eb1a0e02f403c832f0409152e07c80dd804e1524019877f003219bc0538297091a1f1482587b9156e151c3a18611143e484c2f540278a9200cc3bf80190cde36343da9001004e037468d85470c7a16ca2a4c03300321c8c019877f003219bc3fe40eb81f203aa013c033004e00a43e0441380661dfc00c866f014e0a5c006872321ae024c2a48ab7082603ac0b288a1143e081405a8c028a930c1c00c80330e461dfc33787fd0f7a1edc34d947302fa349c632441381f20c1e00c80330e46174a019c4c9003218d4209854900660a5c00683ad060d048e00c808f0ce603ac0b28123132a152c0bc8c990c211526264854c81bb006432d80dd0c22151c2a58549219e194c2ba86468e8313dc40888fd13263e8c44b8a6080ff01fc2bd87408e87222c3084741851e04e495c40c18266076418280c08b6f0a3c148858a8a9b00640498635004e19cc075854d2606049c2a5910b0b6e2634408858a8e5312e46f5470999d21932304c29903b60c9410040ed843e070a019c0330c6a03b22bcce1b092e10d43434033801a08f400c86350ce600cc04790b7260513fe1e9848e899308f4006433791b204242644033866e00cc00c800d0c6a023c452935d0af208f44c6816489bb2364084862c866f006431a8672822310d470d40dd80321372053c00d09fe03740538e0a81bb13fc00c808f01ca0a5c19b8111075a08f406e44ff8c6a029c39444c99c8a050c31441e1889a37420efc439099102460488d7c814f003405381df0efd029e00c86090ce61d0405380190e82182419b829703c2023c27f83ad022113fe00c87210ce61ff4047829703c21c24013844d09fe44c40e385490dca0164443858a8e8300340efc23d003218243398337052e077c56583ad01bb006404886730e4e11346ca866501ba4c0a0efc2970032182433981de8c130cdc01486350c111ca600c866f289919de6878626866f19dc07c833689bf2dcc17a438b8716184c29384df22111c5612289468cef03ac00c86730e4e023c89f8164866f0cdc304c0190e42174e00c866f0efe48f219bc635060f0064339808f01d604b40b24107a5ea05e40ce8e4e806718d40134023825205a200cc00d0032008c14b8337004e041c543886d0ba608f433b80eb0c12236448e8c891a1e36ac01983068ba70cdc00c8023047a182414b8715020e21b4543891f1912343c64a8bd315ce322c7c48487066e009c00c8023022e130446c937d0b56021c1f3850d084a398c5af8bfb0ba615842b182888e2b0cdc3a0867701da008c1cc8dab02d500261cc841b1b561984004825f02f241c2083c33700321c5419b8027052e1ca446c801900462a0448d8c891a1e08f407586771c1636ac019c6710066041a2e9c0190c5a18a43d1870f0ba51d0611e80188e530cdc00c8023047a182607586770955110e3d6867125ce08ea1cfc0270cee1dfc102816b02ce02d482a433781f20062132c5291015020e2218f1505ba0a441328812803300640064051a33e50cc349401980a2008c00c80830cee39fc3be80eb143e18020c0c97b1096297a041c0190302008c0288dab0f12454c0418d75093610d434381c107b2467436e938a83030064011844d00a21e240418d75143e0e7a037d25b0635006614b81810046014400c86771b5639fc55b87c500dd0a4e8af8337207507ae46c8e63206a2be4625855f0b4e4c0400a80391a6e00ec1ab406f8cee1dfc2a687fd013633dc0ee93f080330604380829710da2a0402880270526008c075808d123e322c64a8c8d1f122b9c5e98a5d03d60f9c265801900dd132e49d84251a390f9e20f84bb0a190066013829711b20b848af903b0636045408780191c9901be436891f192605dc6468e2f1912343c6458db311b21c047318deb15f20f9c8cf90d50abe42fc2d380398072005403743e785661f9c50787951e3907ae0288297030221b454080230e0203ac046891f192605dc6468a5d1912343c64a8bd315ce322c6d9802711b236ac149839902c603dc04d90d504be1c6c25d84b505660b7478e841b1a39060614b8a8100a2009c149802303d623641f38677289a130c48d8c9517a6143420d8180898f25dc231c9d5147d)))) (q (q (q (ReplayFast.packedGroup 6 0xb8c3af93b08097130c0a283ef060237545e783e680930e6c05d804904ba012c0a5425d865201246e08d8d064e4b0414c83eb1d42462c3fb90148097006402484b30096051405d810911ce443412e83730c021d646c7863b00be0fbc58b8d4b27c220c473c437389660e6c23d8e1b07e610346cb830086db343c1ea86291b6a28fa1b4cb891fb636cc66f82ee86c30d541ab895b28610d7e00c852f0a5a3942181c50d27e643a2180c01902120514473910d07de2c5c58a8dd51b660f545e7850d02020bbe00c8f210ece2e7451f899d1411097600c81090966239c886841b05320fac228875927c220c473c8c0b1802301458f8ae71a1e0f5452e83ef01160d541ab825d05de02a4314862b0b32165c3d090e884bb01a423a917d16ee0c02025c39b01760124025814b997613bc12e817b0952069a025c019065202ec0a5814706d20c9c02484b3019a031c1cd814506ea18043ac877b0ede363c8258cf7041e19948f581f1045e02dc6c493e1048620c41b6853d0606040420f850900950c0e00c80c7019a37a459e84b3028a239c88683030aba1bc420884f908a20d7c0e886ff0b1e154478283610bed0db600c8147028a239c886814b0ac60c0c080841f0a120dca181c019019a031c18183bb08fe0db2181c01911ce443406680c706060d7a1b6c8e7221a0db4286437580320514473910d019a031c23d8e1b07e60db4286810106e614f4025d03513aa239c886837506ae45f442d856112c60e7c51f804b0b490dd600c8b89171636cc7178f21141217d477643738ac6239c1cf83730dfe26a44d38b9d0b4a3b7c504437391ce158c1cf84130b46216c4b18285184e2faa1b6c8e717962f246d98dcb1a1e0d5c1b586290ac2158c8be436b803217cc790436980320ca402484b3019a031c1cd81450176106c14c8d9f07d61144277846d08de362483786390eb2363c117824304be1b249f08ecf10620d7c37f83030b1e158c6f48551167a3c142fb81d106c31e844e98c0717690c0e00c86ff060614bc433893710462fb42d243038032239c5f98e9b060618a46648e2b140e337c4cd8a3e86bf006447386c9019a031c2a4835f0aba158c378853d12c234fc2e189d1147e33f466d85910a1d0d7e00c88e706062fac2d385a30a5a17c45f986291c56337c51f8cc91332281a181c0191b96343c181943c8653067470d85ca864f36349608ea11d3e3d22024c2d505320bdc0ce83970d0e01240c4904a8607170c314430185e61004a4442f785aa386c1e285cb09c2409216ac49703b6172c164c6391dfd069e1509082817702ec006413383664ff205dc0bb071e04cc54082d4826718d40d382c90f0218042568d75115e06741cb86650265069e31a81a6859b08cc8d086e8834f0b2416688af034e0b4632e872502f647ac35282d0834f0b3427b84b3034e121c05d838f0592428455b8c8b192a36cc5e9850d05ee107c3ac94391b1d0b3616482cd0e4a197409942fb9b1a04fc1194133854647ac09981d91c8e400c11942cd8032069c24380bb071e0b2406790a119163e24190831f04860b7c18082a3059a0bdc1b08ab705b21d2417d42cd871e0a8c17b8ab70f8a3e8c11982cd1d3d0c063ed835f18810a8e3bd876f209628d467b82a285ef1b6c30042d5950e29d454584f705a902ee31a80ba84c7381c6ba40bb8032098c16490cd034e02ec06782f705aa42846458f890f02432423d8d750642381c39942f78592433405d88af0f0212b486442d580321c945518ab10bce1a146c0813f23650a460ed82d484c702ec2aa81a705223d344578262852302ec0d3863505210b5619281fe85230a642ef89230aaa22bc6ae889b05220de48b6846701810a3600c8aa301821e0482981dd0d0a35841ff42639e063572060c781040902ee0d3828d059202ec49089230c6a23aa05dc019219a02ec45782d51052098c461800f1116030216ac2d505ba0da417b40bb803202ec41488c3111a0bdc1be87db005e18d40e493fd19ed02ee16a82dd1c0e3a8417b813301760c041e286351e1605ec0cf8302860b1c3c17a428d8032069c24380cf15020a34463891b19163e24190824305920b5416e837506e63a8431a81d91e16067c0d783039b1e0802164c29909d618d430481db0ef6363c8258da2851b00640d38a81090e033c14682c9219a0bdc16e824306423e2464590a106060df427b88af2352098c041800f0bc60302181c7db005e18d439281c885ef3a848f9817b03b2080431a8d8f033e083a164c019034e033c14c84eb089a0df485080f7027e322c64a8d4b163e053403186350c121d646c786c91d050a3600c81a7090e033c16f831f1f12322c850844d219a0c0c1828e0705220dac1b482c9051a0f1413182f701050c1616d80251d423c4c05d88af02f63d440ff4303889a433416a82dd1c0e0a441b583691d420a3418280bb078a18d4409895104663ddc0bd87ed04010bee7238ea085ef0c14007428d860611cc1808813051a493a168cd8f1c8d0a3631a8233209a18220d3c54705a21dc414881a707060a3417b41a78706097412f81a7115e1f6c3e142f79b120b5424c8298851b0b443b8829107060bdc1938328834f381c457838304c2097c3ed828d06ee356c2f682f905f6069c48442d18032151c1c182d119d609842e98d8905ee0db419442d18032) (ReplayFast.packedGroup 6 0xe96195838f05a20e941ff813f11f210f21ffc38f06560e94287848705a2030c866844b162e2c546ea8f891b660f545e78321063e0b7c1ff80f7020603f421e83771bc209cc40a924f015e08cc785878d2096063434e8f7d088e151a1ffc48707fe12fc2a484731e4115262af87a715a50ffe00c850d0202107c1ff447380321d9c3af8487097212fc239444b80320e3c1d2832b219a143c151848705a2030c0a680c501ee040c21e8de1102a493c05880af06ee08cc78582730f1a412c7bf818d0d3a05f422385470d223df44b2855f08b6332450a844a8a8f00647418499180e107c25f89671605111e00c82d101861d7c223450f85a2231c21e87db1d4a18ba237c8e111b63df41af443d803246441be80b1004247ac74f8f7f04650e9600c832b090e0e3c16880c308360a64220845103b6181c192846f15c211e41d2850f029a175c58b8dd51a9636cc5e785ff141a1434296843c8a1f006430380f7020639ac785878d2096063434e8e27097e126437c8f7d17d63004773907c893300647908eef1d0511e600c81db0162119c01080f509c24c64771446f80320cac22086070532114420d8487071e0b4406187590ebe1d9c1b18467074a11bc58b8b15163237547c48db307aa29745e783210a1a12fc23c869308e637ac08180fd04a22b5223cc6f912ca1e9c7a5447380321a4c78e8deb1412094c21eca33087911be00c829908821d641b184670ece1d7c30381db071e0b44061814d018a03dc0818ea91cd63c2c6f0878d031a2054223c4471be23da42258471082711e474d43a5918e238446d8ea9029a2c5c6ea8db3179e143425f8a31141224dc90d432b871e0b440778fbf0fb60a3c195837b11563782168c04900190a361d28ab31c1d012631a804883cb042429a41418bfe006205dc3d7064102e66ba8f5706a5012600c8049028202ec05c84c3152e414c342844d0e4a079205cc049028202e4168847b051a11342e583268197032c48f428d803201240a080b905a211ec146847f090e02ec34288d90212414c48d8a97191632546448d4b163e2b9c1ea853506ae1134392865d0c0247ac3ac8d8f012e1b2430683ef08260a04200853d147e2ddc4e882f28827006423f8485090e398c29b8b750a5a40c417940b994c62a0453a90530f020a3437684ad1aea32ec05c42d18032050402482d10f022a8c55886851b1a1ce2168c141009202ec1a08d8d089a1c9432e832705a247ac0ce85cb1c263c6a1a0c0190d0a2364084905312361c9454b8c8b192a32246d98ae717a60f541ab850d02020fdc21689d525ce2834198c7591aed050619885050032012454380bb10da247c64a8b1f19163e2419884bb098612cc0a082f7019e0c7c0458341029a01a40f483c724b50bde16a829905ed0cc60a0804910da02ec19887810c0235d421a819d064d0cc66c68a87123e322c64a8f8917a60cc423d84870c02172c237832725821fd414c8ea1202a462a198c0190a1a106c193819f0652363c06783b10642090c16e8ea1035e391a0a0c019009202ec34284130966130c3e28133046a3bfc1cb80b503b6050414c83308827006420980bb00922a1c4368e45192a2f4c0848ae70a6a2c7c46c87810c0211ec257850d07ce033c8af82e3084a40d423a83ee882700640248685082611ec243846f8c02363c7b98ab705ee06ac21bc1db0531104e00c8049017604244368a871c8a3254573853519120f545e98c8b1b66236428683e7083604041ff82f706e6457c171847520690bde3ab83291c360bdc3008cbb148e363a1ffd10d05dd0c666f58e631d7a2ffc2ea922880930c6402483ff018235d421b872507e10ffe0ed81dd1a4235841f8c781154e1ffc9698ebe8633012455383191b1a19a41c1c78110010c66024831906eb1e0430087571ae90c6600c80490f020dd406780bb02122a9c2618a7111ce4434300847b1aea0fcc21a819d094a1bcc67b83970e564ff40de8383081a018c03483f10a1a109492d835517123e2418c82431a150fc600c8bc9179a372c717835506ae0b8c8be8d6910b647321c1c0190212130c53888e7221a033c1f78b15163237546e58e2f179e38341aa83570a1a0b942128deb172a2d6c773880b05120d7c43385ce86eb357c024c0bb009210c4180caad0e4a408a024c04906022a6ca3787c501760dd425983790296017c31d8e9f1b1e3bfc10081b31fdd052e00c84b50976042424380cf028a0fbc58b8b1516323e246d98d0f1c5e0c7c1a1833b0706052c34886f90abe3b9c2d185312585052e00c80cf1f120c846a581091d06052c3af876704aa1ec421e4383803205142b18ae915a618a436a87350bb21d9c3d843798f8a0a640ed899f1dfe363c0dc8fee86eb0064067814501760dcc02f806300d200cc20d863b1d3e363c1008fef02f606cc65d83968067121c2868bcb179a3e246d9814b14ba1a4437c92c310b600ca1b9c019090e033c0a283ef162e2c646ea8f891b6638bc5e7903b24ce0c8428683e7020237ac6f68cc716a21ddc12c880b0a62216c2b085a4860300640248487019e051405d84c304ba19a46c68133064e106c14c84410a1a462c0f48bcf1baa4a9a099c19f280204cc67b425d8032130c24380cf028a0424473910d0096018c034814b17122f2c1aa850d07ce040492d414b80323e246a5831f1d06)) (q (ReplayFast.packedGroup 6 0x5f431c8437143100ce00c85c10f423aca00fc2d10186007c12e8a9b0f8a51bc08482ed00be018c03483731f7e4a2c01984b306f23a7c119403380321d2424380330836040420f863b1d3e496c6c78f3704060c0c9c983e50dd50dce1b9819b24d10bb616882ed0966052c7df8373a52a0de467b866485db0b441b98fbf00f6066c164cf2f19760a1a12ec01f05a2030c261825d00be018c03482c91b1a19a40f4946f07820efc1e3844102f63cbc67484f91d3e066c3798cf7059e08cc7df872b08f63ccc1f280f712520b6413982a5247e193c2df830305ca496c20f82ec8607496418f42ed803214341818bcb0b3e352c2fd42c984ba007c16880c305920bb418cc019090a11fc26188e7021244340318e83181630046028c0715ce343c52e8cd106ae14241d2847706321e8431543a58dfe24e46ac8a07135e0da64e880dc8633006423b8c4b0c5240d42cc859728fd0bb616880c300c6130c4738109221a0b24174c499083e0ffa164c0190986239c084910d00d2018c3af87670d2611dc56a82e908fe12140538cdb19be352c71582c885d3006426188e7221a0ba428683e702020da46f582ed06a90ba600c8bcb1792352c68782c98bf6164c3144287872e070c0fc81ed0591097616880c3003e012c243825d1b1a19a418c828705d203dc1958cf70e32077451a83a5045d0cae6c68e69280207d497d42e98986053458b8b15163237546d98dcb1c5e2f3c50783570a1a0f9c4d38e931fad0a1e00c8d8d0186130c3ac875f0ece39a43798cf70e320774195828705d203dc6b883a5833a06cc27c8465059d0ba6243814d162e2c5458c8f891b9638bc93383571d260ba2195ccf71b1a2e8c7828c430f5e0cac07b92bd046635c4008819b033a003c79a84f88657130c85e814d162a0ba41ea8ef886330064025825d090e130c16880c3118e23744718319203217f42df8eab029a2c5c1748db31f250c6600c82d101861d643af8e69015a1c3467b871903ba0ba40a680f722aa3aac6b880b3033606e407a8589005648fa174c019090e2c5c6ea8f891a962f3c81d831f0a1a0f9c171810106310a1e00c848701863c6c51a80f501ee00440a68b17163237547c48e2f179e40ec190831f0a1a0f9c080881b1c6a496a025c2d101de3efc01b819b009636341938ecf0157462c14c404b8032130c16880c30212239c1f7804b0a922c5c58a847f090a352c1ea8e83014f00643af876714021a4c32f8a3e803f0b441c7801f11ee13dc54d87c52322297c7df875706f20a8c21e87ff0fb63a94386802b205e264a00fc38f014e22bc220817b0156007c02f8ce91e660b3a055c8af02f611041c7813f11f2363433483270cae066c0cf821d0b12363c7ad8202803f006405388af078e12cc195848705a2030c055801f15c20a1c34689650f4e15244de8e27020603f44ea841f032240d2143c287083e12641d28488850f14341ff8bcf020637540a6401f8032007c37c89650abe1e9c5228cdd19be38bc7158fce803f00643b3875f090e0b44061869318962b5c5958b4102ea06d4286841f173a37ac1d2814d018a040c0e98ad51ad20a1c00f841305d230ec5cf401f90ce24dc12a801f1845104e69f8df11ed2216c51f8c7519bd0e9658b8b151b660f5417741b580321d7c3b38693090e2f2c5e78f891a963754190814d018a040c2488ad50bf609542e184128157006405388af078e12cc195848705a2030c47088db01562b844058b59203241f4000810304b22c740a640ab91b6238419580a7115e05ec22083c709660b4406181b50df225942af87a70156107c1d2810301fa064469f903510ce24dc4ea9264832300642af8b331a6e0644298845a874b00640a68b151632343c7178fcd0c4d02ae00c82d10656029c25988af078e11040bd81b50ece1d7c46d88e1090e030c28680ab1796202c2388f891a962d6419085fb0a6209620dac0190ece1d7c46d88e1090e030c1af8c4b1a7e24dc055841f173a282466a8cd1163e301c0a6861d0bf502ae00c893710ce1d9c3af848701860c0c28686f317962f245e78ea7038a17746ea8097031a09540da814c814f0e3c16883a500be029c31d8e9f1e6e1ee4119862f0fb5029e00c83a500d2018c195848705a2030c20d8299088211440ed8607064a11e405380ab02920ffc37c89650abe1e9c886862d0e2e12fc60885c51756001c596819087ff00647418499181612fc92e40ab80320cac303838f0ebe1d9c05586f912ca157c3d383ff0c5a189475485c323de11c21ffcc111c56297466f8f4a815700643b3875f00d2018c24382d1018615443498ad716822b540ea80fd088e143425f82871e3a37ac055852f10ce48a41298c09184902ae00c87670ebe112c5048cd519a202ac71583fe889700643b3875f13a228b45198bf31ed218ac42d8c151089111e00c8bcb1792352c5778d0f24520ffe1758f690c51029e00c832b0882181c20d8063090e0b4406188e1014e41f46058c0717a63344197c50d097e3f5a053c0190656110430388db11c2106c0348063090e0b4406180a70df2157c1ff84bf065e202c29788671ab23ad42d043ff80321be43b3875f06561104303841b090e0b44061850d06062f2c433859f1a9611c42fd40a780321d9c3af88db11c215441af8c4b0bf634fc6028c0710ce24dc52e8cd1014d) (ReplayFast.packedGroup 6 0x1a7410080b10f122c5c5b3814d0eea040c2ac92170a560af4819827311e60e023c4cf8907360c8481b84e310422c020b9c03b090e10a415580cf0b7616f42ae852b218205cc2868bcb17923e246a583d5063e050422387590a8e170438784911aee37c48b48a4113aa19420b9c0cf090e430421484b9097e0e6c58b8b67181e15640a4806700c205cc29785798c4e28ec3144173958237a490b8b211cc61a14190893b0b822dfc0b98af28ab3033c0a680c50206485c190900d057a2e0c42e8c091f96137e248844687373e246a59037063e111c1de870f0922137a155c0cf0986239c084850d17962f245e78f891b963754190835705560fba0fec92501f218d448981fd07361c8c3f280930af10e6e0fe839b0c6a244c2ac41fd8c6a07f448987230fbe12a470d8497115e1e240c4808920961f6c51a47df8e4612343fb808900fa1f6c7df87de83fb10a440986350f9600ec26188e7021214345e58bc91b66372c747835704f2244c39188190fee386c6f2817d03fa48d240cc7231226062491a87591fad205e6c685bb0ae65002409c0f908f618d4489881307361f942acc8ab0ab1204e3918913091a11ec3fb8189011201f4733904b1f7e07642e5822f03fe02dc0bd892f203d1fde07694010ffa067c31d81c302f607c422784051dfd1f96391809301da33a43da9401115e076c6d145598e46024c2ac47df8e461f5c37185cb115e1fb4117817b23e11f661f088ae8faf1c8c37185cb0e8e1fb43e6c23525ea1f6a3e5c6351536244c07c848c8f931c8c87c90d68f8f386c0ce8fd9056904e627b8fbf027201f40cd928c8e8f022473387db05f90ad60ce82b51bc915663da85bd0b76339c2ac83fe8be73a5452f8747109a17cc63486bb0b711f0e76782351e3646c23dac2990d0d1e7e24886248ecb327c349896513621d944d747998a761e4e2ad845a807718d401d47578852120c23e8e63242e2d7c16282bd10ba0a2a01dc03b12261e043a8caa721ad00ee31a803a8cbf067c0e1423f8fa605e411f46019ec6080c1048e6703ba3efc634921489af0edc26b457ba52e28d20c1c2a70a76312a01dc00d0f02060c07c87230ec604243c9803b029a030c067865f065212bc0be835321920304825807d03ba3a7c34d840b0af61bc201dc00d030603e43c087230332130c3b18a8700be00ec23d849b23521a1c64a841b24b900ee02f800d030603e43c087630e4606643c984c311b20424543803b085221bc1d9905f0e9601849be8c9504ea2b9c5e983550a1a0b7c22a8073091e0f1c30087511f7e066c4c481c68c030ca497a901e80e7120c92d403b8e46017c076878103321d8c300875100763efc077866503360a64673918b00aa1d5a01dc4c311b204248d4863d192a2b9c1ab835500760b8c039801101ea07647b280b3045e05f40cf819d0d363c1c27c479391b22a1c83641838f0203e40c180891cce1f6c3c584ad1aea22bc219478b83b23d9431c817b1cd5060e3918183095a35d424d88af0f13379434381ef0649060e39187810dc61d44457817b0306070a3a8c72301da0a1c0cd819f033a3efc3a881db03ba0f14678869a81db412c31c817d01d91e1e3ff877f82fa42ea3bec91f028221842a1477590d24c2a3b9d0bb0ffd1d8e33187628ed32a9c87047678fd2466a3b2c81712911d8e3918e688ec3198c39190da887715cc3784431803e2ab416890530cd210c40fdc43b089a363c0fd86a480334dbc00c4135826a0062080c1010031148629080188a7b14f400c440f881e00623afd38f0031081e10380188b03160400c45dd8bba006228fc51f00310ea61d48018854f0a9c00c41e383c600622f3c5e7003111de23b80188927124c00c407180e20062271c4e300311d768b380188417082c00c4021804200623adcf43003115462a880188dcf1b9c00c46c38d8600623abcff900311d46907801889fb13f400c41cd839a00623a5d3f900311d0e8b280188e7f520c00c4733a452006238bd12500311bae8a080188db73e5c00c46d5a9160062342d245003105b60b680188d073f2400c4673a7ae0062337cfa10031197e6cd80188cb73b9400c44d589aa0062327d3c10031191e9dc80188c7b4a1c00c462f9d060062308d0a5003118367a080188bff3a1c00c45fda0fa00622fdcae1003117a62f480188bf333b400c45578aae00622fbc685003117d634180188be71e2c00c45f19b9200622f7ce79003117b645d801881eb03d400c45eb986e00622ebce9b0031174e76e80188b9f3ab400c45c98be20062067c0cf0031171e2f780188b8b17cc00c45c38bea00622e0c767003114b629680188b3f1d8400c455b8b8200622a3c75f003114ee3ad80188193032400c45318b920062297c5c50031031e06380188a1f14bc00c44998b8e0062248c5c3003103460688018819b033400c44798a620062239c53b003111c63b2801888b717dc00c444b8bf20062223c5fb003110f62fe8018882735a400c43ff8ab600621d2c7a10e7e290a181c3d51f663df2176c85b11c21584a0c40538f021f143ff875705da33dc6ba83451975007e00c801f0f022a9c168830328de09743ff870d19ee10240ee82cf20de06f40d9822f250e4a2c029839b05b50c0e168801f154e0e3c2aa88af05db1e0412e87ff0e1a1024270425d8f021efc8258f7f0812))) (q (q (ReplayFast.packedGroup 6 0x106c4d641398ab604cc01d8015123e323452e8c891a1e322c6d98d4b0c6a1bcc03381410a561a842ac8c2f0d921b3c049800d1b1e04e449a8143156e3b0489a41439b1e08da09cc9ad141e106c23d80ed0e11005631a86f30266019c01d89a3002a04e43ac85470b8230bc36486cd0d960cc411b88d51236050c312423781261ed427581db19d21f143848e6b06c618243ed846b005a16e411b8903187104e6006843d1a96301c6458cd11236283c46c88d5090e13dc09c82f6802b268c099886110aa1bcc03380930076156c2488ebd198600542e086a10032050446a8c070f6a33442289084802b04cc430885509223af46618bb917ae202c5ac8b790a5e156c4d186350de6003403380930076175c36480150eb21ed422883fb170a0cc417a8489156e1ffc89a80ed19ce11ec05e89fa8913024c3da81db0f8a13bc11987090fb6182400889fb02710cc646c856d06610fee3798093182e0e3c3da845119d21d6464a8cd5123623543e289e50e12282423d8362802b04cc0068067012600ec3da8d8f08a2076c1fd8b1f170a005455b88d50ffe44d400c80ed19ce150c23d8538802b114401d81330f8a27942778233140e03dc668814d180e37140a080150ef90fee64a8cd51236281c46a89e4837724ec12d4067837604cc437891f191a2974006842900ce030c06780f907f626c44b086350877198c3918d8d065210eca0043fb80ce03e406780c303761bcc31a86631b1a0ca4a0092c11cce16d2033c00d085206ec099803b10de247c6468a5d192a36dc6458db31a9618d407c87630eb2050421e806707f6347c83c89b11272150c5eb8bdf17b612642448f0489331cec24c8a0d177225ac29443fb826621bc48f8c8b1a9606ec31a80f90ec61d6421e81410d4206ec01d81330c6a0034214886f123e32546db8c8b1a961d8c3ac814100ce0fec244c6c91b1d0fee61787030e7630c45ea875a837706ec00643378aa209fc2eb41bb807604cc31a886f123e323452e8c891a1e32545e98db719163e2421480f90376033c2438541066e497c18f850d0a8e170422c82ab07fa0fec4d882c3185e052436586cd0c4e18b4248852f11a219420ddc429007604cc31a886f123e32545e9872303762adc24487590ffe412c0be860108f6386c2868de50966130c03e8fbf0e8d122601d81330c6a06ec46a8ab7085221bc48f8c8d14ba32545e98ae7191636cc19b85b3091216dc68f9079136225944b189671e3e3f5c2eb852917be147a2dbc3370266235401d863510de247c6448d0f19161b54617870313a6156c2db8c308913030c194848d0e4604cc01d886f123e323452e869d1272412c89a89ad0912258445786f102f616b40e146d5828e1f522d9c0cd018e130c084850d0ba22dac23f93d0837718d439187c5037613dc24483370eb23fbc09c87d70e8e1f1a244c72301861d1c19487cc866f10a4099803b10de247c6468a5d192a36dc58f8c8b1a96050421e852f00ce018419b8ad51a3e41e45ef908c80c30184244406780ce007416243378d4214bc56a855117be1b3c2a18937135906ee214803b026618d4437891f191a29746448d0f021223642a081bb0a8e17042e2838f066e18ac4d886d70f6106ee2a080c7026600ec437891f192a2c7c084874b15ce23645b584290c6a323452e8c891a1e322c6a585b31a3e41e44d8893903761a442ad833708b620fc62f8542837724e408481bb0dd61b4c3d841bb927223640848f2d182606ec26e86d31e3916ce09988d9021232246878c8b00760cc42d9868f0ab61c0c3158c310e6e16de5ea851e8b6732246878c8b1b66352c01d81330ab20e3c22d89390922283c503847f0a5214422a0c133007621bc48f8c95163e04243a588d9085218d46468a5d1912343c6458d4b07de01842a08019087a156c2978ad517be156468f907921191566350838e8a8304cc01d886f123e325458f83ef00c204243a58ae711b22dac2148635191a29746448d0f17a6322c6a585470b820e3c68f91b920f2281428684b51cc62f6c6f4844b8a5e1b521c7cc2f06631b2c36684dc82e727444e985d48267003431a8913026602140b988f901f2363409f82398caa195c2b98577001e178468d940082e704cc0b9863512261f2c01487230126205a0fec7230a8105ce099803b03fa033c31a808504722f2c6a580f902e508e621484870a1a03e42598d8d0f8505ce48980851d9e1c8c6c687fd28021d642b992070b6616fc295844a826700ec0fe863512261f2c0b98331071e08e4099841b012644c431d85b705b504ce01d848702662f2c391803b090e033c04991310b7a14ac3ef41338a1a03e425987e50e46024c8988ce90f6a16f423385590fb64bd40168229026515661bb85591cd51f7e7c48d4b06420504121875905ae1ff42acc7bf0b6d0cc624380cf0052130c47381090e46024c89885bd0aba14ac198850d083618ec79b87b928010cc65e58bc91a96343c0a083310c590ae6067900d029a03140819216855736cc1cd82b90f1105ce3e581fd0076121c21482ab0c6a033c39180f9122605cc02f8e67012e15642868bcb17922f345e78f891a960f547ef8dd509c61dd40a6810315aa2f7c36a84910c3648da2acce6703b2025c04487db00be244c2468723085200ec24380cf096612e425f82331e161efc82587ed035e) (ReplayFast.packedGroup 6 0x2c694b931680533c646984015805200541b3403b9b863d3a00ac0150076298c014800d150603e40584029826600a400a863507b504ce014803b14c600545408a7f0e4206c4099948d18aa08ac1d784a301f213a437684d10ef6363c21f897d1de62dbc4478339252620344af422b8892374481583c10a4906c600a803b14fe1c84540802914c6139c0d88c608317109c2a1407d863e4d5421e4029807629cc53a807d005200543908a6714c608aa03ec03b14ea299c0c5403b8c6a005401d80f9065900ee31a803b00fa033c06180150e422a5c07c848d0dda363c19481ab1722076c2d683890d0d00ee00a83ed007600a431a83fb955a02c201dc3ed00fa033c00a863500750a4621c84450712386c457829087db01f406780cd0186005400683ed0052235c261891b192a32245738bd31a1e0f5420a8635028e10ec5b583570ba216cc13c853d020232a481a83fb09a910ee3938d4f1b1a198c194843b28024b044dd8e670c7510561f6802900fa033c06180150c6a1c8422680930652071a1f6c635089503fe393844d012603fc6e68dd105b60fb420a884f1ea9112e03e80cf0186005439080f90652112c27588af07124092225c7210e8e0b541c4836887f71e9c26343db8e422a341e7c7810ffe42ec4a680310d150e3e406890d28150d9e00a863501f2244c558407d8c6a01f2198ca3f0e6e291203ec0f900fa0054196caa30e421e043ff904b20a605f41e78e3f087216c46ba80ec84571e048c187fe8163244c8294089955a414a03ec635002a01f44898aad01f2414a03ec635002a1c8407c807d0f8a1bb47cf8d8f12fa067c37885ad0c76070c22281f11976267a03ec32d0662003446a891b192a322458f8ae717a6343c1ea806100fa042426183ef16d60d5c3a582af04f2143423f84850a5240d426a8be91a6e1e9c2b7852f0c5101f6196800d0662235448d8c95163e018464483d517a6322c7c480150e4203e41b38369011201f473387db03b20e3c3df904b1b1e05f410081c51f7e02c40ce822b076a405c1188376871f1c841b48e6703b2025c04487db1cd608cc11783c702f612cc0cf8ee308f612a41f484e30a1a27246f4841d12c2118c73143698d0e4e1c0e484eb2096190c51a4367883611141c488af03b60c941b386391b463b8a1b3c45111aa246c64a8bd31916352c7c4847b092e138c286925f206e0c8425f9035242e2f74225432d802a1c84198800d01f211340498369270e18ec0e3891b2096363c64a87090dde2b9c08484c306ae09cc16d82d907620cb41944363890e0c82198c635002a1c8433190d3239203e46c694010ae6067c96086f11cce26ec6f342378c0e35ec22286a483cb198c049882f102d06c607c87c50dda0f6c6c7843f159e3bcc0ed8367046500ee4898564802b00ec00a8a7d028a29e43f4414395aa2f7c5ff81430ba904de09b8b0c82871a3c2a389d30eb504ce54f8d4e802b03e400a40678cc620ba00ac015026600340338093007606c43ac854708e21c8c3b183690f6a246c2288c8b192a32246468f891b662f4c68783d514ba050c55b87ff0f1a1efc3dc80ed1e6e11ec20d850d1e9612fc1b18a2d21bd06c6099800d00ce024c01d81b10c6a1c8c3318761156e363411f865f280106c6099800d0076079448f8c8d14ba322c6d98f890c6a1c8c00a806701261ed42288331126e24ec0a18ab703623e3406e89b10836072431d914c836300ec09980670c6a00340f2891f19163e240a18093002a1c8c6d98c8d14ba0cc43da845106d232241ea8d0f1b8a14141d2823706c64e5a0a1c0930e461ed40ed800d0f8a13bc0a1899f23760bdc1198d8f019e121c31e83b10642080412181b105b90cc600689b3141e106c2438665038e0cbe7df832883cb18d4099800d00ce00ec42a833103ca26641b4891b191632546448db317a60f541c7832f074b14142a6438f8266003401d80670c6a0cc41b4891b191a297464a8bd31916352c0f2899901261c8c3da845110aa00543e2814305ee033c24386e707ce34ca1b4c8d911aa050a0f2c067012618d4391800d06621ed4228813310c2005401d81e51236322c6468db314ba283c50389af08f6121c24280ed06d20bde3da81db09de0bdc53291ba86c7019c09989650da61b5c26e8142866318d43918133001a019c049803b0836269433281c703ca246c6458db3141e11ec2438fbf0b95050e27b87230126050a0f2c6350e46019c049813311b2235427b81438f6a2b240a1401581f2005209cc8cb092218a200ac6f300ce024c00a80c3019e1ed41e181db092e339c1a981ff02f204e48d78ecf231606c46df4139802a030c03380930de61ed4067849707860d4c3ac845119d203340638133001a00ec31a82d50652363c25988af1976071c364810911b2106c48d8c8b192a32246468dc51a9636cc5738bd31a1e0f5452e81e506ae14342428139046e30bc2ac893908b626b424884011d5d08de2ad87a113a60e945da413990c2268c839943c802b019c0498635002a198c3798816802b18d4379813300ce00ec00a891f191632246a58d0f027210f422385470b82156461786c90d9a1b2c0a188d50c4904e6099800d0076005448f8c8d14ba32241ea8d0f0c6a1bcc03380930ab604e43ac85c1185e0e3c36486cb0d9e050c55b88d50ffe28f43dc89fd1e6e)) (q (ReplayFast.packedGroup 6 0x6c67318deb16be37a464f9425049e25220a4c50507a20c242474133802a35dc3109480820312fc4b3947f25be2912070c00d00c610a400a886d150e31cc07c8635008a1e0425786e31f7e066c01b806d0d7a36346bd860709660b3c1e383450a1a03840e181c5091e013c1f18457147e25844b192d70de22d8434d8be70d8e15c429585a4815b00345438de30029018e0068a87008a005443680ad01f20b4431a825d0f02014c46b84c300c624746458c951f122c7c5e9814d07de03dc034819b033e3efc20483b102020c84286824308360b7475081af1ec5040600a886d001a2a1c07c8635015a0b44022805311ae130c48e8c8907aa323452e8063192a2c7c1f780e104ba053407b806903363efc07d808b1c5e322c6a58509093a120c23e816d1a6e37ac403896308f2327c4d68d170281038620f8967135a31cc4d88a45147e1a8c39b8ba5188a1eba034c0ab064d014e548805280c700544368045150e247c64483d5192a2f4c573814900d2018c46b84c306aa03842d582e31a6e3314080925b093a1094286410192ce0cc428a40e1898600544368045150e0b4431a805f123e3254573814911ae0d549be8c8d14ba2f4c644806900c61e0412e8fbf03363cbc0f485f70ffa1bcc67b947f03ba0384286842506c215844b1836c81c3142422a84ff1a3902b60068a87008a005443680f905a202b431a804b01ee146a025c25d0f02012c7358ea1095a3dba056c01501f20b44022805f0c6a1e0412e804b027e1f6c2fb81790ffa1c3420482ce8097097473584ad02f60b3c6744045802a21b453c804b01f2003448f8c95191a36dc7178a5d015a030c06680cf009201b421482c3058a011482b905904ee14f45ab8ca922c61be44bc89ad126e06ea022c00d0c6a02b406180cf01f20ca400a886d14f2247c6468a5d009210a493d8c951b6e01b416282c3019a031c7178c891a1e322c6d98d4b00961f1427b8bbb072e08d42fb80f70ffa50043ac86c9008a143c070825b090a0dba070c01516a22d64560856304fe04e44054045802a169422d80450aa102b600a886d14f2003448f8c8d1c5e32545e98db7163e038404580ad00da10a4161905720b205341f7834701f61434078c16d0a3902b600a886d14f2003448f8c95163e038404580f917a6322c6a58f890c6a012c16880f1029a0fbc07b80fb020232ec1e38441064e066c7df848720760c7c1f39267206a496c5fe8479015a0502080c7c5072228d41198ea10e3203ce0ed87b481e303e400a82d10c6a012c02f82c902920054034805f01f20b44025800d0c6a29e4436891f192a2c7c070808b191a29746448d0f17a6322c7c4819b1f7e121c1b183b1063e0f9c12182dd05c6496c20d844108ea132c129927b03d2129c2a940e181f2003431a8a79002a21b448f8c951b6e2c7c02587c509ee038403684290586053413980f71cd628d4119823507820efc34a86970e3207640cd874127fe17a44fb85f7120e19643208a6081c303e402584f70c6a29e400a886d123e325458f87c505a203840a680f70e9239ac51a823308821c643bd81f31431038607c801505a2012c27b800d0c6a29e4436891f191a29747178c9517a6322c6d98d4b1f121f1402f806300d20a1c0cd819f1f7e363c2438363063e0b7c07085f70ffa1bcc26580f1083e3b645a882590a1e272c39985c101e611da078cd591362143412c845907fa4e82070c4f7120e181c09f82fb1d76077470a404b8266012a057c93b1cc502b62a380a78baa111a025ca79002a21b4006891f0c6a32546468b1f1b6e38bc07c88eb0bee029c03684290586012c301905720b209dc23f84850361012e00680a70852005431a80f911d617dc025822b1af604fc05685e7038a067c6c740ad99ee06dc1ad40a7802a003431a80f910da29e447585f7123e322c7c4804b05a2030c19380a70336067c7df8d8f06c60ec42f3824301c1029e00680a7083e03e4080801505a2030c4368a790c6a247c6468e2f19120f546458d4b1f12012c6c6813f064e066c0cf8fbf1b1e121c1b185e7063e090c37980ad19ee1c6428380f10e5628d41b285bf087a1ccc2e0825916a2373c6f690a912ca27544678a3e814f003407c801505a2030c4368a79123e323452e8c8907aa32545e98b1f1916352c31a804b18e602bc46b84c30116143423f8487090a029c7df862f03360c9a057c00d01f20054168886d14f218d448f8c9517a6012c115807b1d423efc05784870a1a12cc15182fb0bee1ad2115c01510da29e448f8c8d14ba49ec63980f90c6a32241ea804b0c763a7c6c78f370bce1ad439586f30bee43a45d282fb1192274462284b30f5e290a025c04b02672adc006404b81f2106c53c801510da003448f8c95191a2c7c6db8e2f14ba31cc31a804b00da0b0c099860320ae416413b847f090a136c0d8d03502da14f407d814c8267003400a891f192a36dc036841b058a0b0c6468e2f17a62c7c6458d4b02660f1c0bd83dd059e413c2f385f71b1e04fc8d984b30a1a11fc24381b1018e033473290510b4a2d440dcc50f04b506c63ac8015029a39ec0a0803f014611e4730404b81f2005416880c305321144220841b10da29e4006891f191a29746398c8907aa32545e981330986143424384850096235c053831903d104ce00a8607115e17dc82781b9072d) (q (ReplayFast.packedGroup 6 0x62409980f7029a2c646ea8027023d04ce6c68235231608bc27c81dd080a33dc34d820f03e239a2013c47f090a29c4214801510e601b47ef8e2f14ba0b1416190591ca631cc13b85291cc62fa45aa85710b4a143c0994001803e014c21480f9005a00540c8802714c62a9c54d814f0376062482580010186051c0f48c11179a333c28684b3097e12e40dc8397205a0b543ed90090d361b241b585790aba158c378853d0816443c81a4001805a03e40dd8189029e009c54d8aa714c6064400f800100a5062638c817d0312070a0ddc19b065d053e07c8607095206ea013c02d1bba007c07c82072096009c47b84f714be0dfc0dc8d5f0fb605e407793fd06520b5467b869b25ea27dc62e84951f71009e07c802d040e412c0a78191003e014c2148a711abe08fc0618147065207a45e68ccf0a1a12cc25f8397226a009c3ff41e9819a031c00a887300da3f7c7178a5d058631cc0f491db0b4a170c2e4839f1e42236c4708cd106be38ac3d0862683d30edc1dd81e8847f00b407c801f1abe014c5388207029e0644000c429002a01b4000822b979a2c64286814d096603dc0dc42078e321dec0be81890ffe379470d80ec8373412c51a400194e210a400a887300da3f7c52e82c5058631cc93d8001037224ec1268337040e158c0818061162a37546878bcf0af21432103c87314e210a452e927b18e650945ad8ba30a8e0ba20dcc001036e00544398a710852297493d8c7300da3f7c16182c51c5e06e4002806103d2375425c811f979e1432000c1b7002a21cc538842914ba49ec639806d1fbe0b0c1628e2f0002000c23c883905162d6c1748547023d06e600a855103a203f48ed8d370b4a2d5c0dc41d1802a053458a8dd51a1e2f3c28684b90af2398c2b09284836f00544398a710852297493d8c7300da3f7c1618967097e09f44d6850d126e2f245e78bf307aa37545208a3f0c4605320c8c02d003e014c214801510e601b407c847b0a1606dc5538a9b090a11fc0c881bb81f2014c00f802d037600520dbc47b01f200b40db802d01f2053c029850b08f6007c214801510e601b46af848508fe06460c880c3018e03340a386e30eb2363c36481e9182233746028ccf03a214a481a8e6316662ca429e8b7516aa06540b8856305e2081c1628b6516da47a4571827f0b4a143c240880a840f0054439806d04b6143c49b85a5140e2fb45ce86ff0d6107460a3847f090a142c214801510e601b44b381d10ac609ec1618b6d1ba636dc5718cb505da16944d685c9074a189c46d87a106bd074606680c7002a21cc03680f90a7a37a45ab8b27167a05c40e88207058a2d9c6e98cb524f626b42a8822b1e09081e00a825b0a1e24dc22d89ad0aa251ec65741e9802a21cc0368fdf1c5e297416282c320a22d4412d850f126e16944d6896723b50646282850b0852005403680f9090a11fc0f48cdd180a2c64030814d01fa081c2949035167e064469b81d108f217ac2238c4b1e3a124437f85c10aea196c405420781fa00544b3820708f2111c30e861b1489081e4b3801510e603e469b8de916ae2cf40e8820716ce374c65a8c7324f626b42a88f05140a08ae4ff87a1176d081e00a887300da0b14161825b04fa17f428785c10a8e3b2c78241e988fe1214282850b08520054439806d1fbe38bc52e82c318e649ec0f48529206a398c5ce869316be081c08180fd051634dc23c8838840f151c2ad87a1029a00cc58b8b1511b6238429083d5223d07a6285801510e610a452e8c7300da3f7c161850512ce09f44d68a0513fe17bc6058c01163e0f540a683a50c4629020ddc8f9027e36346bd86690caa0b3c3fb832b1c3a227c10341b791ee13dc2708d5f1fde363c62e93e082db17242d2414f9bba418a029c02d029d007e07c802d002a0b440b6801f14fa29c4029416d81f200b41464149953651ba099c47904b5040652089ff135d03862c98446815b0e4c27388f70a4e17346fe849f0946102c2038df914b2225c85640459cc61b9c75e402d808a00b406180cf095e003405680f90c6a1e0406082090dc607640ed817902f60ecc80f830d101e09bc15040ad805a030c00a80f905a100b602280150c6a03e43c0802d15220664475870d19ee17dc0ee89e9047e0804031c4090c3100b6031800d005a0ecc02286350f0203e4214801500da2a1c43686031c4211ec26d8c95191a2c7c6db8e2f029a022c162905720b203dc07d824307a205b424e903508a202b406082a121023622056cd8d1f7e03bc0cd87c3045e13e40ee81ed080a33dc50c402d808a18d43c080f9005a13dc0cc84e123ca0e5a016c01500c601b4016814d1e46324c056402d808a003431a878101f2018c214801500da2a1c43680e1214232546448c8d1b6e2f4c1ea8a5d05860b14888803f005a17dc07e80f511aa040207ac4290eae485c25c850c805b03dc3c08d8d1af6181c73083c1077e12b404b8353059e080c01080f525ea056410e802d07c61b1c51a40e181ee011431a878101f212bc371878b1f7e066c07088c711aa36346bd8607059e0d140e1804f0cb2228c2f440e1801a018c214801500da21b40568c951b6e0b141618c8d14ba38bc64483d517a603e431a80450f0212bc3718fbf006e2a1c07085f701fa040409981490a1a12cc25c84e1246a1a740d8c1b104960f5c69b8b612849) (ReplayFast.packedGroup 6 0x1d640dd81090296005404a8b17162a352c6e5865b16d60d5c13c8044828f22bc7358eff0fb6076c97e40fb90be21ac44e40cd8b82151c349402d829603e4000872501de03ec0dd81b5036200b464a8b1f012a030c0e880cd001a2a040168c9517a619ec64483d515ce005400084c311ae180c0a381351c6e031c1aa827904ee2754973895b147e328c3698976812b000407c87250362003400a806d07de05346c692c101ee0644117918b197607741c484f902b240240e28411012a05f40278fb481f703bc000872501f2052c006847b037606c40da848508fe03ec06181b703a3077c65d82d5078906de0168c9515ce030c00683b3002a21c403684c311ae286c0a38275018d06d6000872501f2005455187810bcd03ee00080f90e4a06c400a8871001a01b4540802d192a322464685090a0a2c7c6db8ae707aa38bc161905709b6022c0a68275069603dc07d85290a3a06445f48d3719764dec01340ef80021c9407c81bb036222bc0c887db201203bc14841b1888a40920c8c0010e4a03e40dc8f0b02fa076c98a418980021c9407c8d7b0c0e11140e2414b801a005407c8049000219747df414594d610c209fc3cb05c210b2099caa30f021c943ff844d2235047e18f843d0dce0c12063c0c7077a40d45b9887d0a7903d600a865b008a42cc89140ad888a35b2016c00d067a0052012c725152e3ddc4e6894b0d7d007e0cd8665038207b435c91af045d000631a80f9005a005400f806d10e6000406780250f8a2a6c056800d085203d43c08383033219a4379810907de2c5458c8d0f1fbe38bc3ba81332656169c2968cf70e561ec43758f6881eb007c0068429015a009400080cf002a21cc03680f9005a0514029814b029102b6016802501f223dc27b80ad171a1e0467b8198815b007c01680f90002009405684291536033c00a806d028a121c07a822b0e321dec7f740f5803e000400a806d005a03e401280ad0852033c2438873201a091c0a2814920b623dc54d84f706fe273c3e28a5f12c23f7c7178a5d058604cc93d89b1066e1bcc7f787591de210f2056ca9b0159009600f8001019e0054439806d005a0094006842914e2130c0298aa728de042447383ef23b22c5458c8dcb1fbe1dd47c34053890e403482d850d048a2f2c5e68f891fbe499c81d8dee804b007c000801510e601b409f842914e206240c88025179a2c6428684bf09720ae2013c4790b4900960c880250002007c09f8429002a01b4538878101f206240168aa7019e21cc7ef8e2f058a1dd495f82c30266091c0da80270ffe1e34825869d066e047c08180fd01ea06c469b8bc909722d841ea91690515009e00a806d004e014c29791da836b007c000801500da21cc09f84291fbe0b0c52e8a71004a1e040168aa701f20fcca3f8d750de603b20c8c02500021e0407c802d154e11ec0768cf709c20d1445740ed81da1ffa0c4c02d004a03e433485de827f00b40128aa701f20e4c2729114804b007c00080cf002a21cc03680f9028a00940068429090e403409f8bcd1632143403080c5097e12e490b413f803e000400a806d001a10a40678873090e4034122824720b6009407c81451fbe38bc52e81b7058604cc93d8337027e05340e8811f162a158c02187a11a1e16942378628827f007c0128e2f026600340008487019e06dc7ef801500da10a4439900d01f2051408180fd05d206d407a411f802a05340e88b150ac619da076d04b02fa03b43718f650041014e00a806d0de6009c88091db01fa0742012c0f9028a000400f80cf002a21cc036802d11f204fc6c686690cae19542ae85bf004a10a424380271cd24ffc3ac81b9087a12cc92e8c0a804f005437987190b4e38bc115402591f219a46c6813f0caa0e4c2729127267222648b64001805a357c07c8027019a030c01680251536000400f805308520054439806d14fa047c0c481bb11d6081c0a78fef226a1d640d581d903e2070c766857b096632ec28683c717962f346d98fdf13960b14161825b04ee14f45ab414f83760e5c902814e8313000401680f9004a009c08f80c3153611ec0dd88eb040e053c7f79135035607640ed81f1038a070c766857b19760f7c49881a6829f1fd43968cf6823f2a6c3e286691b86413c4008d8f0dc21b7c44a8e48804f00b46af811f0002014c00a801f00da009c1f78dd5179e00b40128a9b01f21f142148a7d0a1a06ec10384b303720e5c77f8fef03b207c476681c2823f00b408f8d5e82670054439806d0df2157c2d3411f803e0004029801500da21cc214802707de2c647ef82c304ee394c1628a5d1c5e2c5c6a5802d004a2a6c07c8a7d08fe18142fe86f30eb23fba013c02d02920096000801f00a610a400a887300da00b453884c3004a0424473910d1f5a09e413a8277004e031c0668de9023e14345e58bcd1b6629746af927b1fae151c782411f803e000400a887300a60094084806d098610a44738fad04ee009c29e8275005a14746af4027802a21cc084806d098610a44738fad04ea29c488683ef00662c5458c8dd51b963f7c52e8bcf06aa0b14286845507a240d4247927b1895009607c8053000200b46c68669004e030c0dd946f031204cc767817927fa33dc73481072012009412b81db03ee24bc0d34027805a19a407c8015003e01b4029842914e2000426181bb0bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1214284927b0a6e259c1d289ac8117000407480090966039a036c41f084a0bba004c4c9001101866ac80dd0201015e46e9232809312147eb40098002003426280090d020e840748a5b1cbe03dc02f8049228a029483d8dab0102025c05b80b50f5a239c2148873221a3eb413c827700aa11ec2868bc9179a343c7ef8a5d0dd601c4162927b18e1015600080e923da407a025c00101d236240ff82090ede516a024c001001203a40478e5e801300342628ab7006621b400488d7122a32546448ae71a1e0f5400587ad022e042c32491690dd64ddc71b853512ce45242218289008b2d745b9400b800219ac86940098002003455b803310da03a4262802d0f5a235448a8c8b191232346d983d5060638bc52e8a43148a27444e989d512ce3cc40048efb18962e742ee851d099609344e586f30cc21d643ff800b02f24fc43a7830e8013000407486ff24f60ea40044033800219f40478057170100b600080e9070e0082011c001070e000433e801501b6008c84c4021800204c43358166802b000433e9160800318d407c80010e4a005437781df1b1e067c0d88cbb15920f1200ac0f9000201241808aad002a0114036800d005a033c01084c307de04244738b17162a2c642a480331f12372c6878e2f0e2e38345b585d106aa0d5c41c82e505c6485c1b187810e721e348258eb30e7e1a740be8e3f0aa2205400885568043000402480f9155a1c94016804b0e7203b4010904b1aea253402a404b8002012407c80890e4a1fac6c7819f0362051a010c00100922ab4022872501f200b400a8739209605f40258369094a387410f8020809703e40008049155a1ce4825869d0f1a00b439280ed009602241808015008a01b4067841b0712367c82d845108ce022c04a8b7f17063f7c791814d018a018407b9217057a09cc1bb892b0701025601680f9000201241808045001a033c1b190371bd6025446d88e11015025607c800100920c0400a804500da00b40678095242e040c2b18ad2812b03e4000804906020054022806d005a033c38780fd1d65022e000838908a201140258015005a033c006806d0836416c53580f900920c041db84bf0a1a2f2c5e78f891b66375418f84e3018a01846f48d3719362ddc4a392d505e9012e0008049155a1c9401680f9001a11ec243878101d90126000872501f200540248a970dde3e7c2fb877b1b1e067c356897d036218cc0584049802a0114438802d00da00340678a751b32322c64a81b51f122c7c6db8bd3090e40dc0a6925f0132012481d9267011619ec1334049801a00b400a804514ea06d42438d9919163e24067806d192a2c7c0a6809924be0c7c1b18db31a9603e400080490eb2363c73d875d141a1b2411b855b0c3a14b44624049801a0054022802d14ea02540da84871b32322c7c480cf00da325458f814d013203dc18f82df09c6497c81b8db3076a000439280f900921fcc2fb8e6b1af606241e0844503361a1c2f28e1d043a00860108200809300340168487008a000439280cf01f239a491a80610d3a37a469b8c9b16ee251c5f78a08808b000439280f9001a0054024844d1b0a01143e286ef24621a946c7404581f200042268725009601141f8404b801a012c26180f900021134392802d002a012432e91eb019e0ec453a81b511ae121c48d8341191636341938f1b1f12067c0ce83631b1e13e4121846527f60b72025c00d002a03e40248001089a1c9432e91eb016636140fd809500961fe43f985f70f160b34326823709e20fa40638659120a2b6a063c001002a162442689c88097031c006802d01f200043928015009211346c2804b03f629d41b4805f019e0cac8d488d50a0e322c64a8c891a962c7c1ea814d01de186c73d8d7681df04d45218a4513aa0fe421640c7805a003400a80f9009200040fd80950e4a11346c2804b090e29d432e91eb0166031c3fc87f30bee1e2c166864d046e12cc1f283e90a1a2f3c6e2891b118e19644e4884d2079031e006802d01f200043928015009211346c2804b090e07ec53a836900be19748f58097019e0cac8d488d5191632546448c8d1f12352c6d98b1f17a6343c1b1831f029a143422c8103096612fc15181b91aee1a740638e6304a60f5c12885cf141234dc4e88a2d16c21b642ed40c7802a2dd46f482f508f2137a04ac0010e4a03e400a88eb0bce17dc11b8d8e80ab373420589c2808b03e40068145002900b607c800d000200540a5802d155a03bc39283010376081c6af904b0e721d6402a84c314d6011414d809501ea031c286841b038e071470e81f11d9a08ba063c00d14d6130c0848bcb179236cc6e58d45018d03d604a80c307e6386c0ac4095805a0004556872501f2357c006805514d60a6c02280ef0602239c261820720961ce43ac9135037606c4084814b012a2c5c58a8dd51a9636cc6e58bcf16d61434920841b01ea36bc6d6405581f20004392802d155a081c89a81bb03620c0400a8cbb1de62e440dc88ef00aa161a022c0010e4a00b455680f91abe003423f848508f6081c89a86c901de0c040848015029601b4261804501860564063851d171e2ccc29e819504ee158c576415981f200b40008725037606c4044814b07e60f140ed82d503fe11b40bc8931203d011607780f9005a000418088e7001a130c5568d5f08fe1214103904b0e72) (ReplayFast.packedGroup 6 0x11c47c68239192a2f4c6db8d4b1f120b142868245097e015211cc701085243a20a1c12f03120c141d68d7b011e0c042bb819b0386017438e835d1a8104962648085828e0024092829b009a050c0068487098610a42868bcb17922f346d983d514ba0214439927b18e6078c1c985471746312c62187af0b0502166c6812f034e12341828929010a08e214dc1251b1a04bc0d3800d11d62adc392940106560a6a092c1a7028e00240068487098a04940268143085214345e58bc9179a3e246d983d514ba0dec43981e324f631cc1c987590a8e312c2c1878d0ffa1bcc4d890e912ce499c1b5924a872721cc52e8c7324f63f7c5068a0f1e4227444e98bf31e6209d482c8cfb11c6165c614437b811e28921a5c24b034e052c0da85770d06203c36d4143834e2ab4823404f801236cc50689d1028e3e242718d4b018606d418f843d006e0b8c0a1404d834e04b408c88f9071a008406c81b5009a013c1bd8fc31132194a092c00d028e00240d3834b075a0e340fb80d902490d2e00684c50012121c0a381a700162adc392834b191632547c48d4b1b662f4c286841b084610741c980550eb21ff480087bb02fa4e1c7088da503ee0f0c2588f6480ab00242438a0d141e3e344e989d5206a37b45fe8c9700fa032402a43938e4a023c22e434b834e3664047834b0b750e1e18f843d015219421c2c40f087a006445484791a6d0dfe12c8b5316e5051e1ca8147067f059c0a68386828f00341cb84c3072a04bc0a3847106fe0f3455d8c8b192a36cc5e98a0d0a1a05644ea841b026a0e4c00f8189070a4e1c19f842d235e28d428c929907e607740d984f908ca07fa1c2c4c3079a32545e9850d026a11c46458db3141a275450788d710da0f9c4e58939231e0e121cbc395025e02340ac81b5003e066c14c844103b603521cac4c9028f00341bf81a7028e0cc4261838702b205341e68c9517a614341c9c41b025e052c00fc01f03690e1e097838d00f60c1a0a3c1a7070e05341c6807b1d4206d4092c125028d0e36030808b025606d21c3c009001a0cc426281a706fe0f3446b8c8b192a32247c48ae717a60f54286800b02b204d455b8293085a03bc1fb82131c6d0cc60d3815300420cc403d81b4870b2454a2e8efa86ff00241b7c4870019002600480e486db03a40a3436983d2031407b809b0a6a097c16f871b08f63622132c1910126018201cc84108020992000c00100710d9e0008e4085270004149436580020e121b0c0011c6507ae00081ea8123000404840a5800202921a5c001236d0d06000873c867b00043304339800216ba199c0010a7d046e000811a866300044e040e580020392197c00106650cb6000860a8653000464843278002145a18cc00122a50c3e0008ec8861b0004a06430980024fc2183c0011ded01e60008078860b00046b5430180024fb217dc00127dd0bc60008d2285db00041fa42e980024e0216ac00126050b460008678859b00047a242c980022e0215cc00123110a8e000938a85430004984429b80024c4214ac00121d50a460009384851b0004987428b80024e7a13fc001155d09ee000938c84f30004976425d80024e5212bc00124f109460009388849f00045e1424d80024d7a125c0011ef5090600084aa847f000489542378002453a115c00120f5083e00090f0841b000459142078002334a095c001025504a6000812883f7000471d412f800204ba093c001024d026e000809a80eb000403a40e38002038a0fbc00108c103a600080e883d300041cc41d180020e1a0dbc0010745023e000808e82ab00040aa415b8002056a0dac0011e75069e000866a8323000433e41898002199a0b5c0010d0105a6000867e82cf000433641578002055a0aec00102b905960008d8a82c70004280408d800202320afc0011c8505660008daa82a700041c6414d80020e9a0a5c00102c9051e0008166828b00044ca412580020492098c0011a2904b60008394824300041d0411d80022e1a08cc0010261042e000812c8213000471c410380020f62080c00116f903f6000820c81a7000406940f98002048207ac001048103b6000815281cf00040af40d98002036206dc0010239033e00081188103000404040c58002058a045c00102d10186000816a80ab175422d850f002f14b44a3400980020034004808b08e20314199870100aa130c5e1879b11ce1f9c6278c4d18a236cc1ea830314ba0f2402b8eeb25ce259c78f8a0f0f3645a44e9835f1a961c0455c8471090a01845ce85ef002e4982062c001001203a40458471001a015446b891b191632546448c931b8a36cc5e983d502ee0124063870110da1f9c33a87970f2224e434980c507ce3c82062c3a512ce14a2024c4c308e21e6c1e480c522d2259c02440c78002023c7f240c588e21e6c1e48eeb054e264414a4055800200240748387025a058c0738ec908c2020445782f903b212a402a408b80020024045868107422c8a04ac00101d207fc0ed81a68117003404584c300122adc46b80b710da245c6458c95191236cc5e983d5012a14341f3842505de0c0c0054095801a00240458ab7016e130c04a800a816f000433e848c811700040748009001a0e1c0968015005a296c46a886d122a322c6448db307aa022c181809500da23544368306812b2354436891519120c0c6468a5d07aa)) (q (ReplayFast.packedGroup 6 0x16742cd8337866e0b0a1bfc06d01fe1bec37a800d00120dac23884871816301c5c28cd1206e4fa21b5c15306d6063c226837f06e202321bfc4c900d9063e002806d0f3611c407f8009001a121c38087e7189e31346a58db307aa283450789cb250645a449c8fd71a7e2fcc7be818f081e17f21b5c153001a12cc12e84c5097e0d841b5844d06e343340da436b800a01b43cd847101fe002400684870e021f9c6278c4d1b663c843648f7d031a08b2036c06d02d604b4107835d836a04a411b4325897e1ca2036c00d00120c9400280ff090e23546cc8c8b192a32245e983d500da0cac1b587590b82151c1ae850d01ea108c20e8b47172a2e8c4ea87a714850d760858725096612e41ae81b90d8a254c0808e6b03ee070c0cd821f0612003a1b5c32501fe01b41958009001a366464a8bd3191636cc0028487141a283c4ea893506ba143407a8423083a2d3481a435d82161c9424384b3097e06e43bd817d0d8e040429581f707361ba40e180c30c1d0cae004800d1b3232241ea8d0f192a2f4c6458f89000a235424384c50f5a14345218711084610744ea86730ac6044c316406d801200346cc8c8d14ba32545e98c8b1b6621c4243842900da31cc28684bf1e4203345a780f4864b0c940b5818a864b00240068487000a235448d8c9519122f4c1ea83250b820a1c26287ad0a1a290c522813501de107c1b8428782b202340da819b1e5e22bc143406d800a2354004800d123632241ea8c8b1b66121c26293af00da035a192c00511aa0024006891b19120f5464a8bd3191636cc07f8487141a283c4ea824101860c3c046825d0f5a1434522899d01dd0906243891b191636cc5078d4b1f12196c00c8363023e11e41eb837e8317054c12080d9036a3a84094808a81ff0cac264808f021603fc0968169011503fe19584710012003424380ff000a1324085808f0f362aec46a891b0316322c6448c93018636cc1ea8177141e3a743f389350de61a8c1ae87070d921b3c93e8bad09661ba4999821f04020c946e6435d801200342438471191636cc5078a0d192605dc64a8bd3000a1e6c21489910a1a12fc78f40ff865600340a980ff02d22da207fc09302a60014195879b08e2002400684871576235448d823d1916324c08585f91f12352c6d981770ebe03fc1b18991054e3e6c00e849286570cac096801486570034004832b0322121c00288d51236322c64a8c8917a60f541ae8721011e0dac0c587590b8235dc1c9850d148610744ea87888727121c25f84b90f11062e00288d5001a002448d8c8b1b66352c7c48487141a283c4ea818a86d7002400684870cde09740a2850d02f231e20c5c4e324be006408f86ab0315033e8e080ce86bb00140068009065606442438429156e21bc06b848c8657054c00a42ed8836054c0c88723041e3614027429b82d2051a11cc50f04921a120b9c0c905c60c7a0a3c07901f2026c73380e300c1028e0048471141a27445078e9d000a239c3cd89cb1276051c49c80d11ed23bec051862c828f0014473879b08e21d7c32d84790a5a3bec2ff80a3899e045426a409992661844488408581c6026a03ec25923aa150a027c1910126022a00bc10d0c5500560c8801500f2038c0a24005828e00240428471000a0034243804f099201540518423083a05440d080411b66283400b86f50df62e7200bc00d028e028c211841d001202142388487009e0014264805502a206840208db3141a27546f58c9f17fe40d45078f8909c6352c03e84c3002e2fd47178ae718a21f9c9938a2f0a5a25047c3845b013205ca00bc20b002e16a2020c07d098600242438b6717122fb46278cdb047233545c280410dea1bec3f18b9d00ae15fc0e78f0f194632a42078bf704ee47da020c00909c611c43f385a90b4e1e5c3c8852d0e2e1a4c04c804115a908e662784711d3a28344ea8deb206a08e437a87e3166908e66278bed0fce16a429693268343002442f886b056e45d45068cd5170a437418d40a3801a00140a3808508e2002424384c900aa130c097804f02ce14345e58bd11f12352c6d981771d3a28344e880a300a604943cb86f50fcd014e243850d17963e242718bcd1fbe014c064921e824b017c032866f063e05041718412814700240428471001a121c5e58db3141a274474e81471f12138c5e881771792372c6a5800509920154261804f10be21ac69f80a30fce1bd497840a390d6217c69f8bfd0f2e28bc1af8f8708b6028c2ea407d8986002424384710e0210a4439850d1aa62f2c5e689371b660e4a02ac167025a083c17680d903ed013e04280050992031c06c804f0e4e15f2027c009028e02142388005001a121c26480c7025e0ccc2618429009e3672002c08508e2051c0048125001a121c0a188711b32322c64a8d4b1b6636dc5738bd31d3a28347c689d500aa235c301867b0986108c0a88deb206a0e145ff800504ee17541608351062610f202ac147010a00340048125028621c46cc8c8d14ba121c6458db31d3a11c47c68239141a27545078f8909c6324c0bb8c9517a6352c03e80c90656143414d84bf1466019402a87e715aa25140d0432b828e02140068009024a050c4388d99191a29742438c8b1b663a742388f8d0472352c7c48423083a015214dc147010a00340048125028621c46cc8c8d14ba121c6458db31d3a) (ReplayFast.packedGroup 6 0x534030808b18da06d2048c135001a01b4261800511ce00242438c8b191236cc1ea830305dd01f60068009090e01b4261850d000a239c20f82d107ee02640da8e37022e1972027c19100ae151c2e08009001a01b4261800511ce121c08d8f89009e2f245e78d0f07aa37141e6814d013209940a380c3036a1eb433893af064200dc89c82550aa1013e03e811b1f12024c0c880570012003403684c3000a239c243850d009e04d448d8c9519122b9c1ea82931bd603343d38a4512ca10b203ec191000a01b4473800900fa2f245e783d51b8a0f340a68099028e259c3d6922280fb024c004800d00da130c243850d07ce0b4420d80910e4206d402c81c680af0024006806d09860014473848700fa03fc09280571f1236cc2718173141a283c4e889d5031e2f245e68dcb1fbe17443398ad5242e04d44a180fb1e5a0afa0c7c009001a121c02b8db3141a27540368f8902e6049407f800500fa130c473850d08524834211867304ee158c08a85d11c6e2e3c0b58aad182a200c3c6862c80af049407f800500fa0024006806d0986239c2438b6717122f2c6078c8b19b6174428683cd08524834211815102d62ab40d088030f1a015c97384d50006034411c8266824b03fc002807d0012003403684c311ce121c1db841d0cf609d43018bcb17922f340b58f891a9636cc6e58fdf09c605cc5068a0f0ba23a3c4e889d31bd234dc56a80f7193603ec45682bf024a09243468303128d03fe002800d00da130c004848701fe36cc18981d717922f3c1ea8dc5031e0f3404c41d7801201f407f8f891a9600342438db3141e28344e981d701a20c4c4ea806d02e60014261850d026a398c6f48115085a0014006806d0986239c0048487221a3c820ebc009001a121c19083d703ad0c4e004800d090e03fc6d98a0d13a6283c6a58f89000a01f403684c311ce0edc0eb80c305a22f245e783d51b8a0f340b58099061a272c49c87ad1df50b461f98009001a01b4261800511ce121c28683e708360fdc04c81590e4a38dc9c38ce9038e03dc08b81b9078a11942e541d780120034243806d02e6001426188e70642196c0a084790a5a09645a88b551b9e2b0464d8115221a251a07fc00500fa0024006806d0986121c5e58c8b19b603fc28683cd026a05ac0a68099031e33546688159170a301c03080c30012003403684870c9637b45a885fb0642050423c8258813305340b58aad0131073e0c88009001a01b42618487000a143420d8429241a2ab4047833905a2071c71488030c1a1b9402c858a831f3c847eb87a722d1013e004806d03220534049800d0986121c286841b009e01843918d8480fb0644004800d00da130c00288e7090e01f405d8f891a9636cc0b98a0d141e274c4ea818f023e030c0e7850d08364834211808f038e072433983bd031a05e408a85d116760b545c781d70f5a2d0c10c41cf80120034243806d01763e240b984e3098600144738bc9179e372c6e285d1079a19cc49d89430fde0fea08fc4e3206e431408f418f80120034243807d017636cc507806d1f1205cc2718d4b0322130c00288e7083a19ec13a8bc9179a372c7ef85d11d1e0d4456080f717ae047c06183130296017c15e411f828234e4a4240bb83220024006806d0986121c5e58c8b0a1a0f3420d8429241a2ab419c808f0b7a07247bb8e29105636ea03ec1910012003403684c3000a239c243809300fa046c7c48d4b1b66283450789d113aa007406180d10296099407b814d1c6e246c64a8c8915ce2f4c68785350a1a0c4c09a864f1bd64524142880b0c5a25043d38b9c803b02ec00e411b81260024006806d09860014473848717122f2c645850d079a106c0a6804f05b603dc3c2407d81260644004800d00da130c00288e7090e0edc07f8f891a9636cc507801d018609940a5814d01ee246c71b8c9507ee497200ec3210282207c355801d00f903fe004800d00da130c2438bcb191614341f383cd0836046a036c009001a121c00280ff00da11c43cd836b072e063c08f80c906fe073c7c48db31d3a283450789d113aa0e4c28684231bd6398c3398c9f16ea0bd418d8249056e251c34686fb166a38c4880439380120034243806d08e2073c6d98a0d06fe047c00280ff0992042c3cd8bcf17a237140bb91a90fce04b437a86fb0bf22e740d783c7115d073e1bf8397031e0034004836b000a01b43cd847101fe121c5e58c4f19b614343f3928308461bd437d8b9d141a073c2bf8a4119a2329c75e8fb7180e143c3c9437f8012047c0648397031e00341b5800500da1e6c23880ff090e0edc1dd841d0a1a2f2c5e48bd11f1236cc1ea81771d3a283c94187e70dea1bec6e78b35192e2de44a382f522ed047e1cb818f001a00241b5806d08e2001407f8487023e0dfc6d98d4507290dfe0048005001a03fc036836b072e063c08f879b08e2313c66d83930fce108c37a86fb06fe2e742bf85ee823f11c424383bb083a14345e58f891a9636cc08f875f141e2dcc2968c1b27b50e5e036800501fe0024264810b09660e5c06181af021219bc2fa812c835f07dc04081d9065208cc0cf81af266604021cbc00d097212fc004836b00da11c40028487072a141c1c943959f12352c81b9435023d0e4e004836b001a03fc002848700da11c411c879b16ce313c3f386f50df60dfc3af843d08f2))) (q (q (ReplayFast.packedGroup 6 0x13243c08067123632546448c8d15ce2f4c1ea8e2f14ba01243c687ad0f561e941098133034e38dc8af85ab10da1ff4379947f023610941de80991982144a08dc50d1362120c04c4049800e1324002864912c2046c003800d008a1324033864911ae246c64483d5192a2b9c6458d4b1f12056426993af1df2259c0248509084a26840c7811701de14d20c7c00711ae246c64a8ae719163e240ac81a701820b84745831f01ee19ba060c96710da001c46b891b191a38bc64483d5192a2b9c81a809915f62f9c2d5937b1a02000600085a6809319244b388d7123632241ea84d31df24ebc4368a431a1e32545e98ae71916352c646800509921e04286848308fa03ec24e81a717ce4dec02486f30dfe1ff48e48c4b0f761cc4a398037070901264b38deb1c5e02644ee804880cf011400388d709a600143c08723032204c43fe878d00ce045c8d486491c6e322c64a8c8912c6259c4b28ae71a1e16ac00b937700e245249e28eb722fa218412a893d08e6208a022c159000e235c00684d3000a07a407484af01ca031407b80c110da24749be8c9519122b9c68783d506aa0b7c6c4877104be20c412587ad002e4ddc775816f0c92158c22f89670512011417940c1801a08f407481e904c9020e0d3822a80ff15dc7df4007800a054c003807f01821d9c2aa8083021622bc0ac810906323c2c93586b681ab05640a9809304c60b6a049c15305f643340da833c80ff001c0a980050106042c0c580c10bea024c0848319036a3cbc06a807f03e607d493f40c1800a020c085815302b2042418c81b5003e3cbc21b80d4814700146f587648107132400340098ab61d52003c153000a001c0b58768800f0014003800902a60cc446a91a9192a32245e983d501462a8c0c7810b1562073c28687810342075c3c687ff0b0a358438588af09e207742568645018222240ae808283af00145518a4512c247ea0e7c18f021600140518aa3066246a464483d511aa002423d878103423b544e78889148628fc14e878d12c208cc10187d9138906863c0810b1546253c4a688af209616120c7c33111aa002400291a919120f543d68a4512c2028c08dcaa30e4a0782051c0a3000a001c19891a9192a2f4c6458f890012054c08d850d083605640c7810b0bf23e3a077c005148a290c22f80ee831f001400380a3066246a464a8bd30012046c2868159083e0bb4212841b19120f546458d4b1f1223540a987ad148a290c077845f063e0c6c061824305a60244147907081df398c0778b551012220418f81258636034412c411b814600140038331235232241ea8d0f1916352c46a800902a6005418180fb0f5a0a1a07dc47d090600145228a4312ce1274077849113ba189462585630a5a103c22340ef92ce37ac66380dd13c6143c3988792802f14bc00b40bb8d9e16541128624814700140748781095e0244104409992c640d406e8be70a1e3402048c179067901b665889b080af143c68b4049800a38bc52e85a10a5a1d92003c1531556001c1c58d9f0c2501060b585de801312cc0028153000e131414340079556149c8d5842f221100160048005001a121c03688e70986001c238879b09922c1c4ea804900ae19ec2868423009e398c0d0815100823e2427181731bd202262b1811528b2174202bc04900120034243806d0986001c238800511ce1e6c58389d317962f245e88f891b66372c1ea817709c605cc50785d10ace1f9c6f486cf0d463c12027c08f083610a439381c9038e05e40cd809b036a052c06283ad02d10126003800d000a01b42618009090e239c0ac8049079a053402780570122113416d82dd0a1a09cc1218bcb17923e246e5808881230014003806d0012003402483cd08e2130c243804f00ae05340ac88e70f362c1c4ea841b026a10b407782dd07ee336c67182431f122b9c044c36306ae01f607b85f880af0014003879b08e201b4004800d090e1c043f38c4f18a631346a58db31c560f5405140498012003403684c3090e3254024925c809f05a40a68b688093001c006800500da130c3cd88e7191632246498db307aa05dc02480ee800f013c02b85470b820024006806d09860014473848700fa001c5e58bc9179e3e246e58d0f1b8a138c0b985d1079a37a40b58f050f4e157c181862d022e0222003c04f00ae1d64004800d00da130c00288e7090e14342148339201e0cac6458c9501ea3e245738b4709c605cc2e8800680fb013c02b85470b821d64004800d00da130c00288e7090e02ec7c484e302e601f45e48bcf1b960f546e285d1079a37a478287a7148a2594390828a80fb06440278009001a01b426184870a1a073c20d920d075a023c03c8d8500c1013e02b85470b820024006806d098600144738487009e01f45e58bc9179a2f3c7c48db31a1e0f5452e8dc5079a05ac04c83031e0a024407d893b1412274408d836301861714338830c8237094c31880ff90b63af207dc0cd07aa151c2e0800d00da130c00288e70012121c5ce8deb141228fc170854b1e6102463ac800d00da130c00288e7083e259c51f8a4513fa35dc37989ae80fb001402b8009001a01b426188e7090e143409a807d0122026448d8c8b1912343c07d85c50ce20564216872508a21ed207dcf89026a40ec216409180fa0034004848700da130c286841b009e056404883cd02d6) (ReplayFast.packedGroup 6 0x6e209fc043000a1e040858319027e05840be817b0a8905860e1810103ed04fe1ad8cf682671e046c681a702661ff206ec043000a1e0400680070322051c06e83ad01d20ba40ee81d91a36399c3fe8223029503760c88043001a001c002810b06321c8c04787f7038607e40a540d78642017c061814a809b00341928be90099018e68d87f103ba08ca026c6930ab6013440393e6809b327c003800d0852001434989490ab626b44b193e6808700143c08007001a10a4262804309f60134439806302d62a9c40288011b221e3436e80d711ce045c3ee806d0e9e1d344b0861908f635d4204850d04022f240df81b31b961e1420c40d7800a018c553800a80c7001c0268873001a010c2628429000a235c301891d175e32546448b451b6e2b9c68783d5275e018c1d6816108fa069c1c6805f03ee025c82e406388f613140028781000e03a41748209039605f40bc80630f5a045c3758eeb04322dac038845722b9018e0d3900104961ff40de814a809b00143c081910ea201340068007008600141d68161060901360028d5f000a1e0417481cb001a001c02184c5085221bc46b804d0f5a045c5c9937d192a32245d780d704ea2d145738d0f07aa08641aa80170dd64ebc0cb845505e62dc4596404d800a12bc3c080e904121c8c0be8bc6808700143c081a1008605ac553804d025a201440086dd21ca1a6c3a7874d00c6083a021c007001a068409f8873098a10a448f8c8b192a32246468d4b17a6343c1ea8a5d0a1a31cc02187ad11aa03ea021c00d0342001c21484c5027e21cc48f8c9517a6143423e8483191a29746db8c8b1a963e2400281a70232036c0a081a30086232435980dd19364cf20d1c7331a8e196c397935481b70c5c337805f0589010e00681a1000e10a4262813f10e6247c64a8bd30a1a120c23d8c8d14ba31cc64483d51b6e2d146458d4b000a1e040a081a301b6259c01b8065093a06d41618c4b040a010c01f87a508a5050637f852d1a3e1aa40a040db801a001c21484c510e6247c64a8bd30a1a11f42418c8d14ba31cc64483d5168a322c6a581a312ce037424e8b331626312c0cb87a513ba06dc06d81cd043106de17585311109068e00684c5000e10a40028a45135a1e948fc4021834e0d7401041a1800e00143c081d101d212bc104817902f6051480f80c505f207da09fc00d098a001c2148005002a008c096886f06f623543d68b9301ae3224241847d1a1e0f549d79169148a290c4b381b681df06440a580e3069502661248d390a1e308a022d2631361001e00280450132357c003814d233615540ac844d0632070416e8179114e09c203ec16b1561001e003800501320534022919b098607846af833f11ce1e6c0ac831905361c0406080ef0a1a2f2c5e48bd11f12372c68783d5060605dc1e491691dd61f9c153818312ce14ec5b08cc5027e278c40486eb00fa44e209fc8e7034503be0f080450132053414d8701067e1e6c0028d5f2336120c23e80ef12ce259481a8183189a0f5409f418383061f9a09fc005008a02646af814d2336120c07789650536078419f879b000e239c2618c4f18a6352c71580fa81df011404c814d000a466c0f08007067e0c6414d80c10e021e6c47384c3079201b466e8cdf19c2216c4338a5d1c5605dc4d787e7054e345c29d8c9723f22ee42af879e8183056420d80fd038e05e48ce809b0dba0d840f68250815705341868085810a022a03dc16b02c606d403d8127011502660228007000a235c04c80c10156130c077815901ca113418c91a9038e07046458c9519121c9c0bc8f8917a60f542fa809b0ace19bc0d0850d063e0c841fc813e8343001c04c8005008a030405580ef02b203942268319038e1c9c2fa81c102f2026c33791a9192605dc3cd86f30fce167c64483d51dd6235c2b38c8d1c5e343c64a8ae71916352c5bd872b0986120c23e81a105ca16ac43f8351021e189422384010b2207aa0d0c9e3199a3f42077c0c1008a00140ac844d03ad030604c800711ae030448d8c8b192a32246468c931f12352c5738bd31a1e0f547178177001a130c0f0879b0ace3be4153896712ca07d4436870101f61f9c0b9850d0a7610940f58ba301de3a2c5ad81a083eb159c4b289670f360a9c2618ef9039e143421289a10fce14ec5d1869317c237ac9f382e10b8a0c7a0f0c045000a1e040ac81d7086a0a646ba835303b618e412841d786321e0474f81c71efe0a8a0e7c47d0906130c0028ef91dd629144b38965036f12746f58be7198e00249f341478322051a0d1c2e11d1606861a88115051103060228007000a07a407484af06c2026c0bc825f012902660228005025e02640ac844d06324a640e340ab836e11247114099808a04bc0038005001a05640558319031e02640e381c102fa05e48ce91af146a1b7c8c592c109f2003c20681a2813302ac022800d000e130c46b8099123632545e980050632063c380886d191a297420d82990a1a31cc4d884510906258c060418f82b204bc17880c7003e06d4165857700b902ae022812f000a36340d380ab1b0239a4099ccf703ba0a8a055c159033e02ac31d4099825e07a40748360808b011400284c902b205340b58aa70f0201840458805100206d43868cf70e9e31b4204906e80cf00146af404981d20182022c00d000e134c00288d7008a)) (q (ReplayFast.packedGroup 6 0x116c2b0852d0a1e3de2026c00710e2010c46a87ad0abe0d64367896f0c4a4c0408985c70b9217f2021c041000a010c264812f06324a6402e8f57009a05840f7904280cf11ec18c805d1eae013202ec12f25320ae43e782a1038d01360979299068205840da81ed02fa46bc13f404589c601ba021c041000a069c551876a8083001c0068429008204fc26180450f36239c021870110e601b44b3896312ca01340e689b300ba14345e58bc9179a2f447c48dcb1a1e3f7c0bb85d1054e1f9c29d80a31e0a4afc49f806b0ba6043c6f4405d809a01040218701001a04fc26180450f36239c003842910e601b44b28967093a060c6278c53189a352c71583d501f5013602680668087001406e800d000e0c64026829b02d2023c02186f304f2071c0e1814b07c2113c0f684051e15010e06e804d065e04fc02288e700821e6c00684c3000e10a4002805d0086073408d89b300da035c2868bcb17922f447c48dcb1a1e0f540bb85d11dd60a9c3f381830a7633140518eb70772002431240d7801a04fc2618041008a1e6c47380070852046c036896301ba0134197805d008607344d98005090611f424e80d71bd6060c49e881d0eca313c6a5879882370374026832f0086017409f804511ce01043cd800d0986001c214885d10d2035c2868bc917a2372c68783d502ee17441e48eeb054e1f9c112853b1d6e189206bc48308fa12746f58be70306202c62984911c564f9a021c05d008a003409f84c3000e0104214868d0d2225941e48ce319ba2f4c52e80430a19017609f804511ce01043cd800d0986001c2148005076e09d44b383c900da338c66e8ce110ba21a45738a5d02ee0d444d782a705ca33fa022c0dd009a04fc0068005025e059c18c80450f1a4b0411a918b045e07dc27c81fb080a4aba022c04d01ba0174127800710e601043808167025e003409f84c3085206e402281cd1366046c2868bcb179a2f447c48fdf02ee0a9c3f3853b0146091406b92be8237010402e8701000e00342148873027e013412784c3037201140e689b112c626cc002848308fa12746f58be70306327c62c8c5317a6392c08d8d01101214b44a440458372013402e824f000e21cc0208701001a04fc2618429000a1a444b28c7300da011465c88dd17a61434241847d1f5506e6026805d049e001c43980410e02003409f84c3085200141dd827512ce26c40368045197232dc46e88e31b6e05dc15f87e7049214ec14b405d809a059c06e812f027e001c002808f018e0c64180857700ba06e465f829f1e16101c95741b982ce2044478868281470034003813f0852001405191f905c245da026c00d027e130c0038041085221bc46b891d192a32246468c9317a60f5452e81770a1a01343808d1f13620f4c4b381b90f363bac15387e708ae14ec05141b9800e21bc0068429008204fc46b891d191a297402687011362258c4b384c3192a2f4c2868d1f07a631cc64981771c5e06e481a8be703064c9c2968d0083730374097800d0082001c437813f11ae24746468a5d009a1c0468f89350852130c64a8bd30a1a11ec64483d5000a0c6455e845108ae290c3c68235045e4b0427c81dd03ee10148c389f8809b00340038429027e130c020886f11ae247464a8bd30a1a32241ea8d0f000a037418c808f03461e6c7758457009a0f240e786f312ce123c97a81c7078e026c2278407080a08d411684330dca514a026c00d000e10a409f84c3008221bc46b891d192a2f4c28680dd03461e6c64483d51dd6115c6498177191a297468780051a3e26c41e98967009a123a0d1c0c7028603a209fc0dd0082001c0068429000a04fc3808873034604b418c80550f36357c0d984b309e222bc6ba83c702f606e40e581cd136626c44b181d7189e31646298d4b17a6392c2869101093a103c2f787430b3e010a0ebc2a70fce060c3ac853b093a08248fc850d01862f2c7c48d38839b32e465b8bd302ee14340c1849c839700340d1812d0082037402a8005063206cc5b484f11aea22bc1a284eb0d923d5c34d8957125a27e20dcc04101ba068c0968005063201540d984b30f36001c09f88730e02003421483bb12ce26c40368045196a32dc46d88e11c9605dc15387e70a76278c6608ba518b6157c0dbc50f0b4106ce0858f0b24d606bc35b81088347001c09f887300821c0406e800d085200146cc8c95191a324c5e98e2f14ba05dc4d88c7312ce258c0d081a30a1a12745f38183264e14b43cd8d008347001402080dd027e06840038873001a10a43808d99191a29744d8896718e6324c0bb8c951b6e12e451c818316c240d412292bf057e019496b41a18216074407484af06da04cc2fa81f71af63dd209fc0dd021604fc1994197849247e209fc0dd021601040068007000a21bc18c808f123e32546448c8d19262f4c6878a5d02ee04cc0a1804d0de64bd493e81c3038e05ec4578e6b089e1b94219840728a50136020879b054e2354003886f001a10a468f89b10fce259c4b189650a762e8c0218be10a1a4f9c026893f0bad04ce074827a81bb13240204043800e0034214848308fa028a020c0050086010402180050f02001c006842910de037409f84c311ae180c810847b192a32345738a5d18e604cc2e880f516922d34597819315fe127407482e9041243241a981dd02fa01d4093945707d6) (q (ReplayFast.packedGroup 6 0xb9406e826d057d037643580dd1a7e484415e40a3808600fc00380091792372c0028041009a0034013807d027e17441ea8bad179a3f7c072847b090611f4051849d1bd606c40c98cab0262091c5d982be814700fc02180270f3600245e483d514862eb45e88177179a3f7c6878dcb1796352c0028041009a001c03e813f01ca10044b9811b01f501f625680a2801301bc0208007001a009c021879b007e039402680050a1a11ec241847d014601f424e8deb198e32ac09f81310326000c6718bad148625dc0048561182e1892001c47d1b6e2b9c2e881b1000601ac97041b1893a01cc69b810f06a9064e0028041009a001c01380430f3600fc051813f1bd6331c5948e63063201bc07286c90d1a157c7ab81750682030c0da8037032618946078c171822352c57385810e6646040d7c10f1a6d064e0378041000e003401380430f360394002852f001234dc90b8eeb00d611e456c4131800a01040268007004e010c3cd803f014604fc655806f01ca21ac42f880b05ca12440c98977175a336c66f8ce11a96221471581770c4a04c42ca87e683270c6407286c90abe3d5c3128341181e305c0618f8915ce0c741568350827f009c0218005009a0c64036812d01af22bc0d9407d800a01040268007001a009c021879b007e143423d80a3063201bc07283f300fa0f140ed832d065213ac13a80d701c2302c62c8ce3175a290c4b88c1702360b0c7d68b65022a372c1a882e5062a1d0c2fe859f1999046e0378007004e010c3cd806500d6046c3f386fb0b3a154422d411b8086009c3cd80050b3e14ec7828ccd1bd2043c37540e19b6e2b9c07082be81af001c02683f3000a0104006802700861e6c01f850d08f6028c1e2831903b60cb419484eb04ea01f403780e510d6217c06b80dd0236302c60b8c5919c6290c09887e701771bec05d413186321d642cf8341044a030c3128591088d046e6db8ae701f70af4070c31106a1037642f886b04ea0194035859901b6305c5738b6b06a2043c89d40db8c5a1894087849115a1035e037800710be21ac13a8041004e010c01f80e5009a2eb46718ae7080617441a8819305ca3972051c319068a14640d8407d87e601bc003802700861e6c01f804d000a1b242af86f512e602e45d681b519ba337c67080371c5e38ac0bb86250fce14bc24885c70b461684035886b10be2b42037c0410e4e023c026800500de0c6421c81c680df01b40b4800d004e01041468727011e0014550804d16d20c6497a827903860c040be9281071e0ffa036c041000e0034013804301ca01b42fa806f075a2da2037c00700da21c402180270bea00fc3cd8041001a03948d48c8907aa290c5d68c8d1c5e343c64a8bd31b6e322c6a58f89009a0014085806f0836108c20e815100fa033c051845f06360c7c121866f035e13c44578d75129e48b2051cdeb198e32ac00480a2819f157c37a85a680fb1424006406f800e01b44388043004e17d401f879b0082003407291a919120f545218bad1a1e32545e98db71916352c002850d01b6120c23e806f1bd6331c65580090c4a157c051406f804e0104003800d00861e6c01f80e52352322c6a5874300da21c464483d5175a343c64a8bd31b6e10044b88973058617bc032806b0b3e2e8c2a88ca3014501b601f8043004e1e6c0208007001a03948d48c8907aa290c5d68d0f192a2f4c6458d4b000a013418c808f0e4e4bd40e3809b08360e24286845103b6120c78584eb075a17e43a1806d1bd6331c0048625087a1b5c2cf84cc80db009c0208007001a010c3cd803f01ca46a46458d4b009a001418c8727011e4bd404d81c70712076c78584eb075a17e43a18451192a2f4c20d850d19120f545218bad15ce36dc200897106a20b9418889e3057e33044328c5a807f0134006825d0966009c0218041000a0c640d78f0b24d63e940e340278082001455180270f1a518a013c007001a0014026804100fa010c46a8ab1032221c448e8c8d1c5e32241ea8d0f192a2f4c6db8c8b1a962a8c0138a4514862584036872500de00fc6628ca90146035c00440a38c4a15844bb841d0802143415f82c3062e0382037c043000a0134020807d11aa001c558819110e2247464483d5004e29146468e2f1a1e157c367896f0c4a4404980852f092211e42878ad0804f001c0068005009a010403e804311aa2ac40c88871123a32347178c891a1e32546db8c8b1a963e2426184bf097201b4013803f093a40d4283871109c6091415f91db058a18b403280ce807f01f4558819110e230cc01f80650ac644042d2852d0e0900fe3928ab103222a8c207862f0eb21ce4825831902fa0582013ce2f0abe18b4312852f007e033c0358026807f12442af8e2f00ca440401f85a50d9e0b0c28785c70b9230a4281838680db0104072404d89920104002804d00bb1e0419c404d800e003402080e50e4a001455180430f5a131446a91a9191632546448c8d1a9636dc5e98d0f07aa38bc00b8a45148625840988871009a01b403780a300ba035e22883891ba1028e398869f22f101be2b1811326ed01b602187ad002e001c00684c5220201b423e89e10a1a104c0a885a880db010c00391010f5a005c00684c5000a017439884130b5201ac0a88c571a6e1434660849d001210048e5844680bb010c002862f01a2103c66280090c4a) (ReplayFast.packedGroup 6 0x472016c017001a2a1c019886d017a130448e8c8b192a32246468f8915ce2f4c6878a5d02b21e04005811726fa0d540388359005a021c069850d07ce1c6c2128deb206a090c34983210dfe14b420785632601034e00281590f0200b41718273001611ec188831501a608240be82db217606fc3ff40d3800a09cc0ac8d4b10da06d401b8413088e0b6c20d8299006224d44d989ad0bba1bfc42085d6817b001400b878102b2009c05d8d6d09e6110408240bb816a35d421a80d4816b062c05a814501da05e410440b5800a0c3c06c81b5051e0ddc76888fd061645b44f58618805f01c41ac8c4a805b12bc07482e9116a031410480b51a2209ac76a4017802e00b401780b782d623aa03dc0050f8a3bfc0ed8dbc808b00143578efe805f00342148a7d10de387c6458c951f1236dc5e9802f016e0114026c48709c605cc28683e7096a4b8403280f51bd22d2a022c00501d223ac0dd814f1fde363c0d581d903e207dc0e1402f89fa00143e284f7021606ec11a402d802e01ec0028017001a29f40168487016e428464a8bd3008a143420d815906e600ba022c005096605641b98379005f06d474f863b06c20b746c7809b005e0802016c017000a03a410387c502b2053c17b4017800a003453e8033008a10a400b816b005a130402684870a1a2f2c5e48f8903c6372c2718f87022e23d2026c005002e05ac74c402d800a013200bc00d008a10a4019887314fa245464a8c89191a2b9c5e98d0f14ba49ec016801709821434005811706b201c45b585290d2500b60068a7d10e6245464a8bd30852323452e927b1912343c645848703c6143490c8215001618b42b085d2802f0014006804514fa00cc4398915192a2f4c2148c8d14ba49ec6448d0f005a005c2869219042a12dc25e835900e218b4625911d0ac2509a00bc00d0066011453e8873122a325401680e90852323452e927b1912343c6db8c8b1a9611ec05d8019017a034c06b85290a3a1a4c585801681af21cc48a8c8d14ba49ec6448d0f1916352c200827d136226b449b85d708b6163c31482130c49034e07482bf0586090c02f804b018a033e0bc8144817b1be42af87a92602172431240bb800a11ec3ac8a050412347c0be86f30ee500664398915191a297493d8e2f192a36dc6458d4b0032196c21e847900121be42ce8336801321cc8808008802f1e8c2ad801708b611e406940a3940a033437c8d1e808b001402280a182d63d646c7876f0f7a4c8204cca0f141a24e49ef406f941e18bc1408f1c808b003402284c1006629f448d8c8b192a32247c48db315ce2f4c68781590016045c1ac807100de021c243808980821c6c121836280df003453e891b192a2b9c1aa835704e605646468a5d17a6322c6a580e900ba01b67f0850c80bb0b7c4368a7d08f611fc28484851b1249ec13086930bda2de46f5887705060bcc11d835f013a111a022c005008a01360b58d42801300244d840458066003453e886d122a322c64a8c891b662f4c6878027090e0cc40ac803f01860c3c19e80f706b20104228829905f6010e09e84b0808301c453e80410a1a04d420f8deb1e3a0334507404194fa085425e862b0b8a176201fc15914fa21b448a8c8b090e3e241908243007e114414c82d31c0e0a3c1e2817b20e100fe2438a7d10da24546468e2f1912343c64a8bd319163e2412085c1007e143409a841f1bd6398c0668af9000100fe18f82150422005c316816f06b218ac2b08563017a1542000c86d0df2157c1ac80012601009e0748159061e024419e812904be012c0889070801317f44b4862e800f12444f24005800e0014004800d14ea29ac02e4009800a29c40064007800a29dc0028a6f14e626d2002c0050082010c0268027000e239c46a812d063201f406b4007807e010c013879b009a0104003800500de01f409f8089000e0104021800d004e1e6c01f800500da2a84037804d00fa04fc00480e5008a2eb4521809902a2107421180a1108215844b780a317162e3c7ef8e2f182a0b042d28625048e14b42a840a1800e0104021800d004e1e6c01f800500da2a84037804d00fa04fc00480e5008a2eb4521809902a202ec0508e31019d028e420856106a243ec92d8b6d08f22b8c2d240a18142001c0208043001a009c3cd803f000a01b4550806f009a01f409f800901ca01145d68a430132054420e80bb019e35cc05140bb814200fc02180270f36001c006804101ca01bc002804d00fa04fc004804514862eb420e842312ee328c6548b95081e277c4f08bf71896167c11c40a38abe1bd406786250fce2fb42e293608143003428480088133258420e842308360394435885f013237445c48b8f0de63e2460a81770fce142405d859f022a174a022c151083a108c66d8ce31f1236dc57385d10a12026487d82a900890266435885f056243741a84009800a01040268007004e010c3cd803f00fa04fc03780e500122f2c5e48bcd17a22f4c7c48dcb1a1e0f547ef8e2f02ee2eb452185d10146037405d80db013221041a88357057e0b840509216813325dc6518ca9081e499c04c8bf681b7157c37a86250b42171c3f340bb90d6217c05d87e70b3e14ec7db855f09c6036a06ec043007e001c0048bc91b960014020804d001a009c3cd807d027e17441ea8bad179a3f7c03780e516d610044b8810f06a2))))) (q (q (q (ReplayFast.packedGroup 6 0x8423d806f81aa1432031c00500022a4400b80630f8a0e0c073837480c7001400b814d03d200fc43689191912343c64a8bd315ce0034543815300022a44260802f0016039c08b8359010e0d5c038802108f614341f38425172a40d45ad8c4b0dfe14b4980856122920a22010c00515221e04104817d21761ffc67b89e90c6e3b52000c0050002008454d80b68043001401080010f8a003400b8063075a01e407481bb27fa33dc0e1827902c20a846c74063800a000402ec7c509ee042c11a823303b207742bd8e6b033e06740cd81f70ef638540da83dd06a5016e00287c5034e02240fb80751ea50006002800d14fa00fc00b80010852016c090812d090e13042868bcb17923e240f18dcb09c63e1c08b814880b700fc0008873001a005c53e805b075a13040748baf00ba069c031405d800a29f470f8c9517a610a4260850d090a11fc6468a5d1912343c573811706b22dac1ab807100b9018e53e8e1f192a2f4c214850d191a38bc6db887300c6052c02f81f720ae416404b80f080c729f470f8c9517a610a42868c8d14ba2b9c6458d4b01ee092c5b58355002214742948d37014602a404e843c80b700140068017000229f470f8c9517a632246878db719163e2401f887308520744243850d096603543e081a70232059448380418caa010402f81f7058602fc0914041860219bc02d92b48003003400b8a7d007e05340a981e910da13042438919191632546448d4b1b662b9c5e98d0f0a1a0f9c09a8001034e045c1ac808706ae01c40208deb019a01ba000c4c1090e29f44368919192a2f4c286813507ce05646468e2f1912343c5738c8b1b66352c7c482931bd6398c81a8af900c6045c000835700e20334020806e80c700145ff8cc710da24646458f8902e632545738db31a96018c07b824b0b560d5c00887771a6e0a14405406382e60c04337803724ce0e146f4854708f2029a01fc005007e2a44019403f800a064400b800d00421c8c04780630f8a200c54d8079007e1fdc6f283ad1c35022609781fb14ca08d2031c005011e1c8c0068021085229f40c880170f922a6c70f8c8b192a32246d98ae717a6343c03183ad098203a4286814b08f611fc07b8b6b06aa14a4663806d00e24a7c04487fd0efe0822044c7591b1e281c3648f1c80db06440478723239204ac2da947280c700140068017004229f40c887c91536387c64a8bd3191a29746448d0f191636cc21481d1090e143490c84b7097a085403082ab0c5618b402084910ad21b5c3668d3280c30014047819103fa0592026c54308b500fe00287c509ee042c01f823303b2399a01fc005032212343e2814b046a018c0da81a92801008600b814d09fa07a200bc005001a005c5318a911536008401f886d122a322c64a8f891b6e2f4c030842900da013403c81bb041a1fe43fd816080f300143a48179013501b600280210f8a13dc0858235046607640cd81f7036a0422030c021002e05640308127013606d40bc81630ff21fec104830908d21ed2030c00502b21f141b0808b04a21fec079404981be0a4201fc1470043001400b8a911536298c0068021098200fc4368915192a32246468ae717a6343c52e804908521434243847f090a020c08b83591c6e01c45b5805da25e4472024c005001a005c5318a9b0042130401f886d1522245464a8bd31912343c5738c8b1b663e240ac8049090e017408b835922be022202ec1a707190126002800d002e298c54d8021098200fc4368a91122a32545e98159191a29746448d0f15ce322c6a580e90106045c29a83591c6e01c402e827300d900fe00280171536003401084c11522298c0c88079123632545e98723011e012403084871b0a106c2864021800a005c5488a9b14c6003400a886d122a322c64a8c891f1236dc5e98d0f007e10a407684870a1a035401040ed800a005c54d800d007e10a400a886d14c6245464a8db701d202943fc87fb01ae05140ab81791bca386c10440d7800a03a4062805f03ee0b1416182f9048609cc6c48377095235b201fc005002a005c54d8a91001a0cc40c587f90ff6009c01f80c302b202440e48209040211a414c402d82d60e0a00bc005002e00b43c08199059a33da069c005021613dc7508367036a03a4147919106ee23f418540cf800a1f1427b810b046a3c94357819f1f7500be0028f590eda1de485d9320805b001400b802d02d63d7a016c00d005a10a400b8a8710de00bc26087810592408464a8ae717a6002c286811708f62dac1aa800305be1154074848f0412362445a83c702f209ba017c02d10de00345438429002e1e0400a891d192a2f4c00580bd01ae143423d802f0412033c069402f890611ec01780ed0939034e00280d281db21bc543891d191a297464a8db71916352c21480c3036a00bc0a08037193a037420089ad126a252440a86c281bb05044378429057e0b0c12482471292347c37c859d0aa2111a06bc017005a005405e800b001a21bc543891d1912343c64a8db719163e2421480d5897a12dc10a850504221c4431684e30ac6476c90b82be81a7031410481bd0f0d00be594886f150e24746468a5d1912343c6458d4b018606d40a0803702ea160469b810d005d02f60028781095e03a4104817d02f242ec0a287ff037a0312019c00503221c8c19182c8805b001400b802d02d6) (ReplayFast.packedGroup 6 0x158c08a813913c9008602085a0802f00340008a8b0bea062c46c891b1916352c42b886300421bd437d801680430004002800d10ae039454585f50316236448d8c9302ee32246878c9515ce322c6d98d4b089a05643f384c90f1e1e540ef85ef018619bc07b80f9024e457c8f587130172121c506804b0922008409c404b800a33bc66189e480271a4c6258b59195244640094043800229fc8f040418c2a116a01fc62306220d3a01ec5c31e1d00ce000800514f611c450789cb141a0acc49d8939189633145ab825906360b8494f4031800a081c074814d018a026c12f8095125a248c9f08187030a0b5c42780b0805f18b437586c0805b00140a9810b09ee08cc0ec81db01a50096000805109c605cc56a4023800211c42d0845b0abe15842a889411a7d00862c8845a802b1324000400b93ca330434483bc800300140008a9b01410006000800d0016005446c81a7025e008401183ad046e0c1a011c0050016000400a88d9025e069c3e2815900d2066c1804021800a000400a88d9034e231c005812f066a1f14011805b004232ec23d817b059e03a414a9400804701fc06340218016000400a88d900f600340d38207085210ac6cc805b192a12cc92e4015800a0174005c00d0002002c46c84c1034e2c6c0108015090e01c40118429075a14345e78dc51b320c12011c00100162364011872303c9008e00280010016236403881a70042003400a848716361f04260886d2142322c64a8c8d1f1236cc5e98e2f14ba05cc28683e7084a008c28789cb126e1d642a385c10bba1ff412a86f3135616a42d0803d0dae34d2011c07716b237ac1708125207500860028a91005d0056000800b11b2231c00a808f00da03ba00ac00501ca000400588d9010607a4437800d0852069c58d87c1098223344698d99191632546468d4b1b6636dc5e98a5d0a1a49ec23f8485002a143c6ac89370de61be44d685dd0ffa44bc3ac82c30cb6116c50380650e76027c6384015919a01dc8598b5900270b0c15f801304b5002e002800d004600945438015152200cc3c0886d2142322c64a8c8d1f1236dc5e9802d0852002c40a82490a1e1dd460e8065126a24fc361847b1aea143492f83f3096e0324339400b800a009400680010046005454880330f0200b421490a1191a297464a8bd31b6e322c6a58f8900162344465886d150e148c4058c9b006211ec23e8483004237ac06181b5028200dc4a480dd080226b2018c50d096e5114122831b00960c82016c00502a602ec27984ed1aea0a640494015801a009454380230002121c00a8429006201842108c8b192a36cc5e9850d096e12f401682ab1396170c8474031800a009400a886f001a10a40118487150e000446390a1191632547c48db303c636dc5e9850d096600b43e081a7023201040b2402d950e232c2918078802b0014011800d090e009454380010662054c465801510da42846458c95191a36cc5e98a5d005a49ec28684b700f201bc29186f913961ddc2a39408805b001400690a1191636cc4658487150e106c212841f0126009c2288e631bd61e0c291402782b2054c021800c804b001454b8725004e1e0401287ff071242ec4a68030804f00b401f819110e2000403888d1119600340118a81090e36646458c95191a3e245e980270a1a12dc044925f0492143c064831b183a0bd44a18b752889022625b84871d7a511412290370636012e0648650804f008c0068487005a00fc0c88a811b32322c7c484e3191a38bc6448d0f192a36dc6d9887100e2000446888cb083a0544013925f0492143c06482c123b61692013c151001a1074211848709c634fc5dc8ebd1866325c73180270226158c88085a50d421c144a387a9141e00e62e38626804f103c69b82e7063d00960028024804700140e88023152202f2011c0e5001a07440138429004621b404180a5150e00040f38c95191a36dc52e80d7028a055c008804b0de641e401c404b82f2039400681c91bca113c70d8269009500e646588d117722d440f38c8d14ba32545e98db7085221b454389b1237201bc12d850d00720afa043c88b0bd101ee0028001118e069c11f8f9f17321d146b04079800a12dc661944512760b1c507406f950e356426580ea80c7163c22d4001800a018c0008a970dde01e43c08d8f0d4a067c4be8445197601ea031c00100c605ac01fc005152e00fa031c00500022a5c39280630f82069c4014063800a00043928a97079e00040728063001a2a04243891b191632547c48ae717a6138c03784c1022e17440b9867b0a1a021c69b8cf280df001400080e5001a2a0448d8c8b1b66121c3928a9700de1d646c78a0f141a25f449a89cf138e02b45b7406f800a00040728063001a2a0448d8c891a1e32545e98db719163e242438a9705920224438841b00dd022600280010e4a039454b800d1eb21ffc3de87b721763cdc0be8e1102ba495a038c005034e2a5c8234063800200b201fcb990ef6363c85d92c8805b001454b844d0e4a05640d240178bae166c22d4001800a0004548803f0f8a00b4031800d0002005c0388005007e000454880ce807f00140008a91007e05ac017403f80c6000400b800d007e01c61d684af01d2008201fc005002e00fc0318873001a2a1c48e8c891a1e32545e98db719163e24214800115220744017800b01ce)) (q (ReplayFast.packedGroup 6 0x282c4e78b25124e2982018c0e903ee055c17e402f81d200740ac802f022200c2017c15906c90076002812111ee13dc085837d05f207dc09940178dd64c34017400f90ce03fa005c0050002005c047800b08e20122005c005002e023c00a802100020034545807911b2003c48d8c9517a62b9c6db8c8b1b66352c7c480170016121c507817307ce24ec00e842910de143425a8673023e09dc08a92e3057d007600680010016003c2438a8b00f2236448d8c8b1b66283c49c893b192a2f4c1f389cb1a963e2400a8017011e007406880330de61bdc3da84511cc617645ed804c80670034000800f090e2a2c03c88d91236322c6d98a0f002e3e246a5801d01a2324c0bb800b00861e540194079800a003400a8017011e002c27b810b003615ec15a871d0392070c0cd81b5061e113c1ee83df041207fc35d81d91aa1003e0028017011e003c024c01500430b34634805c801f00040068005002e023c0058a8b01d2005400d813311b2246c64a8ae717a6008402486f31bca07240e18e1b089e066c11081ff07be086c0ec857b001e153c01a4049801a0004002800b002a2a2c00b808f0266236448d8c9515ce2f4c010886f0852323452e8db720f226cc02191b9136224e4009c78f0f2a004a010c001001a001400b808f0266236400d80e9151607a41b483610966026c15a825f1c36025200cc00509ee042c13d81d104ae012411a4017801a00042fa8015002e006c00c80210eb211c408081f700820eb4042815e8083006c08081f70632070421a82991aea4a6a010c00d0002001400c80150036002c43680171516236448e8c9302ee32347178c8b1b66352c7c487010fce012c3c687950042056423c804106323cbc0e08cbb00df0a640ed8efe8083003424380328033000400a801b01d200643ac847127ed006e0be80408033000400a85f5040e006400d406d800a477200dc00d000200140058701151621b400b88d9123a324c0bb87e70f2a1e3c6468a5d085226c468f8e2f220232246878c8b1a960024010852d0a1e104c2e48c4b23f2043c3148ca9076e15844bc4019801a00040058701151621b400b88d9123a324c0bb87e70f2a1e3c6468e2f002a17d41039101085229746448d0f192a36dc6458d4b237249ec6ac801900423c1400d84130b922d54087862904b6164c1624017800a00340008015001621b42fa87011516062c27b810b085215ec0be891f191632546468c931f12352c5e98e2f14ba05dc68f89b1002e1d642388101034207dc337806f11a2232c03c847d090601b42af896d1a12398c287852280db0014000800d001621b454585f503160054085891f192605dc38084f71916352c6468e2f002e11c418c82350f1a10a47c48c9517a6297468f89b1034215ec0be8759020207dc337806f11a2232c03c85050906052c78581f3220236dc0c181d7193a01b203cc00d0a1a0c8418f8d3907fa091422c8e5480df0014000800d002a13dc0858a8b00161c042fa886d0316247c6458d4b191a38bc6498177002e11c418c82350f1a15ec0be8759020207dc0d0866f0a7610a452e89b1220232246878c951b6e3e2434e80db03061a4c64e805b09061274036c40101b9016e271871115a9005e0068001009607445b4400b800201b4006800100b61c9c047801701ca2a2c037801500ba121c03c88d9075a013c48d8c8b192a32247c48d4b1b662f4c6878a0f0cf6143425a811f0bf203dc03d878f0f2a002a03dc0010fce18ac31686a30ab61b343834079800a1c9c04784f7021601c42bd87d102fa4e1c0e183890336087c0da820103fe1aec23385b9000a162c48188510701017618c805d0082070a005c00d000a013c0478487141a283c33d850d096a047c2fc809b02f2002c03bc49105ca116c29583aa80e3001427b810b0dd101be000800d000a016c393808f002e03945458c4f18b2314c6d98bd31b8a246c9a188d90a462f1400a84f7021615ec34e805d270e121c20d83891586143422884d680b7000402d806d899201a6000800508e21d6416683190a32058402e804080b700040068a8b01ca005c6cc8c9302ee32347178c8b1a9621c42fa804b0dea005402d83ad02be018606181b5006e18ba02dc001001a001454580e5002e36646498177002a21c46458d4b191a38bc02586f309ee042c2bd805d00b61e3411986e903b207da02ec17d0d2a0c647ab816080b700040068a8b01ca005c6cc8c9302ee005408588711916352c6468e2f00961bec37a8c891a1e36cc7c485f5090e283450784e300b6234446585ef019219bc02f805d0ab6276c22d850f0a46194464d87150635017600086fb0dea3c141af925080b7000400680e5090e138c37d86f50e2201742ad855100ca016a02ecadf08b5016e000800d01ca121c37d86f51e0a312c6f48c9d0ac64f6c0b686248097000488087e70f1e1e54010862f0192104a00bc00102b211349c380170e4e012a028c15306e2024200bc00500020564226938700a21bcc28c801708e2132416640518002012e0e484c9008300140bc9297013648c200bc00d0002001400b8a8b0bea062c46c891b192605dc6468e2f1916352c22681590fce13243c7879500420104166831916f50106000800d000a14b46258cc501ca2a2c46c891b1912343c64a8ae7191636cc7c485f5090e0a4c50681730826) (ReplayFast.packedGroup 6 0x40d2008c001000a00345e58b6700461e543c6801300162a542648047090e2a0c018806903be007401983c7084632ec1e2850d03b63bfc0c6802f002203240b990610c5d00460068001000a002c54a84c9078e32ec011878d03be0f140ed801b04a207fc2358e9511d22054119809b002203e40fb80310026091421187950f1e011c2438a8300d200746f48f05128a283c66a8cd1170a301c18d8077067600aa019c005000200340058a950992011c541801d002600c42438bcb0cf6008c3ca878f206a2cfc5998c4b03aa06542968049005e34dc207925b0a5e2bc40b9402f80021324018801d0ac6019413b8adc8047000400680050026002c54a84c9008e121c541803100d20074017810f022a008c34686910dea1f9c6278c591f1236cc5e984e3141e19ec69b8cc5193a0e74712864e804700140058a95006611441c48051000a0004006801d002600cc17084b507720eec0178115021e002c54a84c9008e121c541803100d2104c0248d3718ae2b0456a8b3b16422cd434981d302e2313c62c8c53189a314437d8ba7172e3e246a58bd31c962764327850d056e008a024c00d00020014009800b152a13240238487006201a406882470d0900ce000800d000a00740178115021e004c0058a950992011c2438a83006201a4019868f0ab601247c48d4b1b66138c22d8a0d009a34dc7cd89d7076e108c1228ca91a7e3cb4015897510be23942b08c2a80930014000800d003a00bc08a810f0026002c54a84c9008e121c541803100d22d9c5e58c0f189e19ec3f392170092108c286834d068e18942ca82be809300340008005003a0454087801300162a542648047090e00c4339903516fe2ca469b81750b0100ce0068001000a00740178115021e004c0058a950992011c2438a83006201a420980331f12352c6d984e308b6283469b849127b900ce002800d000200740178115021e104c009800b152a13240238487150600c40348bcb189e19ec59a921715aa0344342402f800a0004006801300162a542648047090e2a0c0188069003a012401984b505c2014c01786f50fce313c62c8f8915ce2f4c18d834f05521432029c005009200cc228838900162a54028c72b0a321492017c005001a000400e8013009200cc17084b500162a542648047090e2a0c0188069005e3e246d984e302e60c6c506824913b23cb41a78b8f182a05dc00b813b0fcd00be002800d00020074009804900660b8425a800b152a13240238487150600c40348b8917962fb46078c4f22be0d3c28686eb0fce239415782a905620c6c1af8b830b4a302430b802e80930014000800d0026002c54a84c9008e121c541803100d20074211824500921bd42af87e7189e31646298f8917a638ac18d850d068618b2024c005001a0004264803100260914211800b152a011c2438a8300d20074024868f0ab601447c48d4b1b66138c0b9831b08b628341728f9b24a600ac5b28b6d1a1e05dc01787e680a3001400680010026002c54a84c9008e121c541803100d200745b38bcb181e313c28686270c561f9c2ca859706920b0a024c00d00020014009800b152a13240238487150600c4034801d00923e246d98043141d01260068001000a13240188013048a002c54a8047150601a400e8c0f189e1bac3f386fb1e0a2e9400b8cc110d6143c4a182bb183a333a019c001001a0014009800b152a13240238487150600c4034801d00923e246a58db309c605cc506804d00661bd43f38c5918a62f4c715867b0dd637ac288404d80020014006801300162a542648047090e01a45418a0d141e00c400e868f0ab6275c22d8f9b128e325c5608ded1772019420e84bb10be014a019c00d000a0004009800b152a1324023848700d22a0c0248db3141a00c400e8033097609d433d8bc917a2372c0bb834f0fce4a7c37d94088067001400680010026002c54a84c9008e121c00e80491f1205cc5418031206a37ac3398b33166a158c032827700650126002800d0002004c0058a950992011c2438a83006201a400e8bcb181e313c33d87e7206a37ac73186f5002e2cd411c855b1b52103a023c0050036077c03e82cd063232ec1e2851902c213640e24043800200340028a83073a2514a044033832a011c62c4031800a006c0ef801d00162a540ac844d029a4e1c0e082db252e066c1528181036a089c1b0402f80c6189a00ec001000a002c09688f7003a132427b810b06fa00bc1c481db190a119c19691b11e1500be0008005099213dc085857b0e3e1a5c005812d003a2a549c381f7190a149200ec00b025a0564226801d05b643340288e07238900ae15f82bd10be0194568401d889a001427b88f7025a042c1be8159011a464416e802b1ed5004e000800b1faa002c6af8001002a006c074800b065e0484072801308f607fc10481d90be207dc14893230385004e0068001000a002c00a801d005e0394197887308521c04544803117962f345e88db31fbe29740bb89cb237226c493d80130fcd00c600680010016005400e802f01ca0cbc4398429003603a43808121041a2a24286867b096612d401880c501ee026c083804300661b8499182090402386c205810280870034000887308521c0454487e71e7a314c6288e2b14ba005c8dc8e628067003400080051512002c3c6878f0f2a3c744d98caf1b66))) (q (q (ReplayFast.packedGroup 6 0xd3a001c00d1b6e2e140da80370186004c011848308fa0074003800f10e610a40018e6311be239475e87751a8e01ac039400980020034011801d000e003c439842900261c045448011189e31646298c511a9636dc7258a5d2202002418b840f057e09d424e401180020034011801d000e003c439842900261c0454487e7004e14143c78795005e09d413b849d0006103c30f80110c8d00be0068ae71b6e008c00e8007001e21cc214801301c200fc15f40238002003400e8007001e21cc21480130e022a24018847100460ee425a82e10a1a2f2c5e68f891c5e29742718173063644044d98d370492327468b4023805e003400080310a76167c00e8007001e21cc21480130e022a240118bcb179a3e247178a5d09c605cc88089b11bd23c142af896912da00f42d04023801a0004018801d000e003c43984290e022a2428680230fc22fd460b80330abe036c2d0834d007100ce000800d000a001c00784290e0221cc5448023197226cc4d88bf52202305c01880130fc200741f3853b0b3e11c46258693195240d44bc893f11ca05fc7ff805a80630034000801d000e003c2148a89006212d42868bd117a605dc0134031806200be0178c588063009c017cbd30045009e0068001000e003c43987011512004c5fa8c0b0095008e000800d0026003c0038a890852143400e83e710e62e146db81730046019482e402382e6485c31f401d801a0004002800f000e1c045448013001604b447b802708a2005427b810b0036008c1be878d003a1f9c3ac84710202226c185401d801a0014009802708fa005427b800b11ee04b40858ed104e60df416f8007001e21cc214801c804f000401384c9001a00140058013090e23dc096802e804f0004002800b11ee04b4009802708e20054017c4f702160c641be8f0b113645b2013c001001a001400588f7025a001c00788730852004c3808a89002a13dc0858ed104e6008c3c687e718b231446db8bd314ba0afc28689b1048a0ff42994023800a042c00588f7025a13dc768837d002639ac1198235077e45b40cd8230803b313c62c8f891b6e0c7c161805f0bf1003e00084c90002003c2288299001605340ac800700361ed40e0819f0336067499181b5078a3ccc1a9400f80020034009800b029a003c24385550992005a007c001001e1d6423884c90081003e00e8027001d005e00281590045003e000800f0f2a005a013c005001605340ac80f7022e0d8400d81b501c6066c79781c119760a640ed8328801f00040068005001605340ac80170f1a1e740078555063232ec0378326801f00040068005002e1e3c3ce801d001605340ac80070e022a24013802b19aa33446678bd3180e29741f380611e3a00bc4d992b1001e329a017c00d0002002c0a6836101f2006c00380c11d46067c10d9323040100ae0068001000a2a2404c40278002003400d8013000e2a2446f82e5004e3c745078cd519a22e14603926700ee026c2fc40278002003454484bb191e0f9a00bc001001a001400e800b029a056411e80170aaa008e020831919763d5c1938437133d005e0068001000e2a2438087e718b22f4c1f38c531c56313c6d989cb141e005c057401d801a0014005814d000e004c47b801d08f6121c5478555006235b489b8a17016900760028001001a002c0a688f70066001c3808a89003a008c3f38c5114ba314c7158c4f1b66004c01586c90abe00c4024802f08a20a6401380928093003400080071512124489086248067001427b808d232206d2018c00d000a002c47b814d02b2001c0098a8f0aaa3d5c6b680b51aea126c2048e07086a02446a681c1082e3492017c001000a003434887011512283c506893b13ca330466183bd001e107c10b402b8002003400387011512007401187e7189e352c03084c90119008e000800d000a002c47b814d000e004c3ac847100822a3c2aa8d6d016a35d424d8e071bf209346a688970612295c3a7945a803b00043c6879d0059001e002800100162a54264801b008e001c047872702d207242dd81c3088a0e240cf819b1976076c0da83010b16080411488ef0be5001e0028001001a004c0058a950992011c2438a83006201a400e80230fc61e3c3ca8007096a0b84015810f022a186c31186210826116c6058c0515ce2f4c71783510a1a0abc2d1402b800a0004006801d0026001c17084b500461f8c0058a950992011c2438a83006201a40158f891a9636cc27181730636283412489d91e5a0d3c5c58fdb1c5e2f3c629850d056e012a015c0050002003400e8013000e0b8425a80230fc6002c54a84c9008e121c541803117122f2c5f6834f06aa143415782b10c3e169a003c0050002003401187950f1e1f8c009800b152a13240238487150600c400e802b0ac60194003867b17922f346e58e2f0b46004408a8b6a8023237c472835e800f003400080050026007426480690062002c54a804700461e3c3ca80111f1236cc2438a83141e010c5068d4b206a37ac6258cc70a5a001a015c001001a0014009800b152a1324023848700d22a0c0088db3141a00747c481730062138c6a580230f2a1e3c69b8413198a001e003845a80230004006800500461e543c7801300162a542648047090e2a0c0188069003a2f2c33d8011021e045430d841308b601246058c071a6e2e146688cc5073a) (ReplayFast.packedGroup 6 0x106c02d81c9012602dc10e82008023006c04880e90052004400980891c360d4c11081c3016e1b840308a1d142e22d4051807680270044074801b012201f41198a3501a208d40ed819d1c360f141a982690d7600d2008c0e9012207dc0ec92b30161002603e8c531b8a0024056800f80da023c063830103360352004cc531b8a03a46f18028800f0054048807d000601ac039855d0036035c01e800700a621cc04a800900be02040fb815b0b4e03440ec8bf5096607fc5e9847b006d002600a809100fa026c035801d00fe03641288753010d001e035807d011e029c1804003802a001c0018c531b8a0054072800f00121c9c01480c701b20332004c00f1b320082001c01500060044004400381ca0dbc0014011801e0244072801100da1c9c05d802900f2026c06680b3013d004600980e50042366464a8bd30196322c7c4817309c636dc6d98d4b10e200440278047141a283c01180450186373c0218ad5192e09dc03284a0808b013c07289d70e76276c22d859d0a1e487c0228e1880471cdc05f402180fa02440104011812201f4008802180d6026c04e8013003a01cc02c81f700ea008401180cf0141016603e8091017a0c0402c80a90385000e0018066801b000c0d1800c81b7050400640d780060cfa06ac003031d01560018054818f00340018142803f000c00f40298006031a002c005005100ee00180050075034e001813681a3000c3e140cf800a1a9a000c003000a1a6400040cd800615f2065c67b001903261598000818b001424540c3966a0002060c005225d02fe00180051aa902f600292308177000c17840b98006399205bd323000102d600282cc8163000c96040af800a3f9a056d0a1001902ae0028cba8153000c94c40a7800600142c640a5800a000c70140a38006001447d40a1800a406a04fc003200902760028a948137000c0028dc2813300140018906812b00045b4800c812700143574091800a000c3e9408d800600145dd408b800a13da044c00509e902160028e948107000c095407f800607ea03ec003025d01ee0028a8e80f30eb40064077800a34c2039c003000a3e52038c00514ad01be00289e880db000c0c4406b8006059a031c00d157e0002030c5f10001016e07e800c80a71c040004051800a279a027c6fb000101362cf8000809714ec000404988fa0032023c6f500010116211800c807f00144f5403d8852003201cc471000100de286800c806734240004031801a2a24000402f85fe0002015c00115160032013cd1f001900963f380008047000c2f140218006178200ec0030ca90046001800d0002005400987e7002204bc0728009075a36644388c8b191a3e246d98e2f02e6138c1598a0f00161a3436885a700be01942fc8d372805004e0028a8d008d004600a8009001f0014001844d02b204bc3e981df00364e1c00f81c9038215ec28c819b043a32ec10081ff07ca1d1416c800302b20a947c888510cb1002e00280031aaa1ecc2968c43188e2f640658c8b1f12352c6d9817308b622fc5064009802a001e00280030fa613dc1c881f700e1000e000800308e213240074003801a00040098003090e08f40074003801a0004002800918b22f4c6278db31f123134005800302d2023c0038a890026007411e83e7053602ac0078011009e283c506871d18d214340b9893b139e4a5c39581dd096612d43398eff008a3c742b5818d12521e5453089610de62ea200ec00b000604b400a829a801300340098015001e004424386f300110046006800b000605a404780ab0036001c0e481c31bca113c0cd83dd036a46f41804009800200340048013000e2a2400a800f0016000c0b4808f015610a414d812d0fce354c3c78795127224dc00884b50a1a2f2c5e48bcd1f12372c52e82931362237c6a4401180020034009800f0016000c14d812d02d2023c05580071512004478e4009801a00040038a89002a003c005800302d2023c055885d10d2002437b86fd1f02268c2eb852b141e3bbc22d4009800200340038a89002a003c005800302d2023c0558429053604b400987e70f1e1e5400484b505c214345e58bc91f1236cc6e58293004a188c702400980020034009800f0016000c14d812d02d2023c055800715120024008c4bb07ce2f2c5e48f891b66372c015802505ca04547024009801a0004007800715123c749008008801f0014001808f00410026000800d0006002c0b4808f01560a6c096800710ba004c78780c305aa21a4214801b15123c745078cd1199e301c52e807700da26ba001c009001e3144001400f801a000429d859f0026008c2418487003a001c007887308521c045448fdf14ba26c44d9801104ea25b40cb82be802300040068007001e10a43808873151229744d98e2f0a76167c0098023090611f4243849d1bd6009c6254003801a0004008853b0b3e1d6400980230906121c23d8007001e21cc2148701151208f400d8209018606d401b800317ea302c65c89b1136600bc4b691f904161ccc0358550805f00340008007001e10a4380887315121d64011847b047a006c1048011000632e44d98bf500261f84241847d090e37ac0eb8027993e157c0db8d16802300342828022800700345738db7036a00dc011801d000e003c43984290026000c13a905901c20afc03588df11ca09241888d3f035e)) (q (ReplayFast.packedGroup 4 0x16c02080b500ba31a415181d90382367c05583e3001a02b464a8bd3006e01243798873191a29744d880271c5e0f1c4b686d71bd600cc64f8056801b0014003806b013601ec00e8ed500a217a2005c04d000500260258002800f00e400140058eb2000e00180018002002c002807c80030024018802b013601ac0178f85000205540034005801200c40178a63000a01bc0624005800a002c041802b013600bc000803114c6029403881ac800b00c4015809b005e00240008a6316f601bc002400b801200ac035802f0002001e0038072801300ac04d802f000200c45318389007e0012003c02b006200bc5318e3d015e357434d884d00de00ea001c003002a02440038099011602340048055005a0c640068d9906de018c6458db10109002604580990122074400c80d303ed001e00a807d0006001c008800f00060054003800910da014c0568025192a32346db8e2f0016017c0ac81f7203a169c01e809708f21b4405c82c28017001c0018015002202b46468a5d1916352c0048053004a21b403e800b007a01e44d885f90da6036c21e8735017d002e00180150022024403e801306de002c1288437003d004e18c8f2f002d002e0038003002a00440568c8d14ba322c6d9800900a60094436801b0122018c50680c9139e002c36486d31362) (q (ReplayFast.packedGroup 2 0x1c00081f7002a02440ec82a28003001c004800b0002001400a807d01220a8c00d8319016a010402e81d900b608d404681c10de631a425980ab0022367c1f18873078e00340568c95191a36dc5e98a5d006e009c4d88049001e47e406091b4801f001400080070006005418c8011012201f411a84b30036) (ReplayFast.packedGroup 0 0x15000201a40014001800a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700469 : (runProg 6 (evenMask 217) (s700469,get4 s700469 0) p700469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h12 h14 h16 h24 h40 h116 h118
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u76 := (R Z3896 u12 12)
  have u78 := (R Z3897 u14 14)
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2485 u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u78 Z719 78) u80 80),Z3168,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u25 Z1356 25),Z3671,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R u118 Z1953 118)⟩,⟨⟨(R u76 Z178 76),(R u49 Z2699 49),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z953,Z3279,Z953,Z953⟩,⟨Z1509,Z3806,Z1509,Z1509⟩,Z2076⟩,⟨⟨Z306,Z2830,Z306,Z306⟩,⟨Z1082,Z3368,Z1082,Z1082⟩,Z1606,Z2240⟩,⟨⟨(R u76 Z500 76),Z3033,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1200,Z3531,Z1200,Z1200⟩,Z1810,(R u78 Z2371 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2532 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z764,(R u118 Z3201 118),Z764,Z764⟩,⟨Z1403,Z3704,Z1403,Z1403⟩,Z1995⟩,⟨⟨(R u1 Z206 1),(R u118 Z2768 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z985 u81 81),Z3301,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1539,Z3850,Z1539,Z1539⟩,(R u41 Z2119 41)⟩,⟨⟨Z328,(R u118 Z2868 118),Z328,Z328⟩,⟨(R (R Z1121 u24 24) u54 54),Z3412,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,(R Z1653 u80 80),Z2266⟩,⟨⟨(R u76 Z546 76),Z3062,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1243,Z3568,Z1243,Z1243⟩,(R Z1839 u40 40),Z2396⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2590 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u16 (R (R Z799 u12 12) u14 14) 16),Z3234,(R u16 (R (R Z799 u12 12) u14 14) 16),(R u16 (R (R Z799 u12 12) u14 14) 16)⟩,⟨(R u76 Z1434 76),Z3750,(R u76 Z1434 76),(R u76 Z1434 76)⟩,Z2016⟩,⟨⟨Z244,(R u118 Z2784 118),Z244,Z244⟩,⟨(R Z1012 u24 24),Z3317,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1561,Z3869,Z1561,Z1561⟩,(R u105 Z2151 105)⟩,⟨⟨Z349,Z2963,Z349,Z349⟩,⟨Z1162,Z3449,Z1162,Z1162⟩,(R Z1734 u33 33),Z2300⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z3091,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u89 Z1273 89),Z3608,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1873,Z2416⟩⟩,⟨⟨⟨Z147,Z2639,Z147,Z147⟩,⟨Z922,Z3263,Z922,Z922⟩,⟨(R u25 Z1466 25),Z3771,(R u25 Z1466 25),(R u25 Z1466 25)⟩,Z2060⟩,⟨⟨(R u78 Z282 78),Z2804,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1044,Z3335,Z1044,Z1044⟩,⟨Z1585,Z3885,Z1585,Z1585⟩,(R u105 Z2199 105)⟩,⟨⟨Z398,Z2999,Z398,Z398⟩,⟨Z1181,Z3505,Z1181,Z1181⟩,Z1771,Z2340⟩,⟨⟨(R u78 Z653 78),Z3121,(R u78 Z653 78),(R u78 Z653 78)⟩,⟨(R u89 Z1317 89),Z3644,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1912,(R u16 Z2439 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2491 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u78 Z723 78) u80 80),(R Z3180 u54 54),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u89 Z1370 89),Z3677,(R u89 Z1370 89),(R u89 Z1370 89)⟩,(R u118 Z1964 118)⟩,⟨⟨(R u76 Z182 76),(R u118 (R u113 Z2712 113) 118),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z960 u17 17),Z3283,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1518,Z3826,Z1518,Z1518⟩,Z2081⟩,⟨⟨Z310,Z2834,Z310,Z310⟩,⟨(R Z1091 u81 81),Z3376,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u16 Z1618 16),Z2254⟩,⟨⟨(R u78 Z504 78),Z3043,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1231,Z3538,Z1231,Z1231⟩,(R Z1815 u97 97),(R u78 Z2375 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u118 (R u113 Z2555 113) 118),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z768,Z3222,Z768,Z768⟩,⟨Z1412,Z3716,Z1412,Z1412⟩,(R Z2000 u40 40)⟩,⟨⟨(R u1 Z213 1),(R u118 Z2772 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z991,Z3305,Z991,Z991⟩,⟨(R u78 Z1543 78),Z3856,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u41 Z2123 41)⟩,⟨⟨Z332,Z2875,Z332,Z332⟩,⟨(R u118 Z1130 118),Z3418,(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R Z1658 u80 80),Z2270⟩,⟨⟨Z556,Z3072,Z556,Z556⟩,⟨Z1247,Z3577,Z1247,Z1247⟩,(R Z1844 u40 40),Z2400⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2613 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z896,Z3241,Z896,Z896⟩,⟨Z1438,Z3755,Z1438,Z1438⟩,Z2021⟩,⟨⟨Z257,Z2789,Z257,Z257⟩,⟨Z1018,Z3321,Z1018,Z1018⟩,⟨Z1568,Z3873,Z1568,Z1568⟩,Z2170⟩,⟨⟨(R u16 Z358 16),(R Z2971 u57 57),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1166,Z3471,Z1166,Z1166⟩,Z1750,(R u105 Z2309 105)⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z3102 u116 116),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u25 Z1289 25),Z3614,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1880,Z2423⟩⟩,⟨⟨⟨Z154,Z2643,Z154,Z154⟩,⟨Z926,Z3267,Z926,Z926⟩,⟨(R u89 Z1479 89),Z3778,(R u89 Z1479 89),(R u89 Z1479 89)⟩,Z2064⟩,⟨⟨(R u78 Z287 78),Z2815,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1051,Z3340,Z1051,Z1051⟩,⟨Z1589,Z3901,Z1589,Z1589⟩,(R u105 Z2209 105)⟩,⟨⟨(R Z404 u80 80),Z3007,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1185,Z3510,Z1185,Z1185⟩,Z1782,(R Z2352 u14 14)⟩,⟨⟨Z660,Z3134,Z660,Z660⟩,⟨(R u89 Z1321 89),Z3651,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R Z1922 u97 97),Z2462⟩⟩⟩,⟨⟨⟨⟨Z35,(R u113 Z2511 113),Z35,Z35⟩,⟨(R u16 Z732 16),(R u118 Z3186 118),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u89 Z1380 89),Z3683,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z1972⟩,⟨⟨Z186,(R u113 Z2719 113),Z186,Z186⟩,⟨Z969,Z3293,Z969,Z969⟩,⟨Z1528,Z3830,Z1528,Z1528⟩,(R u41 Z2090 41)⟩,⟨⟨Z317,Z2839,Z317,Z317⟩,⟨Z1100,Z3385,Z1100,Z1100⟩,Z1636,(R u76 Z2258 76)⟩,⟨⟨(R (R Z533 u9 9) u12 12),(R Z3048 u121 121),(R (R Z533 u9 9) u12 12),(R (R Z533 u9 9) u12 12)⟩,⟨Z1235,Z3543,Z1235,Z1235⟩,Z1821,Z2385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z773 u80 80),Z3226,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u76 Z1426 76),Z3726,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2007⟩,⟨⟨(R u65 Z226 65),(R u118 Z2776 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z998,Z3309,Z998,Z998⟩,⟨Z1548,Z3860,Z1548,Z1548⟩,Z2143⟩,⟨⟨Z336,(R u118 Z2882 118),Z336,Z336⟩,⟨(R u118 Z1137 118),Z3427,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1725,(R u41 Z2282 41)⟩,⟨⟨(R u76 Z594 76),Z3077,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1251,Z3586,Z1251,Z1251⟩,Z1857,Z2405⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u113 Z2617 113),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z900,Z3251,Z900,Z900⟩,⟨Z1447,Z3760,Z1447,Z1447⟩,Z2025⟩,⟨⟨Z266,Z2793,Z266,Z266⟩,⟨Z1029,Z3325,Z1029,Z1029⟩,⟨Z1572,Z3877,Z1572,Z1572⟩,(R u41 Z2181 41)⟩,⟨⟨Z382,Z2987,Z382,Z382⟩,⟨(R Z1170 u24 24),Z3488,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1754,(R u105 Z2319 105)⟩,⟨⟨(R (R Z639 u9 9) u14 14),Z3107,(R (R Z639 u9 9) u14 14),(R (R Z639 u9 9) u14 14)⟩,⟨(R u25 Z1293 25),Z3618,(R u25 Z1293 25),(R u25 Z1293 25)⟩,(R Z1893 u33 33),Z2427⟩⟩,⟨⟨⟨(R Z163 u12 12),Z2647,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z934 u81 81),Z3271,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u89 Z1486 89),Z3784,(R u89 Z1486 89),(R u89 Z1486 89)⟩,Z2068⟩,⟨⟨(R u78 Z291 78),Z2819,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1063 u17 17),Z3347,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1596,Z3907,Z1596,Z1596⟩,Z2221⟩,⟨⟨(R (R (R Z480 u9 9) u12 12) u14 14),Z3017,(R (R (R Z480 u9 9) u12 12) u14 14),(R (R (R Z480 u9 9) u12 12) u14 14)⟩,⟨Z1189,Z3519,Z1189,Z1189⟩,(R Z1791 u33 33),Z2363⟩,⟨⟨(R u78 Z704 78),Z3147,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1340,Z3656,Z1340,Z1340⟩,Z1931,Z2467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2525 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z750,(R u118 Z3193 118),Z750,Z750⟩,⟨Z1392,Z3697,Z1392,Z1392⟩,Z1990⟩,⟨⟨(R u1 Z195 1),(R u113 Z2726 113),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z979,Z3297,Z979,Z979⟩,⟨Z1535,Z3845,Z1535,Z1535⟩,(R u105 Z2106 105)⟩,⟨⟨Z321,(R (R (R Z2863 u24 24) u40 40) u54 54),Z321,Z321⟩,⟨(R Z1116 u24 24),Z3394,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1643,(R u76 Z2262 76)⟩,⟨⟨(R Z538 u9 9),Z3054,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1239,Z3559,Z1239,Z1239⟩,Z1828,Z2389⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2579 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u16 Z785 16),Z3230,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u76 Z1430 76),Z3735,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2012⟩,⟨⟨(R u65 Z233 65),(R u118 Z2780 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1005,Z3313,Z1005,Z1005⟩,⟨Z1557,Z3864,Z1557,Z1557⟩,(R u105 Z2147 105)⟩,⟨⟨Z343,Z2958,Z343,Z343⟩,⟨Z1148,Z3443,Z1148,Z1148⟩,Z1729,(R u41 Z2289 41)⟩,⟨⟨(R u76 Z601 76),Z3084,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u25 Z1257 25),Z3594,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R Z1868 u116 116),Z2412⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2635,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z907 u17 17),Z3259,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u25 Z1458 25),Z3764,(R u25 Z1458 25),(R u25 Z1458 25)⟩,Z2029⟩,⟨⟨(R u78 Z275 78),Z2797,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1039 u116 116),Z3329,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1581,Z3881,Z1581,Z1581⟩,(R u41 Z2186 41)⟩,⟨⟨Z389,(R Z2993 u121 121),Z389,Z389⟩,⟨Z1174,Z3496,Z1174,Z1174⟩,(R Z1762 u97 97),Z2329⟩,⟨⟨(R u78 Z646 78),Z3114,(R u78 Z646 78),(R u78 Z646 78)⟩,⟨(R u25 Z1298 25),Z3633,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1900,Z2432⟩⟩,⟨⟨⟨Z174,(R u49 Z2692 49),Z174,Z174⟩,⟨Z943,Z3275,Z943,Z943⟩,⟨Z1497,Z3792,Z1497,Z1497⟩,Z2072⟩,⟨⟨Z302,Z2823,Z302,Z302⟩,⟨Z1071,Z3355,Z1071,Z1071⟩,⟨Z1601,Z3911,Z1601,Z1601⟩,Z2231⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z3025 u57 57),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1196,Z3525,Z1196,Z1196⟩,Z1799,Z2367⟩,⟨⟨(R u78 Z714 78),(R Z3157 u121 121),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u25 Z1345 25),Z3665,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1946 u40 40),Z2475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2486 u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u78 Z720 78) u80 80),Z3174,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1366,Z3672,Z1366,Z1366⟩,(R u118 Z1956 118)⟩,⟨⟨Z179,(R u49 Z2700 49),Z179,Z179⟩,⟨Z954,Z3280,Z954,Z954⟩,⟨Z1511,Z3808,Z1511,Z1511⟩,Z2077⟩,⟨⟨Z307,Z2831,Z307,Z307⟩,⟨Z1083,Z3370,Z1083,Z1083⟩,Z1607,(R Z2245 u12 12)⟩,⟨⟨(R u76 Z501 76),Z3034,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1228,Z3533,Z1228,Z1228⟩,Z1811,Z2372⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2548 u54 54),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z765,(R u118 Z3202 118),Z765,Z765⟩,⟨Z1405,Z3706,Z1405,Z1405⟩,Z1997⟩,⟨⟨(R u1 Z207 1),(R u118 Z2769 118),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z986 u81 81),Z3302,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u78 Z1540 78),Z3852,(R u78 Z1540 78),(R u78 Z1540 78)⟩,(R u41 Z2120 41)⟩,⟨⟨Z329,(R u118 Z2869 118),Z329,Z329⟩,⟨(R u118 Z1125 118),Z3413,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R Z1655 u80 80),(R u76 Z2267 76)⟩,⟨⟨(R u76 Z547 76),Z3066,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1244,Z3570,Z1244,Z1244⟩,(R Z1840 u40 40),Z2397⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2591 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z883,Z3235,Z883,Z883⟩,⟨Z1435,Z3752,Z1435,Z1435⟩,Z2018⟩,⟨⟨Z247,(R u118 Z2785 118),Z247,Z247⟩,⟨(R Z1014 u24 24),Z3318,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1562,Z3870,Z1562,Z1562⟩,(R u105 Z2152 105)⟩,⟨⟨Z352,Z2964,Z352,Z352⟩,⟨Z1163,Z3465,Z1163,Z1163⟩,(R Z1736 u33 33),(R u105 Z2303 105)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z3099 u116 116),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u89 Z1277 89),Z3609,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1874,Z2417⟩⟩,⟨⟨⟨Z148,Z2640,Z148,Z148⟩,⟨Z923,Z3264,Z923,Z923⟩,⟨Z1471,Z3773,Z1471,Z1471⟩,Z2061⟩,⟨⟨(R u78 Z284 78),Z2805,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1045,Z3337,Z1045,Z1045⟩,⟨Z1586,Z3886,Z1586,Z1586⟩,(R u105 Z2200 105)⟩,⟨⟨(R Z400 u80 80),Z3004,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1182,Z3506,Z1182,Z1182⟩,Z1772,Z2341⟩,⟨⟨(R u78 Z654 78),(R Z3130 u57 57),(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u89 Z1318 89),Z3645,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1913,(R u16 Z2442 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,Z3181,Z724,Z724⟩,⟨(R u89 Z1371 89),Z3679,(R u89 Z1371 89),(R u89 Z1371 89)⟩,(R u118 Z1966 118)⟩,⟨⟨Z183,(R u118 (R u113 Z2713 113) 118),Z183,Z183⟩,⟨(R Z962 u17 17),Z3284,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1521 u14 14),Z3827,(R Z1521 u14 14),(R Z1521 u14 14)⟩,Z2082⟩,⟨⟨Z314,Z2835,Z314,Z314⟩,⟨(R Z1093 u81 81),Z3378,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u16 Z1622 16),Z2255⟩,⟨⟨Z505,Z3044,Z505,Z505⟩,⟨Z1232,Z3539,Z1232,Z1232⟩,(R Z1817 u97 97),Z2376⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2556 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z769,Z3223,Z769,Z769⟩,⟨(R Z1417 u12 12),Z3719,(R Z1417 u12 12),(R Z1417 u12 12)⟩,(R Z2001 u40 40)⟩,⟨⟨Z218,(R u118 Z2773 118),Z218,Z218⟩,⟨Z992,Z3306,Z992,Z992⟩,⟨Z1544,Z3857,Z1544,Z1544⟩,(R u41 Z2125 41)⟩,⟨⟨Z333,Z2876,Z333,Z333⟩,⟨(R u118 Z1131 118),Z3420,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1712,Z2276⟩,⟨⟨Z557,Z3073,Z557,Z557⟩,⟨Z1248,Z3579,Z1248,Z1248⟩,Z1848,Z2401⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u113 Z2614 113),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z897,Z3245,Z897,Z897⟩,⟨(R u76 Z1439 76),Z3756,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2022⟩,⟨⟨Z259,Z2790,Z259,Z259⟩,⟨Z1020,Z3322,Z1020,Z1020⟩,⟨Z1569,Z3874,Z1569,Z1569⟩,(R u41 Z2171 41)⟩,⟨⟨(R u16 Z364 16),Z2983,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1167,Z3472,Z1167,Z1167⟩,Z1751,(R u105 Z2313 105)⟩,⟨⟨Z618,(R Z3103 u116 116),Z618,Z618⟩,⟨(R u25 Z1290 25),Z3615,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1881,Z2424⟩⟩,⟨⟨⟨Z157,Z2644,Z157,Z157⟩,⟨Z928,Z3268,Z928,Z928⟩,⟨(R u89 Z1480 89),Z3780,(R u89 Z1480 89),(R u89 Z1480 89)⟩,Z2065⟩,⟨⟨(R u78 Z288 78),Z2816,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1052,Z3341,Z1052,Z1052⟩,⟨Z1593,Z3902,Z1593,Z1593⟩,(R u105 Z2210 105)⟩,⟨⟨(R Z405 u80 80),Z3008,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1186,Z3512,Z1186,Z1186⟩,Z1783,Z2357⟩,⟨⟨(R Z670 u73 73),Z3135,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u89 Z1322 89),Z3652,(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R Z1923 u97 97),Z2463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 Z733 16),(R u118 Z3189 118),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u89 Z1381 89),Z3684,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z1977⟩,⟨⟨(R u76 Z187 76),(R u113 Z2720 113),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z970,Z3294,Z970,Z970⟩,⟨(R u78 Z1529 78),Z3831,(R u78 Z1529 78),(R u78 Z1529 78)⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z318,Z2840,Z318,Z318⟩,⟨Z1101,Z3388,Z1101,Z1101⟩,Z1637,(R u76 Z2259 76)⟩,⟨⟨(R (R Z534 u9 9) u12 12),(R Z3049 u121 121),(R (R Z534 u9 9) u12 12),(R (R Z534 u9 9) u12 12)⟩,⟨Z1236,Z3553,Z1236,Z1236⟩,Z1822,Z2386⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u49 Z2576 49),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z774 u80 80),Z3227,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1427,Z3730,Z1427,Z1427⟩,Z2009⟩,⟨⟨(R u65 Z227 65),(R u118 Z2777 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z999,Z3310,Z999,Z999⟩,⟨Z1553,Z3861,Z1553,Z1553⟩,(R u105 Z2144 105)⟩,⟨⟨Z340,(R Z2891 u116 116),Z340,Z340⟩,⟨(R u118 Z1139 118),Z3428,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1726,(R u41 Z2283 41)⟩,⟨⟨(R u76 Z595 76),Z3078,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1252,Z3587,Z1252,Z1252⟩,(R Z1865 u116 116),Z2408⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2626 u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z901,Z3252,Z901,Z901⟩,⟨(R u25 Z1448 25),Z3761,(R u25 Z1448 25),(R u25 Z1448 25)⟩,Z2026⟩,⟨⟨(R Z268 u14 14),Z2794,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1036,Z3326,Z1036,Z1036⟩,⟨Z1573,Z3878,Z1573,Z1573⟩,(R u41 Z2182 41)⟩,⟨⟨Z383,Z2988,Z383,Z383⟩,⟨(R Z1171 u24 24),Z3491,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1756,(R u105 Z2320 105)⟩,⟨⟨(R (R Z640 u9 9) u14 14),Z3108,(R (R Z640 u9 9) u14 14),(R (R Z640 u9 9) u14 14)⟩,⟨(R u25 Z1295 25),Z3619,(R u25 Z1295 25),(R u25 Z1295 25)⟩,(R Z1896 u33 33),Z2428⟩⟩,⟨⟨⟨(R Z165 u12 12),Z2648,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z936,Z3272,Z936,Z936⟩,⟨(R u89 Z1490 89),Z3787,(R u89 Z1490 89),(R u89 Z1490 89)⟩,Z2069⟩,⟨⟨(R u78 Z293 78),Z2820,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1067 u17 17),Z3349,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1597,Z3908,Z1597,Z1597⟩,Z2223⟩,⟨⟨(R (R (R Z481 u9 9) u12 12) u14 14),Z3018,(R (R (R Z481 u9 9) u12 12) u14 14),(R (R (R Z481 u9 9) u12 12) u14 14)⟩,⟨Z1192,Z3521,Z1192,Z1192⟩,Z1796,(R u78 Z2364 78)⟩,⟨⟨(R u78 Z705 78),(R Z3152 u121 121),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1341,Z3658,Z1341,Z1341⟩,Z1933,Z2469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u49 Z2526 49),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z761,(R u118 Z3195 118),Z761,Z761⟩,⟨Z1394,Z3699,Z1394,Z1394⟩,Z1992⟩,⟨⟨(R u1 Z199 1),(R u118 Z2762 118),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z980,Z3298,Z980,Z980⟩,⟨(R u78 Z1536 78),Z3847,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z322,(R (R (R Z2864 u24 24) u40 40) u54 54),Z322,Z322⟩,⟨(R (R Z1117 u24 24) u54 54),Z3395,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,Z1645,Z2263⟩,⟨⟨(R u76 Z543 76),Z3055,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1240,Z3560,Z1240,Z1240⟩,Z1832,Z2390⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2586 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u16 Z786 16),Z3231,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1431,Z3738,Z1431,Z1431⟩,Z2013⟩,⟨⟨(R u65 Z237 65),(R u118 Z2781 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1009,Z3314,Z1009,Z1009⟩,⟨Z1558,Z3865,Z1558,Z1558⟩,(R u105 Z2148 105)⟩,⟨⟨Z344,Z2959,Z344,Z344⟩,⟨Z1159,Z3445,Z1159,Z1159⟩,Z1730,(R u41 Z2293 41)⟩,⟨⟨(R u76 Z605 76),Z3085,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u25 Z1261 25),Z3596,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1869 u116 116),Z2413⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2636,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z908 u17 17),Z3260,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u25 Z1459 25),Z3765,(R u25 Z1459 25),(R u25 Z1459 25)⟩,Z2057⟩,⟨⟨Z276,Z2801,Z276,Z276⟩,⟨(R Z1040 u116 116),Z3331,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1582,Z3882,Z1582,Z1582⟩,Z2195⟩,⟨⟨Z391,(R Z2994 u121 121),Z391,Z391⟩,⟨Z1177,Z3500,Z1177,Z1177⟩,(R Z1763 u97 97),Z2331⟩,⟨⟨(R u78 Z647 78),Z3115,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1314,Z3637,Z1314,Z1314⟩,Z1901,Z2433⟩⟩,⟨⟨⟨(R u76 Z175 76),(R u49 Z2693 49),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z944,Z3276,Z944,Z944⟩,⟨Z1500,Z3794,Z1500,Z1500⟩,Z2073⟩,⟨⟨Z303,Z2827,Z303,Z303⟩,⟨Z1072,Z3357,Z1072,Z1072⟩,⟨Z1603,Z3914,Z1603,Z1603⟩,Z2234⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z3030,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨Z1197,Z3527,Z1197,Z1197⟩,Z1800,(R u78 Z2368 78)⟩,⟨⟨(R u78 Z715 78),Z3158,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u25 Z1352 25),Z3666,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R (R Z1947 u40 40) u54 54),Z2478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2487 u80 80),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u78 Z721 78) u80 80),Z3177,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u89 Z1368 89),Z3674,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R u118 Z1958 118)⟩,⟨⟨Z180,(R Z2705 u54 54),Z180,Z180⟩,⟨Z955,Z3281,Z955,Z955⟩,⟨Z1513,Z3809,Z1513,Z1513⟩,Z2079⟩,⟨⟨Z308,Z2832,Z308,Z308⟩,⟨Z1084,Z3372,Z1084,Z1084⟩,(R u16 Z1609 16),(R Z2246 u12 12)⟩,⟨⟨(R u78 Z502 78),Z3035,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1229,Z3534,Z1229,Z1229⟩,(R Z1813 u97 97),(R u78 Z2373 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u118 (R u113 Z2553 113) 118),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z766,Z3207,Z766,Z766⟩,⟨Z1407,Z3708,Z1407,Z1407⟩,(R Z1998 u40 40)⟩,⟨⟨(R u1 Z211 1),(R u118 Z2770 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z988 u81 81),Z3303,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1541,Z3854,Z1541,Z1541⟩,(R u41 Z2121 41)⟩,⟨⟨Z330,(R u118 Z2870 118),Z330,Z330⟩,⟨Z1127,Z3415,Z1127,Z1127⟩,(R Z1656 u80 80),(R u76 Z2268 76)⟩,⟨⟨(R u76 Z548 76),Z3067,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1245,Z3572,Z1245,Z1245⟩,(R Z1841 u40 40),Z2398⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2600,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z894,Z3236,Z894,Z894⟩,⟨(R u76 Z1436 76),Z3753,(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2019⟩,⟨⟨Z250,(R u118 Z2786 118),Z250,Z250⟩,⟨(R Z1015 u24 24),Z3319,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1563,Z3871,Z1563,Z1563⟩,(R u105 Z2153 105)⟩,⟨⟨Z353,Z2965,Z353,Z353⟩,⟨Z1164,Z3467,Z1164,Z1164⟩,(R Z1737 u33 33),(R u105 Z2307 105)⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z3100 u116 116),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3610,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1875,Z2418⟩⟩,⟨⟨⟨Z151,Z2641,Z151,Z151⟩,⟨Z924,Z3265,Z924,Z924⟩,⟨(R u89 Z1474 89),Z3774,(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2062⟩,⟨⟨Z285,Z2806,Z285,Z285⟩,⟨Z1046,Z3338,Z1046,Z1046⟩,⟨Z1587,Z3893,Z1587,Z1587⟩,(R u105 Z2207 105)⟩,⟨⟨(R Z401 u80 80),Z3005,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1183,Z3508,Z1183,Z1183⟩,Z1774,Z2343⟩,⟨⟨Z658,(R Z3131 u57 57),Z658,Z658⟩,⟨(R u89 Z1319 89),Z3647,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R Z1918 u97 97),(R u16 Z2448 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2506 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z727 16),(R Z3182 u54 54),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u89 Z1378 89),Z3680,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u118 Z1967 118)⟩,⟨⟨(R u76 Z184 76),(R u118 (R u113 Z2714 113) 118),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z967,Z3291,Z967,Z967⟩,⟨(R Z1523 u14 14),Z3828,(R Z1523 u14 14),(R Z1523 u14 14)⟩,(R u41 Z2085 41)⟩,⟨⟨Z315,Z2836,Z315,Z315⟩,⟨(R Z1094 u81 81),Z3380,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1628 u24 24),(R u76 Z2256 76)⟩,⟨⟨Z512,Z3045,Z512,Z512⟩,⟨Z1233,Z3540,Z1233,Z1233⟩,Z1818,Z2382⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2557 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z3224,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1418 u12 12),Z3722,(R Z1418 u12 12),(R Z1418 u12 12)⟩,(R Z2002 u40 40)⟩,⟨⟨(R u65 Z221 65),(R u118 Z2774 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z993,Z3307,Z993,Z993⟩,⟨(R u78 Z1545 78),Z3858,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u41 Z2126 41)⟩,⟨⟨Z334,(R u118 Z2880 118),Z334,Z334⟩,⟨Z1133,Z3424,Z1133,Z1133⟩,Z1723,(R u41 Z2277 41)⟩,⟨⟨(R Z564 u73 73),Z3074,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1249,Z3581,Z1249,Z1249⟩,Z1851,Z2402⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u113 Z2615 113),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z898,Z3248,Z898,Z898⟩,⟨(R u76 Z1440 76),Z3758,(R u76 Z1440 76),(R u76 Z1440 76)⟩,Z2023⟩,⟨⟨Z260,Z2791,Z260,Z260⟩,⟨Z1021,Z3323,Z1021,Z1021⟩,⟨Z1570,Z3875,Z1570,Z1570⟩,(R u41 Z2172 41)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z2984,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1168,Z3473,Z1168,Z1168⟩,Z1752,(R u105 Z2314 105)⟩,⟨⟨Z633,(R Z3104 u116 116),Z633,Z633⟩,⟨(R u25 Z1291 25),Z3616,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1885,Z2425⟩⟩,⟨⟨⟨Z160,Z2645,Z160,Z160⟩,⟨(R Z932 u81 81),Z3269,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u89 Z1484 89),Z3782,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2066⟩,⟨⟨Z289,Z2817,Z289,Z289⟩,⟨Z1056,Z3342,Z1056,Z1056⟩,⟨Z1594,Z3903,Z1594,Z1594⟩,(R u105 Z2211 105)⟩,⟨⟨Z459,Z3009,Z459,Z459⟩,⟨Z1187,Z3514,Z1187,Z1187⟩,Z1784,Z2358⟩,⟨⟨(R u78 Z702 78),Z3141,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u89 Z1323 89),Z3653,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1924,Z2464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2522,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 Z734 16),Z3190,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u89 Z1382 89),Z3686,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z1988⟩,⟨⟨Z190,(R u113 Z2724 113),Z190,Z190⟩,⟨Z971,Z3295,Z971,Z971⟩,⟨Z1530,Z3832,Z1530,Z1530⟩,(R u105 Z2101 105)⟩,⟨⟨Z319,(R (R Z2861 u40 40) u54 54),Z319,Z319⟩,⟨Z1103,Z3392,Z1103,Z1103⟩,Z1639,Z2260⟩,⟨⟨(R (R Z535 u9 9) u12 12),(R Z3051 u121 121),(R (R Z535 u9 9) u12 12),(R (R Z535 u9 9) u12 12)⟩,⟨Z1237,Z3555,Z1237,Z1237⟩,Z1826,Z2387⟩⟩,⟨⟨⟨Z87,(R u49 Z2577 49),Z87,Z87⟩,⟨(R Z775 u80 80),Z3228,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u76 Z1428 76),Z3732,(R u76 Z1428 76),(R u76 Z1428 76)⟩,Z2010⟩,⟨⟨(R u65 Z231 65),(R u118 Z2778 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1003,Z3311,Z1003,Z1003⟩,⟨Z1555,Z3862,Z1555,Z1555⟩,(R u105 Z2145 105)⟩,⟨⟨Z341,Z2946,Z341,Z341⟩,⟨(R u118 Z1140 118),Z3430,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1727,(R u41 Z2287 41)⟩,⟨⟨(R u76 Z599 76),Z3081,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1253,Z3589,Z1253,Z1253⟩,Z1866,Z2410⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2633,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z902,Z3256,Z902,Z902⟩,⟨(R u25 Z1452 25),Z3762,(R u25 Z1452 25),(R u25 Z1452 25)⟩,Z2027⟩,⟨⟨(R Z269 u14 14),Z2795,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1037 u116 116),Z3327,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1576,Z3879,Z1576,Z1576⟩,(R u41 Z2183 41)⟩,⟨⟨Z385,Z2990,Z385,Z385⟩,⟨(R Z1172 u24 24),Z3493,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1759 u97 97),(R u105 Z2321 105)⟩,⟨⟨(R (R Z641 u9 9) u14 14),Z3109,(R (R Z641 u9 9) u14 14),(R (R Z641 u9 9) u14 14)⟩,⟨(R u25 Z1296 25),Z3620,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1897 u33 33),Z2429⟩⟩,⟨⟨⟨(R u76 Z172 76),Z2652,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z941,Z3273,Z941,Z941⟩,⟨(R u89 Z1491 89),Z3789,(R u89 Z1491 89),(R u89 Z1491 89)⟩,Z2070⟩,⟨⟨Z296,Z2821,Z296,Z296⟩,⟨(R Z1068 u17 17),Z3351,(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1598,Z3909,Z1598,Z1598⟩,Z2228⟩,⟨⟨(R (R (R Z482 u9 9) u12 12) u14 14),(R Z3022 u57 57),(R (R (R Z482 u9 9) u12 12) u14 14),(R (R (R Z482 u9 9) u12 12) u14 14)⟩,⟨Z1193,Z3522,Z1193,Z1193⟩,Z1797,(R u78 Z2365 78)⟩,⟨⟨(R u78 Z706 78),(R Z3153 u121 121),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u25 Z1342 25),Z3660,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1942,Z2472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u49 Z2530 49),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z762,(R u118 Z3198 118),Z762,Z762⟩,⟨Z1399,Z3701,Z1399,Z1399⟩,Z1993⟩,⟨⟨(R u1 Z200 1),(R u118 Z2763 118),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z983 u81 81),Z3299,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1537,Z3848,Z1537,Z1537⟩,Z2117⟩,⟨⟨Z323,(R (R Z2865 u24 24) u40 40),Z323,Z323⟩,⟨(R (R Z1118 u24 24) u54 54),Z3397,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1647,(R u76 Z2264 76)⟩,⟨⟨(R u76 Z544 76),Z3056,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1241,Z3561,Z1241,Z1241⟩,Z1833,Z2391⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2588 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u16 Z787 16),Z3232,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u76 Z1432 76),Z3739,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2014⟩,⟨⟨(R u65 Z238 65),(R u118 Z2782 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1010 u24 24),Z3315,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1559,Z3866,Z1559,Z1559⟩,(R u105 Z2149 105)⟩,⟨⟨Z345,Z2960,Z345,Z345⟩,⟨Z1160,Z3446,Z1160,Z1160⟩,Z1731,(R u41 Z2294 41)⟩,⟨⟨(R u76 Z606 76),Z3088,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3598,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R Z1870 u116 116),Z2414⟩⟩,⟨⟨⟨Z139,Z2637,Z139,Z139⟩,⟨Z920,Z3261,Z920,Z920⟩,⟨(R u25 Z1464 25),Z3767,(R u25 Z1464 25),(R u25 Z1464 25)⟩,Z2058⟩,⟨⟨Z277,Z2802,Z277,Z277⟩,⟨(R Z1041 u116 116),Z3332,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1583,Z3883,Z1583,Z1583⟩,(R u105 Z2197 105)⟩,⟨⟨Z392,(R Z2996 u121 121),Z392,Z392⟩,⟨Z1179,Z3501,Z1179,Z1179⟩,Z1765,Z2332⟩,⟨⟨(R u78 Z648 78),Z3119,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u89 Z1315 89),Z3639,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1906,Z2434⟩⟩,⟨⟨⟨(R u76 Z176 76),(R u49 Z2694 49),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z945,Z3277,Z945,Z945⟩,⟨Z1502,Z3801,Z1502,Z1502⟩,Z2074⟩,⟨⟨Z304,Z2828,Z304,Z304⟩,⟨Z1076,Z3359,Z1076,Z1076⟩,⟨Z1604,Z3915,Z1604,Z1604⟩,Z2235⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z3031,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1198,Z3528,Z1198,Z1198⟩,Z1801,Z2369⟩,⟨⟨(R u78 Z716 78),Z3164,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u25 Z1354 25),Z3668,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R (R Z1948 u40 40) u54 54),(R Z2483 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2490 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u78 Z722 78),(R Z3179 u54 54),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u89 Z1369 89),Z3675,(R u89 Z1369 89),(R u89 Z1369 89)⟩,(R u118 Z1960 118)⟩,⟨⟨(R u76 Z181 76),(R u118 (R u113 Z2708 113) 118),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z957 u17 17),Z3282,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1515,Z3823,Z1515,Z1515⟩,Z2080⟩,⟨⟨Z309,Z2833,Z309,Z309⟩,⟨(R Z1090 u81 81),Z3375,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R u16 Z1612 16),(R Z2247 u12 12)⟩,⟨⟨(R u78 Z503 78),Z3042,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1230,Z3536,Z1230,Z1230⟩,(R Z1814 u97 97),(R u78 Z2374 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u118 (R u113 Z2554 113) 118),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z767,Z3211,Z767,Z767⟩,⟨Z1409,Z3710,Z1409,Z1409⟩,(R Z1999 u40 40)⟩,⟨⟨(R u1 Z212 1),(R u118 Z2771 118),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z989,Z3304,Z989,Z989⟩,⟨(R u78 Z1542 78),Z3855,(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R u41 Z2122 41)⟩,⟨⟨Z331,Z2874,Z331,Z331⟩,⟨(R u118 Z1128 118),Z3417,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R Z1657 u80 80),(R u76 Z2269 76)⟩,⟨⟨Z555,Z3068,Z555,Z555⟩,⟨Z1246,Z3575,Z1246,Z1246⟩,(R Z1843 u40 40),Z2399⟩⟩,⟨⟨⟨Z113,(R u113 Z2612 113),Z113,Z113⟩,⟨Z895,Z3240,Z895,Z895⟩,⟨(R u76 Z1437 76),Z3754,(R u76 Z1437 76),(R u76 Z1437 76)⟩,Z2020⟩,⟨⟨Z251,Z2787,Z251,Z251⟩,⟨Z1016,Z3320,Z1016,Z1016⟩,⟨Z1567,Z3872,Z1567,Z1567⟩,Z2169⟩,⟨⟨(R u16 Z355 16),(R Z2970 u57 57),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1165,Z3470,Z1165,Z1165⟩,Z1749,(R u105 Z2308 105)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z3101,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1288,Z3613,Z1288,Z1288⟩,Z1879,Z2422⟩⟩,⟨⟨⟨Z153,Z2642,Z153,Z153⟩,⟨Z925,Z3266,Z925,Z925⟩,⟨(R u89 Z1478 89),Z3776,(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2063⟩,⟨⟨Z286,Z2807,Z286,Z286⟩,⟨Z1050,Z3339,Z1050,Z1050⟩,⟨Z1588,Z3898,Z1588,Z1588⟩,(R u105 Z2208 105)⟩,⟨⟨(R Z403 u80 80),Z3006,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1184,Z3509,Z1184,Z1184⟩,Z1775,Z2346⟩,⟨⟨Z659,Z3133,Z659,Z659⟩,⟨(R u89 Z1320 89),Z3649,(R u89 Z1320 89),(R u89 Z1320 89)⟩,(R Z1920 u97 97),(R Z2456 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u113 Z2507 113),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u16 Z728 16),(R Z3184 u54 54),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u89 Z1379 89),Z3682,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R u118 Z1969 118)⟩,⟨⟨(R u76 Z185 76),(R u113 Z2718 113),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z968,Z3292,Z968,Z968⟩,⟨(R Z1525 u14 14),Z3829,(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u41 Z2086 41)⟩,⟨⟨Z316,Z2837,Z316,Z316⟩,⟨Z1095,Z3384,Z1095,Z1095⟩,Z1634,Z2257⟩,⟨⟨Z532,(R Z3046 u121 121),Z532,Z532⟩,⟨Z1234,Z3542,Z1234,Z1234⟩,Z1820,Z2384⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2558 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z772 u80 80),Z3225,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1425,Z3725,Z1425,Z1425⟩,Z2006⟩,⟨⟨(R u65 Z225 65),(R u118 Z2775 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z997,Z3308,Z997,Z997⟩,⟨(R u78 Z1546 78),Z3859,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u41 Z2127 41)⟩,⟨⟨Z335,(R u118 Z2881 118),Z335,Z335⟩,⟨(R u118 Z1136 118),Z3425,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1724,(R u41 Z2281 41)⟩,⟨⟨(R u76 Z593 76),Z3075,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1250,Z3582,Z1250,Z1250⟩,Z1855,Z2404⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2616 113),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z899,Z3249,Z899,Z899⟩,⟨Z1442,Z3759,Z1442,Z1442⟩,Z2024⟩,⟨⟨Z263,Z2792,Z263,Z263⟩,⟨Z1027,Z3324,Z1027,Z1027⟩,⟨Z1571,Z3876,Z1571,Z1571⟩,(R u41 Z2173 41)⟩,⟨⟨Z380,Z2985,Z380,Z380⟩,⟨(R Z1169 u24 24),Z3475,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1753,(R u105 Z2315 105)⟩,⟨⟨Z634,Z3105,Z634,Z634⟩,⟨(R u25 Z1292 25),Z3617,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1887,Z2426⟩⟩,⟨⟨⟨(R Z162 u12 12),Z2646,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z933 u81 81),Z3270,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u89 Z1485 89),Z3783,(R u89 Z1485 89),(R u89 Z1485 89)⟩,Z2067⟩,⟨⟨(R u78 Z290 78),Z2818,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1058,Z3343,Z1058,Z1058⟩,⟨Z1595,Z3904,Z1595,Z1595⟩,(R u105 Z2212 105)⟩,⟨⟨Z479,Z3016,Z479,Z479⟩,⟨Z1188,Z3515,Z1188,Z1188⟩,(R Z1789 u33 33),(R u78 Z2359 78)⟩,⟨⟨(R u78 Z703 78),Z3146,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u89 Z1324 89),Z3654,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1929,Z2466⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2524 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z738,(R u118 Z3192 118),Z738,Z738⟩,⟨(R u89 Z1383 89),Z3688,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1989⟩,⟨⟨Z194,(R u113 Z2725 113),Z194,Z194⟩,⟨Z972,Z3296,Z972,Z972⟩,⟨(R u78 Z1534 78),Z3842,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u105 Z2102 105)⟩,⟨⟨Z320,(R (R Z2862 u24 24) u54 54),Z320,Z320⟩,⟨Z1112,Z3393,Z1112,Z1112⟩,Z1641,Z2261⟩,⟨⟨(R (R Z536 u9 9) u12 12),Z3052,(R (R Z536 u9 9) u12 12),(R (R Z536 u9 9) u12 12)⟩,⟨Z1238,Z3557,Z1238,Z1238⟩,Z1827,Z2388⟩⟩,⟨⟨⟨Z88,(R u49 Z2578 49),Z88,Z88⟩,⟨Z776,Z3229,Z776,Z776⟩,⟨Z1429,Z3733,Z1429,Z1429⟩,Z2011⟩,⟨⟨(R u65 Z232 65),(R u118 Z2779 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1004,Z3312,Z1004,Z1004⟩,⟨Z1556,Z3863,Z1556,Z1556⟩,(R u105 Z2146 105)⟩,⟨⟨Z342,Z2957,Z342,Z342⟩,⟨Z1142,Z3441,Z1142,Z1142⟩,Z1728,(R u41 Z2288 41)⟩,⟨⟨(R u76 Z600 76),Z3082,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u25 Z1256 25),Z3591,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R Z1867 u116 116),Z2411⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2634,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z903,Z3258,Z903,Z903⟩,⟨(R u25 Z1454 25),Z3763,(R u25 Z1454 25),(R u25 Z1454 25)⟩,Z2028⟩,⟨⟨(R Z272 u14 14),Z2796,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1038 u116 116),Z3328,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1579,Z3880,Z1579,Z1579⟩,(R u41 Z2184 41)⟩,⟨⟨Z386,Z2991,Z386,Z386⟩,⟨(R Z1173 u24 24),Z3495,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1761 u97 97),Z2326⟩,⟨⟨(R (R Z643 u9 9) u14 14),Z3113,(R (R Z643 u9 9) u14 14),(R (R Z643 u9 9) u14 14)⟩,⟨(R u25 Z1297 25),Z3632,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1899,Z2430⟩⟩,⟨⟨⟨Z173,Z2681,Z173,Z173⟩,⟨Z942,Z3274,Z942,Z942⟩,⟨(R u89 Z1492 89),Z3791,(R u89 Z1492 89),(R u89 Z1492 89)⟩,Z2071⟩,⟨⟨Z300,Z2822,Z300,Z300⟩,⟨Z1070,Z3352,Z1070,Z1070⟩,⟨Z1599,Z3910,Z1599,Z1599⟩,Z2229⟩,⟨⟨(R (R Z484 u9 9) u14 14),(R Z3023 u57 57),(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,⟨Z1195,Z3524,Z1195,Z1195⟩,Z1798,Z2366⟩,⟨⟨(R u78 Z707 78),(R Z3156 u121 121),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u25 Z1343 25),Z3663,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R (R Z1945 u40 40) u54 54),Z2473⟩⟩⟩,⟨⟨⟨⟨Z61,(R u49 Z2531 49),Z61,Z61⟩,⟨Z763,(R u118 Z3199 118),Z763,Z763⟩,⟨Z1401,Z3703,Z1401,Z1401⟩,Z1994⟩,⟨⟨(R u1 Z201 1),(R u118 Z2764 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z984 u81 81),Z3300,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u78 Z1538 78),Z3849,(R u78 Z1538 78),(R u78 Z1538 78)⟩,(R u41 Z2118 41)⟩,⟨⟨Z326,(R (R (R Z2866 u24 24) u40 40) u54 54),Z326,Z326⟩,⟨(R (R Z1119 u24 24) u54 54),Z3399,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,Z1650,(R u76 Z2265 76)⟩,⟨⟨(R u76 Z545 76),Z3060,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1242,Z3566,Z1242,Z1242⟩,Z1834,Z2392⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u49 Z2589 49),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u16 Z797 16),Z3233,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1433,Z3745,Z1433,Z1433⟩,Z2015⟩,⟨⟨(R u65 Z239 65),(R u118 Z2783 118),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1011 u24 24),Z3316,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1560,Z3868,Z1560,Z1560⟩,(R u105 Z2150 105)⟩,⟨⟨Z346,Z2961,Z346,Z346⟩,⟨Z1161,Z3447,Z1161,Z1161⟩,Z1732,(R u41 Z2295 41)⟩,⟨⟨(R u76 Z607 76),Z3090,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u89 Z1272 89),Z3601,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1871,Z2415⟩⟩,⟨⟨⟨Z141,Z2638,Z141,Z141⟩,⟨Z921,Z3262,Z921,Z921⟩,⟨(R u25 Z1465 25),Z3769,(R u25 Z1465 25),(R u25 Z1465 25)⟩,Z2059⟩,⟨⟨(R u78 Z281 78),Z2803,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1042,Z3333,Z1042,Z1042⟩,⟨Z1584,Z3884,Z1584,Z1584⟩,(R u105 Z2198 105)⟩,⟨⟨Z395,(R Z2997 u121 121),Z395,Z395⟩,⟨Z1180,Z3503,Z1180,Z1180⟩,Z1770,Z2337⟩,⟨⟨(R u78 Z652 78),Z3120,(R u78 Z652 78),(R u78 Z652 78)⟩,⟨(R u89 Z1316 89),Z3641,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1911,Z2435⟩⟩,⟨⟨⟨Z177,(R u49 Z2698 49),Z177,Z177⟩,⟨Z946,Z3278,Z946,Z946⟩,⟨Z1504,Z3803,Z1504,Z1504⟩,Z2075⟩,⟨⟨Z305,Z2829,Z305,Z305⟩,⟨Z1078,Z3363,Z1078,Z1078⟩,⟨Z1605,Z3916,Z1605,Z1605⟩,Z2237⟩,⟨⟨(R u76 Z499 76),Z3032,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1199,Z3530,Z1199,Z1199⟩,Z1808,(R u78 Z2370 78)⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z3165,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u25 Z1355 25),Z3670,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R (R Z1950 u40 40) u54 54),(R Z2484 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700469 ok700469)
