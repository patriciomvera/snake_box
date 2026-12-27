import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s685280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140752589668572) (lf 57349) (lf 57349)) (node (lf 31337759285257) (lf 8658083937) (lf 31337759285257) (lf 31337759285257)) (node (lf 8781505959233624260750) (lf 3539313) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 57729259986953)) (node (node (lf 40134926016521) (lf 7181262891) (lf 40134926016521) (lf 40134926016521)) (node (lf 34636696870927) (lf 3293455) (lf 34636696870927) (lf 34636696870927)) (lf 16443187381) (lf 122609439694991)) (node (node (lf 81000833945388945089052676) (lf 9372026984762366017742) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229502117) (lf 3457325) (lf 125906229502117) (lf 125906229502117)) (lf 12819325083) (lf 5973401671)) (node (node (lf 1140973581) (lf 69827243630683) (lf 1140973581) (lf 1140973581)) (node (lf 10994736874783114616842) (lf 3293521) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 96718788228421268288241696) (lf 53332555767837))) (node (node (node (lf 78582687194285503361908741) (lf 7315693637) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 972878684850667668) (lf 141304358904033) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 62126769446957) (lf 3506553) (lf 62126769446957) (lf 62126769446957)) (lf 1663051)) (node (node (lf 110512261111941) (lf 62129722662989) (lf 110512261111941) (lf 110512261111941)) (node (lf 122608365592719) (lf 3277079) (lf 122608365592719) (lf 122608365592719)) (lf 12416639143) (lf 7583948873)) (node (node (lf 112710479093893) (lf 8389566517) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628540137479) (lf 3391797) (lf 56628540137479) (lf 56628540137479)) (lf 68723839311917) (lf 16577650887)) (node (node (lf 15944596496389) (lf 68727731888189) (lf 15944596496389) (lf 15944596496389)) (node (lf 59926403964941) (lf 3293529) (lf 59926403964941) (lf 59926403964941)) (lf 46734143692805) (lf 139103053717709))) (node (node (node (lf 2617368583) (lf 6912794663) (lf 2617368583) (lf 2617368583)) (node (lf 102814874558603) (lf 3260675) (lf 102814874558603) (lf 102814874558603)) (node (lf 132503030849681) (lf 3539325) (lf 132503030849681) (lf 132503030849681)) (lf 6241755211)) (node (node (lf 2885804043) (lf 69826572574823) (lf 2885804043) (lf 2885804043)) (node (lf 53330676293663) (lf 3440925) (lf 53330676293663) (lf 53330676293663)) (lf 3825655833) (lf 12396716473472877428752)) (node (node (lf 43433863553039) (lf 8523800631) (lf 43433863553039) (lf 43433863553039)) (node (lf 31338833174565) (lf 3375425) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956063) (lf 6510288921)) (node (node (lf 117108257235077) (lf 2089087) (lf 117108257235077) (lf 117108257235077)) (node (lf 95119165653132) (lf 3539297) (lf 95119165653132) (lf 95119165653132)) (lf 117111747289221) (lf 69825364451407))) (node (node (node (lf 7305658333200028598407) (lf 62129454227497) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 85837127663781805736280076) (lf 3424519) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 450613) (lf 1638472) (lf 450613) (lf 450613)) (lf 121509793800333)) (node (node (lf 15944059559947) (lf 140203907735787) (lf 15944059559947) (lf 15944059559947)) (node (lf 55528894308389) (lf 3211559) (lf 55528894308389) (lf 55528894308389)) (lf 101716973658265) (lf 7852433477)) (node (node (lf 96217938927759) (lf 7852597337) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716168319113) (lf 3293511) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117023) (lf 6376087627)) (node (node (lf 10256777044238889312262) (lf 115457138711701987074490430) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 91277957943850287122137102) (lf 3178857) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 12027736550504854511622) (lf 140202699579599)))) (node (node (node (node (lf 1106053) (lf 876645) (lf 1106053) (lf 1106053)) (node (lf 84628054252200188107210772) (lf 70927023611969) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 26941189365777) (lf 3309941) (lf 26941189365777) (lf 26941189365777)) (lf 5973286921)) (node (node (lf 79791760605869319544422404) (lf 16040943787) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 86440483642843358226989070) (lf 3440913) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1098979476296204436) (lf 131405532684431)) (node (node (lf 95117487743115) (lf 7584211053) (lf 95117487743115) (lf 95117487743115)) (node (lf 1026919682362613892) (lf 3408175) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16845856923) (lf 6376054807)) (node (node (lf 3288473613) (lf 140204713140459) (lf 3288473613) (lf 3288473613)) (node (lf 96218878664843) (lf 3277139) (lf 96218878664843) (lf 96218878664843)) (lf 141300197744825) (lf 68725718556749))) (node (node (node (lf 13221568645) (lf 6778560549) (lf 13221568645) (lf 13221568645)) (node (lf 1269787) (lf 141304224686273) (lf 1269787) (lf 1269787)) (node (lf 62125695639569) (lf 3195259) (lf 62125695639569) (lf 62125695639569)) (lf 50032947060747)) (node (node (lf 110512261243017) (lf 62129722466349) (lf 110512261243017) (lf 110512261243017)) (node (lf 999903581552459918) (lf 3408153) (lf 999903581552459918) (lf 999903581552459918)) (lf 12819292311) (lf 7583948817)) (node (node (lf 7526974222789667537028) (lf 68727329300565) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218610196615) (lf 3359031) (lf 96218610196615) (lf 96218610196615)) (lf 68723570810909) (lf 1777753)) (node (node (lf 46730922074117) (lf 68727329235005) (lf 46730922074117) (lf 46730922074117)) (node (lf 90671650296583557193433100) (lf 3539291) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 11953940565911115726917) (lf 1135030266232471708))) (node (node (node (lf 4765048839) (lf 16040911015) (lf 4765048839) (lf 4765048839)) (node (lf 102265185853578) (lf 3326211) (lf 102265185853578) (lf 102265185853578)) (node (lf 106114751766673) (lf 3441023) (lf 106114751766673) (lf 106114751766673)) (lf 59928551710733)) (node (node (lf 9597722763) (lf 69826572574767) (lf 9597722763) (lf 9597722763)) (node (lf 35736342732817) (lf 3359007) (lf 35736342732817) (lf 35736342732817)) (lf 31339638497305) (lf 745557)) (node (node (lf 25840603750407) (lf 69826975031351) (lf 25840603750407) (lf 25840603750407)) (node (lf 57728185999399) (lf 3506497) (lf 57728185999399) (lf 57728185999399)) (lf 34638307647519) (lf 123709622509721)) (node (node (lf 954848893111279748) (lf 69827243728959) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 25841409253391) (lf 3260771) (lf 25841409253391) (lf 25841409253391)) (lf 1026937276696404100) (lf 52232641437727))) (node (node (node (lf 40133315338247) (lf 7584161865) (lf 40133315338247) (lf 40133315338247)) (node (lf 121506572230805) (lf 3211529) (lf 121506572230805) (lf 121506572230805)) (node (lf 1499317) (lf 1966192) (lf 1499317) (lf 1499317)) (lf 120960038027404)) (node (node (lf 42333143932939) (lf 132507192058063) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528357404677) (lf 3375401) (lf 55528357404677) (lf 55528357404677)) (lf 833265998702641304) (lf 14564368581)) (node (node (lf 113810124955787) (lf 13872528069060857757752) (lf 113810124955787) (lf 113810124955787)) (node (lf 792726454291169416) (lf 3162443) (lf 792726454291169416) (lf 792726454291169416)) (lf 105015642808479) (lf 6107521051)) (node (node (lf 118208171548823) (lf 141304358756543) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015240155279) (lf 3244397) (lf 105015240155279) (lf 105015240155279)) (lf 127008023060679) (lf 1144037465621446814)))) (node (node (node (node (lf 1089541) (lf 1925349) (lf 1089541) (lf 1089541)) (node (lf 101715094462613) (lf 70926889525313) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688745) (lf 3277175) (lf 62125695688745) (lf 62125695688745)) (lf 119310502125705)) (node (node (lf 92919001325703) (lf 1126030764498567338) (lf 92919001325703) (lf 92919001325703)) (node (lf 86441664369572614550765582) (lf 3178773) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7986421815) (lf 1071970524325265550)) (node (node (lf 112711552835723) (lf 141303419363505) (lf 112711552835723) (lf 112711552835723)) (node (lf 25841275035655) (lf 3522863) (lf 25841275035655) (lf 25841275035655)) (lf 68723839311931) (lf 103367511432038939215052822)) (node (node (lf 97316511015049) (lf 138555311341754) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816082649227) (lf 3424597) (lf 102816082649227) (lf 102816082649227)) (lf 1153027620231119024) (lf 105181121531399715726983244))) (node (node (node (lf 11074183301) (lf 15369543845) (lf 11074183301) (lf 11074183301)) (node (lf 50029725442059) (lf 1157564759124345024) (lf 50029725442059) (lf 50029725442059)) (node (lf 106114751783085) (lf 3309947) (lf 106114751783085) (lf 106114751783085)) (lf 12175328519692063694858)) (node (node (lf 7379454317793297612932) (lf 68726792233005) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 18144022470673) (lf 3522841) (lf 18144022470673) (lf 18144022470673)) (lf 16577388695) (lf 7584096333)) (node (node (lf 17043571204107) (lf 139104664461493) (lf 17043571204107) (lf 17043571204107)) (node (lf 127004935774343) (lf 3522871) (lf 127004935774343) (lf 127004935774343)) (lf 35738356244527) (lf 5973401625)) (node (node (lf 46732801187861) (lf 114852675792889672658288700) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421238059478307602444) (lf 3293535) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 11953940565911115702276) (lf 69825498701915))) (node (node (node (lf 11208302727) (lf 7584161895) (lf 11208302727) (lf 11208302727)) (node (lf 33537051025421) (lf 3424517) (lf 33537051025421) (lf 33537051025421)) (node (lf 132504104607913) (lf 1179664) (lf 132504104607913) (lf 132504104607913)) (lf 7315628109)) (node (node (lf 10403045515) (lf 61030076637231) (lf 10403045515) (lf 10403045515)) (node (lf 53328528744465) (lf 3490079) (lf 53328528744465) (lf 53328528744465)) (lf 4362543145) (lf 1753300)) (node (node (lf 81605370651179753903570950) (lf 139654554370230) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 89462576903014139050622984) (lf 3195205) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405487) (lf 119311307448473)) (node (node (lf 17044108140551) (lf 69826975227999) (lf 17044108140551) (lf 17044108140551)) (node (lf 61026049810447) (lf 3424613) (lf 61026049810447) (lf 61026049810447)) (lf 56630151028807) (lf 105784551419033653416149022))) (node (node (node (lf 13745036271621) (lf 108807456308923179341512744) (lf 13745036271621) (lf 13745036271621)) (node (lf 990878240020267148) (lf 3391755) (lf 990878240020267148) (lf 990878240020267148)) (lf 1482805) (lf 6375989263)) (node (node (lf 42332338626565) (lf 132507191861423) (lf 42332338626565) (lf 42332338626565)) (node (lf 10773348927599102173188) (lf 3506473) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4094124075) (lf 16443482325)) (node (node (lf 113811198697607) (lf 13872528067960540692536) (lf 113811198697607) (lf 113811198697607)) (node (lf 32438747504683) (lf 3293515) (lf 32438747504683) (lf 32438747504683)) (lf 7084410014100092207262) (lf 53332555817037)) (node (node (lf 963870386017198214) (lf 9445881518900173848766) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015105904783) (lf 3285391) (lf 105015105904783) (lf 105015105904783)) (lf 118211393151111) (lf 6510338137)))) (node (node (node (node (lf 4630585349) (lf 7852597349) (lf 4630585349) (lf 4630585349)) (node (lf 119309428007063) (lf 8657838145) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737416605737) (lf 3408249) (lf 35737416605737) (lf 35737416605737)) (lf 110514207752328)) (node (node (lf 92918464454789) (lf 68726792478797) (lf 92918464454789) (lf 92918464454789)) (node (lf 122606218076311) (lf 3326229) (lf 122606218076311) (lf 122606218076311)) (lf 7986405415) (lf 6510207053)) (node (node (lf 95118293082253) (lf 17181843632) (lf 95118293082253) (lf 95118293082253)) (node (lf 56627600613383) (lf 3227955) (lf 56627600613383) (lf 56627600613383)) (lf 35738221977645) (lf 14564384919)) (node (node (lf 96766755192972) (lf 68727732084829) (lf 96766755192972) (lf 96766755192972)) (node (lf 24741897609229) (lf 3424599) (lf 24741897609229) (lf 24741897609229)) (lf 1613893) (lf 123709890928797))) (node (node (node (lf 1543577607) (lf 7047274535) (lf 1543577607) (lf 1543577607)) (node (lf 10404369013426366930954) (lf 3195139) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 97318524493969) (lf 3416479) (lf 97318524493969) (lf 97318524493969)) (lf 129206509461643)) (node (node (lf 1006739467) (lf 1957999) (lf 1006739467) (lf 1006739467)) (node (lf 35736342749209) (lf 3293467) (lf 35736342749209) (lf 35736342749209)) (lf 35737953558553) (lf 6510157841)) (node (node (lf 25839664226311) (lf 134705476960436) (lf 25839664226311) (lf 25839664226311)) (node (lf 1035927981531660455) (lf 3506491) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738356211743) (lf 48933972287513)) (node (node (lf 86321931657349) (lf 1153060609606975708) (lf 86321931657349) (lf 86321931657349)) (node (lf 792728653582860428) (lf 3440993) (lf 792728653582860428) (lf 792728653582860428)) (lf 125908377215173) (lf 53332690001951))) (node (node (node (lf 13355835527) (lf 7047274537) (lf 13355835527) (lf 13355835527)) (node (lf 51131384569869) (lf 3514795) (lf 51131384569869) (lf 51131384569869)) (node (lf 8855301943827497320616) (lf 1376296) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 100344827939107644646129676)) (node (node (lf 13624369291) (lf 69826438094895) (lf 13624369291) (lf 13624369291)) (node (lf 29140078370853) (lf 3227941) (lf 29140078370853) (lf 29140078370853)) (lf 106115288719513) (lf 7852466261)) (node (node (lf 113809185431691) (lf 7986913337) (lf 113809185431691) (lf 113809185431691)) (node (lf 89464347826477860678565896) (lf 3342661) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691372703) (lf 6376104027)) (node (node (lf 47832447000599) (lf 115457138711704186634747998) (lf 47832447000599) (lf 47832447000599)) (node (lf 91276186993368266130636814) (lf 3359079) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 12027736550504854519879) (lf 123710025162911))) (node (node (node (lf 40133852209157) (lf 7315742763) (lf 40133852209157) (lf 40133852209157)) (node (lf 1302559) (lf 3244301) (lf 1302559) (lf 1302559)) (lf 7852171285) (lf 122609439695047)) (node (node (lf 24740957888517) (lf 140203773452495) (lf 24740957888517) (lf 24740957888517)) (node (lf 125905692598437) (lf 3309867) (lf 125905692598437) (lf 125905692598437)) (lf 8254873643) (lf 16443416725)) (node (node (lf 7600842271574581174406) (lf 69827377979451) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 32438747488267) (lf 3178833) (lf 32438747488267) (lf 32438747488267)) (lf 9371806279240076607646) (lf 51133398229021)) (node (node (lf 31337759301653) (lf 70927023841393) (lf 31337759301653) (lf 31337759301653)) (node (lf 8781505959783715651750) (lf 3441009) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 141302345490649))))) (node (node (node (node (node (lf 90117) (lf 140752589668568) (lf 90117) (lf 90117)) (node (lf 48929945329673) (lf 8658083905) (lf 48929945329673) (lf 48929945329673)) (node (lf 1450033) (lf 3178869) (lf 1450033) (lf 1450033)) (lf 4899512329)) (node (node (lf 40134926082057) (lf 109412288176133265261412394) (lf 40134926082057) (lf 40134926082057)) (node (lf 52228882915343) (lf 3326223) (lf 52228882915343) (lf 52228882915343)) (lf 12148056213) (lf 131405532717199)) (node (node (lf 81000834017446539126980612) (lf 9372026984762366017710) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 3506477) (lf 125905692565637) (lf 125905692565637)) (lf 16845889723) (lf 7986683991)) (node (node (lf 1140973577) (lf 69827243499579) (lf 1140973577) (lf 1140973577)) (node (lf 10994736881380184383498) (lf 3162451) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 96718788228421268288176160) (lf 68725987057741))) (node (node (node (lf 9463472261) (lf 7315693605) (lf 9463472261) (lf 9463472261)) (node (lf 7969822186296669536392) (lf 141304358904001) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 62125695672337) (lf 3539321) (lf 62125695672337) (lf 62125695672337)) (lf 50033081294923)) (node (node (lf 92919001391241) (lf 62129722662957) (lf 92919001391241) (lf 92919001391241)) (node (lf 855771350710796430) (lf 3293463) (lf 855771350710796430) (lf 855771350710796430)) (lf 12416639127) (lf 5302198289)) (node (node (lf 112711552835717) (lf 7852564565) (lf 112711552835717) (lf 112711552835717)) (node (lf 10847144912192706764806) (lf 3424565) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 68723839311901) (lf 14430036119)) (node (node (lf 29139004497941) (lf 70926889492541) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538124849165) (lf 3359067) (lf 33538124849165) (lf 33538124849165)) (lf 55530236715013) (lf 121510330736797))) (node (node (node (lf 4764852231) (lf 108203214782563847118569510) (lf 4764852231) (lf 4764852231)) (node (lf 102815008776331) (lf 3285391) (lf 102815008776331) (lf 102815008776331)) (node (lf 106114751766697) (lf 3359103) (lf 106114751766697) (lf 106114751766697)) (lf 7315497035)) (node (node (lf 2885902347) (lf 62129856897103) (lf 2885902347) (lf 2885902347)) (node (lf 18143888220177) (lf 3473693) (lf 18143888220177) (lf 18143888220177)) (lf 35737953542185) (lf 12396716473472877395984)) (node (node (lf 25840603750411) (lf 7986667575) (lf 25840603750411) (lf 25840603750411)) (node (lf 22542605918217) (lf 3408193) (lf 22542605918217) (lf 22542605918217)) (lf 34638576082975) (lf 5973286937)) (node (node (lf 117110136316053) (lf 70927023726687) (lf 117110136316053) (lf 117110136316053)) (node (lf 96768634421388) (lf 3162467) (lf 96768634421388) (lf 96768634421388)) (lf 125907840311429) (lf 52232909873183))) (node (node (node (lf 1122313) (lf 7047258185) (lf 1122313) (lf 1122313)) (node (lf 85837127663780156267462668) (lf 3457287) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 483381) (lf 1671244) (lf 483381) (lf 483381)) (lf 120960038027460)) (node (node (lf 24740152582155) (lf 132507192090831) (lf 24740152582155) (lf 24740152582155)) (node (lf 55528088969221) (lf 3260711) (lf 55528088969221) (lf 55528088969221)) (lf 106115288604825) (lf 7852433429)) (node (node (lf 113810124972175) (lf 7852466233) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716705222793) (lf 3342663) (lf 101716705222793) (lf 101716705222793)) (lf 105015911243935) (lf 8255168603)) (node (node (lf 10256777044239291965446) (lf 141304358985951) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015240155307) (lf 3391851) (lf 105015240155307) (lf 105015240155307)) (lf 118211393167559) (lf 122609976598687)))) (node (node (node (node (lf 1138821) (lf 876647) (lf 1138821) (lf 1138821)) (node (lf 84628054252200188107210760) (lf 8658067569) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62125695688749) (lf 3342709) (lf 62125695688749) (lf 62125695688749)) (lf 7047028745)) (node (node (lf 84122371432583) (lf 16846250187) (lf 84122371432583) (lf 84122371432583)) (node (lf 86441664234464075638292494) (lf 3457297) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1499191) (lf 131406606491791)) (node (node (lf 112709673787531) (lf 7584211049) (lf 112709673787531) (lf 112709673787531)) (node (lf 1026919682631049348) (lf 3440943) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1126004372998013082) (lf 7986667591)) (node (node (lf 82208726765350394861289480) (lf 140204713140411) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 129204361732267) (lf 3293523) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744817) (lf 51132995575837))) (node (node (node (lf 10000375941) (lf 107598678076773038304034852) (lf 10000375941) (lf 10000375941)) (node (lf 17044376608779) (lf 141304224555201) (lf 17044376608779) (lf 17044376608779)) (node (lf 62126769446929) (lf 3219847) (lf 62126769446929) (lf 62126769446929)) (lf 12175256455500821782538)) (node (node (lf 6198790635083801870468) (lf 68726792429645) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 999903581552427150) (lf 3424537) (lf 999903581552427150) (lf 999903581552427150)) (lf 16577454263) (lf 6510190665)) (node (node (lf 7527046280383705464964) (lf 68727329300533) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127005338443943) (lf 3424567) (lf 127005338443943) (lf 127005338443943)) (lf 68723570745373) (lf 6510288983)) (node (node (lf 46732801155093) (lf 68726792364093) (lf 46732801155093) (lf 46732801155093)) (node (lf 90673421238059478307651620) (lf 3178845) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 11953868503918762827780) (lf 1135028616360984732))) (node (node (node (lf 79187223900077411688054791) (lf 16577781927) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 132504104607917) (lf 3473791) (lf 132504104607917) (lf 132504104607917)) (lf 6241755205)) (node (node (lf 10403029131) (lf 62129856700463) (lf 10403029131) (lf 10403029131)) (node (lf 53328528777233) (lf 3408159) (lf 53328528777233) (lf 53328528777233)) (lf 3825639465) (lf 745559)) (node (node (lf 43432789794823) (lf 13798732086115580952630) (lf 43432789794823) (lf 43432789794823)) (node (lf 57727112241161) (lf 3522881) (lf 57727112241161) (lf 57727112241161)) (lf 69823216672815) (lf 119311441666201)) (node (node (lf 954862087250813060) (lf 69827243663455) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 61026049810471) (lf 3309923) (lf 61026049810471) (lf 61026049810471)) (lf 1026937276964839556) (lf 69825364418591))) (node (node (node (lf 22541666164743) (lf 7584161833) (lf 22541666164743) (lf 22541666164743)) (node (lf 121506572230797) (lf 3260681) (lf 121506572230797) (lf 121506572230797)) (node (lf 1532085) (lf 2064508) (lf 1532085) (lf 1532085)) (lf 120960037978252)) (node (node (lf 42334217674763) (lf 132507192058031) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528894275589) (lf 3408169) (lf 55528894275589) (lf 55528894275589)) (lf 864792845495894168) (lf 16443449557)) (node (node (lf 113811198697611) (lf 13872528069060857626680) (lf 113811198697611) (lf 113811198697611)) (node (lf 828759099802173576) (lf 3195211) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551833775) (lf 8255135771)) (node (node (lf 118207768879239) (lf 9445881521099734106334) (lf 118207768879239) (lf 118207768879239)) (node (lf 131404458762415) (lf 3309933) (lf 131404458762415) (lf 131404458762415)) (lf 118210990497927) (lf 1144036915261587614)))) (node (node (node (node (lf 872488965) (lf 1925351) (lf 872488965) (lf 872488965)) (node (lf 119307280507029) (lf 70926889394241) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737416622097) (lf 3309943) (lf 35737416622097) (lf 35737416622097)) (lf 119310502109321)) (node (node (lf 110511187370119) (lf 68727060930667) (lf 110511187370119) (lf 110511187370119)) (node (lf 86441664369572064459407374) (lf 3195157) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4228309031) (lf 1071978770998050958)) (node (node (lf 86321394720901) (lf 17181843694) (lf 86321394720901) (lf 86321394720901)) (node (lf 56628003282983) (lf 3260721) (lf 56628003282983) (lf 56628003282983)) (lf 33539064438813) (lf 14967054551)) (node (node (lf 97316510998665) (lf 139654822969530) (lf 97316510998665) (lf 97316510998665)) (node (lf 1053944578930204810) (lf 3490133) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 140750441922744) (lf 105180088500219139439820828))) (node (node (node (lf 13221666949) (lf 134155788124324) (lf 13221666949) (lf 13221666949)) (node (lf 50031738724379) (lf 1157564759124213952) (lf 50031738724379) (lf 50031738724379)) (node (lf 97318524526737) (lf 3342715) (lf 97318524526737) (lf 97318524526737)) (lf 129206509478091)) (node (node (lf 7379454317793767399558) (lf 110016824881924623630630988) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35736342749213) (lf 3162395) (lf 35736342749213) (lf 35736342749213)) (lf 9076653869361651826838) (lf 6510190609)) (node (node (lf 25839664226315) (lf 134705544077493) (lf 25839664226315) (lf 25839664226315)) (node (lf 127005875364007) (lf 3359035) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244511) (lf 6510288981)) (node (node (lf 46732801122309) (lf 114852675792889672121417788) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318390292645) (lf 3318163) (lf 97318390292645) (lf 97318390292645)) (lf 117111747322053) (lf 53332690034719))) (node (node (node (lf 13355786375) (lf 62129454243913) (lf 13355786375) (lf 13355786375)) (node (lf 51129237069837) (lf 3449251) (lf 51129237069837) (lf 51129237069837)) (node (lf 132503030800529) (lf 1245208) (lf 132503030800529) (lf 132503030800529)) (lf 6241755149)) (node (node (lf 11476787339) (lf 69826438291535) (lf 11476787339) (lf 11476787339)) (node (lf 53330676293657) (lf 3522847) (lf 53330676293657) (lf 53330676293657)) (lf 4362543129) (lf 1744981)) (node (node (lf 81605370723237347941498886) (lf 135805122822326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 89464347826477860678582308) (lf 3227973) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405471) (lf 123709622395033)) (node (node (lf 30238650343447) (lf 69826975227967) (lf 30238650343447) (lf 30238650343447)) (node (lf 34637770711055) (lf 3457381) (lf 34637770711055) (lf 34637770711055)) (lf 47833655336967) (lf 105785658223678075989245982))) (node (node (node (lf 22541129293829) (lf 1925227) (lf 22541129293829) (lf 22541129293829)) (node (lf 120956816408724) (lf 3457291) (lf 120956816408724) (lf 120956816408724)) (lf 4094107701) (lf 7449731087)) (node (node (lf 24740957921293) (lf 140203773485263) (lf 24740957921293) (lf 24740957921293)) (node (lf 10773348927599370608644) (lf 3522857) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 4094124059) (lf 14832803989)) (node (node (lf 113811198828687) (lf 2056315) (lf 113811198828687) (lf 113811198828687)) (node (lf 25841543503883) (lf 3342667) (lf 25841543503883) (lf 25841543503883)) (lf 9371810785588751548590) (lf 68725987057755)) (node (node (lf 963870386419851398) (lf 9408965512754617893054) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 131404458746023) (lf 3309935) (lf 131404458746023) (lf 131404458746023)) (lf 127007486173319) (lf 8657838173)))) (node (node (node (node (lf 2483134469) (lf 7047258181) (lf 2483134469) (lf 2483134469)) (node (lf 119309428007061) (lf 141304359002353) (lf 119309428007061) (lf 119309428007061)) (node (lf 26941055115281) (lf 3424633) (lf 26941055115281) (lf 26941055115281)) (lf 972888033719779464)) (node (node (lf 110510650499205) (lf 68726792478765) (lf 110510650499205) (lf 110510650499205)) (node (lf 122606218076303) (lf 3162391) (lf 122606218076303) (lf 122606218076303)) (lf 7986405399) (lf 7583948877)) (node (node (lf 112710479126669) (lf 2007157) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239724199943) (lf 3277107) (lf 30239724199943) (lf 30239724199943)) (lf 35738221977629) (lf 14967038151)) (node (node (lf 96766755192968) (lf 68727732084797) (lf 96766755192968) (lf 96766755192968)) (node (lf 59926403964965) (lf 3490135) (lf 59926403964965) (lf 59926403964965)) (lf 55530505183301) (lf 139103322218701))) (node (node (node (lf 2617319431) (lf 7986864231) (lf 2617319431) (lf 2617319431)) (node (lf 10404369013426501148682) (lf 3219847) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 132503030849705) (lf 3441021) (lf 132503030849705) (lf 132503030849705)) (lf 128656552321162)) (node (node (lf 1812045835) (lf 69826572574827) (lf 1812045835) (lf 1812045835)) (node (lf 53328528793625) (lf 3326235) (lf 53328528793625) (lf 53328528793625)) (lf 4362543159) (lf 7583899665)) (node (node (lf 43431850270727) (lf 2023543) (lf 43431850270727) (lf 43431850270727)) (node (lf 1035927981128999046) (lf 3522875) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823350956087) (lf 5973385241)) (node (node (lf 99516339658901) (lf 140754468946140) (lf 99516339658901) (lf 99516339658901)) (node (lf 96768634470564) (lf 3473761) (lf 96768634470564) (lf 96768634470564)) (lf 117111478853765) (lf 69825498701903))) (node (node (node (lf 11208417415) (lf 57731273269289) (lf 11208417415) (lf 11208417415)) (node (lf 85835946946058649289785356) (lf 3547567) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8855234388183685070992) (lf 1409068) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 121509793849541)) (node (node (lf 13624500363) (lf 110621361578709332567834702) (lf 13624500363) (lf 13624500363)) (node (lf 24741763391493) (lf 3260709) (lf 24741763391493) (lf 24741763391493)) (lf 101717107875993) (lf 5973385237)) (node (node (lf 87420906365063) (lf 7986815065) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716168335525) (lf 3162439) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117047) (lf 6241869899)) (node (node (lf 30238650327047) (lf 115457138711704186634747966) (lf 30238650327047) (lf 30238650327047)) (node (lf 91277957943850287122169894) (lf 3424615) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12027664488512367419398) (lf 140202833862863))) (node (node (node (lf 40134925950981) (lf 8255299691) (lf 40134925950981) (lf 40134925950981)) (node (lf 17044242358287) (lf 3260685) (lf 17044242358287) (lf 17044242358287)) (lf 93091568025198314593222676) (lf 131405532717255)) (node (node (lf 42333143932933) (lf 140203773452463) (lf 42333143932933) (lf 42333143932933)) (node (lf 125906229469349) (lf 3326251) (lf 125906229469349) (lf 125906229469349)) (lf 8254873627) (lf 9003002018649834291348)) (node (node (lf 7600842271574514024582) (lf 68727732002907) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 58827831894059) (lf 3211601) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 68725718605853)) (node (node (lf 48929945346069) (lf 70927023841377) (lf 48929945346069) (lf 48929945346069)) (node (lf 8781442908838841073806) (lf 3457393) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7047028807) (lf 141302345474265))))) (node (node (node (node (node (lf 90119) (lf 140752589652184) (lf 90119) (lf 90119)) (node (lf 84626873552489231146975240) (lf 70927023743073) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 26941189365801) (lf 3195253) (lf 26941189365801) (lf 26941189365801)) (lf 57729259970569)) (node (node (lf 79791760533807327459983364) (lf 16846282987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34636696838159) (lf 3375377) (lf 34636696838159) (lf 34636696838159)) (lf 16443154597) (lf 131406606491847)) (node (node (lf 81000834017453136196747268) (lf 9372022478413690945710) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 810742502202318980) (lf 3522861) (lf 810742502202318980) (lf 810742502202318980)) (lf 12550758555) (lf 6376054855)) (node (node (lf 2214731791) (lf 13946297033705294348346) (lf 2214731791) (lf 2214731791)) (node (lf 10994736881380318601226) (lf 3195219) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 96718788228421268019740704) (lf 53332555702301))) (node (node (node (lf 10000343173) (lf 7852564549) (lf 10000343173) (lf 10000343173)) (node (lf 972878684850667656) (lf 141304358772929) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737416572945) (lf 3162491) (lf 35737416572945) (lf 35737416572945)) (lf 58829174317131)) (node (node (lf 110511187435657) (lf 68727060930637) (lf 110511187435657) (lf 110511187435657)) (node (lf 999886538786652302) (lf 3326231) (lf 999886538786652302) (lf 999886538786652302)) (lf 16577405111) (lf 7584096335)) (node (node (lf 112711552966797) (lf 7852564533) (lf 112711552966797) (lf 112711552966797)) (node (lf 10847144912193109417990) (lf 3506485) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 33538661785629) (lf 16577650839)) (node (node (lf 46731190542357) (lf 68727329366109) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926403915789) (lf 3391835) (lf 59926403915789) (lf 59926403915789)) (lf 55530505150469) (lf 139103053717661))) (node (node (node (lf 2617434119) (lf 16577847527) (lf 2617434119) (lf 2617434119)) (node (lf 86871888846986) (lf 3293443) (lf 86871888846986) (lf 86871888846986)) (node (lf 97318390276241) (lf 3383707) (lf 97318390276241) (lf 97318390276241)) (lf 5167996941)) (node (node (lf 5033517067) (lf 62129856897071) (lf 5033517067) (lf 5033517067)) (node (lf 35736342732825) (lf 3490077) (lf 35736342732825) (lf 35736342732825)) (lf 35737953542169) (lf 12396716473472743178256)) (node (node (lf 43432789794827) (lf 69826975162455) (lf 43432789794827) (lf 43432789794827)) (node (lf 57727112241189) (lf 3440961) (lf 57727112241189) (lf 57727112241189)) (lf 69823216705583) (lf 103971162662587912732344344)) (node (node (lf 117108525670533) (lf 69827243729007) (lf 117108525670533) (lf 117108525670533)) (node (lf 1433647) (lf 3195235) (lf 1433647) (lf 1433647)) (lf 954875284611965060) (lf 69825364451359))) (node (node (node (lf 13745036271623) (lf 7047258153) (lf 13745036271623) (lf 13745036271623)) (node (lf 85837127663781805736230924) (lf 3490055) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 483383) (lf 1687630) (lf 483383) (lf 483383)) (lf 990904631520952460)) (node (node (lf 42332338626571) (lf 132507192090799) (lf 42332338626571) (lf 42332338626571)) (node (lf 29140078338053) (lf 3309863) (lf 29140078338053) (lf 29140078338053)) (lf 864792845495992488) (lf 102762974726248130400518164)) (node (node (lf 113811198713999) (lf 7047159865) (lf 113811198713999) (lf 113811198713999)) (node (lf 6789194545579406164104) (lf 3424585) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 6376087579)) (node (node (lf 87421443301511) (lf 141304358887647) (lf 87421443301511) (lf 87421443301511)) (node (lf 97318524510351) (lf 3457387) (lf 97318524510351) (lf 97318524510351)) (lf 127007486189767) (lf 140202699579551)))) (node (node (node (node (lf 1138823) (lf 194620672491620) (lf 1138823) (lf 1138823)) (node (lf 84628054252200188107194376) (lf 8658067553) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737416622121) (lf 3211639) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527523827993837576)) (node (node (lf 92918464454791) (lf 16846250155) (lf 92918464454791) (lf 92918464454791)) (node (lf 86441664369572614550798358) (lf 3490065) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228325431) (lf 1071978770998051014)) (node (node (lf 95118293049483) (lf 7584194665) (lf 95118293049483) (lf 95118293049483)) (node (lf 1368103) (lf 3457327) (lf 1368103) (lf 1368103)) (lf 35738222026797) (lf 5839052823)) (node (node (lf 79724190736521) (lf 139654890217706) (lf 79724190736521) (lf 79724190736521)) (node (lf 102815948431499) (lf 3342675) (lf 102815948431499) (lf 102815948431499)) (lf 141300197695665) (lf 68725718556701))) (node (node (node (lf 11074117765) (lf 16443547845) (lf 11074117765) (lf 11074117765)) (node (lf 32437673631771) (lf 141303419248833) (lf 32437673631771) (lf 32437673631771)) (node (lf 91882494649641645356941328) (lf 3244411) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 12175328513094859710474)) (node (node (lf 7379382255801213173892) (lf 68726792429613) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8191210140077751713934) (lf 3473689) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12282290327) (lf 7583932489)) (node (node (lf 7527046286980775231620) (lf 68727329169461) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100616656707719) (lf 3473719) (lf 100616656707719) (lf 100616656707719)) (lf 95509714816837451367415836) (lf 5973401673)) (node (node (lf 29139004465157) (lf 114852675792889672658419804) (lf 29139004465157) (lf 29139004465157)) (node (lf 90673421184014633310388236) (lf 3277149) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 11953940561512800755716) (lf 1826911))) (node (node (node (lf 9597689991) (lf 15503777959) (lf 9597689991) (lf 9597689991)) (node (lf 15944730714125) (lf 3391749) (lf 15944730714125) (lf 15944730714125)) (node (lf 132503030833297) (lf 3506559) (lf 132503030833297) (lf 132503030833297)) (lf 7315497029)) (node (node (lf 11476770955) (lf 69826438324303) (lf 11476770955) (lf 11476770955)) (node (lf 53330676293661) (lf 3440927) (lf 53330676293661) (lf 53330676293661)) (lf 3825639449) (lf 185823505596500)) (node (node (lf 43433863536647) (lf 140204310323415) (lf 43433863536647) (lf 43433863536647)) (node (lf 57727112224777) (lf 3547567) (lf 57727112224777) (lf 57727112224777)) (lf 69823216672799) (lf 123709622493385)) (node (node (lf 954862087519248516) (lf 69827243663423) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34637770743823) (lf 3342691) (lf 34637770743823) (lf 34637770743823)) (lf 1630279) (lf 69825364353055))) (node (node (node (lf 40133852209159) (lf 62129453998121) (lf 40133852209159) (lf 40133852209159)) (node (lf 121506572181645) (lf 3326217) (lf 121506572181645) (lf 121506572181645)) (node (lf 1532087) (lf 2080894) (lf 1532087) (lf 1532087)) (lf 1695823)) (node (node (lf 15944059559941) (lf 140203907735759) (lf 15944059559941) (lf 15944059559941)) (node (lf 10773132750418941878276) (lf 3424553) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 864792845361676440) (lf 14564368533)) (node (node (lf 96217938911367) (lf 13872483031964266987576) (lf 96217938911367) (lf 96217938911367)) (node (lf 828759099802157192) (lf 3244363) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200551833759) (lf 104576584825608357357895706)) (node (node (lf 118208171532423) (lf 9445881521099733975230) (lf 118208171532423) (lf 118208171532423)) (node (lf 131403519221903) (lf 3211631) (lf 131403519221903) (lf 131403519221903)) (lf 127007083520135) (lf 1843297)))) (node (node (node (node (lf 1409359877) (lf 15705358564) (lf 1409359877) (lf 1409359877)) (node (lf 101715094462601) (lf 8657969249) (lf 101715094462601) (lf 101715094462601)) (node (lf 62126769446959) (lf 3342711) (lf 62126769446959) (lf 62126769446959)) (lf 118760746303684)) (node (node (lf 110512261111943) (lf 62129722712141) (lf 110512261111943) (lf 110512261111943)) (node (lf 87421577519247) (lf 3277077) (lf 87421577519247) (lf 87421577519247)) (lf 4228309015) (lf 1071978770998018190)) (node (node (lf 95117487743109) (lf 16175186096) (lf 95117487743109) (lf 95117487743109)) (node (lf 30239321546759) (lf 3162419) (lf 30239321546759) (lf 30239321546759)) (lf 68723570860077) (lf 14564384967)) (node (node (lf 79724123619464) (lf 2072701) (lf 79724123619464) (lf 79724123619464)) (node (lf 1053944579064422538) (lf 3539285) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 140750441922736) (lf 123709890928845))) (node (node (node (lf 13221798021) (lf 1892455) (lf 13221798021) (lf 13221798021)) (node (lf 50029859659787) (lf 3162371) (lf 50029859659787) (lf 50029859659787)) (node (lf 132503030849709) (lf 3375485) (lf 132503030849709) (lf 132503030849709)) (lf 113813212455051)) (node (node (lf 7379454317793767399556) (lf 110016382146554406048989228) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 53328528793629) (lf 3244315) (lf 53328528793629) (lf 53328528793629)) (lf 1515577) (lf 7583932433)) (node (node (lf 43431850270731) (lf 138554908639444) (lf 43431850270731) (lf 43431850270731)) (node (lf 127005338427527) (lf 3391803) (lf 127005338427527) (lf 127005338427527)) (lf 69823350956091) (lf 53332287332377)) (node (node (lf 10182981059645284720644) (lf 114852675792886373586534460) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 95119232770189) (lf 3375457) (lf 95119232770189) (lf 95119232770189)) (lf 125907840344261) (lf 53332690001999))) (node (node (node (lf 10134610055) (lf 62129454243881) (lf 10134610055) (lf 10134610055)) (node (lf 33537050976269) (lf 3482023) (lf 33537050976269) (lf 33537050976269)) (node (lf 132504104607889) (lf 1277980) (lf 132504104607889) (lf 132504104607889)) (lf 7315496973)) (node (node (lf 13624270987) (lf 69826438291503) (lf 13624270987) (lf 13624270987)) (node (lf 53330676293649) (lf 3178789) (lf 53330676293649) (lf 53330676293649)) (lf 3825541145) (lf 6241853525)) (node (node (lf 87420906365067) (lf 7986913385) (lf 87420906365067) (lf 87420906365067)) (node (lf 89464347790445215167578120) (lf 3260741) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117051) (lf 1008925627905638552)) (node (node (lf 47830836387863) (lf 69826975096895) (lf 47830836387863) (lf 47830836387863)) (node (lf 61027123585063) (lf 3506533) (lf 61027123585063) (lf 61027123585063)) (lf 47834057990151) (lf 123710025162959))) (node (node (node (lf 40133315338245) (lf 7449976939) (lf 40133315338245) (lf 40133315338245)) (node (lf 120956816408716) (lf 3490059) (lf 120956816408716) (lf 120956816408716)) (lf 3825639461) (lf 52232104501263)) (node (node (lf 42333143965709) (lf 140203773485231) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517413531813) (lf 3244331) (lf 99517413531813) (lf 99517413531813)) (lf 8254906427) (lf 16443416773)) (node (node (lf 6420178585566483398790) (lf 69827377979499) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 58827026571307) (lf 3391821) (lf 58827026571307) (lf 58827026571307)) (lf 9371810785588751548574) (lf 53332555816989)) (node (node (lf 1253401) (lf 2105473) (lf 1253401) (lf 1253401)) (node (lf 131403384938639) (lf 3375473) (lf 131403384938639) (lf 131403384938639)) (lf 1035945575462789254) (lf 106390194929471084095537184)))) (node (node (node (node (lf 4630618117) (lf 7047258149) (lf 4630618117) (lf 4630618117)) (node (lf 828746454143238280) (lf 141304359002337) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 62125695672361) (lf 3449251) (lf 62125695672361) (lf 62125695672361)) (lf 118760746303624)) (node (node (lf 92919001325701) (lf 59930564993069) (lf 92919001325701) (lf 92919001325701)) (node (lf 122606218043535) (lf 3211543) (lf 122606218043535) (lf 122606218043535)) (lf 93696104730989123407757334) (lf 5302231057)) (node (node (lf 112711552868493) (lf 8389566565) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628540203047) (lf 3309875) (lf 56628540203047) (lf 56628540203047)) (lf 68723839311925) (lf 16577716439)) (node (node (lf 96766755176584) (lf 68727732019293) (lf 96766755176584) (lf 96766755176584)) (node (lf 33538124898317) (lf 3539287) (lf 33538124898317) (lf 33538124898317)) (lf 42336097181701) (lf 123709890863261))) (node (node (node (lf 4764803079) (lf 7449927719) (lf 4764803079) (lf 4764803079)) (node (lf 87421711769739) (lf 3227907) (lf 87421711769739) (lf 87421711769739)) (node (lf 106114751783057) (lf 3473789) (lf 106114751783057) (lf 106114751783057)) (lf 128656686538890)) (node (node (lf 2885787659) (lf 62129856929871) (lf 2885787659) (lf 2885787659)) (node (lf 35736342749201) (lf 3375389) (lf 35736342749201) (lf 35736342749201)) (lf 31339772715033) (lf 7584096273)) (node (node (lf 25840603766799) (lf 8523800679) (lf 25840603766799) (lf 25840603766799)) (node (lf 1035927981531652230) (lf 3178813) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738356146207) (lf 6510288969)) (node (node (lf 117108525703317) (lf 139105000128732) (lf 117108525703317) (lf 117108525703317)) (node (lf 792728653582860428) (lf 3490145) (lf 792728653582860428) (lf 792728653582860428)) (lf 125907571875973) (lf 53332689936415))) (node (node (node (lf 13355901063) (lf 7584161893) (lf 13355901063) (lf 13355901063)) (node (lf 85837127537679366701088780) (lf 3358983) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8855301943827497287824) (lf 1425454) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 112713566560397)) (node (node (lf 7453250302387237781643) (lf 110620845065368920025317422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 55528357437477) (lf 3309861) (lf 55528357437477) (lf 55528357437477)) (lf 106115288703145) (lf 7852499029)) (node (node (lf 96216999387271) (lf 7986815033) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318121824393) (lf 3211591) (lf 97318121824393) (lf 97318121824393)) (lf 106115691307167) (lf 8255152219)) (node (node (lf 47830836371463) (lf 115457138711704186634616894) (lf 47830836371463) (lf 47830836371463)) (node (lf 91277957880799342247591950) (lf 3457383) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 12027736546106405347334) (lf 123710025097375))) (node (node (node (lf 22541666230281) (lf 7449960491) (lf 22541666230281) (lf 22541666230281)) (node (lf 34636696870935) (lf 3293453) (lf 34636696870935) (lf 34636696870935)) (lf 12416622757) (lf 113813078204559)) (node (node (lf 42334217674757) (lf 131407143362735) (lf 42334217674757) (lf 42334217674757)) (node (lf 125905424130181) (lf 3391789) (lf 125905424130181) (lf 125905424130181)) (lf 94905178124558541550600218) (lf 1761367)) (node (node (lf 1187857) (lf 68727732002875) (lf 1187857) (lf 1187857)) (node (lf 58827026554891) (lf 3244369) (lf 58827026554891) (lf 58827026554891)) (lf 96716463925156082222497824) (lf 53332555767885)) (node (node (lf 31337759301641) (lf 70927023841345) (lf 31337759301641) (lf 31337759301641)) (node (lf 8781505959783715651726) (lf 3482023) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 4899528713) (lf 1153045214564942040))))) (node (node (node (node (node (lf 141837671120900) (lf 843877) (lf 141837671120900) (lf 141837671120900)) (node (lf 84628054144109948558278664) (lf 70927023743041) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35737416622125) (lf 3277173) (lf 35737416622125) (lf 35737416622125)) (lf 7047159881)) (node (node (lf 79791760605864921497911300) (lf 16040943819) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 52228882882575) (lf 3408145) (lf 52228882882575) (lf 52228882882575)) (lf 16443154581) (lf 122609439662223)) (node (node (lf 86321394720907) (lf 1974385) (lf 86321394720907) (lf 86321394720907)) (node (lf 1026915284316102788) (lf 3359023) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 16845856939) (lf 7986733143)) (node (node (lf 1140957193) (lf 13946306040904549089338) (lf 1140957193) (lf 1140957193)) (node (lf 102816082665643) (lf 3227987) (lf 102816082665643) (lf 102816082665643)) (lf 96718788228420168508112928) (lf 68725987057693))) (node (node (node (lf 11074084997) (lf 7852564517) (lf 11074084997) (lf 11074084997)) (node (lf 972878684850651272) (lf 141304224686305) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 62126769446953) (lf 3187075) (lf 62126769446953) (lf 62126769446953)) (lf 58829979623499)) (node (node (lf 110512261177481) (lf 68727060930605) (lf 110512261177481) (lf 110512261177481)) (node (lf 999903581552459926) (lf 3375385) (lf 999903581552459926) (lf 999903581552459926)) (lf 12819292327) (lf 6510206993)) (node (node (lf 6346382602072256233604) (lf 7852433461) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617059377319) (lf 3522869) (lf 100617059377319) (lf 100617059377319)) (lf 68723570810925) (lf 9076798002144061472918)) (node (node (lf 29138736029701) (lf 68727329366077) (lf 29138736029701) (lf 29138736029701)) (node (lf 59927477723149) (lf 3473755) (lf 59927477723149) (lf 59927477723149)) (lf 55531042021381) (lf 139103053652125))) (node (node (node (lf 4764917767) (lf 16040911047) (lf 4764917767) (lf 4764917767)) (node (lf 102265051635850) (lf 3318163) (lf 102265051635850) (lf 102265051635850)) (node (lf 132503030833321) (lf 3408255) (lf 132503030833321) (lf 132503030833321)) (lf 51132458688525)) (node (node (lf 80396297311661228071944203) (lf 69826572574799) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 53328528777241) (lf 3522845) (lf 53328528777241) (lf 53328528777241)) (lf 4362543157) (lf 712789)) (node (node (lf 43433863536651) (lf 69826975162423) (lf 43433863536651) (lf 43433863536651)) (node (lf 31338833174537) (lf 3473729) (lf 31338833174537) (lf 31338833174537)) (lf 69823216705567) (lf 123709622509769)) (node (node (lf 117110136348821) (lf 69827243728991) (lf 117110136348821) (lf 117110136348821)) (node (lf 34637770743847) (lf 3228003) (lf 34637770743847) (lf 34637770743847)) (lf 1026932878649892996) (lf 69825364418639))) (node (node (node (lf 22541129293831) (lf 57731139051561) (lf 22541129293831) (lf 22541129293831)) (node (lf 86322065875085) (lf 3178761) (lf 86322065875085) (lf 86322065875085)) (node (lf 168229171806260) (lf 1835104) (lf 168229171806260) (lf 168229171806260)) (lf 112713499443340)) (node (node (lf 24740957888523) (lf 140203907735783) (lf 24740957888523) (lf 24740957888523)) (node (lf 55528894341157) (lf 3326247) (lf 55528894341157) (lf 55528894341157)) (lf 864792845495992472) (lf 14832836821)) (node (node (lf 96217938911371) (lf 13872528069060857757784) (lf 96217938911371) (lf 96217938911371)) (node (lf 828759099802173604) (lf 3457353) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200551866527) (lf 8255135819)) (node (node (lf 100615985504407) (lf 141304358887615) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524477583) (lf 3539307) (lf 97318524477583) (lf 97318524477583)) (lf 113812943986823) (lf 140202699514015)))) (node (node (node (node (lf 9262121092) (lf 1892581) (lf 9262121092) (lf 9262121092)) (node (lf 84122774184073) (lf 8658067521) (lf 84122774184073) (lf 84122774184073)) (node (lf 26941189333009) (lf 3252619) (lf 26941189333009) (lf 26941189333009)) (lf 110514274869385)) (node (node (lf 110510650499207) (lf 15772246187) (lf 110510650499207) (lf 110510650499207)) (node (lf 86441664369572614550798350) (lf 3522833) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 3825655847) (lf 999912930287337614)) (node (node (lf 112710479093899) (lf 111225898279995991999184944) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239724216359) (lf 3506479) (lf 30239724216359) (lf 30239724216359)) (lf 35738222026781) (lf 7986667543)) (node (node (lf 97316511015053) (lf 139654890217658) (lf 97316511015053) (lf 97316511015053)) (node (lf 129204227498123) (lf 3391829) (lf 129204227498123) (lf 129204227498123)) (lf 106115624272048) (lf 68725718491165))) (node (node (node (lf 13221601413) (lf 16443547813) (lf 13221601413) (lf 13221601413)) (node (lf 50029859676187) (lf 1157564759124345056) (lf 50029859676187) (lf 50029859676187)) (node (lf 97318524526761) (lf 3277179) (lf 97318524526761) (lf 97318524526761)) (lf 12175328519691929477130)) (node (node (lf 7379454313395251101828) (lf 59930162339885) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 18144022470681) (lf 3490073) (lf 18144022470681) (lf 18144022470681)) (lf 16577388711) (lf 5167980561)) (node (node (lf 1171471) (lf 13724936101521842143284) (lf 1171471) (lf 1171471)) (node (lf 127005875314855) (lf 3506487) (lf 127005875314855) (lf 127005875314855)) (lf 1564735) (lf 48934106505241)) (node (node (lf 46731190509573) (lf 114852675792889672658419772) (lf 46731190509573) (lf 46731190509573)) (node (lf 90673421238059478307651596) (lf 3244383) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 11953940565910847266820) (lf 53332690034767))) (node (node (node (lf 10134560903) (lf 1108016365720617126) (lf 10134560903) (lf 10134560903)) (node (lf 33537051025429) (lf 3416479) (lf 33537051025429) (lf 33537051025429)) (node (lf 106114751733905) (lf 3539327) (lf 106114751733905) (lf 106114751733905)) (lf 5167947789)) (node (node (lf 13624254603) (lf 69826438324271) (lf 13624254603) (lf 13624254603)) (node (lf 35736342700049) (lf 3473695) (lf 35736342700049) (lf 35736342700049)) (lf 35737953443865) (lf 1761493)) (node (node (lf 43433863667727) (lf 135805189939383) (lf 43433863667727) (lf 43433863667727)) (node (lf 57728185999369) (lf 3178821) (lf 57728185999369) (lf 57728185999369)) (lf 69823216607263) (lf 123709622493337)) (node (node (lf 1237015) (lf 69827243532351) (lf 1237015) (lf 1237015)) (node (lf 61027123585067) (lf 3391845) (lf 61027123585067) (lf 61027123585067)) (lf 47834058006599) (lf 105785658228184424664186958))) (node (node (node (lf 40134925950983) (lf 7047028777) (lf 40134925950983) (lf 40134925950983)) (node (lf 86321998758028) (lf 3358987) (lf 86321998758028) (lf 86321998758028)) (lf 12483739828) (lf 7449862223)) (node (node (lf 24740152582149) (lf 140203907735727) (lf 24740152582149) (lf 24740152582149)) (node (lf 10773348923201055662084) (lf 3457321) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1531963) (lf 14832804037)) (node (node (lf 113810124955783) (lf 13872528069060052320312) (lf 113810124955783) (lf 113810124955783)) (node (lf 1400875) (lf 3260747) (lf 1400875) (lf 1400875)) (lf 140200551768223) (lf 1810525)) (node (node (lf 118209782210711) (lf 9445881521099197104318) (lf 118209782210711) (lf 118209782210711)) (node (lf 131403384971431) (lf 3260783) (lf 131403384971431) (lf 131403384971431)) (lf 127008023109831) (lf 6510338141)))) (node (node (node (node (lf 2483101701) (lf 1876069) (lf 2483101701) (lf 2483101701)) (node (lf 119307280507017) (lf 8657969217) (lf 119307280507017) (lf 119307280507017)) (node (lf 62125695688721) (lf 3375481) (lf 62125695688721) (lf 62125695688721)) (lf 972888033719779464)) (node (node (lf 84122371432581) (lf 62129722712109) (lf 84122371432581) (lf 84122371432581)) (node (lf 105014032031895) (lf 3293461) (lf 105014032031895) (lf 105014032031895)) (lf 3691307031) (lf 5302231113)) (node (node (lf 112709673787525) (lf 140753663541424) (lf 112709673787525) (lf 112709673787525)) (node (lf 56628540153895) (lf 3195187) (lf 56628540153895) (lf 56628540153895)) (lf 68723570860061) (lf 16577667287)) (node (node (lf 792713258540826760) (lf 68727732084845) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1417261) (lf 3359063) (lf 1417261) (lf 1417261)) (lf 140750441873584) (lf 139103322218709))) (node (node (node (lf 1105927) (lf 7047274567) (lf 1105927) (lf 1105927)) (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783081) (lf 3391869) (lf 106114751783081) (lf 106114751783081)) (lf 129206375243915)) (node (node (lf 1138699) (lf 110016824868412175078228012) (lf 1138699) (lf 1138699)) (node (lf 18144022437905) (lf 3277083) (lf 18144022437905) (lf 18144022437905)) (lf 35737953558569) (lf 7584096329)) (node (node (lf 17043571204103) (lf 138554908508340) (lf 17043571204103) (lf 17043571204103)) (node (lf 819750800968704134) (lf 3440955) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356211759) (lf 5973385289)) (node (node (lf 10182981059645553156100) (lf 140754468946164) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97318390243469) (lf 3408225) (lf 97318390243469) (lf 97318390243469)) (lf 112713432342661) (lf 69825498701911))) (node (node (node (lf 11208351879) (lf 7047274569) (lf 11208351879) (lf 11208351879)) (node (lf 51129237020685) (lf 3490053) (lf 51129237020685) (lf 51129237020685)) (node (lf 7084346957107568115856) (lf 1294366) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 59928551661581)) (node (node (lf 11476885643) (lf 61029808201775) (lf 11476885643) (lf 11476885643)) (node (lf 1351717) (lf 3195173) (lf 1351717) (lf 1351717)) (lf 106115288719529) (lf 5973385285)) (node (node (lf 96216999387275) (lf 7986913369) (lf 96216999387275) (lf 96216999387275)) (node (lf 89464347826477860678582280) (lf 3293509) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691372719) (lf 977398781112287384)) (node (node (lf 30238247673863) (lf 69826438225983) (lf 30238247673863) (lf 30238247673863)) (node (lf 61026049777679) (lf 3539301) (lf 61026049777679) (lf 61026049777679)) (lf 56630151012359) (lf 140202833862871))) (node (node (node (lf 22541666164741) (lf 8255283307) (lf 22541666164741) (lf 22541666164741)) (node (lf 120956816359564) (lf 3178765) (lf 120956816359564) (lf 120956816359564)) (lf 3557072917) (lf 100949364644899552838074382)) (node (node (lf 42334217707533) (lf 131407411798191) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119098552453) (lf 3260715) (lf 95119098552453) (lf 95119098552453)) (lf 3959775259) (lf 14295802005)) (node (node (lf 7600842271574581174410) (lf 69827377979483) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 58827831877675) (lf 3359055) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588483047582) (lf 68725718605901)) (node (node (lf 13745439023113) (lf 8658083965) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010555477762724118670) (lf 3408241) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1035945575865442438) (lf 141302345490653)))) (node (node (node (node (lf 2483200005) (lf 7852630117) (lf 2483200005) (lf 2483200005)) (node (lf 972861642219094152) (lf 141304359002305) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737416605713) (lf 3473785) (lf 35737416605713) (lf 35737416605713)) (lf 118760746287240)) (node (node (lf 110511187370117) (lf 68727060930661) (lf 110511187370117) (lf 110511187370117)) (node (lf 122608365592727) (lf 3227927) (lf 122608365592727) (lf 122608365592727)) (lf 12819308727) (lf 6510207049)) (node (node (lf 95118293049477) (lf 8389566549) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628003266567) (lf 3326259) (lf 56628003266567) (lf 56628003266567)) (lf 35738221912093) (lf 14967038103)) (node (node (lf 1220629) (lf 68727732019261) (lf 1220629) (lf 1220629)) (node (lf 59927477723179) (lf 3178841) (lf 59927477723179) (lf 59927477723179)) (lf 55531042054213) (lf 139103322218653))) (node (node (node (lf 1543626759) (lf 7986798631) (lf 1543626759) (lf 1543626759)) (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607919) (lf 3506557) (lf 132504104607919) (lf 132504104607919)) (lf 1679437)) (node (node (lf 1812062219) (lf 62129856929839) (lf 1812062219) (lf 1812062219)) (node (lf 53328528793617) (lf 3391773) (lf 53328528793617) (lf 53328528793617)) (lf 3825655849) (lf 12396716473472877428808)) (node (node (lf 43432789811215) (lf 8523800663) (lf 43432789811215) (lf 43432789811215)) (node (lf 1384489) (lf 3350935) (lf 1384489) (lf 1384489)) (lf 69823350956079) (lf 53332287234073)) (node (node (lf 99516071190661) (lf 140754468896988) (lf 99516071190661) (lf 99516071190661)) (node (lf 96768634470540) (lf 3514795) (lf 96768634470540) (lf 96768634470540)) (lf 125908377247941) (lf 69825498701855))) (node (node (node (lf 13356032135) (lf 62129454227529) (lf 13356032135) (lf 13356032135)) (node (lf 85837127663781805736280084) (lf 3383707) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8855301943827363070096) (lf 1572928) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 121509793849485)) (node (node (lf 1155085) (lf 110621361574202983892762670) (lf 1155085) (lf 1155085)) (node (lf 29139809902597) (lf 3326245) (lf 29139809902597) (lf 29139809902597)) (lf 106115288703129) (lf 6241820693)) (node (node (lf 113809185431687) (lf 7986683961) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318121808009) (lf 3260743) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117039) (lf 6241869851)) (node (node (lf 47832447049751) (lf 115457138711704186097745982) (lf 47832447049751) (lf 47832447049751)) (node (lf 91277957943850287122169870) (lf 3539303) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12027736550504451858438) (lf 140202833862815))) (node (node (node (lf 40133852274697) (lf 8255266859) (lf 40133852274697) (lf 40133852274697)) (node (lf 52228882915351) (lf 3244303) (lf 52228882915351) (lf 52228882915351)) (lf 12416622741) (lf 131406606491851)) (node (node (lf 42334217805837) (lf 140203773255855) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517413499013) (lf 3440941) (lf 99517413499013) (lf 99517413499013)) (lf 12819325099) (lf 6376071255)) (node (node (lf 9346855575561) (lf 68727731871803) (lf 9346855575561) (lf 9346855575561)) (node (lf 10994736881380318609451) (lf 3260753) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 96718788228421268288241712) (lf 68725987057749)) (node (node (lf 48929945346057) (lf 8658083953) (lf 48929945346057) (lf 48929945346057)) (node (lf 8781505959783715618958) (lf 3506545) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 48933166964745) (lf 123709958095064))))))
set_option maxRecDepth 524288 in
private def p685280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x376a701c53d051d38062338383163237fe6078af49bfb10d46344dfb88ce2b846158b169bf30884113804f1bef008c007409d812202740074df58442314a6f9c7dd0ffd369e366880d1b4e2e226f8c9ef18d937be4fe8ded8a46161a6f2c3c318b532966318c511bca32926f5c8b10a4e0ec26f4c30f0a960f826f3c3710a8a0f7a6f2cc891bb71abc6304ca598ae376c6314a9b925e329454d4de398b237862cb85950aa6325a6efcbc9101937765e3880c9bb71a744018dd98fba31926ebc4df08dd37562a9823f054d374e186884e9ba3088401281bd038602bc006804d1b9f091c2378559054537360cc819d02aa34626e5c7a10da137263df8541051d371e2698c5e952f024c04f800e948f291c54b4dc58bc2001c5ae8c2b1471370e09e813f18ca31744788435122d2c7e58f86cd14962e326e0ca431b7f2c6c2334d8b888e362a6dec43b1a8136ee6328c7b8cd619a40148c7a9b7327c46364c9d993a119a657c439195d34de69b81b69b6f090c2854d7982aa35e26dac8f718b936ce52d8ad29493001c5258a489b6320345258bcc91f323e46364daf94762d726d6c849102936ae2b4846e9b53119c4068b1b1b4f2fc45e44d7f880610e46bf8cde9b0336045834b6794aa2d9a5f7ca4317dd36961c483fc9b4715bc3f382aa9b43029c6304c9d800e327458d4d9f87fa3172258c4b103e1367611e82709797067c6cb4a45948a2ecc5e54c819902318a65eccbd18b1366e44483be9923150429e8c909b33058c0ca4b65983a2d926cbc27718a9365621783ff07fa0c9c1c3846e9b07001c6c18b4e9b270be440a4c91992231726c5c8eb11ca205417c8d8b06cd364667e8b409a7b34f40da4d8f8c66199a6c6c46714962c7a6c5c3ef0779362636d872b1b0f34dc0da4b77988a2dda6c2c10314ef001c53b8d83984e28d26c0cc45168135fe29e8c5c9aeb35d4045819c9afb0e2c62e4d7b8d1e3192675c08b19d535e60ad800e9a33023468c4d7799fa2ed26bac199033a05546754d73880610f422a844f18ba31a462c88c91ae321ac4874c81990231926b7c403085635b648c8c689ad722e44858d69922631a26b3cc21155f2efc5574d6583aa16045a08b4514be294c5648aab0522358e37f820a9ac330c46afcbb31571357639488029ab72d046accc451591355e097814f0332110462e4d3f847234fc3664d5598b20c9c62e4d5386220f626a8ca3d000d156e2aa855b08dd353e51489189a9b23c448b4d4b90ee261a6a4c007047230966128a3c9a8f238c47488149577292c55d448d83a60a44246820a9a8b159447783fe9a87020c1054d1d91ce34726a0c8ef122d34fe5c38c25981e2ad25c1cc2718492c5658a8466946f11e437181b7152228dc58a8b8308ce08dc3664d3d952a2b4664e800694b329645684d3b8fc223b43464d398a72076c1484d378d9a2a446138b829a6b087c25182269a6723ac47288149567309c5594d3181523162697cd070b0534b60e7820a9a571c9438e82a69a532eec693cbfd1515341e6838a8a9697296c5a54d2580d60c441058d2386ae34865568aef97fa2bba68fca3717061b3268ec8e11029346e6228b069a3302640074d17956a303c58c4bfb97fa2fea68acc6511da31a2689c4791369344667489b49a1f1fd45a48d0d977e2ef2685c5831a132fec683cbfd168d34161058d03968a340660e8aaa849b093462a8229033e037c13749ed8fae27b44f88885132133fe600835715e7296c5794cfd988a310a51fc9790ed608e455a8a3f16322e1c23381ab0d9933ee0528c6099f330e461b4cf78d3e067467ac09b18c133ce4f68c6c99e31eb43dd82a902c63192677c6e719db1c4c3684ceb812e003a674cc3718722d0a673c0a318b129ee5218a7a99cb2acc6138a9099c714bc2a08c5702c20aaa670c5b70c3d337e50885230b0533763688cd70f3231ac2918c5499b71f6c47f81650d2915ae1dc8c5a8acb15942b54cd998e618f406d840099af1e5c3684cd58fb623fc4f74cd38fb61ff2668c1cf033e07dc10ec21d18a515ae2b5846e999f06840d28c9f800e327c3664ccd8d6a1a6c628816518c9332e28d850f08cd33260ae8157001d331e0978165051e1f346324cc588ce2c5c58c8a3b147e2b8457a8cc507b60f7c1918287107e2782662c383101621fc19189df050e0f82661c14307bd330662c8cbf888e246265ec453123132ee47a88fb102932e648e8970996f2b0c580cbfd160132d630f861d0b6a16dc40a85ed001d32ce644861f0c3a1ff42d9871b0da132c64da8971186e30e460c455f8abe31725bacc3916e932be0b28196995b2b145df8c3e9957245c6344ca997962032653c37107bd321e3c38c87190a2e0c652cc271805328e40f8827076132860038a471489327e5c48c9d97e2290264dc93b193327ac6364c9789ae13742374c9591ca3172649cc39157d32464778c6c991b21a46464c8f942e21ac4b84c8d942e25c2645c61d0c3e16cc2da86d10bd216dc2f58815001e18dc06e4c898e8e1d343684c878eea1e043664c858dba24ba641c10907120ef2640c6330cd131fe37c848712710cae62c832b18b931f62db868d18f718d40074c798bc616e43684c7798b2316c17c83c298eb16d43354c7381aa18f2638c3c107860f941ca4c6f8d1a1a5406a863a892325c44b384911295) (q (ReplayFast.packedGroup 6 0x1bdc2d985bf016620541108e51109d0ee616480630c7e03d40c5813d18ae1f74716869300a618ec007888f004e008c1e04309997e28b462f80a918b213440e38c55144e31ac2918a2118da27d40318e2918c60c2462e840d0a7e15fc5a38a5515160ee41fd844d18a2389c16480f507fb37cc0c5813d18ad0ee6097815902d2314462b82b107710fee65f8a2d144202a4714830918ba318c62c81c718aa018c1fd8915001a1b3c47486850bea32243ff43fb945a317c26889f5144231b429f8a2718d6148c206857f168e29545458b4514a62bb45a08a5f18861b4c1fd88b91a8e205c70787ad0d1e033c06d83bd05ae20c41ac886f18c2322430a43fb8d2a1a443ee80cf0332315c62882b3027a0ee607a818a86130034005843511e205ac1c483fd07f6129c19d880f1026213463786910fba033c2ba846b06120ee2054cda118ca396462883ff18a602a404e8c611c522b9a1ffc1c718aa32fc5168c5f014636846328e5918a2111c5108c6d00c636946318e29014231843a18c7b006e014402680530b8e28ec297853f18ba23c41ff4a3b9b8e289c6358a2d18be148c4fa8581168a294c555820d0416068451d45c78cd6171c2df8d469477371c5168c5f144e31ac29189f50b022d1c52a8a8b1686293c61b8b4114be2b240fa8a2118da1b4c06f8a41000e399c62b8e5d0fba2a743478695147619746a38e5f170a0be441987090d9a246c4bb87591361399e115813103160a3c20987ad18ba23c434a4a4181be371c5168c5f144e31ac29189f50b022d0c5278abf03ea1b4c51c8a411476290c54e8b891cba07543668e658ef6398e11782609cbb111c5108c6d144e31ac5168c5f0da6315c3ee868f0d2a19746a38e5f05f220cc38483671266078c24584e698f737dc63d4da5997e071c62a8a2d18be028c6d08c65088e28846368e5d18c202846d28c55144e31ac5168c5f0a46371c6448447144231b436987ff0f5a398648a8e5f9172351c40b8e189b4b14bc2a0853f18ae31740b488f11b4939766d08c651cb2396e3578c509cb3111c68c8e57821239360ac819881470b141648c53014631426d0ce4d18c61a7434b8da118a139562c08b43149e30dc4d989b5123a38643e38e4e9ca712ac4274e51894a2542727c97512ee369a68bc4671a2e08ea726ce4d18a6028c71c8c509c9b111c726891487170e2c1fd4e4d83ea19b42238e4d0cd619a401485b3110e18f4639800d033202b2726c111023a02846288dff8d4631826cdc2c5055e37fa65fccbf1b35392e34b8c609c9314fc4ef4e478d9a386c5704dff98ae378462f4dd18d9a0e0c6ff8b869b37366c6e880b3089a2462722c6cd17122fc40e88a41000d390e08e866a9ba31d3c4024dcf8b2e137c2ad8594937326e463542a1804e0f0a14fc2770e9e112c2ca82a1053e154c6e784df1ba139062918e3f941e13442c34e3d8cd6318a71dc8470c2938e634e86a318c631842d98093013e19ac33180cf001d38de1ff8c5c9c6b28d40034d819b020f7a719c00b001a02c2718cd07031538a608886350cd1389629189fd0b0509de005800d015d071e7128e2318a209dc0928c63038e376a6d5cc5d0ac636aa702c59518bd380e15e8e02838f071c6cdcc891009071e0e382770046003c0928c631c4a388c6288e051b352a3e52d8a8e9b3728846368a2d18be27d40e382770046003c0298051024a037c7128e2318a2018c6298dc7059e366c04a8c59084a38a46328e2d0fba315c2a08585168e2954545818b027a317421a88f107f61a441c5863a9c53388c62881250d3a318a6cdce2504ee388c62881251bb6318a6c9c44707f623944758d93077515a62b48c5c84ef38a42238277123102860508095001d1bd6234846d093e36541ca436187f6317213bce290b8e38a47128e2318a2071c37a8d9b04ee28846368a2d18be018c0cf81bd038a1bdc629800f1b8e02546308e2f18ba23ac6c5881506c220ca717c2cf082614fc7154d9b888e366a6e3ca2d1b8d38b63478695110e18ea715c7431406083468185849c53389471181c71c4e09dc0de81c50dee02cc704800e8803100462e4e2799121d3c0594e238232388a712c1c7009a003c012802304ed071e08681c704e93526148828f03a23522612cc25000d28f66078a3c9c4324744da45c7888e2452120c8871229071e08682410b8e11bc0e382768b8f04340688e2301ae003400584690b8e389c6448e211c4a02ac22383610771389e006800b015a136c05745c7821a03643348469021a034471180d7001a002c2e38c891c4238940558447077d389664480d901a2035c086800b0dea06f405488050df616e430783090d2224441de45c7801a002c37a80ad015e1d3c0de8221088e1bec25685c705f20d9a711c44d0331388611e86cf100a28843f587fe9c2f213c40a4ddf9486377a05ace170afd02ce05a800901651bd637a86f904ed387e0f18e1d8d9a2a7470dcc2b170929164068a45000d386650185811c2f36447074e158f5a1ffa709c77712ee26c2704c0530c29381e24283088deb381c011810d001e014c08c86eb0dea382404a8c61023231440928ae78d5e318a525ca4b15cd36c66d88aa49c232c5c6158a9c9c1f277c4f0897512ee383649f893d1b4d382e1c383f69c13185405a4e0780460434007811918a204946318e058126) (ReplayFast.packedGroup 6 0x36862f1868e9b37062c132807d033e087e10f8c529aeb2ffc546cbbf15193516130825f01da03840d18c9c9a6332fc4b48967099a1cec52f4a4f921e2fdc5278c371a0f26cc4da8cfb92f225dc65fc91f1242297a612c0c91bed2e263ca86d0963f32244014ae7833a045c6bc819a9517098412e8529034a297e58f846685470a8c154871f03e129561c3855107f10c9e19384691b2a0fe4529c04d01a6003a521c3af07620dc41ba82d905ba36a2520c5b30b6a1b4440a871d109d28ee331860f0d2124662688584922f13646eb49138d661aac67d8c5091db14bc29e85958546315a276ca8b14aa2d1c71f43b982ce090c2b182a885430bd4244429f98ba351463640a99c163172051c597192e15542ca409b81521e6462a83b90542026c0518c5f145a37846cd88ed18a5026e15083b9013602a43cc8c550dce13b4476891318a20b2462f8a2d053e10d2489cceb021235d2476c2a1077202a43cc8c550dce1b3c62b82b10566314462f8ceb145a04244018dcf033205643f544ed98a602a43cc8c5505420b1462f8a2d11d913ae276846909d515d652d8ab0854315d415088ed877224622bac57518a20ee404d8c6101521e546318d191cae23b2472c22d04563272335c1d51c890ef65c486cc854319ac629857518a20ee404d8c6101521e643ca8c630d9e335c635876f0da627d45168a210fee371c62f8c6d0542066401181090162014c71688ec8543314c630874318b221bc62a852318c6018c097804d054202c4013891318ae15046b2858116822d0c5a28a5f149e294c5998c371556306c184820b041a25bc0e981a3127a23947278899077a20341b78bc914862c6c233822d09f9244e0b188ed8d2e3192472c5411aca16045a18a4f186e0c243eece4f136519ae2ba8c51077233ac084819901a60efa152c2a518ad171e1538c568aeb02a43ca8c630136376a21aca2d10050ff64fb8e0e8773026c63080a90f2a318c2268e5a84431504712409b81521bbc3738e090135037616b8358813702a43ca8c630f32315404d8c5101ea1b3c66b8c6b0dde1b9c378876f0da6018c1fe8c6501ba27d45168a210fee0ee462f8c6d0a460b241108435122a22e46a388f1102e20cc62e82d7004e0be4209853f001e31646f780b5016e2d0c5a28b47149e294c52a8abf15da2a2c132826106a2062c114876506220c3c09e8c5705520a94254857309de15d221ac2c900c604bc21a8e311bdd10d6212841318b231740b580a08443026c62880a90f3231543b786f10dce1bbc3678cd718d61e5463180f507fa319406e8a2d18be0b242918a2118da0ee43fb89f50da6018c2018447086a24441108def18b231740978139026604f45a18b450a7e1a4c62b8a4f14a62afc61b8aed04ca09841848229054a0aa425481f10ae6027c27784ff001e033c1e082d706a20c3c1eb8e190eca15d668b823b035a309206ec9190896317c16489130896317c291843518ba100c4768d4718da1854419853f0d1219ec1d983b7004e38940078b4301ba0ffe5278229157e09821fec0a90f2a318c04d869d18a10ee65168c5f1b8e1344059cd3118a5026e054879918aa1134047809b014a003c6298109031a315c1fe82af18ca0ee45168dc701650ee62268109031a0ff436786e70dde0ee43f58802816702cc62f43fd8212113472640b38f3231543678cd718d6148c226879518c61bbc37386d30cda0ee40598c6c8773288448b8e3b0bee1852059ca0f089a04240c68c570ede02cc3e685411c32201c4558e54831b05540cc40b38212113446c8c5d02ae0662054c18d01521134059819887170754398820a861322ac71040b3815202cc6328023023a0424631800f011e392a0e3c8e5071502a60598c6501523144713869d18c6071c0118111001e1a8c02983b918c1071e6288c650cd616cc6ff418d8166319465f8a2d18be02a462c84d1038e31545138c6b0a4627d4031812f009a0c240c68c51059210942c38b4714aa2a2c0c580df1c7219ac01480aa831b01340c68e430cd200a406a800e861302cc6328cbf1442318c34e830918a10fee6ba8c568613319472586cf1912026c3ff8d790fd50a8601180c9031a04a2059c063038e315465f89f5145a317c5108c6d144e31ac29180a918b21344059812f061201340078029004619ac63182a10443100c226843518a2317416480f5031614fc68385808167088462e88f101662452110c0b3061232fc5168c5f0152316426881c718aa289c6358523144231b44fa840d0a7e15fc5a38a551516088463183fb0332314416480f500c6062c09e8c570fba38b402982a1001d0fee1108cbf145a317c0548c5909a2071c62a8a2718d6148c5108c6d0a7e02cc18486d30046003c0948053011638b462987ad058a39821e1c91b0df5088665f8a2d18be02a462c84d113ea10340e38c55144e31ac2918a2118da14fc2bf8b4514a62bb405980630442037c08e8a2d18be316426889f5081a289c6358523144231b429f857f168e2954545806318a2389c16483fc877316cc30a42218cd616cc630886f06b20b5c1e140b3861232fc5168c5f0152316426881c718aa289c6358523144231b44fa86cf00c6100c2268435122231447138c5d059214fc2c08b4714aa2a2c1dc8c6318f6013c02880530d221a5431987dd18ae04f40c580df0cd6))) (q (ReplayFast.packedGroup 6 0x19b63368907138224022fac5f90be917de33685f6878b0f1448389c1120532ee6368cbb18b91a463488c6487f30fe462e4cb598c232d46314c6f8c7e31bc6324991932a26424c6c99513822632639c66d18e524161e2866d138224124c9c9c1132527ce4f98c6c99ab31b462e8c6519aa319a123c24b048d091613c824b048909ce1398c5484df09bc62a427184e2315213ac27518a90e4e1cb83929afb35f462d43b38766316a1f1c3e318b90f961f28c5c871f0e3c62d438998b60e2462e4391872231721c6c38d18b50e561e28394937b26f463549b7936e31aa1fac3f518b90fce1f98c5c87df0fbc62e435b86b63162194cc5d0652316219dc33f06750f9e1f38c5c866b0cd462e43318662316219ec3c506790cce1998c5c865f0cbc62c432d865a31621aec35d18b115e61e28279138215e219cc33f078a0ce219bc3c5067e0cda0f9c27903e507c60fa81f08acb31b42b28c5c926f265449b44e783ea15ec27344e9867e07d427444e5867e15ec272438798ba0e1c62d43f187e231722aacc5f0aaa31b21f4c3e918b9154662e855118bd155e62f855718b9279e4f38c6c8b17162c62f45898b12317a2bbc3c504f227042bd85768ae70f142bd89c10ae515c61e2857b04f215c22b7cc6d18ae15bc62e45698ad2315a2b3cc6d0ace315a2b1cc570ac631722b0cc5f18ae1584636455f98be157c636455d98be315c2ae8c5c8ab3317c2ac8c568aa7317c2a98c568d1b1a3463246958d2a319266dcc6718da314462e8cdb18c9170e2e18c628b6b318c2da8c6098fb318c6328c7d18c116fe2df8c628b67318c2d98c608b83170463145bb8b7631822dbcc630b6e31822dcc5b918c116f62de8c608b8b18fc2fc85c4945f26543f689c1120e28ba663cc51198e31721b6c36d18b1089e1138c528447088c6294225844a314a2c7c58f18bd186e30d8c608c331864630461f8c3e318230ec61d18c1185630a8c6098e331c462d43bb8776316a1e0c3c118b526fe4df8c6a937726ec63543bf877e316a2cbc59718bd164e2c98c5e8b23164462f40b183ea17e419f80b08c1f183c630409598c2025462c40a798c231440538c58813f318404f8c52842f085c62940a598c231440528c5299eb33d4628409798a2025c6294193832631421afc35f18b102ce0598c608133316404c8c50811b31440468c5881570cfc0fa817d015502b60be81f50bf202b222dc3c5120e05f419f839708b5116619f857b078a0e5c4838458860f0cfc1cb830689d70cfc2bd81f509d5196e32d8c628cbb197463146398c72319231bc63718c518ee31f863a99b319b466c8c5c8c7b19b431e463598c618d463240af82fa17e419f80ae825b0e5c125863f0259049e125839702fa049a095c3970c7e05f40954175878a09e40be817482ef0f1413c817d0cda05da154c2a918ad0ab61568c5685570aac62b4195832a31420cdc19b18a11a4e3498c648b9718fc2e541cd849607320e5c1f50395072612581f5039117262fc85c883db07b462b41ef83de315a0f4cc5703d2314a1dbc3b718b5047e62d811f18a9046608c8c54823b318c628811d18b5111662d8c59088a3142217cc5d18b610bc62c444b98b6317c2258c688893317c628844918b510c662d8c5f08623172091cc5b0246318a08acc51022a316a219cc5b18a210cc62e47eb8cda270413c87ea82f70f14336827902f505e61e282790cda05f40bc4457878a15ec19f817d072e115a22ec3c5067e05f4483857b08b906660cc8c50832f065c628419d833a3142090cc6302423152088cc630222316a085cc630216314208bcc63022e31423d3c7a718a9197e32f8c628cc31984631479798ce1e5c63547a598d61e9462a479f98aa31ac3cf8c6699af31ac66b8c668f47318c3d18c548f43318c3d08c6a8f2b318c3ca8c668fef1fdc633479b98c6319c3cd8c6a8f531fb44ca824b0f511e766318c550f3a319a3f0cc6d0fc231923eacc650faa319a3ebcc6d0fae319a3f2cc6d0fca315a3f4c7ed138209e43f447e398ae1f8c63247e798ca31b43f38c5693d327a4636429d853a315a3efcc6718da1f7c62b4dd998ce376462b47d998ae1f646334805900a319a3ffc7ff18cd1ff63fe8c669007200c6334c8398ba31446418c5a922b245463447ab932a092c31f87aa946326542bd89c1120e28c2519c995138215ec3f68a32887f317462f843f18d110de21b8c5e887b317c628843d18b9114662f8c6908a2316222acc6918a2115462f48f791ee23f440a4e5f884a106408ccc510232316a4f7c9b5136624844bc846693d7307460d44ab93de12ac4f54e5d914e22a43d3cc6b0f4e318a153c2a7044a0aac0688a96886f316421b8c5c9cb71d3c3a486d09cb3020403e8c610ea71d4c6294e57931223cc4f74e558ea627c640188050faa335a390c7210fc21b42390c69513e21c843684e5188ee06d2726c79b0ea62012725c1411bcd386e49f893d0bbe1b3470d8b5c9c73247c48e8e0c9c53289c66b880094df04c45374e27923e069439d8e089c43097c1028e0b957e30e45544e09841a359c4b84dff8a563792537c0e10456062c0638a85188a29ba6fbc31306222912347c6350d1d2c464878a4f180237a452dca5b1621185e33081170216003c04785eb0c2d37860d282649bb715046ebc13f0f9a0a426d2c6330d1d) (q (ReplayFast.packedGroup 6 0x319a050cc61014231626e1ce1518cd368662a8c5f1baa315a6a3cc5518b631447118c68994b31946d08c6098f7318c63d8c64947731846318a3b18c929066328d4718d118fe6318a4118c105f60be863f194a319a6decc650c7e38b268ecc6d1a3a31a2151cdf918a507d60fa82a318ad36ae6d58c56854331641508c5a9b6f36dc62b4a5598ba317c52a8c5a815302a462d432798b231741938c5a9b2731a462e8c591b26316a051cc5f18da028c62c4cc198d2330462d4dbb98c631447218c5a8deb316c37a8c58838f31a462d81c718b90ee662e83b918ad063662b818d18a136d662f8de318ad2a5e6308a9718a52b9e62b8c6315ce314248bcc53122e317a04ecc53013a31626d2cc5f18da373c6294da398ce315c6f98c649227244c6294d9d98c636946324d999c7631825c4cc631712319a2fcc33f0bf207d47194277867e17e40be8276848309046344b1f98ce2c7c6304d8b98b631746348d8b18b1365662d8c5d1b2a31626c7cc5b1b8631a2648cc9118d135fe6328c6d18ba368c62b4d799b76318a68ccc511a323162675cc5119d6314a6b9cc571b3a31526aecc5118b2373462b4d5798a235fc62c4d4f98ca363c6314d4d98d231746a68c6487f7314c1fd8c50896307d42584caf98ca31646288caf18b935066348c5d18da36f462c4d3b98ca31446cc8c569a6b317c6b98c509a57318c6e58c6a9a2b31446bc8c5699bb33746334cf798d231b469d8c6499c331a46ab8c5093db318c6708c608ab7317c2ad8c6c932b31b44ca89ed18cd33c66958c5699cf35746334ce398da31746a08c6899a734d46294ccd98d231ac6a78c5e999333dc6284cbd98ba338c6284c9598a233c462b429f853e31a247cc8f918c923f663288fd18b923ee63688fb18b9239e63488e718d923ae63488eb18b927066da8c6491e731944798c6c91eb317447a8c6c931f325463448e398ca238c63448e198da2384634498998d62624636426984d231520e2c1c518a925364a68c6c847f315411f8c56926324c46354295852a315a14cc29918ad0a5e14b8c5687ef0fdc62e4279932a27044c7424984f209220e0c1c118a506e662981b918a906f662981bd18a906ee62a81bb18a5070e0e18c52837f06fc62941e598a6079462b420f841e314a0f3cc5303ce315a26dcc5909b6314a344c68918c91a163428c648bd317a463045e598c2179463245ef8bde319247fcc6518ba23fc636498b98da262c635456d98da15b462b44d998be136462944e398a6317c2718c5889bf314c26f8c5e89c3314c2708c58842b085462942118422314a10cc21918a5322e6308c8b18c50c0e1818c5a85f3316c17c8c5885fb0bf462c43018602316a17dc2fb18b10bfe17f8c5a86cf0d9c62c436986d231621b2c36518b10bd662c82f518b50bde62d82f718b10dae1b58c5889bb316426e8c5e89af317c26b8c58992f316464b8c5e9967314c6738c50991331a465e8c508ccf199c63145eb8bd631820f5c1eb18a517b62f68c608be717cc632408f98c2023c628409398c2024c629409198a6024462c408b98a6022c62842438486315a11ecc55047a315a1f6c3ed18b919f633e8c6485370a6c62b46878d0e3192345c68b18c9055e62e815718a1057662e815d18a1057e632815f18a10566632815918a105c6632817118b905ae62e816b18c90556628815518ad059e62e816718ad05b662e816d18ad056e628815b18ad05be632816f18ad05a662b816918c9058662b8c5d02c231423cccc670f3231523a8cc610ea2314a3a7cc530e9e319a4a8c9c112a11f6e6338c6d0fb631922f1cc650bc63182319cc650c66318a33dc67b18c919e633c8c648cff19fc63246818d023192341c68318c931e66328c7918c1179e63085e718c917c62f88c6482cb319462e816518a123a663288e918d131d668a8c6c91e3319463488f118b905ce6328c5d02e6315a0b1cc6518a2058c62b48ef98da31744778c6887d70fac62e436386c631620c8c19118a110e662e8c5908723142226cc5b18a21134634444398b6317c2218c58945b316c6fe8c5c88773174634843b18b1114e6348c5908a63142488c91118d1110662e8c6908823142227cc5f18a2113c62c444798b631a42238c588b1b163462f46698cd2318a331c66318c519963328c629457318463a8c629453318c6338cb318c1289e6338c6d19a63192400c80118cd086e10d8c528ea731843a98c668427084c629474b98a61d2c630474998ce1d24629474798ce1d1c63047ed98c2322463346138c263182308c61118c11d36633874d18c11d560fa87ed0ea9049662a8c63024a316a08dcc5518c6046c62843b5876a316a086cc5b021a3152084cc5b02123142136c26d18a909ae1358c5484cf099c62a411398aa044c628418f831e3142083cc55020e3142087cc63021e31524f1c9e318d91fe63fc8c668ff71fec63349e593ca31b250ecc6d18ce28746354a1f98be31b450f8c6a943731a46368a1b18d528966348c6b1452317a511cc6918da288c62f4a2198d231b45108c66926b31a46338a2718d5241e62f8c6b1456319a481cc5f18ce28b4634475798be319c5128c6c872f265449a430b8bf207d43ab4305867e0e5c182424b872e0c2a094c24b0c7e05f4094457b98ba3324628445f872e0cfc0be89070af6117a480cccd18b9) (ReplayFast.packedGroup 6 0xd6c20d840f024a379448a8eaf18b10d6e20183f3083e104c0928d8b06b6294a70ece1d03c1294e6f283bf05ea0bdc17c83871afa0e24237800f102a35541b58a5300a6394a1adc1251bca0efc17a82f705f20d6c1c38d7d071211bc00788150dea129402c884e9b170fcc20f812508260c9c2018c7718b126664cc896a87e70c9c201876f1d4a0fcc64b8d8b0812049475383be9b17138c26e8c591b1638f42e185bf0396365a6c5cc59021e362c4c788f10c7a198a6c5c121021e003c1948c970aa2138c26e88310b7e0da40e5804d04e614141fb43f388060fcc6c584090aa2163a6c5c125077e13fc2c743f3864e100c1f98125077e362c4448ea907290fce1938403081231644c78ead1d620fcc2c74eb198b20d9c757c8311c793ab60878121001e0e4c194836706d60bec026846f0aae0fda755c6f71b2d3aa606b82749d4f141413a4ea5864e3a8e201891494a70fe45298e36864f100c214842b0846105c09283bf1bca0e1c1c48d7d05ee0bd417c8c9708de003c40a85571aaa3a8c193836a9d4721141b58ea1809e12ca74fc56f08013a7600a86db1a793a6e1058357039e0c340304e9991e22452643c741010621bc105820d06b225bc4b8849b0e1e069416e8c871c3e3a5e3d887f49d2b179c3484e93977e2ef43fa4e918c32187437485ca9d1f197430c4e8d98ea1a52745c97713653a263f386949d0f1f9c3494e85880e14fc2c14e8395da30745fc4e818c6639fe2f988149cfb30e457e4e7b86e637da73cc85912dd072637b81c89cef1c8c2fb4e758e521cf430f4e5d85aa0b341608e5d033939b616a82cd05a60b040458e6c9ce71ca44024e7183d2171a736ce4307f50fd61fa8d6d126a1acc6b6891507ea24d473786b91cd939be3538a409cdb24c417d8e6b8b6a20ca734c121001d399e52d8c4e9cbf365c065827292db24bc4b64e3b98ce2012644c2f51c752aae028833c8f4b1e9436843f59912397c04c8d1907ea286c555852f0a7e15042bd83f7019a3572730c51f0b0d2aae72f8cb3126a0b4c053874309a627d468c808d015a16145a48bbf177a2aac3fa876f0d561a7c0858d789557397c6598063126a0b4c053874309a602b44fa8585168a3074555820b039e286c48a846908d61eb43dd87bf11e2058c2b982aa9cbf0fd42e24e5d8336044c68a4e5b8f5a1eec3df81630d250fd66448469126a0fd4053808d122a212419e869f11e139663dd87bf02c6393272bc71318dd3956394873d0c390fd61fa89149c9b1eb43dd869487eb0fd42348849067a015c0cd4e498ede1fd21fac91507ea066a721c1070226003a71dcd7d077538ce31986929c5323647244d338a7a160a641c76f1b2d318611e82a898ab0bd46f245c586d211f41b54129822a15ea056c40318c21714056842b084e105417a8de51906045468c800f06520d92056c1290b8a31842018c5505ea37941dd80cd1c520db41b380ad1a6538a663085c518aa0bd42018de5077603342098d1906d902b6011809d065202b262ac40318aa388e49a8d6c98ab1094206812918c2100c62a4e159276213a708c993137931563558e288253171463084031c2a388c708812918a938b62018d6c9c230bd47038de5019a0eea62ac403081a31547084e239c2a100c711840d084a38a608e8e109c470bd470381111bc93856201842b084e029c17a836c825317146308403025224c42428de507760334703840d1ba9381e050836c8253171463084031c0e0bd41508de5077600ac1b680cd0252029a703cc61080610347038e119bca0c046ea4e07884a103463084031bfb0454084857b1bf2003a6a0c5e70d291716630840308fa37941dd80cd0b8a103421281150af6003c6a08df9811e066a6a0cc61080611f46f285c5084a04741dd840d1afa109c240846b1a82372c6f9c6ab12692f1e4068be9181e2f1a6f1ca03127a27826e7c83310292f765fe8bdd1085350620185c5081a109c50d8ce28b8b3184201847d0776379406685c5085610546994ccb91062fdc61c8be29837306c60e8c48936f2c6c66545c598c2100c23e83bb1bca033423585c5072a222448a45c588d6120423e83bb1bca03344db8d7d1a820da401180a11b9e26f46ea88330dde17143304dd598b224526e7c46b132535061958329102a003c01788329a67045468c800f06520da24dbca1b136e26241ca8d4098c3101c210841918c210842018d331229373642b896e9b8f24f44ec4d339a6611f42408421080e11ac4c78dc71b97264c4db4dc7880e108462c88330832107c2018dc7014e16f42bd819a9b8f101c21088f10d3e24d2699c4190842107c20384031ada24d46998c5911e20bec1b6869f014d2c5e6158b1708cd37060f08e1108cd34ce2018421122931b6457880d1c1a2f241198dc098cb31646554c619436350262eca411ad1121e24386f90395315e70285970aa2325a47bcc6511ee317262ace5f18a912ae2558c6c98a7397462a42a798c2314c1538c5698cf314c72d8c6698d739646334c6998ca31ac72b8c6c98c7314c6358c6118ce395463249f198ca31ac4f88c668e4331b43908c6498b7318c6358c6718a639346304c5198d2319c7148c6a8d1f318c3478c648c2f3144631861718c10cfe19f8e06813731a462d809b18cd317e6348dc718cd31666348d3318b910d66348c5f086a)))) (q (q (ReplayFast.packedGroup 6 0x1c51e8c2c9ee31c5430c4f6f9c1a25ba73bc9f71e82383a569c7290e7a200a55fc61b1cee087a558c2af1ec61fd4116822b176e2f0461c8b4d157e2b4c5588f6d84ca0a440fb8f589ed71fb430d4f698fda20127b3ce7d1831383e4fb8e0d1c1e306c4b74f6580ee0b6c57e4f6384c20a3c6ac8abc93df153c4fb82af0fea27bc5da893d11aa310e6228c4295930abc5548aa71872311455f8ac91ec306841324f5f90061e647aec7d70da13d6e38a85f49eb30abc105820d03a607440d181a11939341e4fb8d069eaf247c69e4f55928225ba621cc4313c13d4e7a78117021615ec7a8cceb03353d3e0ce819902ae33aa61bcb890cc92f260478cf50c26003c0858664977b083451f89de9637200440287130fd527be4fb82af0e821efc3c387f5176e2f045da8bbd18722d346228bbf186e2ac45988b97184226d44d9891d123e25dc4ba8e4f1c1a20340ea8bc317921c446138bf117c22c6c4f784c10a9a0e2c4b7849d069618044384f4d8ea6200c776871b0c292a7e6078a9e96d3309c5b44f4b98ce3bd27a4c16b001d3d1e048832906d53d1610f8cd30bce07ca7a1c91d05ba21941d8882b15fe30745e84f4186ea25d446789df1cce0f7a79fc5b70c313cf649e896e9b5f20342ef8daf17893cee5b08bb315c93ce641c880d10e22f0c6138be09e6f0c4c1878da88aaf155c19d4f358abe0fe25aacbf116a93cce6f48a429e6318641b485c50b6e092a6e9c93b1ba53cbe38987549e5b247c7274f2783363c9c0ce4f2b811e33d468a800f02120662794cd5d1e3a3c9e08a8d149e3f3c8c675819b1e3e0672792c115001d3c8e084815903312e2e5c586cc9e431f6c34a4f1f822a057c0074f1d833606640848d189e37074c1054f198c3218743748f178e961b4278ac1b904dd3c2e2cb8f0b122d3c4e271836a93df27bc28b852908cd3c466ec8f0f82de1a52786c865197128d6105838b041a074c0e88007146a28e46138c2b152230344a5896b1242247c0db4ed190523b42785c5511c093c266498a86957308ec1c28ab917662be2783c41b00fa062a782c41b03152c165a68b049e071f2c1484f0185ba219c57e4eff86260d5a77ec19d03360324096800902f53bee026817a95fb2bf41d84b07988a2c1c73dce7b07bd2b262028ac9160e0a3c1ef83e104560dd46fb4ef9900a200c3cc8ef78fb21b4277ac80510061e64779c7d50da13bc628a8eef86e20eba6f5c2d91bd52c7658e84669ddb185430f80530bed3bae0ac815f001e390c0ce802504dd3ba60dd8df49dcf178c30a4ee58e2632646dc850313213b8e3758cec9dc3186414f86649dbf008c0964afd86b22bf461c8aea962b309c58a4cd180c6334271acc271c693b762d986149cf70f841ba8e7a9db708940128df49db305a43494ed783aa0a42769c5531da53b563d6868c9da7156423745cb8c2a172c30e4ed190360d62767c30d06a1172e01485ca9d9b1efc2a7813d051d3b2e13a82730056121a764cb4515db30745764ec7927226f2761ce3d122a290475ac8311bc939be334888f01b618f23f9c8310b9102b67378eb505aa02b43b786b90d661a9c3f98ec31d6e3b1671e85b51d713b0e6b68a1b0a7e0dbc48a88b9111229042da8e3d0cc6048c06686830cf619fc00783950c3213fc2828095009e0ab448c813d1b012c365fe8b0c9cd70be47354ec185ae15aa75ec633112139be75a876f07760efc0168eb71cde0cfc4df89bd13ea286c29f8ebc9d7f04bc1eb86930f5a277a75ec0ad05aa13442c28b41188a310c4b9891511721fbc4ef4ebb8316018c35c861e9d73290448a4e6f87760be473789149d6b3aec75a8eb907761dbc51289bf077e00b419f8c97144a165a75dceb71d6a0efa75cceb50ede0efc75b8a251376140c7024eb78f061e1c0924eb5922a1dbc4448ccd0f061e1c092866901b63a9c1ca4eb3824a0efa758c485105e092a756c5511d593abe31d86909d5b155c2374ea986c238dc27f83929d4b034413a4e53821a364e06983be98cb22342838394815b1acc0564c259afa0efa08fc10d023e003a1dac387076a325c1b2435b927e297a193c2470b290a7e0268c24815b0c9c3c38403015a108c20f8ccc815b1dbc193878706b6100c1f980ad001e04441df81c781b619a2056c76f064e1e1c0e38403015a105c6b640ad864e1e1c3b781c7137e100c14f8481015a165a14fc76f064e1e1c0e389bb08060d6c14f8d9308de16442158c648b23325c2ab85909b270ca41c3850307f21af462c41c788060d6c1f9829f0d7a289420980ad18b2362c0078329038e11bc1c38d9307f201540268503137a31fc49c86eb043e294e273836a838f003c1948c590dea071c6be804d07f2127c1b546f58652316440a86f5009a01641b584a5109d1bd61b086f514a60ed41b34d8b822233661c483be87e7048c17b8de4853f0d6c20182f91bca0eec0918111001e0a7c1f9842b082e0e1c1948c9706cd0fce00782f908062894209832906d21ae4050429f88060d6c17c8de50222048c00783bb102226fc4dd89310a0e11bc1ca8d5506ce0da426b804d0856264c14f435b8806109420d840f085228944df89bb1a9a0d6c091833f07760e1c6be8cab132623ba19fc82f067d0d6e6f283bf090a20bc1c38d7d08de316440a833f0aae0ccc01a8cd90cc90c9e201876f064e) (q (ReplayFast.packedGroup 6 0x3a7f5c199033a057c0ac8fe999ea003a7f3c199033a056468c4fe58faa19fc36886e90cc53f8e71e8d79106201441b34fe18cf6178c7e04fdf845e1f144bb825d1fbb2b1c5c34fdb8faa19fc7e04fd9997e34c45c58c23163a133429481a308f53f5e505889f123a3f564878b9317f13f4e33d8e8e9e1303b40d0818b1e1209927e4c6691f923f3a7e8c52b077d3f3e3348c810c6a1fb465a4dad86da0dac4188dac9f9b003c40a8719109201827e4c67f0cf6221c71e8d790b6a16cc309804f102a1b4442287269f873f0c7e48fcb0d1a178c5c486690cc60324017800e9f973f2433e87ed18fa186a7e4c0591f893f0e3ea86811f853f1e2d986629f8b1fb430e4fbd8a8e3ef27b5cf6b0bce178c7e180cf001e1fb44f64fc397123f067c086629ed71a4432e8f6a9f7f2a5c06786930fee28ea7dec22d164f145c4bc8b269f771cc47dcc93f12dd0b8e5c583bd19520b8c5684fb784f6081278bc6690d26392e3ea8b889c5f2e2436885c11c7937766a886950d26179c2f18635001e2e246abc5b71c7935463ea8b8918b71b44622c5b31c7930e62db86671c7a19f4615c7a90dce186a614cbf10c3d309e348865d17e2186a60ec1110246003a607ce8f0d211fce01a87f2980b18d400781b9043a089c38c8f9b0da22ff63748e3c97cb19f43408be518fa18625f8c7511e2d2f9602b85e717ca2f9e2da861897cb18cc40a861d0c32213c2d987170da12f8e2d987510c352f7e33386690b661ea25edc0271bc92f6668c800f10da33d25ebc1c30da12f560b88e3700be1a525e9cc551b292f461c38c970b1d2f3e31a8bcd8cd21a4c348871b1f350cce19a8333001e0bfc23746f5888e1bd25e2c4d31c5d2f0e1598d56976710247254b3f920e316a2c8c4370b212a0e59f8a8294db2cfc5364a99967e2a6256fcb3f15bd2bee59f8afa954b2cfc5524b8b97662e2a5d8cbb317612e865d98ba097032ecc5c04b7197662dc25b0cbb316c12d5e5d98b5695032ecc5404a7d976629f2551cbb315452dfe5f88b7e96df2fc45b74b5f97e22d7a589cbf116252b6e5f88ada94d72fc45354af797e22bda571cbf115c52efe6078ddc965f303c5974467981e119a5d4cc0f1aa12d4e6078b5295b3303c56c4b9198562e42596cc2b1659001e6158006974f30ac6144b8f985630125b5cc2b16d52d466158b5095af30ac56b4a9398562a4a5adcc27171d2d366138b5a89fb2d3427e449d969a127223dcb4d08f52b1e5a68ac68e232efc3884b35977e2cd2063cbbf018d012e5df804a94a32efc5284ac5977e2b125d2cbfd17492e5e5fe8b9694c72ff45314a5d97fa29725cecc1d17392e4e60e8b929673307459c4b31983a2cc258ccc1d1631299660e8a6494af307452b4a39983a28e2441cc39110520ae61c882a8edb30e43b646e598721b92594cc39165129ce61c8a7294c330e45304021987200825cdcc4517352e166228b84966f311459b4b25988a2c9253acc4514e929366228a4c91072f8c4414ba597ca220a5d1cbe71105210e5ef8842973b2f6c4214b9b97b2210a415cbcf10552e665ea882a972f2f4c4154b9597ae20aa5c9cbd1105520365e6880c97232f144064b8f978620323b6cba50ed92e365d3876c970f2ea43b64b8597461db2388cb9b0e212cee5ce871096732e643884b37972e1c42372cb8f0dc92cd65c986e496672e543724b3197221b92366cb8d0d992cbe5c386cc965b2e1436644fd967613f2595cb3709f92ca659a84fc964f2ce427e4b25966613f224ecb3109392c8e597849c96432cb424e4b199656127253acb29093911ee593847a94e72c8423d4a71964a11ea532cb2308f5119e58c8466818f29d40634a6394e6031a530ca71018d012e532804a94bb298c0254a5794c2012a526ca5d00950086526802094a3295c0104a3994a20082003ca39000d05e61fd810919d63c9a0bbc179001a05da662c54f198902d64fe80b49d7f0f4c75f46f5801a1bd26a2c2c31a8938ae2698e2a9acb0ae46b24f43915a3d0a717c07f1c5d290e2028a429aaf355c2294e4b91b2392a537c2b114dd05f64fa817c998f331c0b04f7b85763dea795cf2b1e4d3b9638b8ee49d9b0afc7664c958f7e3252644c42f1911376e15e8dda9ce71cf47394ce1827e3382664c6a7199116462368590997b14fc65e4e03827a380a7dac7bb1b85088615982209b131d046c44dc985823722673c74119cd323e2688c8e9f67241c7c54fb1943e369262bc43718ad3ca62228f289e3b111478e4e9d84063a72051c4430145318e4838c629f5f046c69d4d7f82e635fa52ac43114a938b62138e2c9f5b10ec6b64fab820e35ca736c44b199939767368e5c9ca3007c72841c980660722258c72509613ea62ae8d9e89b30fec0858cea896713642ac84b29ce31f947384fa79c9e27627d2ca9719693e8e0b6800e9f431d2c30a4e69821e39a27cfc1bd0da112ce0f384b29f3b142413a4f9b8f461b427cccd9704ea06e47cbc23d001d3e560b4800e9f271b9c3d44f918c6a1a427c7c30f1c3d3e36490896a9f17319c4f84f89861e0d5a7c3ce3b1f0b2e243a487d510053e0e3a88edc9f0316cc3684f7f8fda3bd2722c38b1c8a082a777c5131ddd3df61b88b1c9ef707543dc82909ef324fc4f04f7784960da27bac1cf05213dce24f82751b2e140423f846e947b) (ReplayFast.packedGroup 6 0x233c85a4ff1a1360fec5018a371fe2037c08d8117201e41047ff8b45169642b468089eb09a642dc71190a7940641045a18c930a3e399485350b783aa24fc7dd86018c020e2a85acca90d832e0436046018c022cea859c77b1d15426e84d90aea1631f143e58a030a9e148c2c08b41168a27ac4b8896f1282271c71c8cbf045a0dec59250af823a3fc284dd09b07f61f143e58a371fe2037c08b900f1ffe42b48538e22a15b022c0cd50a7940641045a289eb1686324c28f84d3214e42ae44d88ad1b9a06943c682649b9b2e2c7068dcd195142a64b88e3912dd3fc67f88914a14f41045a28d01168633e473e84070a3e427484f90a30d9942960ce8199012e3ffa851c4d3214229240368e44a143068403c820ca13f0dcc07383aea13b247c3c689b4a13728dc08d879d033a06640268d78a1330ad43c3852b04c2099411790978456333a848c1d50b9e24fc59c4a378d3e424451b900f006e046c08e810b022e037c7ff8f510e7a3a6484ac3fb199a27be2a78a01056a1efc3c3852b13de1fd444d88ad176e2ed46498cfd04ca09840d081a50456424e52483fd11aa2032848c69f1d3228dc08d811d07f628248208b491a1a2d0467e8b431cfa101c28f8541056a037c3df873d0fea1e043ba869f122a22e452089e113be205c7068375211f21dc1d7508d928e2782845c9df210a25d46ef5089899a421e0d1820ca10b27844ef83fd128225e40d290851b7d28de51b8198a10b13341065083971e2d7251bc69f146e3ffc840cbdb033941fe5a59062a0fb0024005817a946f1a7c51b5007806638f251bd07d199a056482182bb1ffe00440b2815f025e0fec83f854f0f7e27ec39e87f5178236cc148828f177227ac2ba8f7b03a62ac40ce8fe700c621bc26a820d146e25c2558c54f0f7e27ec3fa8bc11b660a440e981d11ef60a3c29589ef045a08bc8038cbf099a068c23d83a5156141fe3b78d79033941f60b2840707f628242a781590f7e410c39e8e5d09a616145a48d0d0fea1dbc3348683122941e65198d6ca08733ac0ce43fba08635b4510907907f6045c8078d151bf141ee63a87e71a8141e682190391cba0fec08d8117023a403c0478d6d14361e1c0cd851f01be28642bd8fff00aa34cc3de8b431692324c68682650fea067c3948741043d414e16d83b091a314f4829837511a20f7a7bbc5c51eed41de48d8cb0a0eb074c839c1b70411412e437904b12dd41c61ab8dd312dd419e3ef880087f70fec3348e3d033203547f6819c87f7419c1fd811d20a206345738199203a3452837c2f70ad5407601480270cce40742b5506d8b62078c5528b58a0cf0fec08e905120ce245468e88e10b6a199c31e906b81b60efa834c53d081a0a3c148822f045608b41de8af70706354c1ec830f1c39419e82883fb023a1dbc81c891511de34748308a1905821ef439e87f517822d2c8318c76a0cb14cc29c8d8d182a252a831c53d081a2462822c1631d0d0fee81c904520ba416c3b790431ada27d45108e5d20a224544778d1d11c227944f384070b6a161c82c8b43168a324c68083fb01be046c08b900f04c234540478229055a017430c43fb87f6199c31e8c7301b2065c15680631a5941865108d6ca0bf08a4152505d89a613446598ae6a0b7148428f87a6a0b31d040528e74a08b410c822905120b2029c0cb89151a3a23842da8c730ccd41668218d6d1442411482887bd2072286c29082c113ea1dbc81f8b491a1a1fd43a09057814a067282ac6cf0f51414e290903f1682346c6ac8b4319f2106429e828f045e08b41de8b2f185a261c4d989b1115a32fc6ef830f11ae0f82821d04320a331d448a504f880e14842688f0d12de25c473d891f11b62fbc1de48db9076236c44d904d90f626ca825c08304160d5c24b83131295411e0ce819902ae3462822c76f2072046c08b900f0cbe1984823808f1ada288482287ad0f7a31d47ff8692a08b35b451089f50566245473a88ef208a1fd2824c2b30a3e40fc5a48d0d1cea1fd2823c2b3208631d47ff8cab0d261a444fa8a210f5a27a402f873d0fea38dc822cbc116964102821cd6d0d3e2882820c2b30a3e34ce2038d32a07f106471f503d9cf601ec81dc2db06b140e65118d6ca06f087c26f81cca06b2e243eb90338e92200a564c2af1ec62b24115822d1eb140c65aa8dbea05f1d5c71d502d8d9e1ba4815c7eb0ffd15465b88af8815315440544dc7994240a465489771b8d40a65248b730c5d175e5df85d71751409e71d8801100a1f5c812c6e90615408e2d987ed0da21f5c3fe4ea180a23a82810c61d001e17ac368501f80fe18727f6c04d1fd94076447863ca037231445f8ca8a03325c44b384c106b5405e2da866294772a5c0678a3aa02b05c404985e7184d404e004800d024d4046004800d024e057c046819aa01f045c085800ea01b290c5828c0091e723e44798814a017185430e865d053e28ea804c3ad0756039c2898c9ca00f0aec3fa8bc11b6640161478291045608b40e98c9ca0070f841ab900195da2c2a7eac8a305ba3f527ffc15f02b2003a4c0cca1149232a44c086cc9ffb35447fdc7ed0ff91b8637085b09f9719a431a8fc91aa202847e58ddc97cb1a3434a863501422f927fcc6d11fef1e846224ff590be214c6ef4ff3900a392c4014ff1833206743418fef82be05643338fed8052))) (q (q (ReplayFast.packedGroup 6 0x2f045dc8c9315e615d44f5826106ae4284105896f1f7612640f18e1f153a08c40034cc9833234546648162a15f0fec500807909b21cfc82e8e5d215e046c08e900f0a3e00dc86084190106161c5a28b491a022bb44f58d0d217d430603c810b1a322b9a26cc4d915cd42fe8448c869d2f1dd474b50bd834a1e0413250bb9b9a2e2c1ba8ae506460f6a857c07903321a7c0b14e8b8ee63a2a855c97913b93a9631a8a41028b16d43334079828a01e47b646c58f3626ea03cc0790d8a37e475250a59952234e4698de29d4b01e43628c3896d727b42bd46c587f6280c2a0814500f23a9408d811d201e0acc203851f208200dc5a08b451ab2346c5bb8cfd214a1f340a788d905220a3c4f08de307c20f7c6f3870f045e08ac1ba86c50bbe386c6d78b5d16c6248c0038aa505d22dac24b81e096d7134c0e981a514ca2c5a362c6770d8a18bc5b58b7aa14b403c047811720af3ffc0cd4ea580f2415c03c81451d4a388c29182b307f6280c2a084d3033a1604031808f014e33d45a08b45001e10346ac8cfd1a022bb405b838b122a22e47f587cd029e0a441478e2913c2378c0e8822d045e25d47ac873b12b60b8c1ac50a381aa4082752c79d1fd606740cc808f1d4a05ea848c97913bd051603c8145212237e608b900f0af637e284cc30d06c1425648a898f1969423e706887f211d424603c8145187306740cc848d99ea15ea0a2c079028a046c08b810b201e023c2468c391ea2016402a8be317e240de81b8224a0f3101473d4c39891a051480780370236047406f87412129123603c8145201e023c01b811b056a047408b80df07f628042468c3920f2392261cd00f011e045c7ff8bbd8bce309c4f7cbe7148112365009041169234345a08cfd1a36356420382b50a9e1efc3a0819b13de1fd40978fff0f021dd46e48f7b11b238a45c5822d07be30c41ba8984828b01e482b848d07f601e40a28feb029e33343a082b50a9e28043df87870fea2f046d98575051e08b4115819d00c6029c26a8f589563153c15a87bf14021d043c387f5178236cc14881d11ef62edc6498ab101f24262246c3fb00f205147f588d9029e153c50087bf033a0664031808f014e02940bd84d505761d046b680b701aa2894334876f1f361fd437e8bc1176a36cc2ba8cfd051e12345de4a3798723ffa0a2c3fb14021efc03c8145146e415a724c8d9029e153c3df840720822d046ac8d1b19fa372414883df07c2379c71489e10ed61c3c0228375092e26140f08aa5186528de72e8741033a066404780a702f6418c06a8b490cd2343472446058472177c5af8ab6828b3fac03cca371eda01e451b83fb028a037c08d8117023a403c2bd90ad0c0a388c3e6851f14060acc2a084d30b022d143a1909113d62d0c64990a31cca42aa302c0791d3105161fd8a030a8201e451b90a5056642bc3e68f4f09a61d0c85d8e230a4616045a18b41168a2d246498d591a0227ac84890a1028a0a3c148860521710516097814b028a065c5688ba900c629e41068103034a39941de50b9851e0a44117822b045a07440e98a491eb232fc36681f7217142ee51b80791e9e1d0c26983fb215e1f3485282b31406150428f858116822d145a48d5919fa34044f590912142388c851889b115a42f4147829121761816117822b045a074c7ac8cbf0c0a25c285ec7cd0566280c2a0812f029605140cb8ad11942018c84288d3195142ee3a184d30566280c2a0828f052208bc11681d31b9a32fc0d290b98f1a2cd2851c7cd0566280c2a084d30e8616045a18b41168a33e46ac8d012122427485986cd214642de0a290b584560a3a857c079214f05940cc50a58f3a411c7a9819d033217e47f68e3c9fe32a9460a4079946e01e47b6c9031ad936ee7b1822d04562d0c5a08b45192635646808f6c8bfb1f545c48fe48b43200432f8d7a80f328dc03c82b30572046c3ce819d033233ac06a866880f30fec7f888d9029e1f34501854f00f21ca43a1872d0e6e16840ce819b01be046c08e900f00aa147c8208407006e087c5a18b41033e324c6ac8d1b19fa096c14883e11c521dac24b8e1c8b4323640a787cd1406153c0318cb310de1344206906320062d04188830f1ab233f414782911c521dac70e407987f63fc446c814f0f9a280c2a7807901be046c08e900f0a3e4104203803716862d045a38e7d1ab2346c67e828f05220f7c6f383e11c52378c4f0876b04561c3c1ba84970bfa38740f08a9d174e001c5c889850b42218c1748ca3172f22b45cb45fd940641045a28d0109a6429c8508a3d130901e67f88a3707f601e46dd8e230bfa06740cc8ceb013603540698d490ccd17f650184d311b2053c3e6854f0a4616045a08b451ab22ddc67e8d01051e0a4471490a1045a1dac11581d112ea40a47ac85fd0ced36ee3ce819d1b7639bc04d8d498fe615aa03cc8d9029e280c2a7840700f206740318cb310de13448318b41168a346c576835905b60b7473d4079880e23640a787cd1406153c269858516822d146ac8d1b19fa3404147829107be379c1f08e291bc61dac0e881d306e601e48508f591942020c572832280f3280c26985851682356414782290f3a35241388079033e38aa7f8d0a505721d0c7f850a5a14a045c8078fff21593fc67f890aea137134c50185230b022d144f5897112de247c48e893d1c32) (ReplayFast.packedGroup 6 0x44d437e86c70eaa0ff44998c47106639f416b8bdca28b28046248bb907fa450e3bf87f4a283280436487731aef0ff46bb87f4a27f1654155826b0cfe405a6d4c74109aa04bc40b8a010f5a1ec43db82ab0a5e3b4c238913515fe2c2c5b18aad155e2bbc6108bdd05ae0b6c4198a49123625ac4b8893d068a20341ba83da97bb0d641a88859061e36a25b1d1351616312426a820d041644fc5248ad116c61b3455085db123e078c187894107b625ac1ba8c1f101a21645ee513f89aa06a47c78e1f15de250460f896f13b644f642c8e4ea26b13546808aed13d608341058f8f14922b443668aa1123e436e0f1894112d53e3e16d81a91f1e0d42602ca410b6a44447348ea50cce436c54b85891809444604989ee830b01e40c280630d4e43a448a8a410b6a44c430f86190dce0bee2f186d0830b01e435390e9122a01e452091312266037c0c291351cd214ac165876f1482205c45c8a0100f210240c58a87150a2a246938c931cfa346c6808bbb1bce0bec3a087f50f7e1ec43db90891e1242f41308b2f1a3e2ad456a9110a26b02544f742fba1d229042da80b31851061650090e91ada28cc48a91331fa6037c52091310ede205c45c8079025e04f40c2813902660bec3a091350fea2edc5e08bb5192615d467e913b1f3614ac880d089217a2c9c1fe8ad1220144ee3f18ca4a26b1d0406f876f0f5a1ec43db8d7b194a179c7cd852b226e2b0468090cf226a00440e7800f2273032c1525137a17a2c9c64f5135a19e06841035133948216d475286670142156633d861885f701e409e812f122a02cc27189ef05f6156473451318b6a405c71e8fd39fa644be31a80a09b2b36ac6ca512d8a761612895c0ed194144a61df912786de0f7a892c9772166207c4d85123872a0efa890ca411d6a38f288fce691f31447629a8b1ca23718d47545119868a0ea288bcb2f1a3e2fa45488e5107520ec41ba88b2a22b2a740f051139c3a2e2c7be8d52a10f1324843511185e208ec887c373075144361c4809ca217001c6508a9d163a07844bc893f13b944264b989b08deb0efc6f291071afa0e1c17a82f90de9441e1f98d8b001d44162b3856d08dd1bd637a846e94ef29dc082510392f226c2880c54b0a8a36fa867ca4915a21b3455081a5219d43fe56e82f2a1fb12ec29c8584a1f7161c2c184c7097614cc6df50f9927625ba87bc36f075143d6113821d0e3207ca879c1b91b2d43b649090eca1e3067c138506d892e41b2877cca10a5632a48608b9299a3334414850ed899625c2875c3751bbd43a635c8078a1cf27d46b650e59d5638f2871c1e90fc60aaa86dca4121b605bc34181690cce43862e1800ea1b7436c2df85c321ba0aa4155823d21bf079400750dd8fc61b4286dc6671c7a19fc7cd81e90555436648b858e9b530f241d483ad0a2a226c6d450d7924243564bc89751b512e4e6508d3d1952248423b88ad1725434e73e83b0a1a32044407890485f7138c48a82fb11c636b434186668ab3404c48a836d06d623a40168127067a032c2ac84ad0b29433e10684c103c6081a17dc4e3122a0db41b58a4110620bf417d86670cfe18d400781e5065a0aac2a9846e9b6b28946da50cd8556140415250cb9136377a864c88b18fe26f2863c00715c1430e786897119522d5c3704f57936224847ab50c1915a427285fc637001d42be48a836d211f0be4520505d954225bc4b88941127e248471c8dbf03c208dc1465031985a261280ec6350d250fee5808b4680f301e41fd8b8e9b9718d447485e50d21343e4ef908f13c133266878586971f2b9c0478cf5201e34540cc49ef8bce27ba386c7d910050fee38683fb1ed92d9e3ce8e3c87f701e426c8743171e2b9c03183fb140641745b381610332046c80790c1058a147c01b886f0832161c5a28d0115da27ac105835712de3eec24b893d03c60c945718aa0971f01e4573811d031a066468a901d02c52d9e1fd853f00f2417450184d90e861c342038b8f058a046c7118b670a4215fa5c7c40707f614fc03c905d140613643a1870d15ce018c2c28e2b16862d1473e8d0115da27ac1058b6701be046c085900f0a3e42240d28d19006e21bc4b7835912e23eec4a0893d05ba078c5218a9d171e2e4444d892e96cf2d144f58b411a36101c1fd853f00f2417450181991c4635740978d1502c63c3400888d91cf52c9e07c8f608e1b01e48578ae70e1a05842ae8199021604748078051009e38dc1fb8595131e1cfe28283928e1b01e4664811d0d3e0fec03c84d9215e2b9c0318a011992037c08d829f02163464807803700a6101486184d510de0b1c39f8a4111c6205c3868bb717822ee46868c931cfa2bcc2ba89eb06ae42841059089041a25c47dd8dcb061e06940f18a9d171e001c58b892f04620dcc2a28b268e1b0fec03c84d9215e2b9c0318a011992037c08d829f02163464807803700a610148618a41102e238c45c84d510de0b1c39f8e97217e2b0457f8c491b96308c60f8af30aea2d9c1ab90a104164224106830f034a387c3db893f0e1a27843068545206216c26e5c4d5140225bc4b88fbb123643142958a251c0a154c6e550c5927a250420282c7217a290c7068b8b06ea226c60483a905b224ba85fc4d5058e280439f8d0115da27ac85f50c389aa21bc1638a010e7e32ac7268a250f0e14ac71387f5176e)) (q (ReplayFast.packedGroup 6 0x132c6c6516993b245964ab89b0a2c714ac3c382cb01e62804439840922a223545c9915b1bbe32a454a916300e6019c03e8ca106e645941d48b03158a343413087f50462459e3958733077945961a183d916122c3c6498d0d04ca1fd43998e50a2c70b2c079840903162a1c5448d27192639f45768bbb04ca1fd43a087331ca20ea41e58354972714ac3c382cb01e610246208c3f18762b1c5828a8f1a1a0994130818b1e0e1fd403980670e6636241188a4917262d642d54d898e661cac6c486cd05b2443c5245151940210248b1915b22aa062c0398e7b161e2c346868c4b22a145565008a8522aa33f44bb89dea2c7310461a8a5b22c333f41ef89df06de25cc448515f8f6e1ec43df852b0f0e28045438a85192633e468d826504c2456c8a588d51396377c4d8891f0779457616d82d91939060e500852b22b60b2c0998139027a10248a783fd188e324c0c1914704c9453e46a83d119520ea416d8ca0a28f2804295915b228e25dc8a089b10e8224848a7515b923a22b44da51478a563b445008d0f189e31345798d0d0fea1cac3a091470d9a06b45244ed194022bac5db8c470fea27841fe895f1da23d0a6e9c3e11ba6278286dc12f027a437434a4f8f8a42160c5a28aed1a022d0468d8b4319f2133c105820d1f1e292456886cd15421b8c0f189b5061e0f6c1cd83508fdf2cbc0d78ba8830b01e48748d6d122a061451286a70a7e0b5445c8a01081229042da88b30c32185403187290fde1e9c2ac91311c7a134c48c80df1cd22d045a28b47169200dc67e8d0115da27ac6938d0d041608340c5813d0266436c4f089df0fea250449f86df0eba387a86dca010f621edc7c78a4915a21b3455086e321b51fbe52085b51166186403182d514021024079851f0fde38c474248b38bc619ec69590168fdf280416a851f1d0a2d0467e8b431cfa03cc52088170a7e22e4097813d1fa61fbc6f189e113be25045218877177e2fa44594fd3948244cc8988fd3227634aa3f7c1330272280416a851f1d0a2d144f58b411a362d0c73e8c9301e614fc20484d10f6e1ec450087ef0fe2099489b91170dc606c40d7897112d62b444a08dbf22330dc488c83daa2b30f848abcb0d159d45565008a87150a349c73e8cfd1776343c39987f4a2a716d42d482a902de05a43448683001e186401186668b5316d434290dd0cfe18543739016830b01e4353818521d2245403c8a410b6a30142d4807d2203018c6144c0585a20b2c2ac45a9a1d2245452085b5102e06146b68a331172280403c8409180a03cc3c3852b22023c145438a851a4e324c67c8d1b19fa2eec13082650b521efc2a791518fea1ccc1fe45a98f0e22e4500914b0fea1ca4399861507fa1a24342852f0e8216a28a5cde91bce14ac3c38a010f621edc65f89b1139e39ec00181ad1a2d4406295878701e622e45008409027a04e4099914b0e8245343fa8bb717822ed4649857519fa44028a6c7410a561e1c50087b10f6e44d45609136a29704cc09c813d025e03cc45c8409229635dc2d4868517e218526bbc787140214bc7698471229e4534363872b1aed453e295878714021b244bb914107fa311c6278c9319f22bcc13289b11a7a25844b1903aa29b1e1c500914d0e660ff46238c4f15e6451a8a6c78714021fd48a28bb715da451a8a5c133027204f4097878701e6280420487ad0f621edc2d487f1068116a62c785a905550d062978ed308e20d022d4c219042a187a1a0c52b06822b0457f8c3b04c2099489f82db035e0ea45978371156a08ea1a0c52b15da27ac8a38b09188e16a45248ad116e61b34315891f068225ac49e89c7101a26c41ba889b174a30f21a0c4bf1b7e25e41b889b107b631041a08b05075116a6576852b05b616a40d7826515862c045ee83a9097e0dc41ba83c91efb3634406885906a916a616d8aed0a562cbc68f8ab5169e16a451c8f7d16062c045628c3d04c208ec23289791a0e276c4d89149913638e28a3c52b192639f467c826104ca3df489fcad11b0e2adc48f910304753df629582db035e2f741d48b8b097e3df2602ca410b6a205c45c8a01081230142ac84d50e82031c3df854f229234041068a61150a2ed40c587f501be1dbc71e4a619a3633f473d81a907f9031e2ac8741148216d440b88b9140210240638a610cce38f433d867f0d061dbc7cd86150fea1c645e082ab14b62a3c297914694c315643a08a41102e22e450080df1cd23c144f7816f150a349c0278cfd177644fc3fa852f0efe0ff2063c5590e82135452085b5102e22e450084090f5a1ec43db8a611d4a199c71e86210cf61a0c3b78f9b0c32185438c82ab054a14bc114914915da031c01b80010622003c73d8351004e2c24587883319f22a3448d818b07460e944da40c789aa4524680820b041a2bb420491351f1e038c1b980c7161e39ea8a4c40916162a248a3ce7b01de062a530c40901be39a478280370bce27bc0b78a87151235ec02791350c420a941b9822914c1156652085b5222239a47528667152e1562602ca410b6a205c51988b914021024097813d027204cc60287411266199c71e867b0cfe3e6c30a86fd0e320aac2978da9228244d48a24da9826604e409e8409030236a2499c74109aa04bc52085b5102e22e450080df1cd2179c4f78615009e36a489f852f1da611c48a0914515da) (ReplayFast.packedGroup 6 0x469c06f80f316ce1e747f18daca34f062c09e91a3234b319c6d151a38ede1e745c487fb04ca07a40cf8df48ebf02b43af8e22a237199434685c11de51d7e12580790d46092c43780792326107c26885211c7e2d145768b411a361d7c5a14b73a2361a4a3afc079083e092c040835905ba0b6c1ab8cf913fa148474c89150a7e0c4418788b91cf604cc1e48a4922da45745b9889b12ea220c789875f0c55468644d919f92ea26ca8cac2a50d1e091a868c903086a20143ec8b889e631dbc3ce852b1a0d092e05680792326092c15e82c9059e1e743a986bf0b6606f430f8093152e39a46b94e6d8ede1e745c48265033e087c0e78ddb03d12e5e031818a8ebf25dc3af89b28d7f3bdc3ff424b8d7e01e48c9841f015a24546b689f5144224d42908b970496316447585b516ce39b42c38b471a4e3cc40318f478fda187a798cf31031539b625a8c5f1e8e39b2798c9f5025e04fc3f6861f0166028426985871686324c8cb8e3d019e198a125c8b9083e14fc742814121a22d045a38d1b16ee33f469383e107be0c341b991950316018c79885c506d2211c125800913da46763a385f6a32b0c3486881411172037c07980ef16ce1e743348621110e241441a88471e62184c7da89e10cee250402490c7a18e0c8a5cbd193015a35b449a85211442245445c86bf00f2107c71f8b43168e324c6938b9718b2263c2da8b67232a46725b3c0df01e62d9a8cecf05025e04fc8cb919b9c7a198c067863ca333073c15251978ede1e745c487fb0fee098430a82290e460a925cbc521083e38fc5a38d27168a2bb45a08d1b09a214fc0a08bb307c20f7c6f4831106e645748cb806318d601cc1a5861f1cf6166448e8b96a32f062c1ac80ef10ca39ea35fd193015a01e435f82bd05920b3c6ec879d1f871d4c3ff4f6b9f863dac6ee4b7b8fda185235fcd6d015a245452085b50d7e44c45c487fb1dcd1afe03c80ad122a2dec52085b51d321afc8cac06318d6187a5bdc0df01e61e747e446bf815a35b48c984d113ea24d42908a211d0a2d1c6938b4515da2d0c73e8079083e062c09c81330d7e2dec00382db07520f241a85193815a3db28c8c2b1056e1e748c7c753100937060318c6b00fa20143ce8b890f2a2c7c38f871b206e16dc30d44098a9e1f340a084091e0a2a145448d591a3633f45768dd717660f846f483df13c21c3c022837322ba0d6426584d51b81463658f87d917123da2744c1731d1134de4d989b50fea1d8c490891f0e1234da8c5c1cf05aa03cc3c38f050fea0a1c6bf518982e63a1a8c3c12f027a3a1a056c0ad122946165978bae815b01e405686a718e9460e253833a87f3367c02b83f8a303002c00680aaa24716dc7a4c1711e91448626f81bb091102b689180aca1d3033c54b4e6d8166187c30c874b0bed2a2e1308a63158506167068968815b3a6403c86a7151643a40c28e6d0a7e01e42098a0905aa24540568a41222216d445986350cfe1a0c30a86190e522fc403180a109a624645a28b491a02343410587f5039e1efc8bf81250f4e44828bfc2a505561404123517b896a25ba545ca8b22471a9c03c4f138a8a382e4bc8b28985702cc7894bdb8c66353c3318125183a179c348829f18552a2e8748185122a29042da8079180a238c7058d6d13f602b451991110c6a19ec33f86190c2a018c54b80a10e5213542078a8b0fea2f046d98575151e0834105818b049a073c06f8ecd22463e4c71e4a8ba1d2061448a91110c6a29042da867b0c32028454b84d50c2a1ca403186830cfe35b45198079180a238c45c8e0b015a1efc3d887b71516037c71e8bdb0dce003c3d4804f22452a2e207818b150e2a145448c931a3634046f4820b039e448c1528229048e13bc5455111948216d480b8667183a179c4f791110c2a0a7c3738f2f22f5382e03c8133027204f409790e9030a35b44fd80ad122a22e452088e3180a205c2da85a922f618d433d86190c2a018c54b80a10e5228cc26a8e0b19422b448bf87f517822ed42ba8cfd041a082c0e79123210a068c2a2854b163945fe3d887b722fd382e031813d025e0044007804f054a08a489180ed03420974705820ca2ff1ca471a8a49169e1b342d686d3123e1b4438c917f224704946d09122a2ff292436681a5219e45f62ba8b32a2f7199c6bd85e7183945e68ad916912e6393c448831306de0f72885c54f13c1354e2a78d591a3633f414883d91aa60c3c88551779bbe45dc0ef8dbea2ef377c7278dbf22eb25044ee4e679cf6399c1fe51619a3645828b6c35906ae0b746fb516b976e2f0467c8a5b22b637dc72783d9074226ca8b2ca5b07520d0c1ec4f6794b2313274eca01150a349c67e8bbb0fea1cac3998e4f22ca277211acddf19520ef411a8ca09727152c2a2852b0f0e0b2c0798a01081245b40c58f0700e6019c5c991730e561ccc6838e9d157a2b0467e89eb22d53a76399872b0e5228043c3852b22b6018c1328261033e089c25a8e9d1c1a32fc6c48f6712d13a764bb82311362248474e51738f0e28043fa8bb71772324c4f5826522de248448f9171962a2a440da516f936227244b34b938a561e1c16580f3140210246208c35187e2e4c5638b0519fa343449e82650fea27644bb8d88a2db28045438a851512349c67c8cfd13d62eec3fa872b0e66341c8b5d169139225dc4cb86cd12d2))))) (q (q (q (ReplayFast.packedGroup 6 0x28844fa824b082614fc2c28b411a36158c09291ab1d85466e2d987ed0d7d158e03c83f10ac6466c3518ec384963b0a8d8c86f06b1466e12583f1015a158c481807908260fe426982cf13ea288429f85851682346c8d58ec48ac7037c8cd8562a35f1c241de877b0eca09828d6c5e7131e3c428cdc0ad120601e420983f909a60b3c4fa8a210a7e16145a38d27049637643fc87d902821b440c5809b00fe17162d9861e8ac7092c60e80370222037c0568903126a148c03c841307f2134c16789f5144214fc2c28b471a4e2d144f58d011682346c5a18c9307e21ffc3948563028223641f0818b07be0c340318c6b00e217141b584e70916127c25185c70452096c0d1874f15c20c8c49e883912dd1d3e0038379162d158e0b7917f0e52073c105807f0fd90fc6056824b0f3a2e243fb874f0ac60fc41fc80ad23361d0c03c807f04961e745c487f70e9e158c48189350a46134c16789f5039e082c6808b450b0e109437a519b849602b43ce8b890fee1d3c2b1919b0ff646b41df83891afa0e1c31e82470cce32d47f682a4a35b1d3c05687fb17121c8c48a87f318b1158e60e81ed0ac5466e3a780ad0fee2e243ce824b02e623c48cd8f170d2a18d439183bf054a31de1c382468e9f02b448189350f3a148c3fb87fb17120fe403c82cf144227d412584130a7e160c5a18b41168e324c68d8d270e9e31dc8d5c14111b244a28c9c97510f226ca63bc915049602b448189350f3a01e41fc82cf17121fec3fb8523082627d4510853f0b062d0c6498b471a4e1d3c8d38a41232631da8d3c0ad0ff62e242f18915131f29043f9c5b50c291d3e3b780df183a19848cd826103da050411482a50316013402c807f0c350fe6056824b234e46ac1fc812518ce1afc3ff809b037a087c14c827087f302b48d3824b23560fe471e91a90e9e1afc2df8dd48e9f1d3c3f98de487f302b48d3824b235646940888c1d03ca46b43fc86bf0136087c0e186f71b56198c31e8d7d131e0fe28d6c24b183a07948d38562a3571e745c487f703d2158c1f8c3bf07120e1c12382a507e2171a2b1c111183a05b415582a50ac6091a8d3c0ad0496469c3ce8125234a39bc1df51a98ea616cc35f51a7815a240c510853f00f2104c49a82c91c4a2d045bb91a7234a050446c86a3015a092c3a986bf0ffe026c2d987ad17c6198c2e686210ced469e48a80ad1206288429f807908260b2449a8e251682346c6ac8b431926148c12588b9234e05041ef836f077e1a8c06f8111152e36b28d3c0ad17121fdc1258a4122f6464c17c8de52337307432f816f0be235ea8c9c0ad1206288429f807908260b2449a8e25168a2bb4291824b09a20204437835905ae379405687f70496037c60e816f1b6145ee2f185b51f4143e62df919aa1ab0af416482cf2177319c77c424b849635b2830cf8705860adc3ce8fe39bb22002196ce7d1611092e056824b065a01e448182bd05920b3c35180ad0f3a4692196c0ad20c20cb46b64f5b837a09c20ebca4903ae363265cc863197139b6019821e865b092c03c86a3065936b63fd8e6c865b0cb448a4b678ede1e745c487fb0fee0994346819f0e46087a3afc12f027a142e6ec8692865b464c05689350a4227d43af8079083e22e452088f10a7e3a145a08d1b065a018c2858b6702fe20c44c6c3e10aef0c341b4450b849601e4196807500d201fc031919313ea02b449a852111e23a145a289eb1682346c29f8a41102e238c45c875f083e142c2bb83df07c2182c304837306ea0c34524880d06d624f48bd4577827a4692285c9f50a423a145a08d1b1686324c29f841f0ede1e745c487fb04ca09844c6819f0452089c10f8cd309c207a42bb846f027a449c285432da32627d405689350a4223c47428b431482205c45c824b00f236b442b832d01be03cc07180ef16ce1e742e186690c4218d40078037149220345e5c375113625d4441432da32627d405689351172290440b88f10a7e14847428b4119fa36b412588571fc62d1c6938b451a022d0c73e875f00f2107c0c58607025e04f409c81331bb236c47ad87ff065a20c485d865d18ce2f2c71550bb8cd235ec734805300be0da2196cdd90ffe14fc71e8e6918ce38ac10581cf054a0aac11f85730916127c196836705ae0ea41b88375101a29240d38d8c9eb702b41259193126a14844fa88f11d0a01e420f8b471a4e062c097813d1bb236c452088e90ebe469c2df8da31bb23d6c33d86d10e3246527adc6691af6404c7ad4fe3898e12ec4ae90d513b536c65a18c931fc612d462f91a29b5b464c4fa80ad126a14844788e85168e349c5a289eb1682346c5a18c930a7e290440b88b90ebe01e420f824b1b5a36c406f80f301c603bc5b3879d1062170c3348635001e00dc524818107be0f841ba830d101a0da449e80910e8625ba6d8c75f232627d405689350a4223c47428b4319262d145a38d271b5a27ac6808b411a3633e429f8a41102e22e403c841f0496062c097813d027237647f187ff0e5225bc4b8893d128224fc48f90bb016a1d646338d070416226c6d881e28e4f43e43935195854a0aac2809194a34f01e43318e3d0c6a404c63d800f05fa0cf61b4836d09420cf27f1cb451a022d0c649876f0f3a2e241308229054a073c0f48743041536b647888e31482464c05689350a4201e420f84b518be) (q (ReplayFast.packedGroup 6 0x2a1c5428a891a4e39f467e8d0113d62eec1058f0d0fea1dcc1ad854b1c3e24fc7dd896b10b226a437a435b878e0f5a1a5c4d505a204cc1a585450a960f4c1e6915d06a22bac5788e7d1a1a0ea41d689ab0fe90d2e26a83c70696149c28a88b50fea1dcc4d489a1133225041ad499993ba306c4b548b5976e2f045da8bb91cfa2bcc67e89eb1e1a2f741fe82db07e32354522434b89aa0d2c3b983f11cfa22d4456896585ba0ec245ac4d506961dcc1f88e7d1c1a453c8a28e0f1a0227ac89a8859041625ac0ec86f5934a290a1f8cc19188e3c341ebce0d133227721e3c809119e0dd44ba889b07fa2e94625434b8fea2edc5da8e7d19f233f48ad83fd119e453a120c07908aa11442c68a23144a27d406f8403065a1ae4120432d8a561e1c16587bf027a153c7a08f63049608bc115818b00ce01cc568832d22ce1fd2196cbb71782324c6d98cd104c90906512852b0f0e01e422a82cb0b16114451189f501be100c120874100fa13540c18f07150e2a246938c931a022eec130820b0fea08a40e787ad0b8d060e03e87410a561e1c165813902660f5c8a687f5176e324c73e8cf9217a09948a388cf0305090603c845520260b2c228858d1446289448889f501be100c1e385cd0bca0904439863307e20cb41a5806300ce01cc37a88b50e5239d44f685b3024e437476c48b58a96151429587870fea2edc73e8cf922b645cc42c834d19520ea41e7c37319410d2e2a5854510e614ac3c382cb01be3c145438a851a4e457c6498e7d19f2346c67e8bbb04ca1fd40cf87290e561ccc8bc8df505460f3c1ea81cf016e0ea4526915c865b0fc431988730a561e1c16580df0496062c0338073116a45448b188d510ca0d341a58ca919420dcc1d4832d07b122d606f83f1059621cc125818b0deb018c31987ad1db2158e0938bf113d90fe65829164849714ac3c38a8722be33e48ad824a87e318cc439852b0f0e0b2c06f812f0d261eb486e86d30ea216cc30f8063152e0f5c0668ebd12e60fc45758bb7188e1fd475f89dd12be256c1ab43f18f0e39f467c8182848320542da910104810d3e1f887f5176e2f045dc8cf914b627ac4d88e7b138a0d3a1f8c3f11cf6235446789d1139632a44d88ca118760dcc4f583d912ce0d244b543f196122c2c67c89eb1362271c1a7c967069e25aa1e3c07912223e0c86e8c7d0d2a0a7c30c42418a561e1c16580df102e16d412085450a960f5c7828a871512349c73e8cf915da2eec1e38833123626d44d8889b139e27343fa8b930e561ccc89e43c781be0b5c0168305075211c41ba83c71ef90f5e2a58545059604e409983d3079a45741d48aff16062bb45628d0d06a20d5413084cb12ca3a5c68b4241902e14ac3c382cb01be09047828a87150a324c67c8d1b04ca0984125915f119e452a125ca8719f2455446a8e9c8483037c09782410cbe18d451d8bf11969090609785b50a561e1c16590170d261ea43d686d30de220cc16b824115d62edc76887f507ae0d544b28350848314ac3c38e7d19f20ec444d818280f301e46b640ad8fbe40d44004079849602b41fc86f50f3a38f403c89151d6a316203cc0ad1442158c46c80791206104c12583f90dea1e74334862107e204fc3e682bd0a8227d448a8241120a20d445a8d4909a616145a08d591a362ddc6ed83e10cee074c0e881d506461a8c737cf3b0bbd352603c824b13ea02b448183f1144215041fc85630dea1e7471e866911b2245445a8241120a211c8168bc71cde35225e3c7530166187245ac413027e0af448c8b411a3644a237ac079049627d40568903144224d41f88563153e0fe448a86f500f2092c4fa80ad1206288449a83f10ac62a7c62c88171172148c3e682bd0a8210942688919016a2d0c5a0891f0f1a33e467e89b1136a234c4ba8bc711692a7e291813f0f9a0af42a0841311b238945a08d591a3633f46ed828f07be0f8471489e1008a125c116822f045625d449f838315ea2a7c5d48b2f03c201c43c68f088ac702b42b1879d07f23b0a2b1c5631d313b1658a83151c69158e03c80ad12060fc415e8413027a28842a089351c4a092c1fc85631d8a24528d3c8cf1bed3b165a28aed1682346c20988b914820f7c1b7856b05ae0be426880812361158e1fc91a71d890fe603c83f90d46158a8dac7950ff6087c112847f0399158e2b18e98a3671f548d5c09b0da142565c487f70be21a522b1c3f9015a240c49a824b024a148c06f807907e20af4510854113ea104c09e858316822d1c68d8d270316018c04086a30ac537566ea8055043d3756348857780ba087a2b1c915117229041f082f90aed0fe603c83f10ac604fc0568a210f9a0fe448189350496049429180df057a15044fa89151172316440b85b5212a1ca43a984d30b0238643c68dba8ac73a641fcc0ad120624d412581250a46307406f807907e20af4510854113ea104c09e858316862d045a38c931ab2346c5bb8cfd1a4e39940c5806307f223643e681771bb60f841ef828f1c52073c186822d045625d403083830b9a2be433b8b710c5d0fe605689ef1ed50fc61fc83f100f2158c71e8dd50d463a626eac5b51ba9158e03c85630d460fe474c509584963074088909500a618522b1c3f9049604441f880ad0ac61ffc3ec86d1013642522b1c0ad0fd90fe61f880ad12060fe42698079059e) (ReplayFast.packedGroup 6 0x19748d49161057a2d046994781806e168c3ce814111b227d43e087c71f6a1ca43c08c66879f0f3c58e47818a4214fc16784d30b062d045a28b471a3627ac69383e107be062c1b9807119422b4457283bd123e25ac49e89410645168e0a088d90a4214fc4fa82c90b062d0c5a08b47192639f467c8d591a3633f469383f917660f841ef818b00760dcc35185a311a638a44f08977128224fc1918ae1165a43045c845a380c60b243e687c10f8e168c0388ad1156e0ef411d878d04c1168e3d68dad1f850f361208903126a1484510853f00f224444fa80df08061e040c784530326046c085900f079a134401b909510de15fc5a18b41168a324c73e8d5913d60fe45b38ebf18ce2f742d18da30faa0acc73282910da2073c3698225043e3a740e1872d09ca122c70e4ebf80f2114c437853f058a1d0c84d45a381be14844fa853f09a215fc5a18e7d07f22d144f58b4119fa324c4378c6717ba368c3ea82b31cca050c36886d31d3a1cb41de8b8b15a2383c2d18f429d3b32e47b74b678f5a1a545ee805d058a1d0c858917e8f03090448189350a42288429f8079122227d406f840308ae1e0475f8b671d3a39a44fa80911d0e37643fc87d5057a34cc3688b41037a35647ba821e96cf27d429f8f410a42037c80982c91c4a2d0c5a08b45168e324c6ac89eb1a4e062c0318f6b00fe01a403a860b0c122d9c63382c90a7e27d45ee8dd90522380c0e7822b044a2b4425a905c9d7f1e041208903126a1484510853f00f224444fa80df080604bc09e813902661d7c6ec86210cbe19743198695234a0f5c16784d3178a1d0c2c18b4316822d1473e834b19fa27ac65c8eb51cd217cc2f887ff102a1b4436986eb07fa20cc1e882d707513ad60d281a12125383e1fe88d519511e061208903126a1484510853f00f224444fa80df08061eb43c08e0f20263a1c74ec2cf0b062d1c693818b00c601fc7b54e878f3a387e63387fe9c1f1eb429f80df1cd20b247128b43168e324c693818b00c63dac03f8bdd16cf037c0648175001e00bc5b38cd18cbe46925b3cb670cc52f763498c671727197c3ff47818f5a090448189350a42288429f8079122227d406f8403025e04f409c81330ebe1a54310865f0cba18cc1eb91a5059e134c03f8bc50e86160c5a18b45192639f467c834b1a0227ac10581cf0e121e0473487ff054a0aac2f985f1061608fc40a86d30dd615cc40b88330916373416b81e312ee1d641d48a9d13620dc44908b168f0306940d08ad1235d090603c89f501be100c1208b9308aa063c22981930236403c28f82cd17ba286c29f87bb11b23a142688b4316822d145a48c931cfa346c67e8aed1a1a277c4f088d3128224fc521887719a2379c5f787810eea2e2c6c4cc3113092fbe28f82cd1d0a2d246868b4319261eec13287f5033e1ca43a08e4917dd33463dd88d913be27844a08a4310ee24fc01b814719a21e043ba8d0f05c621946a4c3a907920d4a5eec9f50aef1e1c166851f09a240fc5a18b41168a2d246498e7d1a3634046868265033e33445ee87f50e521d042bb8e5497bb09841148265006e1eb43de87af17ba0a94154800306e6073c0f2852f1b120f641d4834304153346132819f029e051c5ee87f50e521d045f7c1e5043d2f761308229006e1eb43da87af054a44dc0f24b938d4e09023e9c86505ba20aa120c07913ea037c20182410fa6286c29f8b930e7a1ae40c784530236042c80784d110de147c166858716862d045a28b49192639f467e89eb1a1a25c44b78e97194624fc8628bcb0f5a1efc0f2917e97973a5c3fa87811c1a233c6874b938fa6090403c8911079a115c5cb8be517260a7c30e86190e261ba43684b978bc60f5c6958fc09727303c8978690916b133c6a147d38482148403c89f501be100c51988b50e7a1ae40c784530236403c268886f0f0e0b342c38b4316822d145a48c931cfa33e468d89eb1a1a09841fc915b12de25c43fa82290eca1c1c48f87ad077a2cbc7468bef1bbe2ebc02e88db06261f4c476828307c126a602e82aa933314bc15548b5848228cc2908079122227d406f8403079a115c16a89a9116a2f943f387e11a661b445a385b31a4e2e5c30c48b5848228cc03c8911079a115c4d4899905aa14844fa80df0806179c1eb8e690f0e22d429e904116862d045a38b49192635646938d0d04ca0a440c587f5033e073c03181f70e52087a45ace690fce3a1c76c88b4935301e448883cd027a461c3f383d717c92666120807912220f3422b87ad17ca179c73483d70d26032445ac29f024e16dc4f68f930cc51bd60448a691526001c728910e87f30dd444d83ae87af179c73485e30bca01e448883cd0cbe19743198635102a1b440938c7b13da00b41e9c6eb10650f360c78193201e179c607424180f2115435c82408697233c5e54241848239a403c845508a2288c4fa80df06960afc3df813d079a1d0403e84d51e0e2a145448d271ab234045dd8ecd041a1fd4114819f0ede09ca1e6c5e701263c621adc54f1e820d6c73d43c7923e1b921a7c7bf0a9e1fd45e08db305222ed467e8a5b176e33e47a0915b07f20d3c73d83711242247c1adc8d522ed0d2e1208e690bce00dc03c845508a2288c512891113ea037c201816f1c9a1a4434a86210cbe197486e900b0c321b4c7c1872900c60b4426a834b1e0e))) (q (ReplayFast.packedGroup 6 0x374351824100f20244220843f055a0af416482cf0f3a19d2156c079012210fc5168241126a148421d8a2101ba110448880df080638fc5a38d27055a1e7473485ed027e15a47838c6b021e40aa2f6c07908062444048843f087628b422080dd0482288449a82ad1cd21e743f686bf0d9e16cc76e85ed1dd90ab62908e3f168233f46ac89f501be0ab409f87cd0a82376c2b4828f11a600e40318c6b00e608ac30f8ca10b323d0c6548975119a277a156c5211c7e2d1c6938b411ab22d0c64980df055a04bc14f8f071b5a19d2156d0130a4238fc5a28d011686324c2688bdd0cea01f43a582ad0c3a186439487f90b6e082c09381cf22710ab680985211c7e2d0c6498bdd0cea1d2c27587ed05591d2e01180aa855b404c4f6861f024e16cc2da81c9019a032c77b8397060e12246d58401055a2134256833a8ceb1d4c8d4861f21d2198a120c0790122110435380dc821f024c3a585eb0c39037603c8091088228b421d843f1222037c201810f126a090404083b70f3a03742b482bd059e46922b4c5211c6240fa06ec09101be043c03c89110876110412083b71cd205c401b886f010210fc51689350a42134451089f5080603747888695057a150409887ad0faa40fc3688b41168a1b4c67e8aed06b20d5c16d82dd000e38645708bed107a237443d91750649037604880df021e01e4488843b088209041db8e69006e21bc040843f145a24d429084d1144227d420185f100a6037415e8541026240fc5a28aed13d60d6418282db05b22b4454a81b71c561b447438c67037a19e46ea40dd81be02440878079122210ec2208241076e39a402e85f102e21e744378081087e28b449a852109a2100c6ec91a50ffe0aac15282cf09d60c2c6d58267207e1bac5a2848915da03721dbc079087621bc2208081087e28b449a852109a2288448889f508060b246f78b43168a2d1c6498d0115da2d944f58d2706b20d5c78282db05ba0104097830507ae158c6ec86951b6217341db45639cca04c464f43d78e5a3ee21dbc079087621bc2208081087e13448d287431f76082c836860c860b247c39b897084833dac14f80231f7e02ac2f390950fda402a087c07901221104516843b1222090450d86b9172e0edc3d381211cd2043c80581710d2a1a44389865d0c661b4430c87e90dd601441828833102a213c4a8846d0ad20e4c2004305860a11ac70843b780f20244516824108821ae45cb891120260edc348816b053e3cfc09343b780f20244516824108821ae45cb865f0cba18d463d8618848301e4048843f145a148422082d50876244406f8403207e2d1c69386b9076e3c1c0c5901500c639a4120816b0ac5090606f89f500f2024421f843b088228b429086b912220b5481f8b471a4e0edc78390151cd21e1c201818b00c628cc61383d70bc6462434987ad04810ede1db8e69025e01e40488a2d087e148422082d5087640fc5a48d0d168a34045a18e7d09a228cc48889f501be100c80a85e720f61d0403e86950d2204c43d689e90cba1fd430c877f0ee60144722840105b643da1dbc0790122110435c8079012228b42209013025e10fc29082d5087640fc5a28aed09a228cc4888403076e018c0118127015618d40668dcb14761a4c33087a90de227a44f184011d7a0c3440a8351079b0b5c41943b7825e01e44888c0f00f20244516843f0a42110416a843b207e2d0c64980df0f0e0984519891113ea0f5c2f19189050609067c09048812301e44fa80df08060244223811d089604940918c1d059209040a083b7144224d454f84d11bde2d1c3518d270316018c03e8b66876f024408e86a70483024408e8079089604941648c1d088e24444fa80df08060904510893509a214fc291857f168a2d1c6808aed13d6349c1db818b00c602047b543b7806e27d4097813d0266425478891a50bce01f43a190a110de422465c8ca121fe0d62120c091023a01e42258125059230741db844713ea037c2018241143614fc35c89190bce2d045a38cfd1a4e0f340c5806300fa3c621e6c5e7143601e448889f5025e436c72686910f4216cc76e86eb0c6618644de883300a225cc40a8e1513b90906048811d00f2112c09282c9183a111c48889f501be100c75b852314661ae471f85e7168e2d246938d0d0482062c0318e550c321fd432e8ed4848304bc09e907a812301e448889f501be100c1208903144224d429f8521079a2364048818f08a6064c08d8117201e134401b857f16862d045a28e7d1a360fe433a8de907c20f7c6f3831306e6457479988ad1cf6377c6df8921035a299233ac0df0a4227d429f84d10afe2d0c73e83f9168a2bb45a0803711b2051c33a886f1a920b6c16e8ca11bee32a42e88b9a9d6b1eb43e087ff0e5225c448f8e9c8ceb051c0a780df0a4227d429f84d10afe2d0c73e83f9168233f46498b45006e23645b382c517ba19d44698e2913c2250452188ad133a3ad41324675828e053c4f588d90f5a1f043e386750ffe1ca4786913500ee32846fb8ca910b22e6e49e8b9a97bb037c330919696cf07943a991b50f0346a430f409191b214844fa80df0806050422b85a30f3a39a408780370f022f7404886a316cd3b0e633822497bb050446c853f059e160c5a08b471a3633f469383e107be234c4f0818b06e6250403890c696cf14fc3a9861f196a) (q (ReplayFast.packedGroup 6 0x20043b7879d1712404c1588749088e112c26a886f0a4638fc8588dba910f290406e85e70b6a2dea093c1270d46221a475c2d909960d621cdc0dd012246343e6839a910f049c7348c1d1172037404880df00f22c7c3d6839b21aa221c21d88eb18b216d47a6874b0c3e467430c48878a5627dc20181410a7e115c7428f4116862d045a38c9319f2346c67e8d2707c2277c4f08de312a2062c4bb8941127e22b401d8323213a391a1cdc52b13ee037404880df00f2100c228843f231a37040a082b10a9e10247828f4110b221945438a85101a324c73e8d591a3633f47328dd7176637a41ef83e11e6639ec1fe89e10e1e32fc6c6839b069206bc53941279cd230742958079117227dc06e809101be100c4788a41102e221c09390d50a7e3a145a18b41168a2d1c6498e7d19fa340469383f912a21eb44998f85100125464fb83fd13be27846f1878d12f22504406826503623632499c53f00fe1d0c71584d32142082c0c581a5235e241609c813315a1049e06e80791482221c40b88f11cd2307429588b913ee024406f840320c23e1c228807f0e8613544378e27120a24cc6ec85fd100204bc064876f0cc23c1c0938f09150e2a240168e6719f227ac419891b22dd24ce26a852b027a153c73b877b159117f67f985fd0b41241673490611f0e135403f89f710de389c40b8c1d0a56037c3d688010b421dbc5c48661025e032437e8f07024e2a1c544802d19f227ac419891b0b5116867f988010b4222d638a8b88910f39a460e85b51e8e0a7c01181270c6a405c5c485ed8faa32922bbc1cf116a079206ec57700f20374807810b032602446b4888718ea1a7c6b48d1d18ea16d430c85eb1a5617b2443c57700f2100c06e845502360b34226851f1432114c2688587169234345a289eb168233f45a18e7d1926403c0c7844101be14fc443873d10de0f5c4b789711d2e328c8628bcb0f5a1efc0f282a50452096c13086df222d221e03c80dd088211542bb80910806046c166844d0a3e286422984d10b0e2d0467e900f0326037c44387bb1c522fbc4b9876f137515de482807901ba115450c900f0236064c229818f0882113404880df080615dc33a490580f20374226840308aa046c166851f1432114c2688587168633e43c3915b01be110473e83f9169234345a289eb120a037403c8193201e115450c811b08a6063c220844d0122037c201857713de35a2482c73d10de0f5c74b83051b99037635380dc868323bc6b440dd81ba23c41a045a9936225a449e8e4e8483099c10e40dd8d7203740488079048204947348457012a35a435389ee849725cc4dd42418d4e024406e82d50fde282429f82410b52330428f8e85168235645a18c9301be35a452091310ede2c9c13281a3049604f43df88cd85220744802424b81ba0b543f78a090a7e09042d480911ad2092c443829f1fa5092e06e809105aa1fbc504853f048216a4660851f1d0a2d0c64980df1ad22904898876f04ca205c45c90bd169234345a38d2700f2100c3a0824b09a602d474b806301421edc0c580b70272333a2d4c09101be01e42018457099e01f460e85850bce2d1c693818b025e363c6b48a4113de16a402791948fdf31d41a0c0911ad1090606e80910482330428f82d50166221c3c380df14123a145a18c9304ca09845a48d0d168e349c5a08d1b19f239f429f8079080635a445c8a410b6a39d474b87f50f7e1edc1a0818b07c20f7c00a803b06e61bd40d8913e868304e409987ef156a08ec2318371227e007c1d4424181ba14fc04880790806115c0888c1d152e09041a08d8f0f7e01544438a0905aa037c75b85231c4a2d0c5a38b491926349c6868d9b0e521fd206ec6a701b922ce3f28db88eff35a468e88e70b6a186430f87150bed037604886750d721dfc16880dd00f21144225809101be22cc80987a7137626fc4b9891b119a04f42a78f07150a2a2467e89eb0f7e1354500874112e235ac4ef48cd8f4e26fc4dd8ecb1ad208fc4718992916702443a588879ad229042da88b30c311dfe353877e909b12fc7c447a18a12091a3bfc0dd0d7202446b48773948222cc8bd8f830da1037635c80dc8ceb31d46b445ed9ad2198c470863c8ab301cc16d8a5115e20d6206ec0dd057e0b441658e690482024c0f280911ad2043c7cd85590ac2347447085ed0b6a01646398ee08ab3043c7cd80931f0218643318847110e2412120c16f0681037635380dd027a283403c84510896024406f840304821d0403e84d51e0e2a145448d0113d608347868d69069f22e463a87bf0a9e2982120c241012215646b441f3843e334c0f942418f0e01e4225852b01ba04f450684510122037c2018d6918ea29042a785b504823c1475d806700e61ca41a740dd8d4e03722f6c59504ce2fc410f40dd80f2114406e8e6902de0d0403e907b006e112c04884031ad2031c09989328683024c5de40dd8d4e01e4225901308a203743a5824a855b27ac4b7424b812235a452085b50c3e186438a87550dce3f8206ec0dd00f21144225809101be100c6b48c75148216d42d48bf11d76185430f82410d122a5c29780cb055109062958a0d150e092c73e83f881bb04cc09c80790896114404880df080635a445c8c751482205c2da8bf10c3e018c54b80cb22a635dc3d887f10f0e28346bb87b70681024603c80910882) (ReplayFast.packedGroup 6 0x177c4c28ba716b90e9e7fb86691c7a16dc2da810f0da234541d38195011e003c11e8274874f345419888d90f7614fc1668919168233f471489e112e624ec1d38b9b0c7a003c409808f03da0ce40304b9b801a18dc19b8e16874f11a476343318bd217ac85f8814821f38f42da85b70cd23fdc29f8c811ff218d42f1800f021e0b4c3a084d30b0a2d045a28b471ab234046938331156201f41d3820d031609346e490dd1e1d2ac62f18fff011e1a54389861c866316d440a8be5066218fa2a2c0790a8a2ac4353844c956315143dd818314661e9c166876f13ea024482d8e85169234343fa87290e821a9c0528e4913ab06544f68d148a8b060c5198d2b0dfa1e9c166876f00f202447fb853f122227d420185e30a8a111c2268919073a2d045a48d591a3633f46868ab10f7e1fd43a0873322f641a443988cf13a92ac62f190dd0d2a1a340b4816f0cb618cc00786150c32009c38c83c118e213fc28285c68a8b178c166876f20b63a145a38b491a4e34342a28e590fa71fd42acc741014a39522a2c5e30806115c1ce80f317ca062c38980630c39060e03c84550d7201e422a86a700f2244422a843f0122060c3348e3d0b6616d41d385b70b1628942258635001e1b4408785451562365c13a81cb08d609222a2d0dd02de07b415543a782820e7431985e51029060e03c84550d72060a1cec14121b50d6e5438a89069627ac85442d18a8a0dc428a8e0a83071dbc03c843f08aa1144512844b122227d4048840303063e6c37e82d1057e1efc2a7813d1e821a9c2f181750e26185430e85990b6a196c0318bcd1fda02dc068918104de067c2ac80ef17960d6c39987d31cce23545df8e4f16da18b41ce895b12c20e9a1cece6711aa393c7a08df722da2e6c5748c4b183e30f468d89dd07b2255c1ce85a88fa7247445688650fa62bac8b6435b8f7e153c7a087f5176e2f045da8bb917760f1c52d8db319fa27ac46a916b05223c3428a852706b52f2e3df854f1e82132c25f8bcb0fea2edc5da8bbb078e354c46a839d22d52f2e399895f12c62ef41d3c3a713b92ef64bc897714bd2eee5e08bb514b633f48b089d59ba620522acc13d0f7e153c7a082bf03162a145448d271ab2346c67e8aed17760a443fa873313aa156442c886512b6393c4ee45598ab245b24eac4cb097e257c889897713b91f8e48e88ad0fa505d62f186950d1a03540ba865b009a1862168cf9b05a21a9c3f143a7988e33e44d683a713610e962a290908747256c7d3432d86b20d5c188915c85a31a9c7cd86fd0f461dbc2f186950d1a436c0b4816f0c42196c00786150c323e8400880250e52018c16884d504de08a41968f0701c60e9428a8527074e0e8c5de885910ca27545568bbb187a082c3fa81d70f6220343668975123e26b25decb9b06b22eec60f8aeb0fea25bc4b8834b0f6238e21d2c4d5177a216443289d5155a2eec61e820b041a1fd469b87b111360e941d08df71bbe20341a883bd15d606ac78981d693ab2bbc58689d51bee2e44654880d06a22d74650839905b2176452e83d90a8a075a5dec4d517362ab45dd8c1f187a082c10687f512de25c469b87b122912e6e577916d13ab233c1ba897511362e92196ca87150a2a24693834b1a3627ac5dd8f0d0fea1ec485488591bbe0ef448f896b13aa274473d41838ede01e421f845508a21634512844b13ea024420180f3065a060c3538bdf0c662e6a5d9c0910f5216cc3a88edd0cf2199a0c1c52b059603cc3a0807d0306062c5438d271cfa2eec1fc915f0fe92e6e5ef8635172f2fc47d24a61845a150c14747ef8a560fe47328da6828f3da458f87d71711049e4fe88d90a7e147c268839b0afe2b4c400880316862d045a2876f1712324c73e8cf919fa27ac8ad86fd0e920fe41828dcd058a1f044a840dd927a2504192409181ba024409381470f3635a463a8d1d11c243e4530830b9c76200440287d70615051e09380dd012201e45308b9708aa046c3f788b5028e35a25bdc0831eb122d616282b30159051e68e8817117201e4229886f08aa13442268521201e064c0c7844101ba024406f840316f62d0c5a08b451cfa346c6808aed07f2051c45a8c91207922d643780ad0fbe339c0418801100622d474d4147829e051c6a480ad05b6020c8b64b9794c2049c35187ee96f7283c2908d330b0e134c0564a61812229846b44b67994230c46548987159324744d74a61824e1fbc06e80911a3a239c2da8b1f0fae1fb47764a5192e6246c4dc4127812203740938a3b8f3626fc4008ee3100927be3cd8f6893d338c42c249e38f3627c47f28800824f02440938d68910f2bb44f590708d17018c2b4412793ee037404880df00f2100c45c812708aa1134220818f08a6046c28f853f09a217f42bf8b43168a39f44f583f907362c7c569886f060a32e474e87c101690e6e28f89f70a7e13442bf8b431cfa0fe45a08cfd19261eb44f08de31282290c45680b512a21b4c1598ef6824f1a2c351868b024e22e44fb80dd012201e458f839b110e28b40928a9f1dee026c3ca8a28910f037404890130f3a3da21cdc0dd01222c7c3d689f701be01e4201844b08a210fc8c68dc1073605048c8854f08121e747828865100a2a1454487290ea6340426a8a6104191a2e093888711e201e406e809101be100c7f985fd0e5204bc0b7868b0a9e)))) (q (q (ReplayFast.packedGroup 6 0x3a3432d81910c3118fe04880c718ea253c03c863f1d1a179c3d4800f0dce33d44f6463f832228da19bc0c718ea35a450d80c718ea024419b86691c7a320431a85b30b6e16d41d386d1001e20543f0894d109e015c7464337818e024419b87e10da216cc373856d8cce19e430a4337818e31d40488d29066e02845f285e30bce3e6c0078f9313d90cde04880c718ea34a4087807908ae18fc7cd87a302ea178c67b8e8d0cb618cc0b786190c2a003c013871718e22054427833708da15b44c889f298e320cc49b846b18e118fe0638c750c7e1a3432d87a90dce1852694c6350a8a05d476c410f821e01e43538454821f031c5118674818f01e406384410d4e043a664c8f11ad1043e06388f1021e35a20a6c14d06220f82643c1a3199e2b444c18dbe915b067c7d540c7818e1a7c4564c7b90de1344290857f168a27ac7868305016922b603c8c7b08a6113422a80c7021e024420188ad190e0b0416982cd014a1e9c648c1951c7a16dc68a4c87915a14fc50487bb12322d0467e8e2912e626ec50487bb0a7e24645a08cfd1c52346c5a18c93115a134446c876f0f4e34ac82d87e90e521d040528e4903d2065410f812f1a2a067c6f383e107be004412f831110fe0dcc5d4876b206122b6268853f141223643dd85210afe2d0c5a08b451692346c67e8aed13d6343471483a511a627844bb8975128238e44568865190e02d440682d31b1a029416c8a65032a06cc5aac12f1cf522b64f0893f12e21ccc1de83fd16aa22b416e882b06b200642d54c8789a22824432895b2286386263dc6a7018d31762868b1c984f36dc2374bef837208a413845f39a7618d467540c7818e02443348621021e20b461385f300f2115422685210a7e114c4fd840309a221bc39e857f16862d141a589eb21520c147868bee905b024471e89bf105a3172635c46b132626ea613c0c7021e024471e8d6914821ae42da4c0f85ba0d62602c23d0549031e08780c70be601e422a844d20b614fc50484530122100c268857f16862d045a28b491a36340457689eb1a1a1cf4437896f128230143d38d2b059a1fa43d687bf138e27440b18b9b06b20d5c16e82db05b20c4473d8c87079234ec0f48ceb054a02dc1148b290659301603c845308aa1344226905b1412100c2bf8b4513d6043c2f9886f0e7a25bc4a083d7168633e43b7915b060a341c44d8e9d17df1ec405a8773917235a22f9cd690122290475285b50cce19ec30c82cb811e3fa2063c0c71a561e9c3b786b9021e35a42f1810f0b822804165809100f2100c52087731d4a17cc2da84d50cce185433f86830e322fbc29f858522fe2d243df8e9297df17cc08785c114020b2c03c844b01e646543df813d0fea34a4783450185560a942808572818f1ae43b7810f018e35a416a853f13f601e4201810f0b8224645a48d0d168a27ac5768d01168233f468d8b4319f2115c2688091117229047529111102e16d433d85f30c321fd40318a970f6e1efc1058b6310b22fbc4a089c712aa26c44d6851d0a22363458e880d154621e40f1813907bd2fbe4b58f2d13b52d8e4b88359079b246c1e645c1812244cc6b440c7821e031c6b4434f96e232a2063c07908a2112c4fd876f0122100c5208c051d4a205c2da86670cf617cc30c861500c62a5c37384d50f521b4437e87190b821fd45e08bb50aea0834063813d069d031e0488ea500f229042da86670cf6186454b80630be61a0c33f8817180a22e4228844b13f6100c06382ab027204cc297914116c517060488ea500f229042da86670cf6186454b8063180a22e4228844b0f7e36a406343a7874e1b442e085bf1cfe003a443c6672246221a5efc00f011e40825eec195043e06e468a45eb8bd6023c30e4bdb839e087a5e7c1b9043d2f360ac8bce8edb25dc117876c977712d42c2494f82b218d4443cbdf179918fe2f285e7001e16dc5ed881506061ea437888328a8b18d433381838dde1b42087c079122227d40488403030628cc087843b145a110435c84d105aa1a9c7fc85e3043a15142f987e91c7a32042db85b5102a003c19a81710c7e1a523f4c76f20b633222f9c741152e39522a2c7bf02e6393210ec16b1f21043e087869f021e1cf40c1853f146601e448889f50122100c2a2844d08a6253c71e8669190218d42f986cf074e1fa416080790122100c48881831466043c39e8545089a114c268886f129e38f464086690c6a27d429f85f3074e24645a289eb12de24ec5dd80090066170c0148815110e213c0418337095a128410e4bbb80f224442a280910806060c519810f0e7a113422984d110de253c71e8c810cd218d44fa853f0be60e9c72c8919169234343fa8b4513d625c436e896f127a2d9457686fd0d9e16642e4800f1ffe205c01b8bbb06b2183416c85e11797420c4974bbb80c606523f4d0dd02c61a522f9c86f09a21cf436885c10b7e1bdc0078fff102a17cc34a87e91736221c5a2857f0a3e365a5cdc0631a75253e4fa876f0f4e34ac82d82cd1d0a2d2468687f50f5a396c72c87bf0c6a19f4391917e8a8b1ae4087432f865e253c42743a78bde17c48708814821f060c29f8a3300f224444fa809108063fdc2a286690c42043c3dd88d90d4e113422986d10dfa0e9c1609063029e2d046ac8d1b16ee33f4147829107be0f846f386771c52234c3b5804510fe) (q (ReplayFast.packedGroup 6 0x1fc0c5812f1b610d8e3ce876f04ca067c3fd8b8903d2468c1b1821e876f031c03c8a2d01e60eda387c0790806031c5c487fb0fee1024437808106b613443ce879b0a460b2471f8b4515da0d6416b8a0f13d60c141ab8b471a4e34045a08cfd168633e451086fd0ede115c29f884d06220c4c68388230b52393c48d89210e1e2f143a181a104160bcc0f18aa315b91c3e0638b890ff61fdc2048081144201e4488879d012207a4387865b1e2e3b640b78fed1cda003a387c30d012201e420186671a9e20cc31a881522fe17bc427812f1276062c4ed80e101da469a204c0791222031c8d685e318fa18521adc40906b61c3c35180c71206051a387c0c712061a7e3ed880086b71024063890301220d6c34f8e3d100a20048168cec8d3f10240638903012243444008bfd1ded0d6e2048079087e11440638903089602448308f87105a1a7c43787431fc619a471e862106b63bd440086e91de50d6e09e89f709aa03cc7838a8706b61ae63bd86a78f8a1db234fc0c7120602447fe4409818e240c204869f0d46051a34fc0c70812240c33a440980f2100c22580c7087e1a9c22889030d46050446c879b13ee2e2437e879d01e61dbc8c68dc123221f342a7869f08123c147a0886510b22a146548d591a362a8c1488de9029a0782353c0c70f3627dc5c486fd00f2112c3ce80f30a561dbc21f84511206100c8308f870faa01f426a869f231a4344569886f0e321c547139195025e3c247838a871512324c73e8aed13d609841fc916d04623a7234fc07d13ee03cc295854f027a3c247838a87150a324c73e8cf91a3609948ad81a51cf623543f746378ade22ca2f9c19503723ffa248c35706b20c4c16e8ca887cf1b8c23c8d86866f0684568410f8a6e0c3c1f040c7821e031c19b8a1b0d3e19d219bc10f066e0f9c34f807908aa031c048849105820b4c2f9449180f2115422984d1021e21bc39e844d0a42284c22080c7080638fc5a18b451cfa340457689eb12e20c14786896f12421244041820d04160d5c1ac849b0e1e0c4418982db129630345498b91000e06dc07383f8892301e422a8a13021e114c268886f080611342908e3f168a27ac182873d0882031c04885f309222f346758195025e3ffc00881b91b2e01e420180c7021e1cf44378a1309a2148471f8b4513d60c14248853d1682346c5a18cf90ede3e6c3f486fd0f66413a2f9c5f3208912462688a130a4238fc5a289eb12de2d2468687870fea1c1c7868b411a362d0c67c8e7d192614f43d98b8b077a2fcc46d8491209e0f8407c83130fdd12460a1814905062b4407c826087cf1ae40874337821e031c34f8c7485ab07a415241c9923e1242087c0c7021e23bc0e48a1b1ad1072603c810f018e23bc22080910d4e221c3198635039238f42d985b70b6a0e9c368800f102a0cd44a6884e8393031c03c810f087e100c22082d5145a148421d88ef1c7e2d246868a130d4e024444386330c6a2e5c03e8741168e349c2688b451a02082c8c589eb15da196c3f48f9b0f5a178c7448e8d0c2a0a1c1f387171e0e213c07780e3102a28d442c8b62821f031c0e48a1b00f21e8c229844d066e043c04884031ad222e468e88e1102e28ac2da876f0f4e34ac82d8667059a18f43da8c7301b20294269839711da15f45a18b411926346c5938e7b029e1f9415243978e461c6430a41c9821e284c03c87a308a60cdc04881c9072e19a471e85b70c6e0b040a7853d0f7a418c3d4cb411ab20a3c3bfc22904e918de68a8195011e003c2f4c0d904e90e5e08780790f46114c3bf84d1039211342908a13066e0244201876f1f361bf41cb82c1029e14f43de90630fd22d0c5a0872920b215643a0873319f2356468d8b770bd6196c2db85b50b9a17a4391860f22b60a3c148800f102a089410f819510e606ec06984e51122122c4b989b11242444c11b87691b7e19dc46b8dde872f07247cd810f00f21e8c22984d1089a148450983370122100c3d482d30e8238fc5a28d010c6e16dc68a819500c6023c7cb83968c6f1e8c19b810f0122199c3d7863705961ed67b8861e8f5f1d0403c845309a21134048840318e618f40ca80d900c60e5a3d4c0a517e207a45ee477f821e01e43d1844d0a42284c2298337018e024420189111a3a238451585b50cce31cc31e800d01b21dfc03180a5099e0b4c2c38b451a0241641cbc2d30fd2082c3d687bd2331072608780790f4611342908a1308a60cdc063809108061e1c16688e71c7e2d0c5a08b45192633e468d89eb22b623443d687bd0f6a1ebc3d48a2b1c7a16cc2db8397060e2ac427581c9164e12243378671146e441473d893b0a6214dc4f98cbf22111ea620188d120aa1ea2468c2cd0a4238fc5a48d0d1682346c3c38a130fea416439587410e6616dc558814f11a12ac668a894e8f53100c16685211c7e2d1468084d10f5a1ef43d485b30dce199c82c8eed0c3e204c03180a5032218f410580d9233128de3d787b509a2284c3f8866f0ce239ec2988537197e25aa4a7c0a50329239e19b80c7012234744738a2b0b6a1ea436786e71dd91e8e35383368c7f134c2c34337821e031c63a83371ad2286c0638c750122253c31f8e3d0b6616dc3688ab1001d18fe03c8453018e1344509844d080618fc3d687e70fc20b047cd87e90e822eca31fc0c700f218fc7cd85e319ee) (ReplayFast.packedGroup 6 0x2447e541778e8621bc2688a0f0a4240fc5a28d0115da2d944f5838b041608341ac860d060a074400f8477036e17845af8a94810305dc4788d6906b61e8c15e817711e201e451684d1015a031c048840313ea288449a86691c7a32042a08521207e18d42cc8b450c0634045768b6513d60edc437808106b20c141eb82db05b21ebc7158743036e082c4b7860d1522074449e8b4d0bc11ebe63387ff0faa3aac36847a382ee23c405680c7012237640b986950d2618cc31a8787874e38f20bbc35b09a202b4063809100f2100c22b8177057a14f43d187af1ffa21bc3c38919140619d23c3c091018e3ff4040813d00f2100c5a08b45168e346c5768d2706ae0d640c58311003629dc05e87868f5f1e8c1ad81770a7a04f415e80c7012202b403c84570cd218d46408e3d09a2100c4fa8911144224d4831860316822d145a3886f0102356468d8aed13d6349c1ab884d06b20c141eb818b0622006c53b80bd01760f7c1478289119e1f1474e87431c391e8e05687a3105a02b403c835b0122031c3d18ffd010221bc0bb813d057a19a431084d10806148c507858716862d145a38aed13d6349c1ab818b062203840768ad10cea1a2e18283d70d151e8e0bb813d06b60af40638091015a01e433486350c42320471e84d1080627d44888a21126a418c5a18b45168e2bb44f58d270c0621bc04083d706ae0c140c5831101c203b4568868b8d720ef2301c3a71aa21fb46ee8cb5009a31f20bbc0c7012202b403c835b0cd238f46408635074e13442018dd9234a0b3c03e88010ffe27d44888a210e521fb4788853f10de003c48c85c302eb2d1457689eb20e22052056c35b018e024403c84030ede1e6c3ce8523141e0b240ba80ad0c0604fc345843b088e05dc29e8d3301e62d0c5a08b470d46324c68d8d270fda09840c5822900c6322c1b787878ee60f7a345c0ad0c0604fc0638b890dfa0d6c3ce82c90f36283c291876f00f2100c71f8b4316822d1c6498cf919fa349c3458a2d01e6456c78385691cca0984132806700e608ac1f38787194226d42a087cd11364292345c6030d46031c5c4807906b61e6c3ce80ad0c0608743eb868a8f0f33e46498e6504c20994116822b07ce32844da89b11862352a301c0ad02ea031c5c486fd06b61e74164879b141e148c3b7807908060d8c3c3843b088e04f469980f316862d145a38c931cfa33e44f58d271cca098413283f9031608b4115807f00ea01a430586030c120f9c8778ca112ce26c4618893d130d1e1e0ba8363015a031c5c486fd06b61e74164879b141e148c03c840309a238fc5a18b4519262bb44f58787145a03cc437808106b20c142b482db026e158a1b1c0c706c62e223c3c35b00f2100c063879d0f36148c1648e3f168e349c5a289eb15da34045a08d5909a22e2405681750dfa283c09e853d06c621bc0408357109a0c140c5831101c203b46508ad118262a841de822f051e0a243e281e10e86412a3b6c7d9206502b605686a3018e2e243ec868b82ea2c7a2e0c1410592148c71f8b471a4e062c0708b4515da2d0468d8b4319f21344507853f11b2043c0a683e107be341c6508313232610244328ca8815b05d433a8175015a1704063879d00f2111c21d8b890fb20d6c164879b141e148c3b784031d0a2d0c67c915b0ee6148c0798a0f05923a145a18e7d07f22d1c6938b451a022d0467e8c930a7e25444999032815b031c5c487d902ea02b447881730d2a1c547f940ad86b601e420180c70f3a1e6c29182c91c7e2d144f58aed1a0213445c481750dfa283c1b1886f01020d5c42683110d1602b43a1820b20963fc40f1468b80f2100c1ad80c70f3a1e6c29182c91c7e2d145768b8902ea0d8c04084d110de0d6416b83570626283c4f58305109a2d0c67c86fd0ede14fc68388230b52393c48d80c717121f641b18b4516ca2d0467e8d69117229044ed88330b86255c2cc865b0c1a17346bd83e982de3e521b1c0c70fda178c4c78d6882eb0d6c063879d05921e6c291876f00f2100c51087fb06c608845a18b41168e324c6ac8d2702ea1db46ed813f039e087451680f30d16366a10eca0f08ae2a7a0bac0790806031c3ce879b14420d6c1b18221168e349c5a289eb168639f464987f70ff624441648a0f0a462e243b7821d02ea04f41f4844701e6099473283f9031618240cf806300fe182c11384b521510fa61108b471a4e2d145768b411a362d0c67c85410592283c29184d107d1087606387fb00f224445c4879d01220edc2f18ddd1ed608747f6861487d31bf43b78175027a21bc0408357109a341c20488cf23260f7a1b1c3630eda1a8c1f4476d818e28843ce879b06b601e420185a38876111c07985a287d30d8c06387f70ff6288403c835b0f3a0b243cd852317121dbc2018e3f1686324c3b68a2d01e6098411483e903da07a439183970c3a16dc05543e98b8e0fa4152476d8f3a1e6c29182c91c7e2d1c6938b4515da2d0468d8b4319f213445c486fd141e1dbc29f88d90282043c1ef83e11a0e464c3c3807d1e12062c20480e10ed91e1e5c4879d03d21c3c0318a970316102405b80ed0edb21946fb470f8ff61e744f691b48813062c1ac80e101da208c6fb4363818e1fdc3fd8a2106b61e74164879b141e148c5c48079080610241db853f0e1e160c2238b43168e03cc6498d2706c6))) (q (q (ReplayFast.packedGroup 6 0x2d0c310834b0c6a33e43b7915b0f3a2d144f58b411a360204437809119d634ec0ca868b025e3ffc6ef801111aa39ea040c0c7010208747b4435b82761d34402421d810201e4034845508a6110422680c708061dbc3cd879d0f2a416c1b18a0f027614f4820814f16862d046498cf91a36456c159821d164e1dcc73d432f81ce08ac13042379c4e45b407387ee843b1dbc82d879b141e1e743ca813b20822d0c67c915b1682346c0a7853d206a2c7c46c839b01f239ea09dcef7163d020603c806908aa114c2688441089a031c048840313ea244451089350a7e14842bf8b431682346c5bb8cfd01021e743348e3d0c42466c2cc85b706961f8c10e88d919c21f340a689e111a619dc49f8dae810301e403484550882031c510853f13ea100c22984d1089a24d4290857f1682346c5a189110122020471e85990b6e04ec10e88d90fc60b1411b806300ee2d540ca423780f201a422080c71442024448880811c7a16dc10e88d9027624d422a853f13ea100c22984d1089a14842bf8b430cd218841a585b30b322d145768d01168233f46ac8b49046e1ffc5ef87ad07363bdc05b89e101f233846b290b912b645b211bc07900d211040638a21012224440408e3d0b6e087446c813b08aa14fc4fa840308a6134422689350a4215fc5a289eb1a022d0468d87290c260834786819503422d5210ecfff1bb904ee06380911c7a16dc2d98669014a1d4c8518194810301e40348455018e08dc16280c700d201e411b8b890ff617ac37e89f508aa113449a85210882288429f840308a613442bf8b4319f21dbc8ad87f70f2a2d146808b411a36324c4888091010216dc00780b7027623640a68b271cf62924097814f032a018c10e873b016a1f04366421d843a1f0486742378ff62e24052870f0e46187209dc5e318f9020620186670f6a0e5c30a80a519ea06442f18b2717be236406c8e7b029e0a92034c0690d46020209ad0271c79038e55181e2815b280c742408180f2100c1ad8069018e04ec86a80810876111c07180ad0b46463c09a823682830fe477883af06e62d9a09ac4d30a7a050450188d90f9a16145a08d591a3633f46ed828f1bce0f841ef8e2911a607440e983730ed60c8c11c8d5f15c9038e09d80ad01220e8c03c8081088e03cc1ad851f00d210ec0a080c702764354056840314063a145a38d270316018c5144081810201e4201835b00d2031c09d90d5145a02b409a85a3231e038c11bd023065d038e03e813f09a2280c2a087cd12322d045a28b471ab233f46808aed1a4e376c14788d307163c1c0e881d301de038c1268a49000e0834570873b064a1b341a8823722b9168e77c8801076f1d3477b41358276031c0a3813b018e27bc03c840306b60204516851f018e04ec50180f300d202b419785991e8604d48c7432f815a024471e4081818e0d6c09d90d500d202b40488079080638f43348621076e280c29f80811232466c1978b410f9a26ec67e89731c510ede04883a3818e0cc68118e3c810316d42d98a03010226ec44589bf18d624e209dc13b0d4601a209dc0c7012202b403c86690c4238f449a8a2113ea01a41ad8403027610ec22381410a7e2364290919b057a34cc3e68b411ab2346c5bb8cfd1bb60f8433b88d313c2011424b83230e1639ba02ac055001d04ee09d80c7012202b403c8e3d0cd2188449a8a2113ea01a41ad832f145a466c3e6813f057a150429087a9207d0cbe20181410a7e23648cd82bd20c61f345a08d591a362ddc67e8e03029a0f7c33b89e11c520e9446980c30e1625dc302413b818e24d4510806906b601e420185a3018e24d41ad85230592024405680791c7a16d42db85b30b3219a451089f500d2100c0408a2d01e63d0c09a91a90ea604fc2b480630c3a0cc4368413581e6148c1648e3f168e349c5a28aed168233f4268807d1e0e04d409d86730ce2087439d8731016a14ec29a915d06b221641d1421d8a4638fc5a28d0109a2421c10681a5034202d4650853b223902062018523059238fc5a38d27168a27ac6808b4119fa346c26881410a7e236410e810f029a46a403e818b01c203b456880750e761cc41de877b0b8101d65508f0d0416421438481e280d301d41ad80ad010201a44168a0f00f2111c29080c721aa10ec20183b71fc634cc5a38d27168a34045a08d1b1ab22d0c67c853d027a024471e87af0cea35a4269807f0e8608341c5820b1172062c0e881d307be03bc071824d07422b441478d07175a1f1436f879280eb0d6c056808100d220b45078079088e148406390d50876100c1db8fe31a662d1c693813d01e6062c03f8e3a80d302b404083b700f2111c21d835b018e024420189f5144224d43348e3d0a7e1484310832f057a04f47428b4316822d145a38c930696356468089eb1a4e01a43d78c5f00fe2f143a1820b1972062c0e880ef01c60934650828f19521f1442b90a880d30af429080f31cca062c304807f00ea01a430590a9098e12ec472828f04c2096c14487090f1a361a197c0c7012202b403c8669190238f431a83a70c420d6c040843b144214fc49a891113ea0edc22384031bb24694788869518be0b3c03f8bc50e86003c0978585033e004471785c316862d145a38815069634044f58d27106a0cbc1058cb90316203407980e3049a0b4413881d7047e11c423743b7818e) (ReplayFast.packedGroup 6 0x341dc891703e21c64401416d8946003c0b681e5055213a42358246838b0e442ae89070b26085421b879f0726071425184e9090226fa0e2c3910f3e157410a843d120e164c1c983b5047a0714007816d05560fb63548dd8838b0e443cf855d042a10dc21e89070b260e4c0e28d970d6a04820e2c3b5047e1e7c23f84e9094a128c1f781c51dee1b4415583ed0c6e26ec4c9881118fe26fa1f7c487137d0ed63cf8ecb137d0e4e2ae8917047e09cc0dc8211093a16521c8c2150d7a10f219ac17305550cae6ec82a8860322e4463817308010a8638e87250555085610a855d07dd08562ae845f02c2163c10a8c97054216541218d1903350a8626b84e3192e05842ae82a10a0a090c1fb8d190652065c0f8800f005e1c6439186b70c350a860b081f5009e066a10ac55d0b1e0584150832b042a38dc44483330b2a128c180839321b200340fa430189460584235839109d23d4210ac32b0aba0a842c7816109420c0419d8813066607d42ca821503350cce06b873e86031284006805b00a216540cb8505072611bc123888d06010cae2ae858f02c20fdc7d484a110920cca180c48106550a862ae84310d160a8418083f71f52212422f86bd0b1e1284199c33b00a2066a180c4310aba0fbc180855d08620e1c1c4868b1c0a241c1998e370d4a23f2199c3350666003c08a8de4860335f41c483870d1610c42ae830108de0ed40cc83ef9c0a1af448343b58b1e381425189070b2a1af412381188603205449883011bca381448386bd022a003c1da8e05120e1af40cd43b5809e16547028a1f1326091c195c26b13790a8634584310aba2f4415084310aba0fdc7d48d5506560ca400783b5102a22146448c26876b0be41dd42a188620bdc1dd855d05ee1b7c01183b51aaa1b0401583871afa0fbc237881512620a821dac431076a0fda36fc4311bc91b06195843106d11a8e4348e068d170584302c6a902e5117e4838e048543365464b82a0868335bc1a0845f0a7a181222fc45f142e01f416784d30b0a2d045a28b470d6a1af43548cfd1a022bb44f58d2707160d641ab8f0705b20b6c16e830d025e04f409881371492001c6058ae10d1603744b789690e761b3449789770f8a2772345c8ff0fb638cc5b9460580fa35bc26983410d160d5c186845f142e0b3c29785410d46349c3028b470b0d1816290851f0d7a1e7c35d86a90c091a8e78386a9025e23fc71b468b942e0b3c2698d6f15da2d1448c85870d761ad435e86a90a82416c302c7db1ff50d061678d6f0c0a2bc45768a8d168a3c1c09e83410c17280c2a089188c0b01f416784d31ade0d6430282dd05b635bc09e853d08ae062c6558a8511722c1a302c0330d3a3322301c73b036d17463d887b717150d9e55583668b8328b474c449d82ce3e8a248c6b300650e8e0b48c04873724642c28447016612d4857439795de2c821b1c84d065905de187849c826b179c04a861c824f1b9c3aa40c7823e09ba048c4bf061e250458c4081a1ba1a145f885b90c2901e6267835880eb0b5c1e0406981da3d82019c081018e00cc03a8069012204d2034c0690066031c03a80911c7a20044028b1b0dd23bda034c0750066031c34f808100f201a422980c7006601d471d80831ce621bc22a84d1088211342018a03105a14fc290857f168a2bb44f5896f127a0d6416d812710021eb46ec8c7b057205dc46790c2824f01d4019882d018e01a471d808100f211542208ebf016b1eb44004075806601e40348453010221bc22a84d10882113406384030ede1e6c3ce8b8920b6283c37e8075016a22d43eb8e3f043a2d0c5a08b4501061d0c6498d0115da27ac713908706ae21348258b270622303460a8a49162e2cb43a782310a6225fc59240b5941e21bc268853f11b215fc5a18b41168a33e468d89eb22b6053418280b50f5a1f343e0821d01061d0c162812701ce3e3a03ac0330cea031c3ce807900d211540198b890faa087416280810e86114c04186fd0f36283c226905b0ede21bc2688441080614fc2bf8b4316822d1467c8cfd1a022bb44f5915b1d7e0d5c426896f2162274418883131e62432c03a421d98ce200a019c07900d2114c040886f08aa1344220844d018e024420189f5144224d429f85210afe2d0c5a289eb060a00cc3348e3d0c4216641a587e3043a236475a80b4843b01e40348441018e24d45108455089a14844fa840308a6134429f857f1686024401986690c420d2c5a28aed010221bc10e80830d82124210ec0c7012219a431a80e399d6319c3ff8681032900ce03c806908a6020443789f5018e24d422a84d1089a14842018441144214fc2bf8b4513d60c141eb8b4319f22d2c3b7915b0b5200cc46c80b50f820ef48d088d910de38e46ef85d10626210a019c0c7126a01e40348455089a14844fa840308a613442208a210a7e15fc5a18cf90ede456c3fb87fb17121e74040886f168a27ac1eb8aed1682346c73e8c931222024407186670d261a34097819102c63ffc0ac87230566004401983a71cf6087c43988d5010608da071c0c70f3a01e40348453010221bc22a84d1144227d422689350a42100c220853f0afe2d144f583d715da34045a18621069608740418743058a426c1ab884d04161244858831101c5087603c80690882031c49a8a2108aa113429089f50806114c268853f0afe)) (q (ReplayFast.packedGroup 6 0x23bc2978539163a291c3dc820d036e004400f8ecf04291ee60198063032e1a640b247b383f21204288851d0a4628cc019878309a227d416087b30e821fd45e08bb90aea2d2c4f589190a722c7452387b9197e25c44b5885920c91ee6363838b03aa01dc83947b3892207e424080330ecf1a64455448180661e0c0fc84d1092227d4160858716862d2467c8d0d0ece26cc458844d09021fd434c87411e3d1206248803313ea07e416084d10b0e2d0c67c87830ece26cc458844d090224523b3c0330f0607e416089f509a2161c5a18cf906122d144f58aed1a0239f451984910ece1ecc3dc8481142625344da8a1911c2247c5c58c310d9a287c654898710b213e44b783af107e03f4075835700d6292250fc91f0d9a2a64490887f12fa0ebc65f80ff01fa41d250cc9f5092207e416080330f061d9c2408a13129a1ef43dc87b31466244c50c494d929a00ca50cc03309a2161c5a18cf906122d144f58aed1682346c73e89b5123e24845c58c31143232fc4c3853910f621fc50f830f1453110448a4a1f87b611040b2819a94332b74268853312fa13e4654885912de20ec41f83db06ae0d4c0b2801705e6236c1d74a138fe21d9e019878303f20b044fa84d10b0e2d246868b4319f20c245a08d5909221fd42a886990e821ccc3958913142626d44b089570ece28643b584fb0d9a32fc541853914ea0a4418a830f017e054a50cc28b051a04bc29e844103351d9e4908b4515da2d046ac8b4316ea134450c897f0ece1dac50f8b1d1546078401c804506ad287e29c849703b60a3c1ab8353002e02145348b51000e16bc05c865894332d145768b411ab213443668a6d143232fc24b81db06ae0d4c00b80849433119429984fb1c3a00fc1474a13806622c44314a01845a27265c58c31130d266e01989df136622e44a6c8b111c3113448a48db81be065246bcb1d22ba328407e83b091571484431c44d1e3d20b625e8f1a9037030c27b8d3e8f4715343d143b5826e0ed222fc48303990316062845e8f272a940f08d8d045a0a22289c22d0a251a9e63a8caa83f312440fc462784ba09fe13f8206885b35f46cf436b80da3d620fcc1f911ad0cb6202832c83f320b446d894d056a206c019878514021e4c31384b5115623445db8bc11772324c6d98a5b13d6238426084cd06d61ea46c6822d0a8e145c12f81f905190dae0198cf90982263c26684d5096a115447385171b1a36fc589842d06d6218c4d689590d4d218e28b897712ea266c431880c86d7029c48a90af06d60db445c830d05f231642a7814f07c1218e431859b203206941e348e1905a236c4a682b51036189c25a84550aa223824c7c8b10a56239a470c0a5033a066c5f880549157115439487410e7a0294442c19d033601561138225019200ac02a481b80661e145008c4d19fa34343fa87410e561cf44704627905a1e4c46d894d00660ad450084550c4e1ca43a0872b0e7a0294470819d0336356434c812f110a3ffc148802b17b5189e0198785056a28044688bb717822ee467c8db313d6189c40b8309123a22ac294896b12e226b448a893f1282206c4e48bbd18b229041e3814f049e0a3a313ccf9192600cc3138a13131e25ac4a089151172277c1fe89791b1a14a40d888e704ca195c1e3498f923e263c1fe462799f200cc3d4880d12ea26b448f86270d9a24fc353c98f13b1189e31386a6942715342a38d8d0a5224844d889c912d5264e2a88930931f22e448a494d88aa00cc2a88699126124ce0cd8199011e390a498cfeb1c86023c0af819a91db233c1fe48e7861226cc86b89b48fd322e46554201899a130410087e891b7115481c48878dc625c2416c4550f7e12045118caa8f2720b422a8887127a1e4a443c82d08aa1e4c416883508aa280444387290e561cf4052819b033a236c15a88e119fa22cc0b2857b02ba00ac0178abe91c31154052819d01be066c6668c35157a00cc3c186991e3e3ffc458852b002242cc4da83e704c9236e39e8e4300b21562443ca01105a11540198887176a234444dc5510d32244c44d48d788aa3332468c2b50f0a1fd2459c8d52215226e7f5819b02263ffa443ccfd140220b422a8033109e22144f088d502ca244c0cd488588aa14bc2a7816511e23d3c6cf80cd1ea1213e34c8032905b1154019874105761f944fa8a2514461e0c3df87f5176a1a6467e893d122a22e488588f08fd3239412f47e588aa35b23d4c8ab11322032289c51304c11e8e2a38b1c8f27288c6d2473f82c6066a38ec1631ffe057c0df90f48d83328480d46bf88aa165a355c43d1e15173e39685cf127e2cda122c00f048a0792345c6bf03d22e2231bc2b30512356c66f460582123c92181c3031bc9154635584e98d6e00ca1e7c371079d135e27b80c31939129608c8274894714f40a7828e893b26cc5808c3c890f097c2c18ac5169112063df87bd18e911fe64c888b19ed117e44086310aa20e1221bc42507df286448c43ed9432418a1dac13115a10e461c880330d761af43a943918d661abc3a942158af6110471b41c59192231c0b9416d842a10f41c883ed02da085421e855d0c0a0aaa0b6c215087a07141c8855d120e164c21b84a302da002c1f683b509d211ac123860505510ed60f482190727335c3fe416d842a10f41c883ed0722157448385930946071410a843702da) (ReplayFast.packedGroup 6 0xb1c21287b90bc600445118c751436134c82287410da2188401988b10a3e03fc3c286d3122a100c220858716862d246498e7d16ea33e468682611de2427c32c83090fea1d9451b45bb884a33d42dd8d3b005e30a22ddc4250b76114c22080bf042b264c10a45bb817e109467a87b90bca1cfc2b4c009033606743448165005a32ac0c7833c8ac7115439f443b8d6602fa212c491017d0d0621d8914817f002c05f8a410b7a106c3dc86890d0a23c463a85e3001200cc1a08cf518a206540cd89f71c8604540168455058a1e3c29588b1015a158c4194341801602fc52085bd08361ee434285e306821fb41e1c3c30da1106e54b87530c3d0d063dc85e30da20b0c01980f5017e29042de88170f721a144788c751172178c008800b0da61d3430f84350142026c21284cf0a3e14fc2be8b43168239f45ba8cf91a3639ec09c81331c6a2ea45a78b6d0b5e0d0449a83928683147c3c789fd11620fe432c90b30c6102fe3dc85e30022002c0198a190fda287c36886d30b76187c031809f0142009404d841b116203dc1a08dd9086a0b3c267852107861e3c6b489f5144223442b48b43129a324c73e8cf90e6209841d790b30d9a13dc05f8abb0475158e48d8d1087871e643ff43418066187c04d80f70836018c36982b71506133c290834113ea28842c3856916862d141da8137192633e4680838b0ac60ef43cc83c31c250d065418521099e0adc01980f71162106c3698cab08ae200c3d687db0a8215f45a18b41168e39f467e8d27075e0ec478380c105ba04dc6508bf306820ff442c887d11b92a0e4818d6894db33a44d943ff87fe2d0a51bc23b0b5e2d4c55a4a1f8fda1ee42f18cf511c2187a40ec03301ee100c104820d007201f421d83f906e642a4650881d143d0d3678688b11bd60fe41d78ef1076242a41b98859069a20340eb820a943f2b7465482f1127a3e324a6c903059e317c01985230f1e23445a18b45168e324c6808d2704c2082c0c5822904f6073c09782a48f731ee44a687ec943324d46b44a1381ee15a24a6c033129a29042de86190d6633d24c9c1f90a7a06e24a6c7b9092233d44c98619129a1a524c9c163122a35a40c78452929b1c4c470c5bb0da123464fa8ded12691fa64fa8d688f731874014861489e727ac5a24481943619d221bc1b900661a6410ac18f0ce906e60c781f90582282410a8d59168206e42678e2d0b0906e60fc82c1031e28243df82151ab22d045da8481086e06e4005800919d6390c64187f50e5238b45dd8226890300cc3598e2d115608d628f8582842b07e4504818f058200cc3598e2d1156085428f858316862d045a48c931cfa33f468687b8842b00cc0fc82151b921acc11480091c863c5401981f90582004450487bf042a372414886b30fd211040c788ab1c5a133c7bd81d10b0a2d0c5a08b491cfa346c68688d109021b3440d8a4907b20f7c05d8313119e13cc4578234890300cc0fc82c114121efc24047e9806607e41608a090f7e085435980091c86063c2a8869919ea38b4005819720860594267858516822d2468d8d0d11a21fa4240c771090123463be87350fe91fa60fc8f7b1b92206c3f483de915711346b6484f80ce2b4210ac215109d11b60dc800b001233ac72190f504de11b4124484f83f2063c71682c1109e2f045a583ee909f002409780330d66244c3de81f9031e38b450482c112322d0c5a08d6d192639f467e87b908991ef6721819489031d043fa421583f20b0450484cf031e154471685851692343410a818f03f2133c1608a091c5a16145a28d01169234343df828d04521efc0fc8a0900120b0401986b30e8223443fa82091c861dbc8784215825e1efc0fc8a09002200241608033007e07543598cf50e8223443fa8e430efa1dc40cb86cd0882050c52441a782320efa0c7c84f03f2063c20688f11d45063e24889f503f20b0401984d1042a286c2a087bf07de2d0c5a08b451692324c73e8d5919fa34046868481089a1ee442787bd0fea1dbc3be87710aa2194432988ab034e063a279c2c105223dec0e984f2831f07e43b3812f031e1dfc6e44767806606540c981071c86179c3b348ab8aa207e401989131156065472185e71e3122ae097818f1ffe2fbc6e447bd8e521d0439e85590be702942f385e303e6390c2f947b39ffe0652240c0330d3207e41608215143615041f78b491a1a2d0467e8b431cfa324c4fa84810f721eca279c81b17160ebc279851916391ee63df81f90a820b04019878511a2147c07f85130e821ccc395826504c208bc1158b8b0d9a0ef457c8a991ca20ec41d488af113a343c6ef88d507091ece2488992834f33d40d347678c32187437487550e2636f20d3c063011e0e2c416820d001e2e2c05b8e4505b6069c1d883ad09e22c72240c49103f20b0410a8a1b0a820fbc5a48d0d09021d9c08c81988ecf1efc4fa803311a21d0439e8913032e042408a800f0bce1562240c215092207e41608a1b0a820fbc5a48d0d1682346c6ac87bf13ea00cc09781651ffe3724148801104523bac468822f04561d04399872b20d21b344678a49008a0f8210ac1f90922120429185210232113410a87bd0aa23faa10ac49103f2120401987670f661b2424881f90902148422685230232144428e8a3300661e0c26889f505821d043fa8bc10aea2bcc5a590631232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228c4b24563822e355a28ac7071076369a24ec0330d661a64489856284f325e428a849d1de10636248867905fa063c1f488d10c72039420289f50066063413c8767099e16ec3a880ff0a3e286c2c387411686264c64990bc8ecf0fa455880a50e7e033c48886928ea309e4290803311621e0c202818f13ea133c2c38b43192639f467c89b30b7603fc1308a331dde0fe43b589871ac223722ddc00d069a0e8c1c7891109521a542f181f084f300340c789f5006611545128a230b720d34458819904f2033c0658c95227616ec152467985fa063c1f488d10c72003407289f500661eb43f38491031a19e422a8a250b720d3445882788cf3063c3f38a33031e1f9c468853f0922063486e86d30f5a0bf41f4863901ca10144fa803309a224645a28b491a02343433c8063014a1d043fa8993041a1dbc4564679892206340c790dd0da61f9c3d682fd07d2234431c80e513ea00cc2e586850cf224543a8874114521d9a3a8c5cb0bca14fc2028919168233f45a18e7d19262d14369800d07d22ac43de88db0ea203343c2851f0c3e098463c86f7102a334c113821f10e6224427281cf12e611c404889df13ba23546368a4291a300cc3598a1e8ebf00342f38eae8df70ebc1fd8586831b0bf40c783e90c720034248818d08aa0b4c16680a50f7918e601986fb12221acc31c46fb831e0bf400785e700661a5486e85cb0d660b2a2e5c61d0dd218622dcc0a50e7d0d3672181988607184430786fa84f314ac07f8783080a1d0426a87f5176e2f045dc8c931cfa33e42ba89eb164e0d320c6c19b12620b1c05240e581e241440788d6d00660394481818f0d663caa072c0f11ada00cc072818d01e22454072830304f2018c52087530b950c0e17e8e5d1e3e1d4c16485ed021a16e213cc0e501e20bf418187530bda09e478f45ed801e0e6e54b85e70c3909e60788d6d0606245429f80e513ea10341cd8b471a4e29042f680df019e03240c5813d1bb209e46bd45ed8ea616e652082790c2a20c42dc856b0da2036c06985ec860703c46b680e5006606360c786b302f1039607889150a7e10346b689f505fa06341818919168203945a2430380c601f47ff81970212193a0c6c2c5059e24c2072cd1b01e235b46808aed01ca06340c78f2a831b0bf47ff8a41102e03c46b688b909a214fc2068033126a351c16285231c4a1e3c5a18c9319f2193c05b8109031a0c0c1c5830f1a0e22646fb80fb1ec1193e7ff86398596066a072ca41102e22e420680f11ada27d417e803301ca12446ec8639001e179c0b78dbc8c73124452091810fda172e13c861c86070f6c1a8836f1d8103c6078830318ea28846b4438f82d23182078c44d00661acc2258a0301e21d4c32788e30896172c50c80f11412148c226803301ea1e3c16484d11ad2100c4688b43192609945a38d2719f21d4c17e88150876179c00780b7071e18e43af8891031625cc03980671ead28263a982fd11c610ec2f385e3001e047c36881bd01361e640f98d72887710ec01948e38066204413c861d236631ba13cc5e3235609e2327c9111efe11340788753122209c409e8a410896280c29f8403006603d4164839b168e349c0c5806304f21872138cdd9100503c6225844d08060bf4019807d059e133c1818271117231d452088e3122214fc40b8a091efe03d4501858501ca2d1c6ec8d27031604bc6bd87ed0c3a460431d40e5827a14fc26782cf00fa16145a08b45168e346c67e8d271bd20f7c1f0818b0622194c07880e50c9e2b446fb837b10fe36fc4ef87c50f960ef439d892703562cc2504c5e7015609e23f4c93f0e12278213cc7ed18f2187a138c3030896133c22682cf00fa100c17e80330fd235a449a8a210a7e16145a38d270b9628242f385e3001e02ac3f686d10c3e1bdc37785b9102a0e3c31c88910ebe09e40c5850901be03d41384a09889a0c0c3f6861d0c2a460404d8fed0da21f5434a45cb8066203c2f287ed0877187404d85ca8607124422642fd85fa02fc181849102290c0e01982fd060610ec2264303922a0c0c52047558d0a1a243aa49c9899e161a470c51918b91ee6269858485fb02fc10a82fd092210923aac2a509520aa22dec2a5055216ee25481f08ad311446da4425801233d47218d3a85fb085405f87b9001600240fc82fd0a8210dc05084251c86114c0cb868912290d06478834085fb1ee42f1800b05fa2a5c4708c2885fb02fc0fc82c1042a1ee42f285e300160024019867513ea063c50d80a10e821e0c45885210d66390c2298caf032e0cf4203853d1a6604bc16b82fd006a2d0c5a08b49102a187c73e8cf91ab234344398755075626cc7bd87f50da60dc43b189c88097074403583110292012a10ac0bf0f7217942128cf50b7615a4220821508a516ee2dd8c750b7a35a22ddc42519ea1ee42f188e10c3e02fc2dd8a9102c628dc504851f0e520b1c01980ff00221d5426986d31ada100c22084530b0e264c5a18b45116239f467c8d0113d60d36745834c9523109467a8163146e1ee42f188e10c3e1ca42dd80bf0da21b4c5144a3788aa066a514c9f5006628cc4c98a1f91e228a24c9c4d30a3e0b1c07f8785080e3a145a18b451692324c73e89eb1a1a098413287f51d2e068c3db85d10d9a302455d88dd115e22744978e0d12d5237684f8eef047516f64fa80bf0b76) (q (ReplayFast.packedGroup 6 0x2e2437e85db108610c46128d8b172d210e2a78df707c2296c421499381ea0ac407080f301da00cc4358a0b04b21d9c3548429037e037c01b813708ea243c44f8d510d3a1d4c3ff8b890bc6027c007868f02d6034c2a78df707820f8416b8b0b15da0d5204fc5b7013e186a34ec033141621ac26a81d11c4e264c6118c41189e3eec34e8aa9155a2bbc1ab831919522dc45c589c58c5a1ae234ec4d51f76389c0e8820b040a095c12681a30b521a745de895722d2276c3e289a397161e8a4c9c57515e608141ab835903460c644afc2f309ff2b7c4064475806e00cc505886b01be22e4464890908ea247426e800f0b6e106c26a81d109fe25a460c8c2319f215d44da882b84ae081227fc9d3138a27444d782911b66310226ec16b1bb911d601988c1141621ac4068ca915be2dc431684dd0d8e1b2484e8c41187636cc57989eb08ea0c54022882b05220a244e8822d09fd20ae505854713a613fe6c684cb038d137601988c11952282c06f84dd159a30ec8598b8b0f960774148828b139a094c4d944dd806623044068adf10d62bb423a8049008a13743e2822f0d722b2c14544dd806623046548b8b1c1a1bf43e58b3917121ca41c3cd510ffd0cfe1c58b8a84b31aec019425188620e1c2b5422396b637dc56a8474837f1d9c07a80ed01e6037c12c825104aa088c0df84dd09fe10c419f855f0eae381219fc4ff006a145c2948033085207440328137056227e443584d50d3a081458a8dbf155a2a9c56a8bfb15de35641d982890516275c48741c790d632fc4b44035867e071c01a44ff806610a40e88065026e0ac4188882b09fe153c4648579a2b20a2227fc0330d76051a26ec22301be03d407980ed0ece096412881bf03a2019409b803704aa00cc15884ff0af21aec31c882b12be12d426e8205154e3564144828b0a9e1eb47e5879b17121e542f1893717ca39ac479495f8886165a415c1d113ea241c3ab85290a9e23241448acf159a29645868d01189a0f84102820706361cec4af8731177a276a2bcc443220d13fe0798443044603d401b84ff006506fe01b8033037e100c21484ff882e441a0dfc037037e110c88383bf8886138c2cb87570b1e00cc35d875301660894254857909fe0efa0dfc1bf071b18e47c341bf80ce04dc01b8033056227d448387570a2e14a4435869d162a36fc56a8b4f071a0dbc4158acf037e0bfc18883dd14b62c2c6008aed0766243a0dfc43107120e1c00789170b1e14bc7568289037e073c6338df49057019c0198bfb15de1aec3a983b3121e23241c48d7d1f490ece44f889308ea0c646ef438d806621ac3ab890713ea019c1c68acf10562bbc44f83bf08ea0c44218438d826e019c1d9803310d61d5c4838289071a011c022889f112611d46ef890915e624f442143b38eae153c1d9438d826e1d5c34e803310d6241c0338289051e077402287c5197e0e3403a8354871b1eb43ab890713ea2bac5768cf917f226b44e5838c905700cc4358acb159e2b3467c8bfb13d61aec48788bb118223246ef8431123a15ac4d682d7138a20ac4b386d70b551a760ed8315097e15344a08b2308fb2964144422384a21d9c07a80ed01e6038415880df1752328457a8223006a145c2c8847d0d3a0eca4b2c43109c60bd4756858e8d3b00d40198417027a152417f869d161e346c5868a5917ea312c144849509361eb428386bb071a2c7c4d1899f13b61d5a34ec54909060f7c187849709320e0c22184e3051221fc2cb8a5913ea1d5c62689da88fb03840768ca101be03d40798767044600d42c8851717522bd412880330562074c23e8417027a15241448acf161a120c187850788860efa241c3d907c221f41c1447d81be03cc11183b388620efa111c0df01ea03cc3b380e101da32844b2825504a2071c1118590871b00cc35d8b1f13ea35c2111c0330d76088a17fc0331192232c3ab8f8684470ac41c6836f0066088c237838709fe105c09e854905fe3794221830f07b22c3c52c8289092a073c0e987ad0ea62a5c58f858d04490bfe2a4836f00660b5c1d9858f096a0bfc271830f10d60f64800835285ff152401981d305122b3c5668b0d1a020f7c10288b91196018c7b5422380660ac4235869d0852141c2188de505ae0bfc241847d001e088c4c9807d097a08145568aef10d60d624c9c0930ea6089a111c1d30ea6073c0e980930445141e019842906de0ac409e83950a920c3c44783d90cd2199c5878b890f2a16dc52c8747001e0a240e781d3012640da1c6c36f0066034c1c480db071a105c09e854908de1a7418783d9161e296414787ad0d762c7c334875717121f3465241c78f36241c4df89bb0a0e11bc2428de5038e10c24b2c48b0b221e6c483833f11c726ec01a81c7838e319201ac9070f3626fc1df83c1006a110a2c8c5170a522c7219fc4310f36241c6f289bf0b2200d619f80351c792346287851b163920de41b803d148922b6449919e912310bc194910690eb10bc5e94495851e1254145484190ea413223ac35706aa11d4179476781ea1af40194751908201246e24707942a00ca2a2c68d0bce178c33386690b6e1514007469d8886315226bc3e107be0c3c18884d70e9e445414441af84ca0984117822b045a0ef40d881af1b7e37dc2a483e08c4f069439d86268cf323bc5168caa8c731aa434e80328b77) (ReplayFast.packedGroup 6 0xff42a683148dcb242401943158066282c15883fd13b2371c2a3893d00ca074418a447d81ea037c0798767006a012c0518c5688eb2144654440983a20a420c4c89f10ba282c0c48a4e862b20346548d8d171613340d1822f1c4109fe2a3822d08fa3ef213ec27d03a219ac3bd8d44814718e406f80f301ea1d9c01a804b0886315401980e101da06fc23a827f014623242a789f904b204f420b82b11f0e3f2c6a8876f17121e5437e87470bc624dc5f28e6b062a227c4498809123e069439d84090b321b9459a8b09187e440c421c3df07c20e0c57a8bbf063e2ea2404c0331126227c464854f13f220ac52d880907c2011433589c50f8a311c1fe482b9846313c1fe87c51716383456e89db05de265c4bc8fd9098225a2404c54f1b66296c148828907be1f141168dd0862b1d9c07a80df01e600d402580e101da06fc12c8fcb17121bf43b784751f0e00cc13f80a31192153c4fc813d082e0ac44878bf7062a33e4032909d115a271213fc47501ea1d9c06f80f3006a012c05180f50066243413f47dd8f960754363c9e1071b3d9c148427f81ea00cc464854f01be03cc3b3803513f211d409e80ed01c20ac413f86c70d9624fc3e589e1189e36cc148866b071909fe07a803310ba2144464854f01be03cc3b3803513f211d407080ed037e012c12c813d082e110c15887dd155e29644158809213a310452d83e1061a061c13f8c2a905703d4019854f01be03cc3b3803513f211d407080ed037e04f41588c4719f2141c3b787031c752026019885d10a2393c4fc83fd13b61f343e2895b12ba3e1c1de8e4500ca2b423eecc4d187e427472789af12aa276a13fca590e0609fc3e58ed68e071dec129878d0cd60a2213fcaaf158a141c61a8cfd0e06069439d825f04fe422a381ce4f07fa276c3e2895b12ba3912283d09d0fb911d607a876701be03cc01a804b04b211d431c84af9f9635445c487fb0bc6185430e865b0142034c652447581ea1d9c06f80f3006a012c28344099b32199c3198814862b30046d9857517ee33e484e90b30cd60a2418a824d0982081218acc011b662fdc67c82890522094c3e58d06828b110c61540358f36241c4718034809703d40198429037e1d9c07680f301c20ac44358a0b028a1d5c18a847500fa135420484af027a18e435d804b121e227c6fb835720062ba457885430a92346c55783dd07062bd45d4846703a20f2e0d1820480971f6c505886b09aa389c48488c500960d641ab884d04460b8418883cb07aa2474472800719422b446068b1d0e062aa45538cf9165235644da875d051207541de470389aa0e2c4eb894b12fe25a44f58b2a809713545758af115de33e45578c1f0716012c48e8f0d136a1ca43b787fc809720346548a4916c2176402544af8abe10c43ab86390fb623fc6dc8bd50e0612bc425833a8e0710c42af88ff0eae1c0a204c4d500fa1d5c6008af30c720d5c18684090862157c47f870399aa3cd452a8d7d1321102615884d500fa30042ba838b151e18e457983570ea20d645fb8cf917fe389c09e804b062637dc20482e3123a1dec4da44758eae0e3218ac767028a1d5c07a831509aa0e3218ac0f50066224c4398767028a1d5c505886b085203cc18a8c41187a2bcc5fd890f0c72061c45c88bf06ae157c66a830d14aa264218ac0f50066224c50581bf062a1dec4bd89b2862b06fc07a80331416224c84e880b028a21ac214831508c224844d7887b121e2fe44f590ed12d21c0c5c58c1312950c5607a8033112620243b38145141621ac21480ed01e60ac423a86fd171220ac4878c010aea2bcc18a902e90571d5c019886b117222f445f87db1f0e157c03e87311b720e2c49d8aaf184225ba23ac1bf01ea00cc5058893213a20243b381450eae21ac21480ed01e603841588b8b077a2b7456882f300ce0d645788aed155e2fe431c890f1f0e21040e8882a828b03d40198a0b10d610a40df80ed01e60384158884317ee30045fa8cf91b662bcc67e81451012224c4ba88bb213a42cc4d789210d3a24fc4ac83bd109e11d234ec9d913b61f2c4d1447586ae0d641798ad51d8a38d468f8547026e01147814315856201f426a89d706b22b6c17941459086300452d8af30aea2fdc67c80f50066282c4358429037e1d9c07680f301c20ac406f81870c721aec0c08a09028a1354713838b06ae271423a81d1062a1a74102889f04ae293a4e2cba914922db44e286cc9413282c2a788c907be0f841888df71752227c48e8af5135e25e41c1414594122a5c31a84dd028a23da4ebc4d51c4e275a504cfc51327178c5c48fce870f18742f18b89070d210e07a8033141621ac21489d31326019c03e884293a7224c45d890e932703d401986a9141621ac21481bf01da03841588993175229246508ad116da18b442184d51c4e274c40688c1127a243c5048fbb12d20ef44cb89210f8a1ae43d18c4713bd282660c8c230d7215d44ebc38b0779274e07a8033141621ac15884d51c4e03b4070800715c22b44214889f123a243c0c088c9139a2b3461d90b3136a26bc1de82531396075414549cd95da27ac1ab80dd12d1210e07a803310d6282c12c87670d5210a406f8843113e243c45c88c909ba2a5c7b548438ece03d407080f301da00cc43582590ea61aa40038b5d149210a406f880d118224f46a881810ffe))) (q (ReplayFast.packedGroup 6 0x9640198a1708560ac40518ad1006e03542c385850a4615043cd8a1d066103563a9803308560ac426880b301aa337c29e842f220d03563cd861f0cd216dc00780d901b6035464541878ea600cc50b842b05622d2c31c818709a202cc1c341878b0e161429185410f3628747fe417f81ea00cc0258a17085603b407082b109a605fc60085751696028c2c38ad104aa01940c0c1d1040905fe0c3804b09a6037c07a876704b200cc50b842b056205fc5a586390b0e148c100417f8096134c06f80f501c203cc076876704b200cc50b842b0562310431c818102fe242448582010a46389c13e85870f5a1f6c5a0854121663564335829084fb2c7c2698033142e148c5188587168a2bb413e828511721dbc5c48841136a178c48e8be51722088c5f688de84fb22e4019883d118a0d5c26e80a11ed505fe06f80f501c203b43b3804b030218e46208c2309a609640198a1708560ac413f817f10a2354458f82010a46161c5a18b4119263564145876f17121fec2f1827d0a6608b4144825f039e07ec393427d81be03d407080f301da1d9c025825905162e242f1876f0562134c0198a17085608042918587168a34041c58aed1682346c5a18c931aa22c7c51888511c4e202c13e884311fe2f941ab8319107e0c5c6a2822f1a6109f63b380f501be012c1458b890bc61dbc10085231aa200cc21580ed01c20ac429e853911fe09f45f2820506ae093418c8d4485173544142c7ed0ffd09fe019885d121e227c100417f89a600cc50b817f1952377c65080a303a22d045a28d591a02081412681a30512095e29985391b7d05fe0198a1701be05fc4878893040335443cd8ff90e8e1ffa0bfc4d30066285c06f886b121a05fc0a38a1d0a46161c5a28d011f961dbc4da89b312c225f47ac417f806621ac06f80331aa23f2c58f8a310f35028e87e89b721f5012e3b380f501e6037c01a804b014622440bf84e3088625942b5910d06c906fe3bd878d171505fe3b3847d0eae03d407980df006a012c07680e10562080437e893f0f961cc40ea8b8902fe328409b806504ae2b34148828b0a9a09341e58aa7037e2cda12bc6fd17122ce40dfc5d50ba63f2a0bfc20103aa1cc43b3847d0eae1f2c49f80f50066037c0798035141606fc07680e1056205fc5658acd14b233e468089eb1672313413f8209071625ac4b78257123a22b441b427f899a1c0c3d190aa82ff08040ea87310ece11f43ab87cb01ea00cc06f80f3006a282c02580a31122110c158827f04a6095c145828d025e04fc0bf852f0a8e1e8c054887507ee1c0c4908c9711ee0e2470482f90d4509fe10081d50e621d9c23e87570f9624fc36580f50066037c0798035141606fc1588321049a08b4381820915522abc67c8c21115a25ac854891d08e908063b3847d0eae03d401980df01e600d450580a3009606fc07680e104fe1b243c6891f034a1cec1428add040207440e982ed115a26c44da8979113e1c0c58e8ca905de21445398c1921510bb639d81a50562310461f8ac70aea2cd412f822d11ca0f2c381847b10521b92100c73b034a1e3401982b105da019418a8c41158e15d41008208862b1cec48f8033141626c44da8979113e1c0c372917d04110bb639d81a5123e1e3450582071552324c67c825f115a26d4116889f0e0632a44288e26850b110c6508037220d09fe176876708fa1d5c07680e1056209fc3e2822f050a328409b81d105150a1606f80f501e61d9c01a847d0eae09fc4bb822f0f8a0c541768033141606fc07680e105620c840e881d317522db4142828f0a8e1e8c13e8921158a30fc4d8428592ee08bc3e28033027e212c1428c4713be22ec460862d19522e1461a912486431d9c23e8757037e0ac4146828b0a8e1e8c0bf87030346388213fc31505da1d9c23e87570146037c07a80f3006a012c0df803301da0384158866b17160ef41da8ad100ca202413f8c41158e15d412f8205045a1c0a13fc3bd15a22e2c57c8add0cd6282c456838104fe1c0c1028aaf064215343d18d07197e227c1778a70901309340d187a305111c0e26084cd16390c862ba8aaf141622b43818d07136a26cc4a084c1164624741908e4e8e07282c44f8ca911822144415431585da1d9c23e875701ea00cc06f80f3006a282c02581bf01da0384158877b04a6095c3358b8b077a2b741da8ad10e060a2c032854d139e151c3d18cbf099a08145548cf914e626bc44f82ee85db1d9c23e875701ea00cc06f80f3006a282c051804b037e03b407082b115962b3467c8d011012212c18a87c50cd60ef41768ad1112625d44568065135e095c10389630409212e67c8033027e04dc1da89c5077a1dec456431581ea038407681bf01be03cc3b38035101229646268acd1a022b2c67c847d0eae00cc50580a300960ac418a866b077a0bb45688893117625d4456806513b226bc12b8957040d20265668d01159633e46498db30066282c158878d123e069439d909d1666097c44f86e5040e074c1e546e580fe01946c185ac8797081c84481d111c90bb65668d01056219ac5c58d1f077a2be45a78ad10702019413f82ed163a13341e542ed95ba2b346808a59006611842a6894109822c8c19082ed1eb232a43a1889f123a21742d58b98862b29646268acb19f21d5c019803514161b244bb877b21661ae445691250dca) (q (ReplayFast.packedGroup 6 0x308c60f8c9316962fec3dc890f08863acc12d899f120e1b12125c9ff1192105c5448d27151a2bb44f58b4717fe1ee4125832300fa13544358359121e208c5df8ca9101a2fa45c58d8d116e1cec876424b907220fc69889db0f36241c12543498b06161487e84f108e62c72149c83903a2074c65090c710c232a2088c1a50346297a077c6330cc503b61f083df1492210c02284f70511000e4ff80ed0f5a000c15e82b1056e000435e88c9082e04f41c886bb0c721ad47d9847d0faa1b4436985b30a72153c6008bf51b66296c67e83df07c2277c4f08977093224fc70e881b052503b635d86bd00060adc3a982b10ffe1ad43ce40038d7a1aec31c86b501da1e74001806300e20e4419086cf037a3d145f1400381da0d3c50386b51192105c2a7813d01de04440c58a851a4e2d1c2c18521000504462a788c90d6a0d3c50380ed01de1af43ce86390d76037c08843218c720e442a6411194623ff2001c5110a3a281c00188c90a9e356468d8cfd07be0f840888585168e2fec1908ab71b7e125c18a828904731f1411c4321800600045718af70706202c43f89d313b612641904111800600042478dbf15c62bdc1c1880b09a20c8a077c001082e04f4088818b01de05fa088ca851a4e2a3468d8b4717fe0f7c1f085850b06123c23984f11b7e2c545718b3d0a5a0e7c487883906920c8a076c34f140e1ad431c86bb00061af446484170a9e04f40768111070e0d940c58a851a4e2a3468d8b4717fe0f7c1f085850b064104487848f08e6143c43c8e00871b2bdc1c143658d7a1ad408886390d761e6c1b243878f3603b4000838706ca062a1c3ca851a4e346c5a383e10b0a160c41c848f069211cc2878dfb06450d96031807300e23dac7f08bc6822303b41a78a070d6a18e435d800300221af446484170a9e04f4291822116862d045a38c931cfa346c67e8d2717f639941ef818b00c601cc0388017002a0e4412d826509ee1e341b2890d0bda2f1c1d8811113250d9648789d3114e26741c189df15ea1f2c597434f8d7a232420b813d070e27d4483848501da18b41a7889f121e3004547818b0032005c7eb434f8d7a0d3c1c8848501da0e1c48386b50c721aec46484170a9e04f41b2818b00c601cc2718225039e12bc3ff83810f5a0e32257c073082e12ba1c0c7ff0a663bca1b2c34f0c5a121435e8387120e27d400180011192105c2a7813d150a2a346ac8d1b17fe0f7c1f0890f13a6229c0a28bbf101a2bd41c1846508c629843e58792828b0c3435d831302890d3e316848501da1af41c3890713ea232420b854f027a01c41bd81a103162a145448a8d1ab2346c67e8d0115da27ac5ff83f707be0f841c0834f06ca20fc4ed84f91a6118b624280ed0d7a0e1c48386b50c721aec46484170a9e04f4435885d0d4618b4257c9070ede2e242f18bc70c2a01c478486610a5612bc2218fd08c5b18b43ff46a38d7a1aec3f6462d8ff21f5436885b30a66187c6278063151e062a242c6bd070e241c4fa86b50c721aec46484170a9e04f43ce847d09ba12141f08d1b161a2fd4625890f10ba14cc2eac7ed0a9b3bcc3ff45338da61d346e183fc89bb11f43ce87c512ee1fb44ef87ff189e312c3ea8db317f61b44147890f0b6608a4435861f012a39a413a44858d7a1aec31c86b5070e241c23e879d13ea000446484170a9e04f42998071090a0f7c5878a8d09b914ce35e86b50f3a18e435d88c9082e153c09e83910ffe1eb43ea83150da21b4c2d985330a73243c43580b30c3d14ce6008bf51b6633f414887e91c39121635e86bb0c721ad41c3890708fa1e744fa88c9082e153c09e807106f612144878c01151e13760c580df051512163ce828b10ba20e403880011192105c06f812503160dd45428a891bbe33f468083bd035211d223ec79d114e0494145447586ca21ac1918ae117222cb443f873b13b6257410643878c721aec35e8f7f0c721af435a8f8700e2232420b854f027a03b40c58a8515122a346ac8d1b19fa2ffc1ef83e107ee27ac5768d01034223242a789ff06f60e041c343f7845e1f14147438793fe06841b288c9069e20e441f89e113b61eb44b984f91a621e6c3fe89b90e52246c4b3438190ba243c410882314710dee49f87dc869f06841b2800300020d3c43584d5121e08341ac88790e760b8a1b2c48f092e08121a7c32315c22e44596837b0e76422458b432190d60c8a18ac499092e1b1a176c9e104fb33f45fa41878a0a061a100c205041a1cec335417f8096037c3d3820102fe3a9c1e0417f8f4e09f40bf89bc84fb1e9c7ce420180961e9c06f8201049203643344259890a24e2100c04b0f4e037c13a4189902243220c3c0d7049105fe4178c7f1b2d03561a7862e813f38d45338088809703d4019804b0856037c07080f301da1d9c0bf80d50c7209640c38c411682346c5a187530312027c004800d0bd9027e5d48af51aa21d4c0198a1704021dbc3cd8b890a461bf42f1809f001e18d434786670d1a04bc0b585b5117214f447983df115a27141c1891f2205062607a8033009610ac06f80e101e603b43b3817f01aa18e412c8d51030e31045a08d1b1ab21d4c50b82b1006e04dc100876f0f362e2429186fd0bc6027c00786350d1e199c346816b0b6a22e429e83e1063623cc02288ad03120a24116884284033f246bc8f6a81ab) (ReplayFast.packedGroup 6 0xc35e88c9082e153c09e875302fe07f455e8bf516822a1431c890f0b062cfc48b847d0096096c0c5819f00c6089a0fec54f1ab2346c14787cb09ad05fe3a98417027a02cc0bf81fd150a349c6ac8b470512160c0e784e3044907f620b813d0316012c31c879d064202245f1417f813e00ec01c8578814700d400286b513fe000c35e88c9082e153c09e817f07c22c3c68d86bb0c720e445468bf51682243c43c81fd049602cc04f8f6b006e08e40518b3f114e30741df41fd90f2246459f88a708fa0e0c0258af50316019c5d4417f806a001435a89ff00061af446484170a9e04f40bf837510f221fc4878bf718022fd45fc8cf91b66296c5a58cfd13d618e44ed89df093224fc3e286bb03fa0c4426b891914922cfc36690ed197e1b544d641fd816602245e3417f806a001435a89ff00061af446484170a9e05fc01d8ca115f20e0c35d803b14922d64650809f061e37dc1a38b1d114624944878fd517f216ac4f586d712e105fe20b813d020a05fc25a824b18022a3c0c5804b0d760e440fe427f837a089a125c417027a18e448786bb072202cc7b5827f03162a146938d1b168e08e40518b3f114e227c42140a3a0820e3405142398f3a3f6c3ff417f882e04f411c8c010c72243c35d817f0496062c13fc0df009609663ce8fca84972a146938d1b168e210c2c288a7167d05fe451889f02fe27a47d94239882e04f45478b4b0316161402586bb0722138c0fec79d0166089c0de8320820b0c441878df719422b446df8af90996092c1c14035800a27fc00188c9082e00d41b88375020a08e40fe807d09aa37dc125d16d11462bb45fc890e847304f42a788c913fe0dec001841710a221741498ca9101a357c650806506363634266824b189e08e45568aa71a4e356413f4239899a081410581ab12b62e2c3e289e084030a2411c829083fb041401a837506e200144ff88c9082e153c09e81fd00ca011418f82591abe08046008a8f1b6609fe0c582890522012c11c4201820a07f418d8045082e27fc46486bb00ca00dc01a8371027a153c1bd80050d6a000c35e8639121e229c1d0879b03163f2c5428a891cd2356468083f704020a2212cc7031952228c4878c0104972a3c2ba8db30496062a0fec105006a0dd41b8813d0a9e23240028003082e328438182590c721aec0fe4259949232844ff837b218e32a44a0831511461f1448786cd17f21cec15641fd9862041401a837506e21ad44ff86bd1192105c09e8807107e07f412c806304fe313c6258a8f17f6062c1d0890e84ff153c13f41fd914e07f44878bfb183d09663818c3113fe23242a7825919fa09fe45989db0f8a261212cc79b1682305c3dc896f120e1ca47b58fdb0ff9041601a8375000a1ad44ff86bd1192105c2a7813d07c2346c5fa8b410f72041448788a70d76049648389ee820b232409e84170a9e0f845878a59161627fc1bd800310d2214442e8b9119522d74650806503a2375c2ec8a56806b00d435e86b500fe0c7201ac0050d6a000c35e88c9082e153c09e8105161e0f8431c8034820b2a3452c818b01be012c3ce8a7704ea074412c40358d7a1ad401a813d0a9e23244ff837b000a000c20b8125150a2a9c0c580df00961aec3ce810514ee29e46cb84dd008a2cbc0cf873b040d049601a813d0a9e23244ff837b000a1ad400186bd082e356467e83490d76062c5438a89151a324c680812517fe09fa092c22909ee0d3c3ce812504e90d3e2a783f7069e0c6c100c11104020f2c38183658e762e2a1a7cca1199e1c0c100427f93fe0dec144828f03a21f1452486cd04fe1e34313427f93fe1e74092847d04fe365c487819f10a211d21a4c0df00961e7453b8275008a0966114828884970a241268204828b1fb47f94035827a153c46489ff06f6001435a80030d7a105c3cd817f0d7600d426987b916822d145a38d591a3634046938bfb07c2062c31c806300ca01f47e58f6b194204947ed8beb07ee1ffc66787290412125c8638807101620e445b890e806b1ad40bf86bb0d7a1e6c002836f120e00d44dd8c1d024a25cc01b824b00c618e40448144849704f42a788c913fe0dec001841703162a145448d591a3633f468083f707c2276c667883f0932080426a90c6828b1e6c0a2806300fa092c7b584430e9a44c412c83ba800b1ad435e88c9082e153c09e8373017a00141f08b0f151a0d22002c0bd06e61ad435e8417027a0014542834983161aec18ec63900c60bbe0448fc48497018c80f41fd8e0632a418e883f163a24844b440898bce30744c94005817a0de4061837d06e6001405b836f0d6a27fc00186bd1192105c2a7813d1ab233f4144828f0fd2125c3e281fd0e9e2cb40448b9110ba092c0f08aa115c60c8c17082ef1fae16642cf841a85df1b4c3cd8320849711c436988171272217449384cd0e7625c46118c1f16962fec3dc890f113e1e6c0a2c907137d02260018005027a153c0618d590512125c35e86b506de0dcc1be8379017a33f414787c503fa1d3c46489ff0fd22cb45d38ad716a2105c4038839062620fc17789db130a092c0f08aa1154629ac0448d27168e0d240a2408983161aec044424b924e1aec266873b035634c42d68c19078e268453941fd892e23244ff87e9082e2a7457081e10496062c03e81ff03ee07f41918839107e276c4b789731832)))) (q (q (ReplayFast.packedGroup 6 0x2945f884cd0b660bec36844cd814a187a264c5b30cb61b442f18690847316cc32d823887cf0f9c243822d130e30b45978929177d07266548ddf171630440e441b58a56324c67c89b5213a26cc8ad89211952377c5238c2f036a261c27d825e895f21ac205890f17ee300467c8a5b22b639ea253c8f30d06170c333449990a632a224bc445032d123e222819c890b12dc18785851d920d4a23ec76b04c111d6097819488e7129c19c445191020dcc317444b925e2e2c604443f8c622dc480d41b184ca098411d8d17156a06c459744179dde0dd47fa8dbe87970b641e543f1861e12f4691882c879713248438d2106b10f1e2ba8b0515e620b41aa8311079e40221dfc27f0736319c3688227044a07040f38245048611ba1ddcbcf07d101ce35d80728743211c2fa427f8736319c13f86d0873f203c1e2439b83d21d24112438d85c209ca100c1f904010e1e3ad876904b90d2665b83b0864320344a08d8c857f0e1415ecafb10190ade3ab863907221f6c40142b183f2240a09fc12f027e35ea11ac235057a0adc1588003057e3c2c35d843e857f0af411a82bf0d76240a158c2b7057e319c15e82bf05621d5c7af8804846b0afc15b82b1046a18e40024293800e32845ae8ca90bbe247449f870112cd00163a9829305f60e6c00242938ea60a4a18fc00505f7178c30e4235857a0ac415f82fb0f3a08d400186b50403240c1004235857e08d415b8753057a1d5c3eb880285f708d436782b7057e0c8211ac2b1057e0adc11a42e18f321b4211aca97046a1b4211ccca50da108d63cc81bd1cbd080621f8d6c83fb0b6c2ce8a38835b280c48c40bf88ca0c3c241409f89920b841ac40738d5e00ca038ca030f71005614484f70401000e00180330d5e0052010cca115f100560018349002a104c2078346802b000c05f834900960ac4019854f027a18e400a802113ea24d4481878f0442148c5a18b471926349c732826504c2062c115806301ca111c18f8915178e22e41bd82388043000c31c81fd002b18e405f834900960ac400180330a9e04f400a8b09161e346c6498e7d19f22a345a0818b015a0d1c783807300ce318c3c789f70a5622c46f5909d04ca427c69e401580e2008450180148043153c09e83df06e60dd46f383e10c72000c05f834900960ac40198a83068e29046f483110626457440b880d1cf636340398525035a062c5438e7d0042193452140158a9e04f403883df06e60dd41f08003017e0d2402582b10066147c2c18b4316822d1c6498e7d1ab233f469383f70516062c01d8235126a35b422b801504ca19443c583b1077a005c5684015999e005404f42358a3e160c5a38d2703162d0c67c8e7d19261e3c17d88b1213a099466780150de901c600180bf06920ac4019854f117208d403889c313962a0c28f8583168633e450c837d8f1e22c44d942359172000c05f83490562153c6ac8b41046901c645c80bf06920ac4001854f00e239f45a18235950602b6501823480e302fc158813d0a9e0a3c115829107ee22e4001834900660e1c230852506fa01c40568a8280e307440ea8ccf00960ac45a18b471926349c132818b0f1601c4335437d91aa22e400180bf06920ac4019854f06fa0d1c50185831686286467c878f131d0e1e05f82b1027a153c147822b052222e40018349009600cc1c383471406147c8208b43168e324c693818b00720e3404f801514321e3c132438d856201c44664387817e0ac409e854f051e08ac530829107ee2354467804b000600cc1be807d1e0e07540e881d3199e2334544915d1b1a28e42d2880c86fb04f42a78003017e0ac41a488cf070e235445c863906f90e1e019893505f6240a1bec04b00660df422b8caa86fb1d4c631852b1162200c52183b11de6076c0ef86d305c50de629283b0869f112c6b643498006124205fc00300661acc05f4347920611446b640bf8c7202fa0ffc71b0c3902fe001854f01260af42098f7f13ea24d40ff8919168e349c3f680be85f7104c07b88b10a42284c1d783b100ce01cc1b982dd07e239ea05fc09308260af4019813d017e039407b8a131e0e018c2f682938c3a003417d41ff80063dfc49a89f50126104c15e854f027a0c743dc8b41168e346c69381ff0fda104c019861d00c6062c14980df088e10ec48a82f91172449c2b541ff8a9e000c04984131efe27d415e831d18be02fc49a8033027a179c2f1800f016e07fc0318293235507fe2f385e50a9e104c15e87b9168a27ac6808b411ab22d0c67c8e7d000600cc09e831f01ee22c429082931de20ebc1d8807100ca0b5c5d4833d156a08040e981d503ee07fc683877710390c7e2f385e5088e2454847833c863b1d4c0598bc7062b179c17dc5e300090a4e07b85211a5e062a0feccc101e235b2049c9031efd000e35e8003056e0ac435d86390d6a1e7419085b31c7a39a404985e703f90a2e49f87cb13c1028e4a0848f12dd000e35d86bd0d6a18e420b854f027a232400183df161e2a34051424b8f1a0f1a11cc065199d028e05180630316037c025879d0515028e35e80a31f8907f63ce875317c615320bfc9071efd028e35e86b50bc62e247f08f6a806b2174451890e800b3e7c0f940038d6a1af401a800310d221ac3a980b3178e187c2d9863905f5000e35d80a309e213dc1b8846309de00d400286b513fe) (q (ReplayFast.packedGroup 6 0xf1c11b83eb13fe1f6a1f5c9f500662004505879a878f17646ec83ea846f08dc266808d009a17642f5808b09aa049c019886d00a600dc03188b90c5a15e42ce8d9d102a17d440b83c70c4e0f1429e8585168a2d1c6808aed17f6243c1f88063041a049c019886d0bd618bc23b88930cbb28744f1462f88b20662313c8b911fe15042c28b41168a2d1c67e8d0115da2fec4f089df105a0d5c487883f10ee0c9619283cd949620321e3c4cd011601342ec857900a636742fa88150b3a18b404685eb09aa049c019886d00c622e43138199089210f41e2875710021dbc32d879b0f3a229c29583cb121e03e46588c01079a0f1a313c033024e17ac43688b9023a197432686268af318b411b84cd011a01342ec85eb01161354093803310da018c45c867f1de61f6c36987950cd2037c08e811b055e0f2c2bc864d121e2fdc6008bf5192615d45798cfd07160d6416e862f07fa14ac73289a28c9b00cc453862f920e17f22bcc2af079600cc2a0851f0b0a15e45a18b41168a2d1c0d08c931cfa356467e8d0115da2fec46685bb13c2277c1058357121e09ec41f8877114e09845ad875d17561e42316c4cd024e1d0c0454237899a022c09387ad07d61d0c11b43eb899a014c0268d9d0bb2013c01991950556046c3ce819907d620041e289e6846f1334029804d0f5a367440a859d011a176404580630bea08dc40b85eb09aa049c019886d11720fc40cc862d086614f42c28b41168a2d1c68d8d0117f6082c106890f050e0f7c43c8aed08ef0d5c1ac831308ee007c4af462d806621b445c845911fe1f143e585410b0a2d145a38d0113d62fec106890f112e221c6e643f1806621b408e811b0cba147c4e48b4515da0fc211bc4cd00a601343d68d9d102a167404685d90bd6022c26a8127006621b403188b9046e066408e865d0b42241c4538627921e30045fc8af307e327ac5b142378bb21334045804d0f5a014c6ce85f5102a205c2ce8621011a17ac26a8127006621b401b80631172112421e83c507e21d5c4008b890f361e7437e88a70a56389c1e5890f01f215142e58bf718020f3c1898763192639f45798883046d17d601982b9055e046c3ce8199100210f41e287568bd700cc201841d023a06622e5d1850f9d16b621e8198899b17642668635001e009c014803317b234646758633102a19fc341900f024e16b40cc874309aa112421e83c50eae20043b7879b0f3a20cc50588a70a5641da2d6d00f1af2133431a8ceb1a32133c0198427001e00443198bd90d06403c03188b90f361e7450882c50a46161c5a28b471a022bb45fd835906ae243c4538893102a205c093819908660c4c5ad8ad505e61d0c84344cda01e018c45c8127006619a43b785ad099a32cc67580b70bb22e243cd879d18ce066437e85cb1fe617ac29184030dfa21b445c8a3109a223cc47f89e7102e116487182b320c62d0c5a28b4719262bb44f58bfb06b20d5c182890f06220c4c449822305c6006c73245eb8806049c019886d089210f43ab88a70a56293c69a8e831099133626685d989d2049a266c5ad201e19a43b780631172049c019879517121e6c3ce8ef30dfa35ec39187150b96066440184030bb213342248757089e10f4453852b149e0c3c2a244cda01e06642018033058a16ac05884391e3a229c26685df9a12243a2ecc8690065172e4fa8ff28b5b403c7f745ab8052199a2cec04d00a635ea266c51f0b0641044cc44c988720da2093c127099213342f386890d0a403c33482390ccd15e626789c91a0608322a2c86b09aa33fc487453990fe261a266c4c90a723ffc26685cb1dba1b9c5e4453999ea3cfa266c6d1099235ec77984cd21ba1eb409388b90dfa1f8438986150bd616d480788f70a7232042ac861d014e135415d876f006628143fa8bc115e615d430e80a70822018c10685450adb215477f4545976a33f430e80a7059602dc031856d0a8914e62648d7b0a7215e43b787130c3a029c03180331de61f8450284cd21ba0aec3d6859d0fea2f042ba84d5041916762ac8ef28af3133409388b9099235ec3d68ef321ba1bf43f087130c2a187403180a7059616d447b8033078a20d429c856d016e15143b787e121ba00cc7798a05099a0aec3d68c4d1a1a1f4a2a2c76f0066281415d854517821f4a2a2c54f006628144ef8af308220aec2ac886b09aa151429983591046007c4c0456d8ede00cc50282bb0e6a1fd45e08bb90aea27ac43584d512e21b8c1064539899235ec38985eb0a7115162a78411140a0aec2ac886b09aa243c2998c0117ea2fe42ba8af319fa27ac106835913be25c400f86e3104e2602264c1270c661a0c31a867b0596186465a85cb0b6e16d47e686d0824f13342bc8545024e15b4319863509920b2c34a8cb50b963cba2b6c1270a8a1a442f38539a01e19a2264c5e7201e17943198a2b1029049e2a28579099a14e42ce84c90ada1c4c093459f862237dc524897b0d9916762a286950d26178c31986350da20b2c3738cb48a8b3ffc67a81170b6e1864343867d0a8915e67b58cf5011e0b2c7ff900f0c6a1a442f1860f186d14e608b900f0cbe3ffc74a453383a23492073c3730456039c545452d85ba0eaa07cc0f91ec90d2616d80f906922c9a288c28d049e082227dc22f140113c6117877504c113760d08c8689af2cbc4a28bbe899b) (ReplayFast.packedGroup 6 0x1a4c34a8e81001d08de42f849881db00740ac901c803b049c01983eb10d20072014c11d092d007611b88f911fa20d445c8033003a168407685d900521dbc5c4879b0f3a1bf4453852b121e2fdc67c915b0a0d00a62d885d9005116c611b88fd11f2211c00e85d90b62153c07685a1109222e40198117201e042c08d8fff0116018485681cf03d6319c3688b891fe61b4c3ff87ad0cfe198c37b82a30b1a41041598b41168e356467e8bfb051a442c4878035045e225c70645b182c637642d88cd11af5178635b81268b93113c7f340ed803a3c7c00e85ab023a08dc47e85a1108e23e441a88b90bb216c42e481950f6604bc34180110bc20acc07645e1823a1e743d786648b9308dc423801d023a17640c88ceb0d1e3bcc3ca80288b63058c6ec8d3b0d1e33aa2d5c4491e3d1686019840308163c7a00ec23711fa00cc00e84030822102c08e8fe6809300cc6298e3c803b007408d812700661adc3ce8029846e203c0938e3d0cd21a0c33f81950ffe00a437485c88087229c2908d0b121d007611b88f911fa20d445c812700660074024853f058a147c2c18b41168e346c67e8bfb121e228c44b8b9116ba010c2bbc033058a14fc28f8583168e2fec4878897114620345258b5b169e2d144f58b651a022d0468d874309a642844b7897112821b84306808300da0c8c524837307b5012600e85d9046e23e447e88b9024e0124253890713c5129e019852b114e243c5fb8bf517f239f467e89eb213e105c2958033114e33e4859854f0e860a2c84e83bd17162dbc381862b069642a220bc52b045a0dc478940498bb2007411b884711f223f445c81270066058c6ec868f1af618843a180470a56229c4878bf717f233e41a589eb2166427474e84d51a32105a023c79b120e200200ec11d003a0abc162816305c900760938743094e04742ec823711f223f441a88b9024e00cc2bb82e50a7e011c274852316862d045a28b47192633e468d8cfd1a022d945fd890f13a6227c5ad8bbf19522d3c5d78b61008618342cc8e3d0ede2e2437e908b003a16c437086c9034a26c43e88487040e25e4143822b1085007600e8f608087010c2f087050e162782021c04900860f82023c0330f3638f426987b91c5616645a28b47034a068c6808b6513d62fec105860d1f76323448780470bc2207c5e54577823a176411b88f911fa20d445c812f02c63ffc34180110aee03b6076879b0cd103b62a7803309d2148c5a18b41168e324c6ac8d1b17f60f7c48789d3113e20340768669045602f43b782608aef1a0c7ff811d089216ac0ce44e98a7e3892253c11d046e21240938063010611141b4819705ee3ffa172c449033108de2ec823705ca3ebc0b18dd9032a042c8bf84a7046e0b947d78163032a047428f900f15ce100c6ec85a107d622e4093803303ca01740f682c51b3a2e243ff872910d2134c2c38b45168e34045fd8577121e10e445383c51439129e1728163046e00cc5738195087a403c2ec8dd90af216841e2858b13523672172c12709d20b921f8c3e107be0c4c87542e585ca08dc01985f5082e0fc411b82e50bea105c093803310d20fac45c85fd033a1ecc0ca8449087a04bc34186690ede2e243cd86fd0a56229c58884a68bfb08dc17285f5082e049c019886907d622e406f8117201e04747ff80370336193421e890f17ee2fd473e8cf919fa15e41e2854f051621cc2fe89070a560ec484e909f0cbb0b6c4e245798fb61d5c2d04417889e0674807901102390fc620e8411023a18ba172c5d9046e0b943cd857905ca17d41f883eb1172049c01980df023a105c303c4210566147c2a08583168e2fec436890f112e2d0c73e85bb168a27ac5768b4119fa324c14584d10c0e1f143168e0d1b9a25a430488eb089518b639b8c8f0dba189e37182648c0f1084159851f0a82160c5a38bfb10da243c44b8b431cfa16ec5a289eb168233f464989df1bc611d46ef8d0f185e1cdc4c28c8f0dba144a20bc5f505660fac08e851f07e2150401984210b062d1c5fd8b4119fa2d0c73e8c93022e037c172879b1172049c20b83c5102203bc2e486d30dd200d43ff87ad0bf7277c6878475845e1d74130441785660fac08e851f0a8200cc2108583168e2fec5a289eb1a022d0c649900f006e045c7ff80df1172049c47b8439102e42b4434874309a6243c850897112de225c49e8ddf1952301c650822b065e096c0d18c8485cb17d415983f107d608dc45c81270066148c23a80df201e047401b8421114e08845a18b471692324c73e8bfb0762243c16b886d0c0e17ec172832909910b96429885f114e0ec41d7909f07f232a4650801f05ca099420b81bf0f96077c4a4871088eb0fc42a083eb046e22e409380330566148c313862d10da109c1108b41168e346c5fd890f13a6227c3178475168518be0b28433032d11d66498127006608dc45c83c5102218cc64086670ede1e545c485c90dfa004423a81af87c20f7c1898df71bbe02f40d7462d846e00cc6578445078a065c444906f1ffd189e1f883eb1172049c0198421114e08845a38bfb10d2243a1f8c127006621a42fa865d006623fc20a83eb046e22e41f885df099917d611b811b0f3a15e60ca86830cd1133629e84150566337a1f8c033114e04743d984a703290fae38383c793ea00cc50589ff0f361a7a11bc0330bb2))) (q (q (ReplayFast.packedGroup 6 0x22fc449890e81c7011c02e80dd024e00cc00a886d003a282c080812f02c63ffc0ac81650022076c29588a701de3e1c17f87570a9e12bc3b780e281df03bc0ba8e2e83b73ffc224908082eb1d5c7f98ee50e2a18cc2d040ef8066282c0774101808e00cc5058015024e017406e886d003a0b940cc81951e2e14ac453843d0c6618d467584d50e86040434a8053074e35e4007876f1712009c65885ef1236373a080c03314161f6c6ec80ef9192129a06ec015006610440b285ea808f01743cd80dd008e241c7798bfd1fe5038e071866881bb1e6c06e80e7858a0acc8d240dd802a00cc213879b00ba049c436801d142e134464086691c7a18d41d380e301061d0c06e86951e423bcc6ec8541035a16fc0ba40dd802a13440198127142e109c436801d02c63ffc0b285c302ea418a045c195011635e2036c709051d0176036801d201e045c7ff810b01ce0acc08e851f002a00cc20e803701be049c4368a1709a2161c5a18b41168a324c73e8d5919fa2bb44f5862d0b760174077854107ae181c46488c1117632a44068aa31716292c3e2822f08ea0a344ee849b03c20374041835681df1f6c11b405d80ba00cc093806d01be005450b811d0a3e107400e900f022e3ffc08580e7056613442c38b4513d62d0c649862d168e2fec73e886d114e399448783af076221f416b80ef0fb63c8434983eb0be20e9c32f86d107a61ffa077c033142e28c474e87291fe50176019812700da037c00a8a17023a147c20e801d201e045c7ff810b01ce0acc2688587168a27ac5a18c930c5a21b443988110c660fac3488ef30fb6014c02e879501de39945188e731d3903be439851f0066107450b82b309a2161c5a18e7d0b762d144f58c930c5a340430380ef11821ba437b8ddf043e301c3a18083210e24bc647406d803a045c7ff810b201e0f1c2bc80e7020201b421e854f0066232400a811d083a403c01b80df0a56229c69a8bf717ea39f467c8cfd213e0fe41d8909d05161972036c79b008e241c0368ef2836b1bac4df4101803a403c08b8fff0216039c2bc83c7002a00cc08e841d024e21b4856819b00a6014434886950c66197c7798ea91192129c483806d937e1bac7f94015802a113c03681db0b924044807406d802a046c2e44015806617840ed8127006600543ed80ed10d2285c68c82370282105429088a700da046c3ce8faf0f661ffc29e80110e52105c236857f036a2d0c5a28b47123a39f44f58bfb12de243c41d88bf020220341b98adf05e20eaa080c033117e231480d880d14fa2b7c08082f1076111b625a84d308d906d650b81b4882f285c2638921036b15fc2798c8c80db00543ed80ed1a3205040ed806d0369076e08e84451fcd06d600e816301ce403c0ca414182ca10e40cd406d802a1f6c0768d19082e08dc01984210b62337c5a289eb1a022d0468d8d59168633e473e8c93092e229c28f8a17024e427c45f88c5028204bc7ff801100da14540ed84bb098e17640da83711b7e36346ef8c330beb24748ad89af0eba261a0dac42119be2d0468d8d59168639f4453851f142e0ebc1ec8045052218dc3b28253036917661e790c707b1076e46288bf114e108466f8b431cfa147c84f8b4513d6285c65c81db1489145667c909d0e521cb43ff876f136606d427d8763051d076e46288bf142e147c453842119be2d0c67c909d168a27ac5a08d591cfa21a4646896f197224844068ddf15be0bc41d583711b7e34e40ed8515045e18da036ca170e86134c65c901b194201b40e8820a828300cc24b88c50fb608dc453851f0842105c50b801d024e065434980df201e197c73280370ffe05043948c6709a642822d8c0150fb603b468c801d0aee06540cd900f087214f4073457782c614f40b2449780661f6c11b88a70a3e108420b8a17024e21a400e890f00862fdc600852f19f22d2c2c384b509a6387c11b876f171240d43fd89b3044a25cc39289f2882f007415982c5208a469432f8d3a846f28743cd8800802b00740198a07002a037c08b900f0216047408d8fff0842404428f8439119214fc07382b320822d0c5a08b47192639f467e8bfb046e1a543d68ef313be1b4c20b4237802a046c08e8033140e403c8088439003a042c08b8fff01ce41045a38bfb168233f45a18e7d19260acc29f88c90a3e108406f85f10da21b4c11b87ad13be105e23a831b806a343a11bc015201e17c45c485cd023604740198a07202210e400e810b022e3ffc0739041168a27ac09387ff0e52319c43484d31e7a125a073cf111bb201748bf401581ce065400a816281cf3f9c00e81911a32028e31a8f16802b3f9c00e81950f66004400a85770b41005609784390a7e00cc46484450806281c09386210d02039c3ff872918ce0ae443484d306f61ee45a08b45168e356468d89eb17f60f841ef896f006a028c1b98375107e20348638751092e2aec022801481cf10e429f8033119211142018a070ede2e243cd879d20b61bf45e188a705662d0c5a0804301ce33e420b834b1a36217c42989b513663fd411b83e11c9e3284496831b1b7d168688d8e4b0d1915de0ca8fe70872111420181270cfa1a1c2d0879d0ffe15dc63345a18cd200cc50382b30a7e23243cd8869008515de3ff86650e2a409224cc7432151125e0198869140e100c2228439119215da1f5c01d01da) (ReplayFast.packedGroup 6 0xf1c633829b100519765c487fe84270f1c1098ef71bb2319c14e86390383055468a8ceb0382087a109c213078e1ffc1c6c3c718cd084e10985530b8e07a41e3838d0cba240c3fd864c871b0f1c0f48b890aa605540b18ceb071a381434d8902871b0e3432ec59304330864401438d8b1a1fec11342138aa6171c0f4865d078e154c2e382130ffd08461e38553047e1a8c6d082a903d20b841c682750422084c02a46a39dee1f640de838c872f0c3c4a0854b072e2132350cf3706ad1a5e0b988f11f5119ee0f48f9b0cf51a2645c88c91be11a1645888a70065091604e8a97048a1a0e057804d055519fe33e8c67120e200a33ec9071dee319c3cb8804804300841c241778da2319c0bb467b83ca447a32ec6f30da1193635a86391712368a31bc86b207518b63a28d1f173d18ae2e382ab01a2091a088c51304c209941178110849309cc72f824880730824106803903c514c61b8853107bd18a60f481e50f4a390c7cc4525862621641ab44c385a627221fdc525098610642c383fb00d918362208cab11de1eec4784607889a3caa078cd6d01e2111a18dc9ff063517f65c086c28be32dfc36145ef96f21b0a2f5cb7d0d85178600a86970065124635e84908bb3148c4a845a990d62c421d9c9f70b510a4e4fb8292800300041d945d3929a24d22e7c4051e65071e50581c68a0f27dc28345c393ee239a2dfc40522d91216206848487e310141f840439422010a2ddc9f7215116c63bd8fde8b4310747ea4579855e23320fec2c31e11073600481cc80f701ec0fe457788d21c722acc85d1fad13c66f9803280df052403742b5856a13c21bec52b06f9152638a8e568a3b03dc46d4515883a16ea263c6b3113503c60788a2c897b27e445644af93f2274a253c7c70b9d02462a58090893b1cf42ac4069858601a2087c40d021d0fb616083ec8603232418040b58f7602d224bc2cd1169121e4fd8e8a88db0b1c85e445f8a4240fa20bd0351c75015614f805487d71d5c83343e791fe3a22054c43101510f6621c904682fb28340be43d383ba35b21a3c1f9068d0f1e0ee849c874f00c422f42498a12092200ac0730029077635e81dc83af075c40643878a3a344a1bcc8b911960cde1c48d9e85ff079c11e8594824f0c34464812684a710cc7a740158aa21ab4350801483d734542ca412988663d3c094819a839b1b3c0f581cd043d08de4b985090a0632544ef4223930e07866ef8c2e83bb1a94358801c83b714f40a78290838711340ce41778386089a05dc26504be02ec11d4175888a42ba093c8b9118e3d241b041018f4a26e2076ceef196e144a071c06b029207441888a4c81bb10741a485bb0b5d02fe29280bd83460992051c549097a074c0bb406d85b20de202ecd8d1b7e1b341c38629066d007609380330d6e005600a879d003a3ffc08d90071b2d007600a879d023600740ca805d01da1a546cb8053004a003a02ec0150236011e3ce90e51de5010615c8584802b007402e806d002a06540518cea802b0074036804701c6148c0198a1101ba049c00a886d058a133c04189c9168a2bb44f580410f2a2e2477986930d2a18cc32d85ef102a1d0c5b1408b88663792020c12701c60b1400a84cf010600cc0238a110a4603744e48b451a02039c4368aed06ae0d645a38bfb168235645a18c93011602f405f854113a6040473283f7003602e402089c482030374023803301c628441628523002a27245a38bfb024e21b405f89d3099e2d144f5849881cf1ce40d2820c817f0074036805d0fb63c8407686930c661e1a05ec033008e038c50882c50a46037400a89c9168a34040938083099e01b46ec80ed0ffe45fc3948d2c811701b402380e30a4600cc508805d01ba005437e8b8901ce022c6ec8b9b032a03b43ff8ceb22fe1ca426889c9039e3412045c0e30dfa2e24073806d008e148c0198a1100ba037400a81270116133c04189c90e5e0754682406d808e038c29180331422017406e8127002a21b409781631ffe05942bb82b3099a00445a18b41168e324c73e8cf91ab2346c5fd80ef0202232446280bd0d9601bc036822d045602fc5248c33101a261c44f89b280db0acc0368636817f08b4115825314923284406889f0b7602fa037c06f062207742e98a5c817f30c457c8987017e26bc4958b1c817b00cc0b28015024e21b406e805d008e038c5088523025e058c7ff8577056613345a18c931682346c5a38bfb0202231446480ef1ab233e405e877b0f1a06fc2e58c31195229844c3889f159102f60198165002a049c43680dd00ba011c0718a110a4604bc0b18fff0aee0acc2668b4319262d0468d8b4717f6040446288c901de2d145768d0119f2004405e822b02ea229c44f901b044601bc6504175845608bc11682b30a4626d44d984fb07ce1ce42678b7a817b05940198015024e21b406e805d008e038c5088523025e058c7ff8577056613345a18c931682346c5a38bfb020223246ac8cf9051e121c05e89b513661b8c3b185ca817b038c0b182b30066011c0b284cd1686324c2918261142203742bb848716823564097828f002a049c436805d1ffe346c5a38bfb020223240778cf90022229c44f901b14fa2ec408187cf017a1d8c1ec8b25136211e479b4101806603bc008890f07be0f8444f83131bee38bc654822b017a1bf40df826081df)) (q (ReplayFast.packedGroup 6 0x1a144878bf718022fd45fc8b7719fa27ac0d941cd810210f47a941b394b61f342a7814f029a442c1d2828b13be3d041ef8de9127a25dc67d8373036619dc70d8daf0526169c3f141b386e64574228902916da119c5978527099606cc23d40c9810203240e6845482f721ac4c28c2d17522efc59789230b4e1682064c0c90016086c2cb4153851a0a4411581528193020406480a5002a05ea0e6c1dd039909161c1824395f630ca0e6cfb3002a1a6c59f40c9819205ec0ee89071c7505ee005808102170ac43f240c98216137c040800b04860ac40fc84550d56335c7d9819b033a1d240e680c902f5090e0ee879b0d363eca085c00b02161e7c11bc1dd03f1042e005810b04370ac40ee89068217245c08585091375042e48b810b0b12140c4dd410b8102245c13a811b04e6086c25284e30216002c12282431c0a1aac20184550a9e23244ff886b1152201411b827d121d09160408275023626ec121c9070b1a131a10cc081041f077422a410b81023ec422a81dd041e042a10bc2491371083e0408fb108aa07746334177853e186a0b3c88b0d1905161ba88bf07bd031e73e8c9304ca0ec40cf80c6826304dc0988ca08257156c2c7408189220202080c2490201020604082b682171d5c8178803015f1f5c66b40818c7201cc00580030102080435a80af152e18d40b5810b0d2235ec3fb8fda8217002c001807304021ad40578a970c6a178c3078b890cc502be3a9861d0bc6179c5c481f30a9a1bdc30f40818016000c10086b500e618e40a2404d8a2e14a44d38dbf097e25044b440319b320f12005c3c701020e340058177021600c448b812b03d20e6c3ec8edb009a2a5c35a863907d2178c347404d815e09dc026917e825705dc1e3810b071a1932063c2d7091102061c68031122e0204112822703d2079c5eb846e8103042c03980b280470384895400b82160e4408581770062245c0058ed3037637d435a867a801700c448b81c1018e05dc085812b03d2079c0f2867b041e11bc2c785930da2008c005823d1cbe059c13786f1053a0334890835f08b609dc1838811101e0cec20089e50cda0202011c0c70216008c0078f99004e085a0b3c23d04de0324154412b8062245c0e08df51db606ec237812b001e0bfc064816682570704006812a82cf00c448b858f037611bc0de80c702ee042c7cc800f04d20bfc368816719e2116c1ae84b2821b37d415585c700aa01341348f98818f042c0188917018e163c22183c718ce0704086815b1bea3b6c0de8ef70d060a9a0adc1e903ca056a10bc6f1224104ae026812a821b043408f8055054607941338594818f042c76981bb018e00c448b83911be9031e0f28297018d084665081eb91da383a0bbc3c702ed070611382250376079c237417782160e34481863904e1042e1e381770062245c2c782190422070408588a5141600c448b8403089e112421e81eb0eae34d44648bf718022fd45fc8c931cfa33e452d8cfd04fe1e3c07f852b213e3bbc84e806d076242cc16d82170122152c6f487e9007e327a10bcd1722e2098a0f5c031122e05dc2c9415b85c23e62085c1770062245c1e384d90216025c67581930322056c0f582ab01b23bdc63387951bea1bdc332415b84220f1c26c844f10d6100c0e08a0b003a10f446584490d0a243c6008af30216018c42688eb014a2fd467e8bf719f2073c0f4867b042e2e24295909d0cba40bc85987ad094e0e9452f410b84220f1c26c844f10d6100c0e08a0b003a10f446584490d0a243c6008a5b17ee33e45fa81770062245c1cd8b89205e09fc085852b213a0654859812f1bce37a476181cf03ce0a7423787ff08e21d4c58e84a71715042e085900f03ca056c1934177878e00c448b8ed304320e6c0bb42198422084e00a80a484230f1c018891712061afa0e0c3c70cfd04ae6fa82251db606f40dd800f0da211bc1508ea08047008c0954031842608442c683c712060704018855308d608646ec832b21c60aac1df82170c9908660e083c704221aa4481421183820f1c10885530b2600c41e382190555084e2a98e05042607a41e389030382319c3264213878e070401885530556084631c8dd883830f1c0e08dd9048a240c108869b09b108461e381c11bb21f7c1228903118e27d41098ef70da6319c01882110aa613bc201844f0892163421e886b0a561a144878bf718022fd45fc8c931cfa33e457990b3052a018c0528ceb109a23ac1218d8d0b2a1b340e784a6852b14ac342909f044a089c0ca81cf03ca067c06f900f012201b43c78d1704c509162a98e0503820f1c63387d91bb21154402869b1711084e1e3867d03830f1c63388030aa600c415483c708d6090c67583bf0b1a3d42018c211078e04bc10982430a0a0a6c14a8c670062058468a816319d6070476d821f0da20e9c271802b0dfa10d446582451006241c2c6856b080a27fc2958685024616a2122c7571005048e3b787fe80630f1c1098c67052a0a6c12182290422154c35289f512061d5c48381c50d5a00c427180f3084614ac342886b0d6a243c5fb8c931cfa33e403683b12166427416d87ff0ede2e2413186fd1b0d00c635285530422084c121829b052a0f1c63386ad0b1a240c28286b5048a087c018863907d100c609180310ad5091614d829f048a009c2b546ad9db6091411246a58426) (ReplayFast.packedGroup 6 0x243c257868501520d5c5768b451bde1574128824681530b0c26a86850686313c6208c231c4e0c340548def0a462d0c5a283b319262bb44cb892100d20d641798ad516b624f418b89db0a6a2c521a1caf316960d5c6f7830d015315740548247848e0caa19dcbf71802324c5798b4b06ae37bc186855d065608a412380a90a5603cc130428997121d1c773425f917623046ef424f88d211ac4f98991111a204c2008051067507de3b18765136232b412f409f8a7a27ac208833d19422b7404f822f051e0a243e1875903a623442be8b43168e324c693825f04c20c9c0d181f703f600741ac80ff05e6209c647409f8a7a27ac208833d1942027c14481d503a619ac66788d10afa2d0c649825f0dba1b54647409f8a7a104419e8ca1049e15f45a08b471a362fec04f901b07c20f7c6fb8879142e243a04fc4110a7a093c2be8b411a3608b419e8ca115f2027c1ae830f068623940d1892514c90d761a982dd0905093e29e8d0108220cf4650851b049e23442bc81d304121bfc1aac73b07790cf6188806b06ad0c9e03e804b0315027e1ab809f061e36fa183c28f051207543e742f5943a262464c84ab12a504ae183800b1172232c464812b05ea077417f807d0822012c09e818b151227ac5768d01150a35645438c93118a22fc50584d510d6389c1c5835706b20f5418883270ef608bc73282b7051209742948f3703f63c32193c5cb216a0b8a183c8cb119204ac0ee87db060e1e6c3fe80150fd90c1e45c88cb119204ac0ee86b505ff1f6c00e880310020bfc66b85490e2e262464c42ff8dce1eac00e42f58256002c464856105e904ae464812a85eb232446587e711721a246dc82d1096200340b787a105510b462e385090c550ade28b82a7845a0982151c51b034613141048d030af90a76291878f1422337c4528a6c85371a1407f878f192639f467c826504c20ec41be89b50ed61b8c46e8ce51ca10a5e49a876d19ae38ea14ac4f70186345a149c36706d901ee07e807a84fb277c41d89dc84ef1104499427391960f7a014c0a716d600a2136c8c3117a377a133c4650a7626144ed4263804e02aa124c61d0217187c2f2810b1229086e2198cd8818b109c20a80c48217290447888310679037625c912c818b029c65740a381fa414a047cef90b461d1c170408184860024085841d001600b4157801d01fe1e3c342852b0102282c0478bf7192639f45ba8cf91cca144c19783af213a0df4062887f0cb20e1406e8b5715f1023e0b2843d04861a14004841d10d6282c48788b91fd6066c165808f019e033434883611b3e17942ab408184861a14004802d0a56002c157801d0f1e042c20e834901fe03b40408aff160639f45808aed158a2fdc61e832f09aa21ac505830906c6243c03586c08103042c0ee82430012042c20e8685005a14ac84f800b055e00743c78349014632840a480ff1bd603b404082430012042c20e800b005a0abc3ab87db09aa21ac67385328147042c01680090486007400584050a5603fc34283b105ba0fe465482af0f1e03b46f58b1d1862406c5058855055e03fc342878f080a03b4295890f17ee30046498cf9014639941be8947130d083e07e80eb194105fe3f3838e805b0074121893108aa22a421e84030012002c26a886b005a3dfc0bf89f50eae232469a8bf718022fd45fc8af314b633f44f5820f0a9e098c124812f1bce0f841ef8de904360c441b9915d11d643b44908527040611ea124c54f11920922131c54f119221ac03182cb06b20d5c4268637016e0b74188915d20f20e9414182d084931fb44988403032a0bec72182e10bce0e0430d82dd0b321562107c9311efe162c00e81631bb210941c7800f0bce36f2016c20f12610026053844f20ae002401685c880130024053844f1fd60504017833d0bca1862121c449046f3fac79181150c9d08662f381f083972154430880c8367046c0ce4019846e0064085412581a2034c13a826f0ad61e6417a81ca8033049400c85e1059624cc08380d10d361e7413a41258bc21124227869b042606cc09242138eae051a0ffc543194d025e0e5826e8033006422481190339006600c811b0d36042a040c54f043500662f08019033a115404089070eae1a6c0d940819ed20b843a381ff10050066227819d02361a6c1a3400b801602040858019012e07743ab869b082d07361218384812f006404b82190eae1f6c10e40978102025c109819a812f006404b89170aaa3814095c1dd0ead025e0408fff012e00642bb812a82130b6c1a94105936a26cc490891d1bbe36fc11684f5051d03267a78129021233aa042c59b0fc50066064800b010200540ee80a50ea609240e6801d0b56006421e89010335006620e801d114a21ac0528a0b0a9e23244878bf718022fd473e8af314b633f408281950a3a37ac778821b0292050c00c83db075a0c3c8ae4019803a39f46f580a50792006400383cf14d2021442640199cfa1d4c16d835506a60ec400c84b50a561f8c113826d0701086e20e8a0b114a21ac464890f1802296c5fb83df07c237a40a283111e6e0f3c2d287e2820b232420e886b025e3ffc1ef83e1028a379c0088373062204140038a69010907360408015014a07743a982490192002c34d81cd0366086a124c08109c6113c442421b8102112408e819c8367104443588c71416))))) (q (q (q (ReplayFast.packedGroup 6 0x91c16f8033077f1f7c77b8a311fed0ee612383b38fda368a0b7c5e702de35ea1d3c7d7074d0b0612380b305be1d4c3ce87ff178e187c38d8f808243091c052811b032a43cc2bd4049848e16dc090804885770aec160800a874f171436843918c66270434942998532087a1c6c2471d1d08e6123801d0cd2199c2d985b70b6a23dc00190dd07d208e21bfc2470c6618d40508cb486db36042c14363839e417a0d9c43d048e24cc24681b286bb12340ce4343848e1ffc6228ef68603091c5c7413f848e00cc09f869505520aac31985e30bce0ccc0f884ad06010cee4bc822d0a8e3ef427e8ac5189e399412d828b199d086e22283f3023a086c2bd8d19032d052e0a58ca0866b046c1ec40d1803a1e7413a819d0332034477d41cd90fe073216fc1dd00650b4625d85370afd0af63b68b891c750a860618ab8852b2a940f1416d8aba05b40b9832b055228bc3f3428989b6138423741899b2e062406c863c84a722fc462880c849f0af41c14247802a00ca0fac433033a0664012857a8183252c4b44041899e010205cc0c101720eba0f7ca6122ae07fa0e5c2d119e507166ec833480ff00043ce804b00660714435807e838b00040e5879d0096000403fc07f0c72071203fc00b1712018c03f87ed0c720cea0e2c00b0f3a0b0c16b87950f363bcc0e28171025e05ac007818b05ee2a1c342852b21a5072e3ce800b05860b5c3ca807d09aa0d645788a8d0c720c9c779812f038b01cc5c48ca50cb60a22045c79b00022e2437e879d0ede00cc15981c5003a072c04585410f9a08840ab88c716862d045a28cf919fa277c4bc8523097a0b5c054889f132e134c1fe8de3128206946ef8a651b7d022e3b7879d0f362e2437e8001038a0b5c0e582b30a4600cc1ec808b13921a144358b4508662bb40ce806300f1072e00e82b30066094c1ec86850686022a0e2c79d0f362e2437e87950ede01946338033002a18e419d85e31de62a5c0b5868e80cb012c164852309a6161c5a18b471926349c128813700ca062a09fc8b9118e071434940a99422148c2698def16862d1c67c8bfb136a42cc84e891d077a141c12f813e81170acc00e80331422148c1ec886b1c7e2d0c5a08b4719f235645fd890f213a26cc45e88c309f619cc3378495020900063ca879b0f3a2e243b780011dee022c05481cb001602a4161855d048e1bf401982a904521b7c211868501e609845618ac517f630fc039821313f2456c28388c1027f214448740a982c216b2045c79500023bdc3ce879b171200cc04582c5059207a40b082ab0eda28c42b7408b97121e743cd824700021e5477b808b0152072c1278719052a2e240f781ed0ede1e743cd813f01e600cc2158a1103ea08a41308c93168618fa14ac79b006615bc31c8a311fe5093e31c8173232a01cc2f141cb8c7205ca09fc1e918ce00cc31c8271146235fa054c79500023bdc3ce8b89015207a409f8dab1bca0aac1f283c0827f07a4235862b07820f8c6f240a9811618e409f808b000201cc03e81730f2a3bdc5c486fd0f361e743b78033194a178c31a869507ce21ac45c88f7102e02a209fc42f1bc902ee3428c931cfa33e413083af13661dac14a408b80661e6c3ca80011dee1e741238b890ede007409f816107b206640ca84330d0a022c1dc80bb0ade0aa415082ab01b207a40f786670bf211bc2da8cbb049d02ee50886fd118e02ec66f89c903d232f205dcb43168e324c67c8bfb097a26cc4da90b3121e25e40e5885510c22aec72786e30175022e2f082ca80031e7400082df0566022a16fc01d087a0d8a045c001027e00743ce879b048e0b7c1ae808b06da0dfc2f0814686ff1e6c3428033142200743ce876f0ff638fc5a18b45168e33e45768bfb136a17841bf857b032227b21bfca110d0a17843b784d11c7e21ac490819516862d044878063014a33e46ac88bd118619cc337863706ae0414249857886db00041b3c01d06c7178461c435f859616dc2bd819686bb00cc00e808b0687231c2a0886b00850b7e00083d882af284411085410f9a231c6218b40827f100c00e803303320f640ce81571fda1074333856b1afa18f2000c79d0f36091c01982df19262d0c1a1800108461b7a000c79d0f36091c16f8ac31a4e324c5a1834300162fec5608aed009608d45c486fd0f2a1dbc01980730fda18e42f1833b00c60d74779818b13f204bc09f86950d1e188445c88f701421354435890f102e00041ab435d801601cc2f182350abe1d5c3eb88ff0e422f94097832686871e7402582350f3600cc215822106850b7e3ce804b046a1e6c1238b890dfa1e543b7803305be10ac00a863906861fb42f1833b1de608840318b471a4e062c09781370d1e094454b434397121f5c019842b0f36005431c87ed0bc60cec47f806317ca1a5409784ed03150cee2f18f6b0c3616d447b42df848e08d402582610456399413282b7001609440d2813700ca0ef45c58af718621b7c211818b150e39f467c8a0b0d0a0ebc4d98385232614e2128c26104ca399484b42478a56148c2188dfe8003012c00182c313f2135471386851126091c1ac8001168637bc36f400191261a14025842919261ae415b83bd17162bdc56d8ddf06fe000418b8a6f15a20b7c58e424795d62bbc64986b9183e0adc1de8e0d038e0c5c6ef40a989aa0b0c21489ff0676) (q (ReplayFast.packedGroup 6 0x227c4498f371bee248429481a301c208c453181f7171901fe1ab900107b9019616f83b88003000416f879b048e011c4838f68809b0b7c3cd8047120e0132000c0470016034400e8019048e0b7c00087db11fe01940c490130e963daa032c2df048e011c3ab918d0fb600cc00e80d1085201fc026c3cf0ff90006023800b003a034403e84d5003200cc43582c31416389c214800101e61a142958f6515fa0b74026828100920ef41da825f1e0e35d4487404d803200042958685003a03cc0198a0b008e002c068807d09aa10a443582c305be091c8c68dd90aba05b40e28229039e013445c890f17ee3004649857504c2082c3948122809b0b7c6ec8173072200cc0238247231a05b4199855d00160074068807d085204fc200830d0a89000616f824700ca1f545c48fdb01a2091c16f80650fda02243d68001008e10c40198a0b0016007403e842910d600640268177023606cc60e829f006e179c028869106c238dc310836f0a5e29bc0fd81c7118224f4176890e83f722ec25789751995071e00c804700160074161803301a221ac26a807d14160a046678e2717162b94025842919520b8c48e8359139a2bc45608a89155e096c7db83268237011c005801d00320b0c01980d110d6135403e8a0b00020a0471381771716091c16f87ed011210c421485290a2e16443d1894103a606cc60e829f006e179c028869106c218841b78a6f199e046c5568aa717f62bbc53a84af06b20c5c17141b3848e0b7c6a8806482ef0134068824705be01943f680890f5a006400e80010096011c21880331416002c03e84d508520b0c117877b12ee012428b8177183a0a7c2f380510d220d8471b862106de14bc5c28b870b6229bc5538db31eb207ec1464177848e0b7c6a8404d848e0b7c03287ed01123bcc2d987d51712011c01980010862227c3318e3d0c421a0460e803700a20d841b7890900990196000824705be05dc47b85b50fda02240d98c1d17261672026c033003a03442148047001601f400c8a6f058621ac26a8a0b0502012c71382471126013419d82071c1a2e2c59683bd199e2b946548b5d15a2176c0fe81c71582312403241c7808e002c06884d5006621ac4f58b9d062e071a0fec0331416011c005801d01a201f426a842910d60064161832703fa2a244d289cc85030e2c6b38fba840f08bc3e28e650ef625dc7ee404d8066224c023800b003a034403e84d5003221ac1618a0b1c4e14a44d3899f009a383434e8c1b12d101364cf89ab00320074025803314160344435804700160b0c11787c5170a16c460b81a115a201320d9c033003a0344214804705be01fc71e4177879e05dc0c4c16f048e307414f8d4082ef0b7c000804700660074068842900fe1ffa000c0d1008e002c00e82df0aba07140b7804f183a098c0008d7882df0b7c12382ee81a3091c16f87ed01a105a6178885109fd034612382df06fe03445c487d50bc632945f2816904721fcc4794169848e19840bb40d186fe091c16f80d11f8e3bca090c8c1121d046e10282070e061cc45c5406584b60a0414183fc804308b411580208093399465690b2808f007400c804900ca046c80981210e960b7c0238121048e3bcc2d987d517122a5c31a866282430b7c02382471de616cc7a3411b80ca011c16f82471de61fb460e85e71db9019612382df1aa2011e16f82470fda012400c801d008e012c019842b0592285c12382df01a21dbc5c4879b0dfa178c2918e3f00ca18745a38063152e349c0c5812f0d1d012616f82470fda091c16f837f00921f547798b891f8d0126024837f048e0b7c0688b890cc2178c0bb8ca481a30b7c3ff4049808e00cc00e842b0032285c12382df07aa1dbc5c4879b0dfa178c0328bc6808f0b7c12387ed048e0b7c02380491712197c2f1913b053e1872050c8b9121d025616f8dd9048e05ba023c2df0066007421580190592091c023886b09a201245c4879b0bc6148c30e8e3f00c62d0c5a28e7d15da0d6416b800108ba15b44268de501e61a14521404985be368a023c2df048e0dfc1ea8b89227605a41f480a113d9006600c811b0c72091c16f87ed0032091c73485e705be0f8c76e8ef280330b7c3ce8247078e012402383bf0366006404787f90685012616f879d048e3da41e382df0f3a091c1c6818905be0efc19a80950066012422c80d08093011c19a82df077e02543ce824702420ae416080490cd215ec0ca85e90595062616f83c70f3a091c019818914620e320c4c2df077e011c3ce84a5031219a21dfc639008d0cd61e382df048e00cc1df808e808f0f1c16f8046858300cc2138a1710d6150446385df12310966309819482e3091c142408985be091c044861c812b0b7c12383c90582084c12c811b1cd2000c04a863907ca05c212cc2c105be091c10983c904b20fcc31c833487e7000c00c42c1848e0f1c160811b1cd2025431c83e5848e0b7c77985e70fda16cc30d42c1878e1eb416083c9057200cc50b82df0f3a0f9429e84150f722d046ac83e70efe128a1f3c2df003a000c3ed43e585be1e7419a863907a90e363eb8c5a82e3091c04a85e702e20e346bd43e385be1e743ff425985be091c12c43d585be091c7e543c985be1e74123808f078e1fe477b85b307920b7c1a143cf848e0b7c3f643c99cd2025430f43c7848e0b7c3ce8284878b) (ReplayFast.packedGroup 6 0xa12032c20906c6096a02fc06501be0064018801300be0b1400e8033082a285c29f82df0f360114025851f0afe2d1c5fd8b4119fa2d0c73e8c930002232c3d68ef71c521b4c18d875d08f90196018801305be1e6c12380a71921017e16f879b048e029c3a98780809700c40144045848e00c405382df096a134c3a982250ffe073c3d680290f0200cc50b801d0002006415981db1ab64102014c247014e04742474013848e00c4053801d0a7e00cc20a8a170002232c00c82df0a4628c4014857f16862d0467c8d591a3633f4009876f0f2a12f409d87cd0566053c0ab81db1bc60f844a0804506460414570889f1721004e00e8033082a285c29f80190a46091c01880a7146200a42bf8b451a022d0467e8d1b1ab22d0c649800111960b7c1ad918f016a0acc0a7804b02ae076c1fb828b074a42dc7148de307c211144a081d1197e333c4ba90c7002633142ec82eb14e500a612382df096a134c3a9918f1006089438f8b88803b0b7c123801d04260b7c0148247003a28740a3404d85be28743cd82470fda408c30f4047823a0cc2014c033142e00c400080190a4600a4159804710d6109c71f8b4316822d1c6498e7d19f235645fd804d0d0a427448786730cde22f402f80df201e14541d883af006e09b416d807f00422a54728825a80bf00cc02384270052285c018824705be022c02f85630af5017e0198047084e006401482b30a4638fc5a38bfb142e21ac0268685121e22e4000866f0ce62d145768b411ab22d0c73e84d10062007403280f900be01fc1d5835306de0c34200407f8002006401982d905ba15e4136825680cb091c4a7404d803200a41598033008e109c2918e3f168a2bb42688a170062007412382df023a022c2b18a2b0af632ec026405f8a5e15942388578809b00c4219811d006621ac123819700c60b2c1ab83892131011e00c80290566148c0198a1700620074000824705be029c21c804708421a1402688fb197616d430f87b50c321d4c2fb805f09a605741b48587032e0b5c5a180df21a501360238685006610840188439003200a41598523142e013406f900f02ba0ca4856836109a60dbc37d404d80620f62023c031043500a600c85230066285c018801d05be15bc3ef816106020aac2018439086621ac268868500520b144e48b43168a2d1c73e8aed17f602840198031060210e44358433080600742b7816105be1f7c15582a9048e011c0ca80df201e0ebc02d836f1d3d011e0b0806305960d5c06b830d1d3d00a616f82470ea607a432e401d848e00c40268065003200a402382af00021f3401988c713fe15042698421015a2d045a28b471ab233f45768bfb216e378c01a801d0582225c654807f00d601dc650407f806621ac00c8001055e42dc4758637029615e200ec03313fe000446380290a821f3400c8047055e019421080ad168233f44ef897300620b7c00e879b048e029c21c807f032e403c08b832909923ac44de407f8032000401487cd008e0abc2a08065006610840568b411ab242dc5a28d0109a600c4123812f0af6331c1fb8291002208b433581d1000e1cec53480871eb1019601882df003a1e6c123811d086619a471e906b06bd011e018800100521f3416f801d0f3600cc46389ff0032091c00580a50a820acc0948f53084210e4056886b09a20b045a08b451146225c6ac8cfd15da158c85b8de313c215ec6548941032a403c01b832502123282014c2df003a1e6c123803106020f3c3ff8ef71fee064c12382df0ffe171477b401d848e00a4018801d008e012c026c43d1bf20d9a025c019055e00043e6852b0d0a00cc463854109a610840ab8043127e2174054878d1c31011e00e803100521a14000801900160acc16084391ea500760188019005214ac34280010066231c4ff801d0602100c21c843d10d60b142ef8e3e8053000401988c713fe00641238031023a10cc7a78301055e1f3402385410a46134c2c08b4316822d146498d5919fa34044f5828b13c2277c4a0897712ea004c2ec885d113e16ec16087290051004e67d897712f2006400083010f9a0abc85b80131eb21cec1de8bbd14f6068c539801b0205004e00c800106020abc85b811d00c6004c0cb8d85025e1022023c433023a091c1ae82e4806318e40004023927a0c8200ec2df0066002c51882bc8003091c16f804700020074483918d07ce013200ec03301a2011c00c801d00160b0c000812b00fa1354214886b05be091c5058e270062008c3ab918d009604f41938a8715122a346498d0115da2ffc1c583590ada243c0778823195211dc5c581bf045e0972018c033141603440238019003a002c1618001025601f4214886b01e61a142958545121e0c3c189900c8047000400e8003004601940188095183a08e2018c2df048e000400e8003231a1fec01986330cb600c2011c2df008e000400e80031bb2091c8c6800b01a201f426a8019006621ac1618a0b1c4e04ac214816f03124604032876f17121e5437e85e3073a3c4434680ab04c6188431980111bca0f042c5836f072a13bc28285c7039e0e5c03f83110626008c44f88931bbe393c04483bc804700cc50580d1008e006400e800b05860004095807d085221ac48785a918021644547802303150226068803310d6007421480470016135403e800100320b0c095807f1416))) (q (q (ReplayFast.packedGroup 6 0x69410dc73b041904ce248813304ae086c31c810301ca115c711421b84ae000c31c821a84af124431c810311e22862101c27d195104ce2488259020604cc50180468267040c09980478c72011a099c103126a095c12c8413059203d4001853f052e1ee42698b4316822d1431c8e7d19fa27ac6608dd90a3e286445c8a41102e04cc3b7809d0246056c3fe83af0e520dd4706896b14a2276a099c51f0592104c29f87b9168233f45a18e7d1926000c07a826504c201a40d18203026604e44828ca1156e2b7417883b1075203441b88ca9004608ec6f1876313b5080e209853f0f722d1c6938b4513d62d0468d84d306da379c0c583e106ea008c1018f3912dd096608183470ad1095e0818491049b24d47d64247903224ba122c85110ba32a211cc7531b4508c63a98270845b178c3f6839281131f6c044421b920e376458f408998d21fb404485e30725000614d800084270a74000420f841e000203dc07b000102160428000840f3bf400040a38146000202ec05d000107fe748800083fb0df400041fb8ebe00020fbc5490001076e46b80008393147400041c7898e00020e2c5c3000107063d48000837f3b7c00041b39bd600020d7c63b000106264898000825b04b4000417d8f5600020bdc17d000105de6de800082e70c2400041718cae000207ac0f5000103de07b800082df194c000416d8c9600020adc78b0001055e3c4800082971df400041478c82000209fc645000104ee311800082471de4000411d8eee000208dc771000103ae075800081d303a400041178b360002086c625000103f607e800081f703ec00040ff81fe0002084c9010001041634d800082071ad400040f98d320002079c783000103be3c2800081c322bc00040d79142000206ac8990001034644e80008183225400040b591520002055c6430001028632a8000813b194400040958cb20002045c78f000102266378000810f2294000407f8f821dac4ef405f9bb2368c1e1826b05a9015e8668288809b068c46e804b85e22b6455a404798ea2862022c79f1001006e0ad801b1982376400e83a305123dcc04e90cd0ff60eea019c57f09e616ea014c0010c8e1924683401d9bb20e8c04e827e8037006c144801d03ce319c0e0810d01363bda00ec01b08de056c6338ee8803708fc0ad86a30b8d006624f8c5509cd004e6548b5b1546300c0f18461093625b2000c01305be00044838a3a8003004c005800100660074465801905be091c505801b10d61354208821300521a14295890f01f200c65fb8c0117f239f467c8af313d6427c84e90b3067a3eec64f40298026091c018811d08920b940ce8d930595006e000801b0c7200a200dc013048e00c4053844f033a066c807811700b2015c5f38f7680270004019801d1196006412382df142e1054009801b10d61344022879b143a125c1ad918f029e14f48318b41168a2d1c68d8aed17f6043c13980470a6200d41b9832d00ee41e2023c24705be004c0228a1d00621e6c023404580361344019886b0026007420a8a170002232c00c82df009601145c486fd009a0acc0a7853d20c62d045a28b471ab2346c4f58bfb00fe043c1f0890f01de0c4c44f8ddf039230441de86d90181013600c805f058a013202fc2df009601145c486fd0032148c00d84d1006621ac00e8415142e00044658e3f168a2d1c6808aed17f6243c077889f009a0cf402f80630ada213423b880d052a081202fc2df0062091c025804517121d1c08e89d4809b0b7c018804b008a1e54123813b17121d1c052868b0e1d012e019801b10d600c400e8415142e000446580190d0a1164487830118020acc83f40458032148c019801b10d6004c018801d082a285c00088cb023a0114159814f0a7a418c1b68b41168a2d1c6ac8d1b13d62fec03f83e1121e03bc189889f101a377c57d804b009a1f241aa81c8809b000400e814f0032298485b8382809700c412380a500bd01160098031048e0b7c3ef87ff0ac6011471e401b8026006c1238031014e013200dc01b0066006400e84cd1682356403f8b4717f62ddc68d8b4319f200044658415029e0acc2918a170a7a0db41238031014e012c3428043028a0dcc01a909d10a2377c1e7861d0b9a03541de87c90ced01fe00c82b3003a000411787c30945017e009824705be1d4c1d387fe8037091c01880a700260b7c0a3801b17121fec30b89d480370b7c00987df02e1004e00e8033082a285c00088cb003214fc009801b00be1f34159814f20c62d046ac8d1b19fa0fdc85b8a61029a09cc1458e291bc621fc0bd82451309017e16f801b0f36004c018801d048e00cc180835b08b2047471e83c50ac61ffc022cd1504b1006e00984d1006621ac00e853f082a285c00088cb00320b7c1238523146215fc5a18b41168e324c6ac8d1b19fa2fec48780ef113e01143b78b890f2a1bf409d87cd0566053c0ab83f7051e0e942ec81af1c72008c00d824d14e50116019801d082a004c4358a170002232c29f84d10032148c2bf8b4717f6243c44f80ef168a27ac5a08cfd1ab228c412382df06b6463c05a82b3029e0fdc1fe873b0b75004e00e853f0066105450b80011196006416f80130f360114025851f0afe2d045a38d591a3633f45fd803500be1f34159814f07ee07fc7148de3028a07844c2405f85be004c3cd824700be) (ReplayFast.packedGroup 6 0x33f468084a3021e0f7c714807f103628fc10d4059800600f4226813b1e3e1784001844d014a1d4c0e1819b0c0a016430e413b8006042c1598523007a11342a084d30b022d0c5a08b45192633e467e8d0113d604ec014885710de054c48a88b914820a2c17c81831bc905ae42b8743011605cc4da81c50a0e25540e987cb0c01054e00187432142022c0b98cfd1ab2062c3e690b70382266c524897906d500a63a18cf91926022c7dd816b12e225bc6838921127a03540e08d8d09320adc01486b88277000c085803d089a08dc098c5230116150415984d30b022d0c67c8173168a27ac5a08cfd0f9a234c0988fbb0a0e0354654813b06ca16ea09dc13b0d7104c600185410566148c2698581168233f43e688d31ab242dc0458b4319f205cc5a28d0119262d2c4cd897512ee2d6c5f088710262245445c85d907fa05c439d81a5049504c60458173136a07142838e3912c2074c4168b3b00ee20da01ec03d021628c400a80c48253000c08c8433026d03160828f7e8153000c2198130807b0054001810b0566022c2918a310a8200f4052918f0ea604a440188c9082a13343d6821316862d040be897512ee33e467e86d302e638344f0403d82160acc0458523010e1504269858116862d045a28b4b19f2356467e8d0102e602a4428803d0a0e232414540a98006021c08585230116150415984d30b022d0c5a289eb19263eec08280a90306031201ec003011612f404390b302e6427470689b510a209144b0850715021f2c14581d516760e2c463803d02a5062e28381c503b2129a0c1c003055e022c06f8605006e09420bdc04f22fd04c60018dfd0265042e001817b021607e4098417b800611240858f6c82d713047aa413d81d2328209cc003014e0da417c81fe826f000c8534133800630e2098c5510c0d047e0018f2a8217000c08280150485040e00181651e3903de39183a080b71a1402d40f58a4227f44e440dd995220345c58d8d0e5e20b2059c6850a422bf4780857f05b22d0c5a28e7d15da0fe477886a0812728843ef8c751df2200417087170e2a11fc772407d940603744a082ad168901ce5108f4a80d3048c5c5406785623eb200ec0570039017e4a0805f04cd000e039800280bf276c3b189e080b714841d8404781660c7402f4003808e000c5078a0d02f627dc505800b040208d41a384d500fa103c09e828301ee3c1c5438a89192639f46808aed0a4a098c049838b04b21fba026c16b066d00fe01f826c8033187c377817c8007040c001400d92ea25dc31840038502003400186390031000e0018200803312446ec8132801f1a4c1528d7b0eaa0862006c639001a0d0431c800d05fa003c248828100060fa400c84b509a61d4c05982390c3e0e6c0c140198a7e000c02386850a42107c07b857f1686324c73e8b7519f20ec400c808b05920004593826504c242cc8ad804c8033000c00c401b8ea60c52006c05b09a218e4023800f0d0a148420f80f709220a0417e806916862d146498e7d16ea33e457683b101460ebc16e801b046a00340458261065e144c8c982bf00422164033831906ad003614080470922003c07b85210d0a18e4268805b05fa01a45a18c9316ea33e45a28d01083e39f41d7801b0a820ec416e80a303662d1c6938b4119fa03d43a9800c81eb08d407b807d1e0e0ed40988a95040a0a1c0e98dbf12f20ddc101400d8502011c248800f01ee1484342863909a2016c17e80691686324c5ba8cf9168a107c73e83af0036150411a83b105ba028c5a38d27168233f44788f4b0bda00340b5831f00c6062c09b813101ea1a4434a80cf01b23bcc3fb8f5a81eb2b9403185e305c21b441c081bd060621f448d8ca910b2273200dc01b01160b2413090b3232613dc150406989a2148420f845f0afe08d416482cf0a5e3764139405b89a218e4023800f0d0a148420f80f709220a04001853f04fe15fc5a18b7500370bf41f480198fda37643ff83c30ede178c89d86150c42166404a400f850218e413586390b8218e400d82fd07d212446ec810b09a6330422380470032148c164808b01ea0a04209853f09d22d0c5a08b45168e324c67c8cfd1a02349c13081730452003c3948747054a0aa42e984a90ae6018c0f8846b00b6294a007c0f5008e022c13281a500d2098417e8135001e02dc08f8063031604e44828ca103d61d948d78d63199d047e09a84470491042e223875301662f1c09a810a803318e4140826b0c7212446ec85c10032006e31c82848033111c00d82fd0fda04d41e1811f001e178c1c783a308760064254880f05f20a4a142c0e50b8109ae00185c080bf376430e85e30785006e17e83e90ea6017c00d426983a208120ddc26b07861ffc0f4839b043e06ec13484e5093e171a102c2050c06082a141ca23069d0736342808b192639f467c8e65065e0adc1d781fd039a14e2140c491144218e433a427f8d0a148c164808b01ea117c5a18b47192639f467c80011a4e098405181fd1e0e24143b58ab711b909f6510867884e3288466040938c72024a12bc7531ebe463a023c6390206120412b8103008e000c248827084e70fa4155838f21bd09c63cf89350b4509b63a0820a848f302c366893f12de091c4b5426b9dee1a8c0de829884c72194607425d88ee0832023c491008d04ce3f68434808f040c099804684b3)) (q (ReplayFast.packedGroup 6 0x3d0c0208d9103d50036018854100960a845a982ad16d20094290802908321a140068051000a13540208b43168233e44d9915b136a25d44bb89791242247c79b84d702822c52006c0250a4200a420c868501fe08841598b43192639f45ba8cf9065e099405183b103fa26d400686e305ba16bc04a404b8062012c090876f011628c42d141218096058c01480250062106409082d5119214fc22c804305060b1414942d58242012c014803105aa0b6c01280ff0a42106434282c513920fec5a18b47192639f467c80bb17f609841d78515097a119448780c311820afa025c029004a00c420c85410096232422c82ef0242010a177c2b3052104864358028809700c4090808b0095048601880290242012a0a0c1d314e904862a080250a42106434280ff04420acc5a18b470426324c73e8bfb12ea25e41978515075e0afc42a8120806300c400a80f782ca3db2018c00b00520094342802d010203fc29580f702821044464886b09aa243c7b2803085db148434284190afe2d0c73e80a3168a2bb405980eb0b7d0bae6ec8163011e0a4448882fd0d2a07c4172c5e30c220f0a16fc05302ed0b56518808e853321bc4f583d7060a2bb40128685136626d4683897512ee393c71c830f109a373446a85ff17390016052800483e309b40ca81f9020f179c0fd881103fd01460c1815511e20b7c09b810703f2014402983611d52223c3484159830623c409b81150d26033c0df41419bb2058c0058165086a062c08a81bf019e17e43088d7a81ef058c2ae81610656062c08a80cb037d00a601480f70aa207740cb829081ef056414c8015009728c47bf40298052058c025855103ba029c0cb8114809700a40b180251bb203dc01481f105aa0054053814100960b6e51882308097009434280ff0116108413c853f058a3a141098b4312ee324c73e8cf904ca0984593909f00b626d41c3823b104e012a0f8cdd90012005448184351fc6066e373817c805300a42a881dd014e026617e8197012f09b408a40298116009407f82d50d0a00a42a780670566101c820804916862d046498e7d19f233f413283f900b626d41c386e3003e209c1788ad516b6347c46a828a80cf002410080151ed900a616a819902aa019c16d8029033a0452033c009002a019a046c193033a02340cd8099047a0e3c1d184a90ae607c423586cf012d0b8e0b182df011a0a5207bc197038204540df808d014e032c0678ed9054a03dc6bd4159832e0b7c046819b03f205640c542df81aa04540af81f882d7066409b8141011a07e2014c2b30a82009434284d30b022d0c5a28b4b19f234044f5816b00510b6e053814085ab0094290852b0533080414c810703f2066c0af8114859f029c06a42cb8c3a06542f1868707850b26102825103360352071c0e304563282001c00305fd020600180808013000c00440c980060322161c0030be500b6001802c846f000c11b4277800609da103c003040d050600181408583000c2fe42bd80061812158c0030be10ab600185ee8543000c2f5429f800618320bac00302e90a7600186288387000c0e1429b800618ba14cc0030b910a56001834c8527000c4994291800624c2146c00305950a1600187bc8507000c2dc428180061cfa13fc003094909ce001849c84df000c431426d80063ffa135c0032089099e00190ac84a3000c791424b80063c7a124c0031e9d090e0018f268473000c794415f8006057a0aec00302b908d60018d3a82c7000c0b1421b8006345210cc0031929044e00181128233000c08c420580061112101c00308650806001844e811b000c04640a580060292053c003014d064600181908327000c0c941f98006390a0fac00319b507060018d5c834f000c657419d800632ca0cdc0031a3106660018438832f000c2294195800606520c5c0030331061e001857a82b3000c0ac4183800611020bcc0031a8d05c6001844c82cb000c22a4161800610f20aac00302c9054e001816082a3000c0a8413b80060552083c003020d04960018cf48133000c04c41158006066a087c0030229042e001819681ab000c0ce404f8006029469d40258006042c0128a33009e11341e940598006181a027c1dd004b000c012804f023201642268d470386345401380030232379202cc10b004a013c5188015011d013e00180250216013c1628125089a05e2027c0030216013c29f852300b2022c0128015089a3c9c794817900c61344437840d0e861604715807d16862d1467c8aed02e6149423b80d50389013e001810b004a10cc02782c502f1013e001810f004a0584219808b0216148c0928f271e52066404d84d101be181477b8581009e0ffc15241258216148c00a8058821f042c2918059004a0054001816108663c9c0cc809b0c0a3bdc0278cbc80b3000c012810b0c0e047c05480871e52100c29f88c909a221ac2ef857e807b000c45540258006042c0128a3303ba22aa012c003007a113402c81191a8e0094729904280ff000c0d34025800601fc02c803d0232070c6a3844d0276009477d907d0bf20492012c0031ffe0094087413b8006016401e81190386351c22681f50af6043e0138003023215ac0c3826e80ff000c02c803d0232070c0318d47025e113408585411262029405480a705961f3426982b911b2103483180b706f62d045a28d591a36) (ReplayFast.packedGroup 6 0x2d0467e828b168639f46498001016a03fc28f890f075e21441ba8ca91bbe30bc02f81110246056c5c5402b80561f143e6802d00ce1054464854f056601c45a08cfd05162d146808d1b09a6032a06ac44b1716118c6c440cd804a378470640cb814e0814061830d07c204bc0a18149050e042c6678209057a1ca409a40c3814e08141b482f704da04e405fc10b00df179c15e402b840a00b403384151192153c1598071168e2fec05c8b4119fa0a2c68d8d591686324c6f180812216277c4a0806f002a04bc0a180a70216137401580df12b6243c04e80c1004a099205cc0d710ba243a015c02d00ce10542a782b300e22d0467e88c9221625044ef8d590102378c102828b168a340468d8b431926134c015806f025e050c08584dd01be082413d825a80df0f841ef832310fe0f32015c02d00ce10542a782b300e22d0467e88c9221625046ac8081168a340468d84d30a1e146c037802b19863312033c0010402019c666408182921022037c2af0a21019e0ee810500cd00b601680f906820774016405583a20822025c0011b1a091a01fc0ff017d00b6000824d0332042400a8020805727844ef887f09f2008a012c50f0a36008a007c4a109cd000600780f90001003e02a804b023a055c012803f001e101c29f800111b21484342802b1cfa028c019802d1682346c67e814d15a201bc1de402d805a015600085e10096022c08e8157007e003c29f800111b204140a3819700aa0b3c0108029168207e409787cd16ee33f401b89e11c3619da037c7c71ef1012e00085e1004a00fc007853f00022364290868500de00b45a18b41168a39f467c8d1b19fa2bb44d989b512ea25e405c808101be101c29f84b7061e37a41ed812f009502e6000800f11b200fc29f8025080e053434285210066028c65081b31946076c83c8ca90ce24232016c025007e003c203853f0a4200b2037c001020a00fc007853f11b200942908685014e065c02a8b43168233e467e89b522b6247c04083fd00de1f3406f81c08103341c0e287c711a50156012800f032e35b4053803f080e14fc290857f096a317c01080d50ea60152037c001020a065c012803f001e101c29f88d90a421a14168894116862d0473e8d1b19fa0ec44f082d70ce22632025c399032a018c1a8402b804a00fc00784070a7e14845a1802c801f00042f0800101f2012c0078183001a01bc0528753049204540a9818702ba00ac01781f3043e1c8c30d406f8116009407f803f083214840008685058a03d41a483fb16862d2c6498e7d19f20984132805b075e42cc4da84f701861b8c16e9193070a2bd42eb8467165e135c3e381d90e622cea025c03f00020664007804b001a04c405381990ea60924010861f005e061a025c19902a60082024c1990ea6092402a8020807f000407c800f01ed00ce0758373075d00a6149813b04360a3408980d48043029c08a400f820a0002006c1330526044c0c34001804a1a14014800d01e615440ee800f083214840108163000209dc29f802d168639f467c80a3136626d44ba8979006606240e4828503660ebc65180370bce07941b981db14920184245880d106a0ce2019c0250d0a0034079800f0a4200a42a881dd08320084000816304ee14fc0168b4319f226d44d98e7d01462d246868b451a022d0468d82d30e82133c3fa87b7139600c483c8de9125624a45de4031814602e4018806b007d00c65d48a7f02a100b6268857e80030084012800f0a4200a420c800d01e61a1407f82cd005a3a145a18b49192633e40008d0d08da121c3a081210fea2ad43db8b2e805b0084012800f0a4200a420c800d03ba1544079818305061d042618b491a1a1fd40c6829e8043009400785210052106400681dd0aa203cc34282bb0f7e150421b858304da2d0c5a08b49192639f467c8d5919fa343405189b3136a1fd44ba89790e821b640c481c9075e06cc6518021050a09dc01b837304210086197826504c245c469e8021029234e2007c00d03ba15440798029004a1a140058741005a02040b284d501fe14ac16381630316045403181bf016e032c06780cd22761a5c007840504f21eb43fa8bb71782324c73e8cf90aea2bcc13081b32166456c10585251a2e0764283400d8052009401884190a42003400a80491bb2012c3b78147011604743ff80510e52134429f886f006615fc1a58b428097003400a802500621484014841900de012c028406f809237640b1800d002a00940188521005210640ac804b8a7e012a024c00d002a00940188521005210642a0804902de051c045811d00a21344437857f01662d0c304834b006501260188541001a00540128521005210640248051009713442bf8b43168a33e40428298809300c42a0800d002a0094290802908321a1407f822105662d0c5a28b4700920fec6498e7d19f23404197826504c20adc05183af076226d4371919305ba00840258d8700de34f2025c419099e020c06e885b016500861b7818302aa23c401082bf1b3e0d8401b8835230500360188029004a012c1568ab3001a058c6ec82eb02b204843a982310506013c48882fd0a16033c2f641218a7e022c01280ff0a42106434284cf058a15fc5a18c931cfa33e413090b311b9003602582c1056200940188521005210642a0800d02de05b40ab808b023a0ef402880050f96)))) (q (q (ReplayFast.packedGroup 6 0x43cf81191b2e00f43a981bd0a9900f600288c9001221ac01280010f3e04646cb827f0452015c2068541057201c45a08b45168e2d2c67e89eb17f60a2c48780b901820274055803d00a2118c02f87c5170e1fb44b9854d0df226f202fc0011c1a2e2c6c489da80a3015c2a0828b00be008c70687c513062e1a01ec6d30ba9001600080250f3e00f4002893516360142002c0150009017e02b85410012134400089e112d21f14225403d800a00942f08128800b00940068183020a00940068183080602a402b8155007a0ae4002403d801221ac05a802500ae13443058b45168e34045768bfb121e22e445d88c1005a018c146863711d6098c05b825f101a2a545248269014900b60ca811303e10096004805709a20004012802d10de00f414b82c501061d0c02f840d0a7e06b4715807d168a06940d18d0115da27ac105833d00f20f5c4b881e3104e2a6a02fc29702a6060c08a818b00ce026c2fc82bd1dee05ea01ec009005a21bc012805709a20004159805f081a418c5a18b451696324c73e89eb007a03fc28f808d015a036c07988d90f9a0352079c9351f15036e004886f00ae103407f82b320c62d0c73e8b4b0a3e02b42688b4513d6324c04683d70002020c3a1807502220f2c4b88123089500f60008025126a00f206ac0570566002420c860b168233f45a18e7d1926147c07f85410bf502b607082dd1946045c5ca408d8e6e056c313897080bf00940c1802d000224d42f08d4c805b00040128935005a017c3a3870c805b0004012893500da015c0048e2d0a820acc3058b43168239f46ac8d1b19fa00f407f851f005a23643e6814f1bc607bc4ef83df07ee173c43f898501c20782016c025000224d4016407583a60242036c1831ad9009600a802480cb080c0a98dd904a204dc12182df057900960008065004a041405287531b460bec66b4025801221ac02b842709a200042a082b30b0a2d0c5a28b47192639f44f58bfb004a02a407f851f016a01b428a83af121e097c45d88c1180e01d4091815b190a061203ac0ff0a260cbc15f40258012015c2688427056615042c28b4717f62d144f58b4119fa2d0c649806510d62324487828b0172027406080a100ea023449e8025195209945d086db0e89023602b85410516002426889e112d21f1436c862c80eb015c159800909a2109c43585410b0a2d1c5fd88c9121e0284060809d01722d144f58b4319260004647896f127a00945ad8265180611e4371892e80cb00244358057084e134400082c5011a01d407f851f016a161c1fd8b43168a2d1c6498e7d1a0227ac5fd8515020a243c12f81631bb222e445d8c070d2a178c66b87ff0e52323c642806480eb023402b82c5001221ac21384d10002047c05488c90a7e16140828b43168a2d1c0b18dd91926340457689eb17f6243c05c809d0182028403287290ffe335c2f182fb227605dc031819301b601d403c406580ae0b14004886b09a20004647896f127a03340128b5b0d92019460181a3125d023602b82c5001221ac21384d10002182c5a18b45168e324c73e89eb17f63eec082808d01fe147c05a806d0a2a243c12f88bb180e02b439d892f077a25a40918513004502b60048057084e0b143058b4717f621ac05a890f01fe2d0c73e851f0a2a097c603806d09a22d144f58fbb1926000403e8c8f190a0442046c00900ae109c162860b168a2bb443584d1015a1cec04688b91192080c04c8063051a04941ab8389024d0236004886b00ae134421382c50c162d144f58fbb168e2fec5a08cfd0a82000448780b9011a03044f0896913b61f1406a40ad8012015c21382c50c162d144f58aed1a0221ac268807d191e25bc49e808d117222ec464886b084e134404c806300f2082c1ab882703a20c9204cc15505360af40878106811b002402b8427058a182c5a38bfb1686324c435890f0172027406080a1004a398c066405780ae05940008ccc80af077402b4067831604542fc81be80bf335c62883b71009015e02b81650002241c6b64057802a00044838035820a00b63f689f0801f03440708022801300b40048197001e154405380f9050100b6000810b001304140ee800f0012058c0008dd9005a335c8d2402d833a07a402b839a801307740158009006a00b40078dd905c6023400a816301e6065201ac02d0a7e102c05a88c9001e000407f851f058a02b45a18b41168e324c73e8cfd17f63bbc84f83af006a243c1ba8851048a377c6af8c2f00be36fc0d1803f04b6048c11d402b840a005411b4009802a0022007c00f0056065c00084f11ad9003e033819d005a003c01581970002026410381c702150266015819d0131025e17e809680cf019c016800f080e153c15c8071169234345a08cfd168639f401581970002042c3df87410fea052c08d816f01f2245475c88b9102e0a2c8858d0f17162504470400f823a1544007411d800200ac085c1971c45003e000802b032e35b449a800f01f209ba007c0010056065c6b68935014e019c1fa80f902ea003c06140f7820a0c72015c1dd002a029c015802d020a03cc07ac7ed059503ce0fc81130bce07c40ff8811073d037608c8205059d00ae000802b033a077408280150ea62f1c09a861f0bc6335c0f986f70a99032e0a190b48057019c016801500561054464854f056601c45a38bfb0172) (q (ReplayFast.packedGroup 6 0x1b2006c001006a288402c8001006a288450e8025084e0032048c0010395023626882c50e86350a011c79f0616201437686eb042d003e07f851f001e15f45a18b41168a2d2c73e8d1b1a02008c056820b050e41e202bc0011c761e5c7ae821c806b35b400a8057006901fe06781ae80af015c03f8d6c810300043ef85c7047e265203fc01500fb00043ef8b1e80f70acc720405780ae35b203cc0010a421a142038a0f01160acc82080ff168603b46498e7d19f2099473283f900b607f48ad8387003e0bc44c38b8315a901c615c87b880af005402b406d80021484159806c80af009402b8e2d001a01c46b6407580021484268853d141e15fc5a18e7d0066028c5a08d1b19f2324c04582b301fe07f48ad80ed08ea0fe483c8987029228f2038c001004a14f47168a0f00ce30045a584cd0082095a006c001004a283c0068523056638fc5a18b4717f6019c13e806d81fe0732033c0871ae1015e02b805f1ada009406280618002148434284070a7a283c04582b3208203fc1098043168603b442e8851192639f423a83f90445017e00080250a7a283c13880dd082a021c266852301160acc5a18b41168e084c67c8d1b17f605cc082890f10a2030c18683e107b6050c43f84f9049d015e02b80598212008202bc00119c5012e00085610fbe1d5c1f580451006335c38c8717039500c600085610fbe1d5c1f588030dce05f436887190e2e36844ca402580021d5c0128105006100f6000855f02c2381201cc00119de1d1c6798df1108a254a018c0010eae00c400a81650d4d00c600087570fb62c7a007c2b9099e103428f80ff0afa2d0c5a08b451cfa356457680230012003a012c1651ad900060008a0313fe0594873400f8106032c040800f0b7d008e0d0807a801f219c42d8a4480130dd406883ae800f146c05e40058566143c1534001800a03e4000855100090006012803d02c601b402f80090002001c052804f053a0a142f38061001e11cc19c859509420902007c81311d207ea003c03d004a01640b1805700be14fc004840d000a13443a082d307de2d0c5a08b451cfa346c68089eb00e21eb43db80750046003c018897112de11e4492893d000d00c63db874110b2219403381ab000d003e0048057007a017c0b18005081a14fc16983ef168a01c43d6807500461ec43db89eb1a022d0c73e874109a2003c4b8896f127a00c43718923000d00c602b800900be103426880010096112c1b880e10a59003e0048057007a017c0b18005081a14fc16983ef168a01c43d6807500461edc4f58d011682346c5a18e7d0e82134442c886500ce001c37181a912d6274483c80310142446400740078072083454e807700d62e4400380d10065019e3d887b70ba20ef465480d1119e00c41f84023800a01c43d887b700ae002402f840d0a7e0b4c1f78b4513d634045a08d1b168639f45a58741007a134428c850d00ce238455180390dc625ac4b889d1138e003c432802306ea2e8c1ed813f068a0eb203ac48b0122073c280407180ae0014004805f081a14fc16983ef169234345a08cfd168639f45a2874100e21fd40b7809d00ea0ec405183af0066290c16e82d906e20dd40eb809080eb001408d814b00ae002402f840d0a7e0b4c1f78b4513d61d0426880010a32019c4a0807d012225ac43281d9089501b600280f900ae001416680ef0012017c206853f07de15445a08cfd168639f46498b45004a00f40368189009e016406f851f04c209940cf80750e521fc43958733044e334c10f807109ca073c2388091148603440708ddf1b7e08cc1de407580ae0014004805f081a14fc16683ef1686324c01e802501de2d24686855100da016428f804f01be09841148163168a1fd474b87ad0f6e086415281cf03ce02442b984ef036202dc10a812c80db00f402b8005059a03bc004805f081a14fc1f78b491a1a15445a289eb168639f4649802509a200043a087f51d2e1edc07280ff0a3e00fc130846d048e0ef455d88dd01a203846ef80cd1cf1017e0028551000a0094036800901f2063201ec0050aa2002402b8005007a0fb45a48d0d168a27ac02f87bf0576134400080f900ea01fc3fa814b023601e42308941012225bc4b581df10ca112a03cc0050576002402b803d07da2d2468687bf004a15040dc805f01f201d403f87f5013a046c0a5826d00f202940e48b4119fa01c45a289eb168639f4046407580f2015c2a080050f7e00f400483ed168233f40388b491a1a2d144f58b431cfa0aec03a87410fea052c08d816f013a02360338a4280ff1ca4161827280f300240028025031e05c41e9407191aa378a033c00900ae134428c850d0095017e0028009004a063c3df82bb00ae150400080ef007a10341f68b4316822d2407c8551192639f467e8d0d01e21fd407f851f0e821cac3998513056a09945c586cd18622a6472883b101a203844c28e0d13b900f60028009004a063c036402583ba001600080250f3e001401e8935008a3be40da8ef6807b005401280010f3e001408283b2800b0004012879f000a24d440288010e261fac00080250f3e001449a880510021c4c77986ed0dd60402002c015000200943cf8005126a3da2002c03d00ae0024002802508b201460828290807b00140128001023200f449a817102f203c40e1807f01a63bea01ec105004a) (ReplayFast.packedGroup 6 0x135443582af0012285c2138105001e231400a906316862d045a28c9315da0cf40038019004203fc00240198002000c43584d5142e002408287db001e00541579063168a27ac003842715da0cf46808b4316ea324c5a0853d118a22e4287851b0a4628740448023163a2c5c6c68b610032303412985dd01ae009436586c9129601744b48825012900960008bb11ab21354157802500ee32840718143060d00961578259067d008e000853d0916074c18785711632262c64d4021800621ac26a8a17001204140078015055e418c5a28007084e2bb419e8b4319262d044628021004600160128004800f000401540058a7a1354157800704ca09840028b1d045e08ac0e9830f199e250c58c402580022d842ee802500571dbc0458a1d0d3d0096157826504c2068407140238002205c001842710d6135400782af142e418c5a28aed067a2d046ac8b4319f2002408287db002a22e40b780fb01d205cc568809f025e3c842f185e505ea2052010c0010006109c43584d5001e0abc50b9063168a2bb419e8d01168235645a18c930012041400a853d117e231480d8b611762004c2ee802100ee3284071814304c2048c183402189aa0cf400982af08ee09641c5806904c9003e0008009000604143ed8427142e135445c80210a5e003c0118042801f05543498203009a003c0d74021800604142138a1700822d145768021004700045a187db03ea285c02c8015143a08b2010c0091172055421384d510d6080c0108357061a0d841c48015051a0262010c0630106008200cc2af04aa004c0358180802703ec09e40038002002445c810500261d5c0014013800204140048a1709a6004c20a853d00e22d0c5a08b451cfa2dd46ac89eb004602d407f851f075e0ec41e8890b0032328c41482e705d225c42bc87310e76172c3b08123012900660008013004601e450e8a170a7a10540388b431cfa02d407f851f07623bbc0198b451a02324c2698105055e0024129901b15be006439487310e76289c5c5876f1cc5008e082802a8043000400488b9017e3c82009c00109a6285c08287db001222e40aa81f50d26040c2108043002a2d0c05385e30bca01640d382f500fd00460008020801f000447a842c801b04bc1474009800200940068403002200dc50e803909a221bc00787df007e05c40c1829718a20114569880301060b1437e87190e2e147c07f80910a5e15f45a18b45169639f46808aed13d602b4004808d01ce0cf42928012801f0004008803910de00942688037143a0034201803f02e2060c02b874300460ae4041853d001d010e1598e60806f0004008800d0806009450780370fbe010c01c84d110de00fc51081710306024c77c880115a642ec34285210ede0b8465880830dfa1c6438b891d123e0204297857f01660bb45a08b4701d603f40868375174a346c2cf83da8087000401b87df007e2884401819b100100de0008025141e00440068403006e00e4268803f02e2060c34285210a7a15fc5a18b41168a39f40428d1b1a022bb44f580a3006641e40a780730e86020c15c8525146900fe00a8010807300340088015032d00de01b819900f20812008c0010022008650e8001163e02bc7b4401985723d6400b8ca105e2074415140118002009400880210ea6029401c87df0ffe06ec05280188073000401080a5004a0044006803704ae288401c845902320654082803b814a1d4c0af831e80730004012800d0022008401b82571442006e0828001014a006c0fa4037941e100c03d8b4717f6019c0b881830d0a01d2010c001004200dc0478a21001a0094008803508b20464507840300ce30045a584d1007215fc29781050002058c0bf828d032900e6000808f144200940828001011e1f7c0b18195051a05fc11e83a313ce09d466e87231e4100d600087df0ade054c01a82a9047a0a3201bc001004200440128a0f001a100c15c803716862d045a38e7d19f2346c5fd8067144205c40c18f7f1ed21a1429080a30a7a053c3b7817320f100de507906308be080a010c001004a00442758a0f001a100c291808b058a38fc5a18b47192633e45fd8067144205c40c1868501fe00fc0fe8075136a02ec4b987df1236122c7b48803018e441401c4011800200340cb802100221d4c01b828901ee159c11f87df1ce20f0a01bc0010ea6029c1128227037a3d743ff82e10e462f1a008c001004200340cb80a70022023c0828163032a00d408989e703e100d600087df032a0aac3f681f903da0f0a008c001004a134c010800d040a14840cb8087014e066450784030a7a0ae4038804316862d045a2810510a239f468d8d0113d600cc0148195059604bc1368729028a0f840088a35048a00ec6504029810e148401984d301be07e4004805b006e04d412287291942007e00b801f04190086000800d032e08140cc8025080601e43ef80210ea61ffc0538018804303fc0458521010e283c26982c50b0e2d0c5a38c931cfa33e45fd803f164e002402d817302d2243a006c001006a288400a8001001a00d450e8a2113ea0094014811f0a461084010806718022d2c71f82c5020a0a0a010c021020a058a006c001006a288400a8001006a28840288001006a288450e89f5004a003420a8061099a2d1c5fd8067002a017a006c001006a288400a800c80db109c72040598842))) (q (q (ReplayFast.packedGroup 5 0x22e4082826b01b2319c36880151b461bbc20d40058006002c0048005119622fc20a853d142e003c04380070a42004426884590afe2d0c6498e7d16ea33e40518033002a0a4417780ff001a1454732843e8023000c00480051196003c003800b00f200543a98046801f000450e8056800f002400288cb0006092c102800b142e22e40038015014a00ec0164007810e21ac2688415117e0acc720808b0a462d0c5a28c9319f22bb44da81731242094c80d8adf000e0c4479b8013056d001e1ab8353002e0bca002c003000a005400d40058006002c00284210566285c00a801100b22d0c021806d096a0122002c00304060322001c003000a00c402540058002000c00488b9000a232c0b18f21000e003c00a82910bce11640fc80a70329003e0008007001222e400180051196058c79087df023206541728001001222e400180051196058c790800702320654029823904d617e405881af004e223c1e040078002000c00480051196134c50b88b904d618840b18f21082a1f7c16280070a3e00542c38b4319262dd467c801101162c9c006c0ff016a022c84e809522b616bc5ab901a800f058c00a85e30bce0af40ca828d01b216f2002c003000a005401a40058002000c2698a170fbe054c2b782a904520b1400280ff0842147c00a858700fa2d0c50e8c9301160982002c00100061f7c2b781530552002445c806504060de463b8d9e8007000400488b9000600143ab803d11961f6c77a880105c21c5c38a81f702ce3262002c003000a0414003800d08b20054148400d800200140038009020a1f6c00188b9002a0a447bf8a1d001a1ca43ff82e10bc60bec0c88f20801b000415c8a1720c62d144f58aed1a0214f445f88c5084e21ac2698f0d21da25c44b782531722247c56f8a99181a097403b81b705e6082424281d51295001e0828003002a00040fa81550fb6002445c82e50059001600080030012001446587db000e00342908a1d008900360008003001200144658007016a285c20a853d00e22d0c67c8e7d117e00547bf8a1d001a30c480d915b0bea05bc778400d8002003c00480051196000c20a8a170572001c05a80151efe287429e8071168a27ac6808b411ab22d0c67c8e7d09a600344b8891d04a62b7c00c400d80023dfc50e87db001222e439487310e761ffc5c5876f05c226cc2f187630ed60034790401992e2248448f80190762007c1784019948e03f410781b700a9003e0008009000a232c0018415142e0ae400380151efe2874053853d00e22d0c73e8b451a0200a407a400782320b22002c003020a05aa001c00100120abc00180050eae04ac01e40058006) (ReplayFast.packedGroup 2 0x1400480071196058c3ef8003033a00740f28284801f00340048005000e232c001800b002a003c22c8282801f00040018007000a002446588b904d6003400a819d046a033c096802f0835003600080030012001c46588b9000a058c790801500de013a003c001000600143ef856f02a60aac0f482a90012)) (q (ReplayFast.packedGroup 1 0x25a004c0f90005001e2a88002800b0774001c00100060024510877280070024001800b000a001c4658163001a003c008845904ce0a52008c001001e) (ReplayFast.packedGroup 0 0x80030012001c0028c750aa206346b44007800a065c0048007014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok685280 : (runProg 6 (evenMask 217) (s685280,get4 s685280 0) p685280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  intro h40 h60 h80 h94 h109 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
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
  have good : Claims4 f s685280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z2485 u80 80) u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z579,(R u60 Z3270 60),Z579,Z579⟩,⟨Z1200,Z3832,Z1200,Z1200⟩,Z1828⟩,⟨⟨Z160,(R u49 Z2700 49),Z160,Z160⟩,⟨Z738,Z3388,Z738,Z738⟩,(R u89 Z1318 89),Z2018⟩,⟨⟨Z269,Z2834,Z269,Z269⟩,⟨Z927,Z3531,Z927,Z927⟩,(R u89 Z1485 89),(R u41 Z2172 41)⟩,⟨⟨(R u40 Z357 40),Z3119,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1065 u17 17),Z3694,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1629,Z2342⟩⟩,⟨⟨⟨Z61,(R u49 Z2528 49),Z61,Z61⟩,⟨(R Z614 u80 80),Z3298,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1216,Z3863,Z1216,Z1216⟩,Z1871⟩,⟨⟨Z183,Z2746,Z183,Z183⟩,⟨Z770,Z3427,Z770,Z770⟩,(R u89 Z1369 89),(R u40 Z2036 40)⟩,⟨⟨Z291,(R u60 Z2959 60),Z291,Z291⟩,⟨Z956,Z3564,Z956,Z956⟩,Z1515,(R u105 Z2210 105)⟩,⟨⟨Z470,Z3168,Z470,Z470⟩,⟨Z1105,Z3730,Z1105,Z1105⟩,Z1727,Z2372⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u49 Z2591 49),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z652,Z3323,Z652,Z652⟩,⟨Z1237,Z3879,Z1237,Z1237⟩,(R u40 Z1926 40)⟩,⟨⟨(R u1 Z206 1),Z2792,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z787,Z3454,Z787,Z787⟩,(R u60 Z1404 60),(R u40 Z2054 40)⟩,⟨⟨Z310,(R u60 Z3006 60),Z310,Z310⟩,⟨Z991,Z3614,Z991,Z991⟩,Z1563,(R u60 Z2242 60)⟩,⟨⟨Z500,Z3211,Z500,Z500⟩,⟨(R (R Z1146 u94 94) u118 118),Z3764,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1756,Z2396⟩⟩,⟨⟨⟨Z139,Z2641,Z139,Z139⟩,⟨Z695,Z3343,Z695,Z695⟩,⟨(R u25 Z1256 25),Z3907,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1968⟩,⟨⟨Z249,Z2815,Z249,Z249⟩,⟨Z898,Z3500,Z898,Z898⟩,Z1434,(R u41 Z2125 41)⟩,⟨⟨Z334,(R u60 Z3066 60),Z334,Z334⟩,⟨Z1029,Z3649,Z1029,Z1029⟩,Z1589,(R u41 Z2287 41)⟩,⟨⟨(R Z536 u9 9),Z3236,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1173,Z3793,Z1173,Z1173⟩,(R Z1791 u33 33),Z2425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2491 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z588,Z3274,Z588,Z588⟩,⟨Z1204,Z3848,Z1204,Z1204⟩,(R u40 Z1836 40)⟩,⟨⟨Z165,(R u113 Z2720 113),Z165,Z165⟩,⟨Z745,Z3394,Z745,Z745⟩,(R Z1340 u94 94),Z2022⟩,⟨⟨Z276,(R u40 Z2843 40),Z276,Z276⟩,⟨(R Z933 u81 81),Z3538,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1492 89),(R u41 Z2183 41)⟩,⟨⟨(R u40 Z369 40),Z3133,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1071,Z3703,Z1071,Z1071⟩,Z1639,Z2346⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2532 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z618,Z3305,Z618,Z618⟩,⟨Z1220,Z3867,Z1220,Z1220⟩,Z1880⟩,⟨⟨Z187,Z2750,Z187,Z187⟩,⟨(R Z774 u80 80),Z3433,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u89 Z1379 89),(R u40 Z2040 40)⟩,⟨⟨Z295,Z2963,Z295,Z295⟩,⟨Z968,Z3572,Z968,Z968⟩,Z1519,Z2223⟩,⟨⟨Z474,Z3177,Z474,Z474⟩,⟨Z1116,Z3741,Z1116,Z1116⟩,(R Z1733 u33 33),(R Z2378 u109 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2614 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z670 u73 73) u109 109),Z3327,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,⟨Z1241,Z3883,Z1241,Z1241⟩,Z1934⟩,⟨⟨(R u65 Z221 65),Z2796,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z791,Z3460,Z791,Z791⟩,Z1408,(R u41 Z2086 41)⟩,⟨⟨Z317,Z3018,Z317,Z317⟩,⟨Z998,Z3618,Z998,Z998⟩,Z1570,Z2256⟩,⟨⟨(R Z507 u73 73),Z3224,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1160,Z3771,Z1160,Z1160⟩,(R Z1762 u97 97),Z2400⟩⟩,⟨⟨⟨Z148,(R u60 Z2645 60),Z148,Z148⟩,⟨Z704,Z3352,Z704,Z704⟩,⟨(R u89 Z1272 89),Z3911,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z256,Z2819,Z256,Z256⟩,⟨Z902,Z3508,Z902,Z902⟩,(R Z1444 u124 124),(R u105 Z2145 105)⟩,⟨⟨Z341,(R u60 Z3074 60),Z341,Z341⟩,⟨(R Z1038 u116 116),Z3661,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1596,(R u41 Z2294 41)⟩,⟨⟨Z545,Z3247,Z545,Z545⟩,⟨Z1182,Z3813,Z1182,Z1182⟩,Z1799,(R Z2431 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u113 Z2507 113),Z35,Z35⟩,⟨Z594,Z3279,Z594,Z594⟩,⟨Z1208,Z3855,Z1208,Z1208⟩,Z1853⟩,⟨⟨Z175,(R Z2731 u118 118),Z175,Z175⟩,⟨Z749,Z3412,Z749,Z749⟩,(R u25 Z1345 25),(R Z2026 u104 104)⟩,⟨⟨Z283,Z2875,Z283,Z283⟩,⟨Z942,Z3543,Z942,Z942⟩,Z1504,Z2195⟩,⟨⟨Z385,(R (R Z3156 u109 109) u121 121),Z385,Z385⟩,⟨Z1082,Z3710,Z1082,Z1082⟩,(R Z1654 u94 94),Z2350⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2558 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z627,(R Z3312 u124 124),Z627,Z627⟩,⟨Z1229,Z3871,Z1229,Z1229⟩,(R Z1897 u33 33)⟩,⟨⟨Z191,Z2754,Z191,Z191⟩,⟨Z779,Z3439,Z779,Z779⟩,(R u89 Z1383 89),(R u40 Z2044 40)⟩,⟨⟨Z302,Z2990,Z302,Z302⟩,⟨Z972,Z3579,Z972,Z972⟩,Z1555,(R u60 Z2233 60)⟩,⟨⟨Z478,Z3181,Z478,Z478⟩,⟨Z1121,Z3755,Z1121,Z1121⟩,(R Z1737 u33 33),Z2385⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u60 Z2633 60),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z679,Z3332,Z679,Z679⟩,⟨Z1245,Z3893,Z1245,Z1245⟩,(R u40 Z1938 40)⟩,⟨⟨(R u65 Z231 65),Z2803,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z795,Z3465,Z795,Z795⟩,(R u60 Z1412 60),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z322,(R (R Z3048 u121 121) u124 124),Z322,Z322⟩,⟨Z1010,Z3633,Z1010,Z1010⟩,Z1581,Z2264⟩,⟨⟨Z517,Z3228,Z517,Z517⟩,⟨Z1164,Z3778,Z1164,Z1164⟩,Z1771,Z2404⟩⟩,⟨⟨⟨Z152,Z2651,Z152,Z152⟩,⟨(R Z719 u80 80),Z3363,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1288,(R u40 Z1986 40)⟩,⟨⟨Z260,Z2823,Z260,Z260⟩,⟨(R Z907 u17 17),Z3514,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1452 25),(R u105 Z2149 105)⟩,⟨⟨Z345,(R u60 Z3078 60),Z345,Z345⟩,⟨Z1044,Z3668,Z1044,Z1044⟩,Z1600,Z2331⟩,⟨⟨(R Z562 u73 73),Z3262,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1188,Z3823,Z1188,Z1188⟩,Z1809,(R u40 Z2440 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2524 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z601,(R u60 Z3283 60),Z601,Z601⟩,⟨Z1212,Z3859,Z1212,Z1212⟩,(R (R Z1867 u104 104) u116 116)⟩,⟨⟨Z179,Z2742,Z179,Z179⟩,⟨Z763,Z3420,Z763,Z763⟩,(R u25 Z1356 25),(R u40 Z2032 40)⟩,⟨⟨Z287,(R (R (R Z2892 u104 104) u116 116) u118 118),Z287,Z287⟩,⟨Z946,Z3557,Z946,Z946⟩,Z1511,(R u105 Z2200 105)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3164,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1101,Z3719,Z1101,Z1101⟩,Z1712,Z2368⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2579 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z643 u9 9),Z3319,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1233,Z3875,Z1233,Z1233⟩,Z1913⟩,⟨⟨(R u1 Z195 1),Z2787,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z783,Z3447,Z783,Z783⟩,Z1400,(R u40 Z2048 40)⟩,⟨⟨Z306,(R (R Z2996 u121 121) u124 124),Z306,Z306⟩,⟨(R Z984 u81 81),Z3595,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1559,Z2238⟩,⟨⟨Z496,(R Z3207 u94 94),Z496,Z496⟩,⟨(R Z1142 u94 94),Z3760,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1752,Z2389⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u60 Z2637 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z691,Z3337,Z691,Z691⟩,⟨Z1249,Z3901,Z1249,Z1249⟩,Z1949⟩,⟨⟨(R u65 Z238 65),Z2807,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z894,Z3491,Z894,Z894⟩,Z1426,(R u41 Z2120 41)⟩,⟨⟨Z330,(R u60 Z3056 60),Z330,Z330⟩,⟨Z1015,Z3641,Z1015,Z1015⟩,Z1585,(R u41 Z2277 41)⟩,⟨⟨Z522,Z3232,Z522,Z522⟩,⟨Z1169,Z3784,Z1169,Z1169⟩,(R Z1786 u33 33),Z2415⟩⟩,⟨⟨⟨Z156,(R u49 Z2688 49),Z156,Z156⟩,⟨Z724,Z3375,Z724,Z724⟩,(R u25 Z1298 25),Z2014⟩,⟨⟨Z264,Z2830,Z264,Z264⟩,⟨Z922,Z3524,Z922,Z922⟩,(R u25 Z1465 25),(R u105 Z2153 105)⟩,⟨⟨Z351,Z3109,Z351,Z351⟩,⟨Z1056,Z3689,Z1056,Z1056⟩,Z1605,Z2338⟩,⟨⟨Z568,Z3266,Z568,Z568⟩,⟨Z1196,Z3828,Z1196,Z1196⟩,Z1818,Z2467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2486 u80 80) u104 104),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z580,(R u60 Z3271 60),Z580,Z580⟩,⟨Z1201,Z3842,Z1201,Z1201⟩,(R u40 Z1831 40)⟩,⟨⟨Z161,Z2705,Z161,Z161⟩,⟨Z739,Z3390,Z739,Z739⟩,(R u89 Z1322 89),Z2019⟩,⟨⟨Z270,Z2835,Z270,Z270⟩,⟨Z928,Z3533,Z928,Z928⟩,(R u89 Z1486 89),(R u41 Z2173 41)⟩,⟨⟨(R u40 Z360 40),Z3121,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1067 u17 17),Z3697,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1630,Z2343⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2529 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z615,Z3299,Z615,Z615⟩,⟨Z1217,Z3864,Z1217,Z1217⟩,Z1873⟩,⟨⟨Z184,Z2747,Z184,Z184⟩,⟨(R Z771 u80 80),Z3428,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u89 Z1370 89),(R u40 Z2037 40)⟩,⟨⟨Z292,(R u60 Z2960 60),Z292,Z292⟩,⟨(R Z960 u17 17),Z3566,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1516,(R u105 Z2211 105)⟩,⟨⟨Z471,Z3173,Z471,Z471⟩,⟨Z1112,Z3733,Z1112,Z1112⟩,Z1728,Z2373⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2600,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z658,Z3324,Z658,Z658⟩,⟨Z1238,Z3880,Z1238,Z1238⟩,(R u40 Z1927 40)⟩,⟨⟨(R u1 Z211 1),Z2793,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z788,Z3455,Z788,Z788⟩,Z1405,(R u40 Z2055 40)⟩,⟨⟨Z314,(R u60 Z3009 60),Z314,Z314⟩,⟨Z992,Z3615,Z992,Z992⟩,Z1567,(R u60 Z2243 60)⟩,⟨⟨Z501,Z3219,Z501,Z501⟩,⟨(R (R Z1147 u94 94) u118 118),Z3765,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1757,Z2397⟩⟩,⟨⟨⟨Z141,(R u60 Z2642 60),Z141,Z141⟩,⟨Z696,Z3345,Z696,Z696⟩,⟨(R u25 Z1257 25),Z3908,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R (R Z1971 u104 104) u118 118)⟩,⟨⟨Z250,Z2816,Z250,Z250⟩,⟨Z899,Z3503,Z899,Z899⟩,Z1437,(R u41 Z2127 41)⟩,⟨⟨Z335,(R u60 Z3068 60),Z335,Z335⟩,⟨Z1032,Z3651,Z1032,Z1032⟩,Z1593,(R u41 Z2288 41)⟩,⟨⟨(R Z538 u9 9),Z3240,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1176,Z3803,Z1176,Z1176⟩,Z1796,Z2426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2495 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z590,(R u60 Z3275 60),Z590,Z590⟩,⟨Z1205,Z3849,Z1205,Z1205⟩,(R u40 Z1837 40)⟩,⟨⟨Z172,(R u113 Z2724 113),Z172,Z172⟩,⟨Z746,Z3395,Z746,Z746⟩,Z1341,Z2023⟩,⟨⟨Z277,(R u40 Z2846 40),Z277,Z277⟩,⟨(R Z934 u81 81),Z3539,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1497 u94 94),(R u41 Z2184 41)⟩,⟨⟨Z374,Z3135,Z374,Z374⟩,⟨Z1072,Z3704,Z1072,Z1072⟩,Z1641,Z2347⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2548,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z620,Z3306,Z620,Z620⟩,⟨Z1221,Z3868,Z1221,Z1221⟩,(R Z1893 u33 33)⟩,⟨⟨Z188,Z2751,Z188,Z188⟩,⟨(R Z775 u80 80),Z3434,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u89 Z1380 89),(R u40 Z2041 40)⟩,⟨⟨Z296,Z2964,Z296,Z296⟩,⟨Z969,Z3575,Z969,Z969⟩,Z1520,(R u60 Z2229 60)⟩,⟨⟨Z475,Z3178,Z475,Z475⟩,⟨Z1117,Z3742,Z1117,Z1117⟩,(R Z1734 u33 33),(R Z2380 u109 109)⟩⟩,⟨⟨⟨Z113,(R u113 Z2616 113),Z113,Z113⟩,⟨Z671,Z3328,Z671,Z671⟩,⟨Z1242,Z3884,Z1242,Z1242⟩,(R u40 Z1935 40)⟩,⟨⟨(R u65 Z225 65),Z2797,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z792,Z3462,Z792,Z792⟩,(R u60 Z1409 60),(R u41 Z2090 41)⟩,⟨⟨Z318,(R Z3025 u57 57),Z318,Z318⟩,⟨Z999,Z3619,Z999,Z999⟩,Z1571,Z2258⟩,⟨⟨(R Z509 u73 73),Z3225,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1161,Z3773,Z1161,Z1161⟩,(R Z1763 u97 97),Z2401⟩⟩,⟨⟨⟨Z149,(R u60 Z2646 60),Z149,Z149⟩,⟨Z706,Z3355,Z706,Z706⟩,⟨(R u89 Z1273 89),Z3915,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z257,Z2820,Z257,Z257⟩,⟨Z903,Z3509,Z903,Z903⟩,(R Z1445 u124 124),(R u105 Z2146 105)⟩,⟨⟨Z342,(R u60 Z3075 60),Z342,Z342⟩,⟨(R Z1040 u116 116),Z3663,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1597,(R u41 Z2295 41)⟩,⟨⟨Z547,Z3258,Z547,Z547⟩,⟨Z1183,Z3816,Z1183,Z1183⟩,Z1800,(R Z2434 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u113 Z2511 113),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z595,Z3280,Z595,Z595⟩,⟨Z1209,Z3856,Z1209,Z1209⟩,Z1859⟩,⟨⟨Z176,Z2736,Z176,Z176⟩,⟨Z750,Z3413,Z750,Z750⟩,(R u25 Z1352 25),(R Z2027 u104 104)⟩,⟨⟨Z284,(R (R (R Z2887 u104 104) u116 116) u118 118),Z284,Z284⟩,⟨Z943,Z3548,Z943,Z943⟩,Z1508,(R u105 Z2197 105)⟩,⟨⟨Z391,(R (R Z3157 u109 109) u121 121),Z391,Z391⟩,⟨(R Z1093 u81 81),Z3713,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R (R Z1655 u80 80) u94 94),Z2351⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2574 u116 116) u118 118),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z628,(R Z3313 u124 124),Z628,Z628⟩,⟨Z1230,Z3872,Z1230,Z1230⟩,Z1900⟩,⟨⟨Z192,Z2755,Z192,Z192⟩,⟨Z780,Z3441,Z780,Z780⟩,Z1392,(R u40 Z2045 40)⟩,⟨⟨Z303,Z2992,Z303,Z303⟩,⟨Z980,Z3589,Z980,Z980⟩,Z1556,(R u60 Z2235 60)⟩,⟨⟨Z479,Z3182,Z479,Z479⟩,⟨Z1122,Z3756,Z1122,Z1122⟩,Z1749,Z2386⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2634,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z680,Z3333,Z680,Z680⟩,⟨Z1246,Z3896,Z1246,Z1246⟩,(R u40 Z1939 40)⟩,⟨⟨(R u65 Z232 65),Z2804,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z796,Z3467,Z796,Z796⟩,(R u60 Z1413 60),Z2117⟩,⟨⟨Z323,(R (R Z3049 u121 121) u124 124),Z323,Z323⟩,⟨Z1011,Z3635,Z1011,Z1011⟩,Z1582,Z2267⟩,⟨⟨Z518,Z3229,Z518,Z518⟩,⟨Z1165,Z3780,Z1165,Z1165⟩,Z1774,Z2408⟩⟩,⟨⟨⟨Z153,Z2681,Z153,Z153⟩,⟨(R (R Z720 u80 80) u94 94),Z3366,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u25 Z1289 25),(R u40 Z1987 40)⟩,⟨⟨Z261,Z2827,Z261,Z261⟩,⟨(R Z908 u17 17),Z3515,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1453 25),(R u105 Z2150 105)⟩,⟨⟨Z346,Z3105,Z346,Z346⟩,⟨Z1045,Z3670,Z1045,Z1045⟩,Z1601,Z2332⟩,⟨⟨(R Z564 u73 73),Z3263,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1192,Z3824,Z1192,Z1192⟩,Z1810,(R u40 Z2449 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2525 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z607,Z3292,Z607,Z607⟩,⟨Z1213,Z3860,Z1213,Z1213⟩,(R Z1868 u116 116)⟩,⟨⟨Z180,Z2743,Z180,Z180⟩,⟨Z765,Z3422,Z765,Z765⟩,(R u25 Z1357 25),(R u40 Z2033 40)⟩,⟨⟨Z288,Z2946,Z288,Z288⟩,⟨Z953,Z3559,Z953,Z953⟩,Z1512,(R u105 Z2207 105)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3165,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1102,Z3722,Z1102,Z1102⟩,Z1724,Z2369⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2586 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z644 u9 9),Z3320,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1234,Z3876,Z1234,Z1234⟩,(R (R Z1922 u97 97) u109 109)⟩,⟨⟨(R u1 Z199 1),Z2789,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z784,Z3449,Z784,Z784⟩,(R u60 Z1401 60),(R u40 Z2049 40)⟩,⟨⟨Z307,Z2999,Z307,Z307⟩,⟨(R Z986 u81 81),Z3596,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1560,(R u60 Z2239 60)⟩,⟨⟨Z497,(R (R Z3208 u94 94) u118 118),Z497,Z497⟩,⟨(R (R Z1143 u94 94) u118 118),Z3761,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1753,Z2390⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2638,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z692,Z3339,Z692,Z692⟩,⟨Z1250,Z3902,Z1250,Z1250⟩,Z1955⟩,⟨⟨(R u65 Z239 65),Z2808,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z895,Z3493,Z895,Z895⟩,Z1428,(R u41 Z2121 41)⟩,⟨⟨Z331,(R u60 Z3060 60),Z331,Z331⟩,⟨Z1017,Z3642,Z1017,Z1017⟩,Z1586,(R u41 Z2281 41)⟩,⟨⟨Z529,Z3233,Z529,Z529⟩,⟨Z1170,Z3787,Z1170,Z1170⟩,(R Z1787 u33 33),Z2416⟩⟩,⟨⟨⟨Z157,(R u49 Z2692 49),Z157,Z157⟩,⟨Z735,Z3376,Z735,Z735⟩,Z1314,Z2015⟩,⟨⟨Z265,Z2831,Z265,Z265⟩,⟨Z924,Z3525,Z924,Z924⟩,(R u25 Z1466 25),Z2169⟩,⟨⟨Z352,Z3113,Z352,Z352⟩,⟨Z1057,Z3690,Z1057,Z1057⟩,Z1606,Z2339⟩,⟨⟨Z569,Z3267,Z569,Z569⟩,⟨Z1197,Z3829,Z1197,Z1197⟩,(R u40 Z1824 40),Z2473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z2487 u80 80) u104 104),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z586,Z3272,Z586,Z586⟩,⟨Z1202,Z3843,Z1202,Z1202⟩,Z1834⟩,⟨⟨Z163,(R u113 Z2718 113),Z163,Z163⟩,⟨Z741,Z3392,Z741,Z741⟩,(R u89 Z1323 89),Z2020⟩,⟨⟨Z272,Z2839,Z272,Z272⟩,⟨(R Z930 u81 81),Z3534,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u89 Z1490 89),(R u41 Z2181 41)⟩,⟨⟨(R u40 Z362 40),(R Z3130 u57 57),(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R Z1068 u17 17),Z3699,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1631,Z2344⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2530 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z616 u80 80),Z3300,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1218,Z3865,Z1218,Z1218⟩,Z1874⟩,⟨⟨Z185,Z2748,Z185,Z185⟩,⟨(R Z772 u80 80),Z3430,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u89 Z1371 89),(R u40 Z2038 40)⟩,⟨⟨Z293,(R u60 Z2961 60),Z293,Z293⟩,⟨(R Z962 u17 17),Z3569,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1517,(R u105 Z2212 105)⟩,⟨⟨Z472,Z3175,Z472,Z472⟩,⟨Z1114,Z3735,Z1114,Z1114⟩,Z1731,Z2374⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u113 Z2612 113),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z666 u73 73) u109 109),Z3325,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,⟨Z1239,Z3881,Z1239,Z1239⟩,(R u40 Z1928 40)⟩,⟨⟨(R u1 Z213 1),Z2794,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z789,Z3456,Z789,Z789⟩,Z1406,(R u40 Z2056 40)⟩,⟨⟨Z315,Z3016,Z315,Z315⟩,⟨Z993,Z3616,Z993,Z993⟩,Z1568,Z2245⟩,⟨⟨Z503,Z3222,Z503,Z503⟩,⟨Z1148,Z3767,Z1148,Z1148⟩,(R Z1760 u97 97),Z2398⟩⟩,⟨⟨⟨Z146,(R u60 Z2643 60),Z146,Z146⟩,⟨Z697,Z3347,Z697,Z697⟩,⟨(R u25 Z1261 25),Z3909,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1972 u104 104)⟩,⟨⟨Z251,Z2817,Z251,Z251⟩,⟨Z900,Z3505,Z900,Z900⟩,(R Z1442 u124 124),Z2143⟩,⟨⟨Z336,(R u60 Z3072 60),Z336,Z336⟩,⟨Z1036,Z3654,Z1036,Z1036⟩,Z1594,(R u41 Z2289 41)⟩,⟨⟨Z543,Z3245,Z543,Z543⟩,⟨Z1177,Z3806,Z1177,Z1177⟩,Z1797,Z2427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z591,(R u60 Z3276 60),Z591,Z591⟩,⟨Z1206,Z3852,Z1206,Z1206⟩,Z1842⟩,⟨⟨Z173,(R u113 Z2725 113),Z173,Z173⟩,⟨Z747,Z3397,Z747,Z747⟩,(R u25 Z1342 25),(R Z2024 u104 104)⟩,⟨⟨Z281,(R u40 Z2852 40),Z281,Z281⟩,⟨Z936,Z3540,Z936,Z936⟩,Z1502,(R u41 Z2185 41)⟩,⟨⟨Z380,(R (R Z3152 u109 109) u121 121),Z380,Z380⟩,⟨Z1076,Z3706,Z1076,Z1076⟩,Z1650,Z2348⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2556 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z621,Z3310,Z621,Z621⟩,⟨Z1227,Z3869,Z1227,Z1227⟩,(R Z1894 u33 33)⟩,⟨⟨Z189,Z2752,Z189,Z189⟩,⟨Z776,Z3436,Z776,Z776⟩,(R u89 Z1381 89),(R u40 Z2042 40)⟩,⟨⟨Z298,Z2965,Z298,Z298⟩,⟨Z970,Z3577,Z970,Z970⟩,Z1525,(R u60 Z2231 60)⟩,⟨⟨Z476,Z3179,Z476,Z476⟩,⟨Z1118,Z3746,Z1118,Z1118⟩,(R Z1735 u33 33),Z2382⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2617 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z676,Z3330,Z676,Z676⟩,⟨Z1243,Z3885,Z1243,Z1243⟩,(R u40 Z1936 40)⟩,⟨⟨(R u65 Z226 65),Z2801,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z793,Z3463,Z793,Z793⟩,(R u60 Z1410 60),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z319,Z3042,Z319,Z319⟩,⟨Z1005,Z3620,Z1005,Z1005⟩,Z1572,Z2260⟩,⟨⟨(R Z510 u73 73),Z3226,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1162,Z3774,Z1162,Z1162⟩,Z1765,Z2402⟩⟩,⟨⟨⟨Z150,Z2647,Z150,Z150⟩,⟨Z715,Z3359,Z715,Z715⟩,⟨(R u89 Z1277 89),Z3916,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1977⟩,⟨⟨Z258,Z2821,Z258,Z258⟩,⟨(R Z904 u17 17),Z3510,(R Z904 u17 17),(R Z904 u17 17)⟩,(R Z1446 u124 124),(R u105 Z2147 105)⟩,⟨⟨Z343,(R u60 Z3076 60),Z343,Z343⟩,⟨(R Z1041 u116 116),Z3665,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1598,Z2300⟩,⟨⟨Z556,Z3260,Z556,Z556⟩,⟨Z1184,Z3820,Z1184,Z1184⟩,Z1801,Z2435⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z599,(R u60 Z3281 60),Z599,Z599⟩,⟨Z1210,Z3857,Z1210,Z1210⟩,(R (R Z1865 u104 104) u116 116)⟩,⟨⟨Z177,Z2737,Z177,Z177⟩,⟨Z761,Z3417,Z761,Z761⟩,(R u25 Z1353 25),(R Z2028 u104 104)⟩,⟨⟨Z285,(R (R (R Z2889 u104 104) u116 116) u118 118),Z285,Z285⟩,⟨Z944,Z3553,Z944,Z944⟩,Z1509,(R u105 Z2198 105)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3158,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1094 u81 81),Z3715,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R (R Z1656 u80 80) u94 94),Z2366⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z633,Z3317,Z633,Z633⟩,⟨Z1231,Z3873,Z1231,Z1231⟩,Z1901⟩,⟨⟨Z193,Z2757,Z193,Z193⟩,⟨Z781,Z3445,Z781,Z781⟩,Z1394,(R u40 Z2046 40)⟩,⟨⟨Z304,(R (R Z2993 u121 121) u124 124),Z304,Z304⟩,⟨Z981,Z3591,Z981,Z981⟩,Z1557,Z2236⟩,⟨⟨(R Z483 u9 9),Z3184,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1127,Z3758,Z1127,Z1127⟩,Z1750,Z2387⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z688,Z3335,Z688,Z688⟩,⟨Z1247,Z3897,Z1247,Z1247⟩,(R u40 Z1940 40)⟩,⟨⟨(R u65 Z233 65),Z2805,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z797,Z3488,Z797,Z797⟩,(R u60 Z1414 60),(R u41 Z2118 41)⟩,⟨⟨Z328,(R u60 Z3054 60),Z328,Z328⟩,⟨Z1012,Z3637,Z1012,Z1012⟩,Z1583,(R Z2272 u124 124)⟩,⟨⟨Z519,Z3230,Z519,Z519⟩,⟨Z1166,Z3782,Z1166,Z1166⟩,Z1783,Z2413⟩⟩,⟨⟨⟨Z154,(R u49 Z2682 49),Z154,Z154⟩,⟨(R (R Z721 u80 80) u94 94),Z3368,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u25 Z1290 25),Z1995⟩,⟨⟨Z262,Z2828,Z262,Z262⟩,⟨Z920,Z3521,Z920,Z920⟩,(R u25 Z1460 25),(R u105 Z2151 105)⟩,⟨⟨Z347,Z3107,Z347,Z347⟩,⟨Z1046,Z3672,Z1046,Z1046⟩,Z1602,Z2333⟩,⟨⟨Z565,Z3264,Z565,Z565⟩,⟨Z1193,Z3826,Z1193,Z1193⟩,(R Z1815 u97 97),Z2458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u49 Z2526 49),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z612 u80 80),Z3293,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1214,Z3861,Z1214,Z1214⟩,(R (R Z1869 u104 104) u116 116)⟩,⟨⟨Z181,Z2744,Z181,Z181⟩,⟨Z768,Z3424,Z768,Z768⟩,Z1366,(R u40 Z2034 40)⟩,⟨⟨Z289,(R u60 Z2957 60),Z289,Z289⟩,⟨Z954,Z3560,Z954,Z954⟩,Z1513,(R u105 Z2208 105)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3166,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1103,Z3724,Z1103,Z1103⟩,Z1725,Z2370⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2588 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z646,Z3321,Z646,Z646⟩,⟨Z1235,Z3877,Z1235,Z1235⟩,(R (R Z1923 u97 97) u109 109)⟩,⟨⟨(R u1 Z200 1),Z2790,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z785,Z3451,Z785,Z785⟩,Z1402,(R u40 Z2050 40)⟩,⟨⟨Z308,(R u60 Z3004 60),Z308,Z308⟩,⟨(R Z988 u81 81),Z3598,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1561,(R u60 Z2240 60)⟩,⟨⟨Z498,(R (R Z3209 u94 94) u118 118),Z498,Z498⟩,⟨(R Z1144 u118 118),Z3762,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1754,Z2391⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u60 Z2639 60),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z693,Z3340,Z693,Z693⟩,⟨Z1252,Z3903,Z1252,Z1252⟩,Z1957⟩,⟨⟨Z244,Z2810,Z244,Z244⟩,⟨Z896,Z3495,Z896,Z896⟩,Z1431,(R u41 Z2123 41)⟩,⟨⟨Z332,(R u60 Z3061 60),Z332,Z332⟩,⟨Z1021,Z3644,Z1021,Z1021⟩,Z1587,(R u41 Z2282 41)⟩,⟨⟨Z530,Z3234,Z530,Z530⟩,⟨Z1171,Z3789,Z1171,Z1171⟩,(R Z1788 u33 33),Z2417⟩⟩,⟨⟨⟨Z158,(R u49 Z2694 49),Z158,Z158⟩,⟨Z736,Z3378,Z736,Z736⟩,(R u89 Z1316 89),Z2016⟩,⟨⟨Z266,Z2832,Z266,Z266⟩,⟨Z925,Z3528,Z925,Z925⟩,Z1471,Z2170⟩,⟨⟨Z353,Z3114,Z353,Z353⟩,⟨Z1058,Z3691,Z1058,Z1058⟩,Z1627,Z2340⟩,⟨⟨Z573,Z3268,Z573,Z573⟩,⟨Z1198,Z3830,Z1198,Z1198⟩,(R u40 Z1825 40),(R Z2482 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2490 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z587,Z3273,Z587,Z587⟩,⟨Z1203,Z3847,Z1203,Z1203⟩,(R u40 Z1835 40)⟩,⟨⟨Z164,(R u113 Z2719 113),Z164,Z164⟩,⟨Z742,Z3393,Z742,Z742⟩,(R u89 Z1324 89),Z2021⟩,⟨⟨Z275,Z2840,Z275,Z275⟩,⟨(R Z932 u81 81),Z3536,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u89 Z1491 89),(R u41 Z2182 41)⟩,⟨⟨(R u40 Z366 40),(R Z3131 u57 57),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1070,Z3701,Z1070,Z1070⟩,Z1632,Z2345⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2531 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z617 u80 80),Z3304,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1219,Z3866,Z1219,Z1219⟩,Z1879⟩,⟨⟨Z186,Z2749,Z186,Z186⟩,⟨(R Z773 u80 80),Z3432,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u89 Z1378 89),(R u40 Z2039 40)⟩,⟨⟨Z294,(R u60 Z2962 60),Z294,Z294⟩,⟨Z967,Z3570,Z967,Z967⟩,Z1518,Z2221⟩,⟨⟨Z473,Z3176,Z473,Z473⟩,⟨Z1115,Z3738,Z1115,Z1115⟩,Z1732,Z2375⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u113 Z2613 113),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3326,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,⟨Z1240,Z3882,Z1240,Z1240⟩,Z1933⟩,⟨⟨Z218,Z2795,Z218,Z218⟩,⟨Z790,Z3458,Z790,Z790⟩,(R u60 Z1407 60),(R u41 Z2085 41)⟩,⟨⟨Z316,Z3017,Z316,Z316⟩,⟨Z997,Z3617,Z997,Z997⟩,Z1569,Z2254⟩,⟨⟨Z504,Z3223,Z504,Z504⟩,⟨Z1159,Z3769,Z1159,Z1159⟩,(R Z1761 u97 97),Z2399⟩⟩,⟨⟨⟨Z147,Z2644,Z147,Z147⟩,⟨Z702,Z3351,Z702,Z702⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3910,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R (R Z1973 u104 104) u118 118)⟩,⟨⟨Z255,Z2818,Z255,Z255⟩,⟨Z901,Z3506,Z901,Z901⟩,(R Z1443 u124 124),(R u105 Z2144 105)⟩,⟨⟨Z340,(R u60 Z3073 60),Z340,Z340⟩,⟨(R Z1037 u116 116),Z3656,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1595,(R u41 Z2293 41)⟩,⟨⟨Z544,Z3246,Z544,Z544⟩,⟨Z1180,Z3809,Z1180,Z1180⟩,Z1798,Z2428⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u113 Z2506 113),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z593,(R u60 Z3277 60),Z593,Z593⟩,⟨Z1207,Z3854,Z1207,Z1207⟩,Z1848⟩,⟨⟨Z174,(R u113 Z2726 113),Z174,Z174⟩,⟨Z748,Z3399,Z748,Z748⟩,(R u25 Z1343 25),(R Z2025 u104 104)⟩,⟨⟨Z282,Z2862,Z282,Z282⟩,⟨Z941,Z3542,Z941,Z941⟩,Z1503,(R u41 Z2186 41)⟩,⟨⟨Z382,(R (R Z3154 u109 109) u121 121),Z382,Z382⟩,⟨Z1078,Z3708,Z1078,Z1078⟩,(R (R Z1653 u80 80) u94 94),Z2349⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2557 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z622,(R Z3311 u124 124),Z622,Z622⟩,⟨Z1228,Z3870,Z1228,Z1228⟩,(R Z1896 u33 33)⟩,⟨⟨Z190,Z2753,Z190,Z190⟩,⟨Z778,Z3437,Z778,Z778⟩,(R u89 Z1382 89),(R u40 Z2043 40)⟩,⟨⟨Z300,(R Z2971 u57 57),Z300,Z300⟩,⟨Z971,Z3578,Z971,Z971⟩,Z1553,Z2232⟩,⟨⟨Z477,Z3180,Z477,Z477⟩,⟨Z1119,Z3753,Z1119,Z1119⟩,(R Z1736 u33 33),Z2384⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2626 u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z677,Z3331,Z677,Z677⟩,⟨Z1244,Z3886,Z1244,Z1244⟩,(R u40 Z1937 40)⟩,⟨⟨(R u65 Z227 65),Z2802,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z794,Z3464,Z794,Z794⟩,Z1411,(R u105 Z2101 105)⟩,⟨⟨Z320,Z3045,Z320,Z320⟩,⟨Z1009,Z3632,Z1009,Z1009⟩,Z1573,Z2262⟩,⟨⟨Z512,Z3227,Z512,Z512⟩,⟨Z1163,Z3776,Z1163,Z1163⟩,Z1770,Z2403⟩⟩,⟨⟨⟨Z151,(R u60 Z2648 60),Z151,Z151⟩,⟨(R (R Z718 u80 80) u94 94),Z3361,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u40 Z1985 40)⟩,⟨⟨Z259,Z2822,Z259,Z259⟩,⟨(R Z906 u17 17),Z3512,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1447,(R u105 Z2148 105)⟩,⟨⟨Z344,(R u60 Z3077 60),Z344,Z344⟩,⟨Z1042,Z3666,Z1042,Z1042⟩,Z1599,Z2329⟩,⟨⟨Z557,Z3261,Z557,Z557⟩,⟨Z1187,Z3822,Z1187,Z1187⟩,Z1808,(R u40 Z2437 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2522,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z600,(R u60 Z3282 60),Z600,Z600⟩,⟨Z1211,Z3858,Z1211,Z1211⟩,(R Z1866 u104 104)⟩,⟨⟨Z178,Z2738,Z178,Z178⟩,⟨Z762,Z3418,Z762,Z762⟩,(R u25 Z1355 25),(R u40 Z2031 40)⟩,⟨⟨Z286,(R (R Z2890 u104 104) u118 118),Z286,Z286⟩,⟨Z945,Z3555,Z945,Z945⟩,Z1510,(R u105 Z2199 105)⟩,⟨⟨(R Z402 u104 104),Z3163,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1095,Z3716,Z1095,Z1095⟩,(R (R Z1658 u80 80) u94 94),Z2367⟩⟩,⟨⟨⟨Z88,(R u49 Z2578 49),Z88,Z88⟩,⟨Z634,Z3318,Z634,Z634⟩,⟨Z1232,Z3874,Z1232,Z1232⟩,Z1907⟩,⟨⟨Z194,Z2759,Z194,Z194⟩,⟨Z782,Z3446,Z782,Z782⟩,Z1399,(R u40 Z2047 40)⟩,⟨⟨Z305,(R (R Z2995 u121 121) u124 124),Z305,Z305⟩,⟨(R Z983 u81 81),Z3593,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1558,(R u60 Z2237 60)⟩,⟨⟨(R Z484 u9 9),(R (R Z3206 u94 94) u118 118),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1133,Z3759,Z1133,Z1133⟩,Z1751,Z2388⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u60 Z2636 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z689,Z3336,Z689,Z689⟩,⟨Z1248,Z3898,Z1248,Z1248⟩,Z1943⟩,⟨⟨(R u65 Z237 65),Z2806,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z883,Z3489,Z883,Z883⟩,Z1425,(R u41 Z2119 41)⟩,⟨⟨Z329,(R u60 Z3055 60),Z329,Z329⟩,⟨Z1014,Z3639,Z1014,Z1014⟩,Z1584,(R Z2273 u124 124)⟩,⟨⟨Z520,Z3231,Z520,Z520⟩,⟨Z1167,Z3783,Z1167,Z1167⟩,Z1784,Z2414⟩⟩,⟨⟨⟨Z155,(R u49 Z2686 49),Z155,Z155⟩,⟨(R (R Z723 u80 80) u94 94),Z3372,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u25 Z1296 25),Z2003⟩,⟨⟨Z263,Z2829,Z263,Z263⟩,⟨Z921,Z3522,Z921,Z921⟩,(R u25 Z1464 25),(R u105 Z2152 105)⟩,⟨⟨Z350,Z3108,Z350,Z350⟩,⟨Z1051,Z3680,Z1051,Z1051⟩,Z1604,Z2337⟩,⟨⟨Z567,(R u60 Z3265 60),Z567,Z567⟩,⟨Z1195,Z3827,Z1195,Z1195⟩,(R Z1817 u97 97),Z2464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u49 Z2527 49),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z613 u80 80),Z3294,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1215,Z3862,Z1215,Z1215⟩,(R (R Z1870 u104 104) u116 116)⟩,⟨⟨Z182,Z2745,Z182,Z182⟩,⟨Z769,Z3425,Z769,Z769⟩,(R u89 Z1368 89),(R u40 Z2035 40)⟩,⟨⟨Z290,(R u60 Z2958 60),Z290,Z290⟩,⟨Z955,Z3561,Z955,Z955⟩,Z1514,(R u105 Z2209 105)⟩,⟨⟨Z459,Z3167,Z459,Z459⟩,⟨Z1104,Z3725,Z1104,Z1104⟩,Z1726,Z2371⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2590 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z647,Z3322,Z647,Z647⟩,⟨Z1236,Z3878,Z1236,Z1236⟩,Z1924⟩,⟨⟨(R u1 Z205 1),Z2791,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z786,Z3452,Z786,Z786⟩,(R u60 Z1403 60),(R u40 Z2051 40)⟩,⟨⟨Z309,(R u60 Z3005 60),Z309,Z309⟩,⟨Z989,Z3613,Z989,Z989⟩,Z1562,Z2241⟩,⟨⟨Z499,(R (R Z3210 u94 94) u118 118),Z499,Z499⟩,⟨(R (R Z1145 u94 94) u118 118),Z3763,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1755,Z2392⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2640,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z694,Z3341,Z694,Z694⟩,⟨Z1253,Z3904,Z1253,Z1253⟩,Z1959⟩,⟨⟨Z247,Z2813,Z247,Z247⟩,⟨Z897,Z3496,Z897,Z897⟩,Z1432,(R u41 Z2124 41)⟩,⟨⟨Z333,(R u60 Z3062 60),Z333,Z333⟩,⟨Z1027,Z3647,Z1027,Z1027⟩,Z1588,(R u41 Z2283 41)⟩,⟨⟨Z531,Z3235,Z531,Z531⟩,⟨Z1172,Z3792,Z1172,Z1172⟩,(R Z1789 u33 33),Z2418⟩⟩,⟨⟨⟨Z159,(R u49 Z2699 49),Z159,Z159⟩,⟨Z737,Z3385,Z737,Z737⟩,(R u89 Z1317 89),Z2017⟩,⟨⟨Z267,Z2833,Z267,Z267⟩,⟨Z926,Z3530,Z926,Z926⟩,(R u89 Z1484 89),(R u41 Z2171 41)⟩,⟨⟨Z354,Z3115,Z354,Z354⟩,⟨(R Z1064 u17 17),Z3692,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1628,Z2341⟩,⟨⟨Z574,(R u60 Z3269 60),Z574,Z574⟩,⟨Z1199,Z3831,Z1199,Z1199⟩,Z1827,(R (R Z2483 u80 80) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p685280 ok685280)
