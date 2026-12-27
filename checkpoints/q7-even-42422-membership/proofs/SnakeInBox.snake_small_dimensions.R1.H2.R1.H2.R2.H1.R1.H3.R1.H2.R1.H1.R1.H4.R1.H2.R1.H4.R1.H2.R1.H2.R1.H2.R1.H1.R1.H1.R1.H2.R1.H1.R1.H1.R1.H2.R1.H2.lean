import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s699673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975227967) (lf 57349) (lf 57349)) (node (lf 122606218043535) (lf 3506559) (lf 122606218043535) (lf 122606218043535)) (lf 68723839311925) (lf 139103322218653)) (node (node (lf 110512261111943) (lf 3440913) (lf 110512261111943) (lf 110512261111943)) (lf 101716168335525) (lf 140750441873584) (lf 7852564549)) (node (node (lf 43433863536647) (lf 3391797) (lf 43433863536647) (lf 43433863536647)) (lf 7010555477762724118670) (lf 113813212455051) (lf 62129722662957)) (node (node (lf 100615985488007) (lf 3408225) (lf 100615985488007) (lf 100615985488007)) (lf 93696104730989123407757334) (lf 1761367) (lf 68727329300533))) (node (node (node (lf 11074084997) (lf 9445881521099733975230) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923201055662084) (lf 2080894) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 35738356146207) (lf 69825498701903)) (node (node (lf 7379454317793767399556) (lf 3490073) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 10994520702001000833034) (lf 125907571875973) (lf 108203214782563847118569510)) (node (node (lf 113810124955783) (lf 3350935) (lf 113810124955783) (lf 113810124955783)) (lf 106114751766697) (lf 14765629636) (lf 69826572574799)) (node (node (lf 84122707067016) (lf 3539301) (lf 84122707067016) (lf 84122707067016)) (lf 31339772715033) (lf 14430036119) (lf 139654554370230))) (node (node (node (lf 79187223900077411688054791) (lf 1157564759124213952) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 30239724216359) (lf 106115691372703) (lf 123710025162911)) (node (node (lf 3020038155) (lf 3260709) (lf 3020038155) (lf 3020038155)) (lf 59927477723179) (lf 12027736550504451858438) (lf 7047258153)) (node (node (lf 1220629) (lf 3293511) (lf 1220629) (lf 1220629)) (lf 483383) (lf 113813078204559) (lf 132507192058031)) (node (node (lf 102265051635850) (lf 3506545) (lf 102265051635850) (lf 102265051635850)) (lf 106115288703145) (lf 12691792315561036808216) (lf 68727731871803))) (node (node (node (lf 40134925950983) (lf 3514795) (lf 40134925950983) (lf 40134925950983)) (lf 100617059360903) (lf 1581121) (lf 17181712606)) (node (node (lf 9887797121270329458692) (lf 3260715) (lf 9887797121270329458692) (lf 9887797121270329458692)) (lf 11142328850567594852390) (lf 12101532526851584983048) (lf 7181262891)) (node (node (lf 954862087250813060) (lf 3227987) (lf 954862087250813060) (lf 954862087250813060)) (lf 12416622741) (lf 185823505596500) (lf 1657386792662171752)) (node (node (lf 34636696870935) (lf 3219847) (lf 34636696870935) (lf 34636696870935)) (lf 8254873627) (lf 68725718605853) (lf 68726792364093)))) (node (node (node (node (lf 1106053) (lf 14093884496544902529086) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 1277980) (lf 999903581552459926) (lf 999903581552459926)) (lf 68723570810925) (lf 139103053652125)) (node (node (lf 92919001325701) (lf 3178773) (lf 92919001325701) (lf 92919001325701)) (lf 97318121808009) (lf 42336097181701) (lf 16443547813)) (node (node (lf 96216999387275) (lf 3473719) (lf 96216999387275) (lf 96216999387275)) (lf 8781505959783715618958) (lf 128656686538890) (lf 68726792429645)) (node (node (lf 963870386017198214) (lf 3514795) (lf 963870386017198214) (lf 963870386017198214)) (lf 16577405111) (lf 712727) (lf 139104664461493))) (node (node (node (lf 13221798021) (lf 141304359002353) (lf 13221798021) (lf 13221798021)) (lf 95119098552453) (lf 69823216705583) (lf 52232909873183)) (node (node (lf 352267) (lf 3293467) (lf 352267) (lf 352267)) (lf 96218878664843) (lf 1026932878649892996) (lf 16577781959)) (node (node (lf 7600770206283894702214) (lf 3473729) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132504104607917) (lf 61029271330891) (lf 69826438324271)) (node (node (lf 1269787) (lf 3391851) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 794711) (lf 7986913337))) (node (node (node (lf 13355786375) (lf 3195139) (lf 13355786375) (lf 13355786375)) (lf 56628540153895) (lf 140200686117023) (lf 140202699579599)) (node (node (lf 5167751179) (lf 3211559) (lf 5167751179) (lf 5167751179)) (lf 7315365933) (lf 113812943986823) (lf 62129453998121)) (node (node (lf 10182981046451145187332) (lf 3195211) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1532087) (lf 131406606491847) (lf 140203773485263)) (node (node (lf 4093878299) (lf 3228023) (lf 4093878299) (lf 4093878299)) (lf 864792845495992488) (lf 6241869851) (lf 140204713140411))) (node (node (node (lf 22541666164741) (lf 3490055) (lf 22541666164741) (lf 22541666164741)) (lf 1035927981531660455) (lf 1441187619047702584) (lf 876647)) (node (node (lf 25839664226315) (lf 3359023) (lf 25839664226315) (lf 25839664226315)) (lf 91277957943849737030778894) (lf 13490503816) (lf 16040943787)) (node (node (lf 30238650343447) (lf 3178841) (lf 30238650343447) (lf 30238650343447)) (lf 1098979476296204436) (lf 761941) (lf 202317723697256)) (node (node (lf 52231030431759) (lf 3342715) (lf 52231030431759) (lf 52231030431759)) (lf 16845889723) (lf 68725987057741) (lf 14020088513050138345532)))) (node (node (node (node (lf 1089541) (lf 141304358985975) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1425454) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 1135028616360984732)) (node (node (lf 110511187435657) (lf 3227927) (lf 110511187435657) (lf 110511187435657)) (lf 792726454291169416) (lf 11953868503918762827780) (lf 7047274567)) (node (node (lf 113809185431687) (lf 3506491) (lf 113809185431687) (lf 113809185431687)) (lf 97318524526737) (lf 7315497035) (lf 110016824868412175078228012)) (node (node (lf 3825410071) (lf 3228003) (lf 3825410071) (lf 3825410071)) (lf 12282290327) (lf 6376054807) (lf 2023543))) (node (node (node (lf 2617319431) (lf 141304358904001) (lf 2617319431) (lf 2617319431)) (lf 125905424130181) (lf 69823216672799) (lf 69825364418591)) (node (node (lf 10403045515) (lf 3522845) (lf 10403045515) (lf 10403045515)) (lf 129204227498123) (lf 47834058006599) (lf 62129454243913)) (node (node (lf 1140973577) (lf 3178821) (lf 1140973577) (lf 1140973577)) (lf 132503030800529) (lf 12322920488879339946054) (lf 61029808201775)) (node (node (lf 50031738740763) (lf 3260781) (lf 50031738740763) (lf 50031738740763)) (lf 3825639449) (lf 794709) (lf 958521))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (lf 56628003266567) (lf 105015642808479) (lf 1144037465621446862)) (node (node (lf 3020136465) (lf 3326247) (lf 3020136465) (lf 3020136465)) (lf 96768634470564) (lf 127008023109831) (lf 8255283307)) (node (node (lf 99516339658901) (lf 3342667) (lf 99516339658901) (lf 99516339658901)) (lf 3825639461) (lf 999912930287337614) (lf 140203773452463)) (node (node (lf 6241624093) (lf 3342711) (lf 6241624093) (lf 6241624093)) (lf 4228358203) (lf 6107521051) (lf 139654822969530))) (node (node (node (lf 40134926082057) (lf 3326217) (lf 40134926082057) (lf 40134926082057)) (lf 57728185999399) (lf 106115691389105) (lf 1925351)) (node (node (lf 43431850270727) (lf 3506479) (lf 43431850270727) (lf 43431850270727)) (lf 131403519221903) (lf 58829174317131) (lf 1126030764498567338)) (node (node (lf 10256777044238889312262) (lf 3391835) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 3825655831) (lf 7852433429) (lf 140753663541424)) (node (node (lf 10551960982613777399822) (lf 3441021) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1126004372998013082) (lf 68725718556701) (lf 140754468946140)))) (node (node (node (node (lf 303109) (lf 141304358887647) (lf 303109) (lf 303109)) (node (lf 29139809902597) (lf 1687630) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956091) (lf 53332690034719)) (node (node (lf 7379382255801213173892) (lf 3375385) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438747504683) (lf 125907840344261) (lf 7449927719)) (node (node (lf 96217938911371) (lf 3211583) (lf 96217938911371) (lf 96217938911371)) (lf 132503030849705) (lf 121509793849541) (lf 62129856929839)) (node (node (lf 101715094462613) (lf 3391845) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 14967038151) (lf 13798732086115580952630))) (node (node (node (lf 4764852231) (lf 141304224555201) (lf 4764852231) (lf 4764852231)) (lf 1026915284316102788) (lf 106115691405487) (lf 105785658228184424664186910)) (node (node (lf 13624369291) (lf 3473695) (lf 13624369291) (lf 13624369291)) (lf 1053944579064422538) (lf 47833655336967) (lf 7584161893)) (node (node (lf 9731948680) (lf 3342661) (lf 9731948680) (lf 9731948680)) (lf 8855234388183685070992) (lf 12322920488879339913230) (lf 132507192090831)) (node (node (lf 102815008792731) (lf 3408241) (lf 102815008792731) (lf 102815008792731)) (lf 3825541145) (lf 794697) (lf 69827377979499))) (node (node (node (lf 13745036271623) (lf 3350935) (lf 13745036271623) (lf 13745036271623)) (lf 100617059377319) (lf 9371810785588751548590) (lf 193520556818524)) (node (node (lf 5167620101) (lf 3457321) (lf 5167620101) (lf 5167620101)) (lf 1433647) (lf 1035945575865442438) (lf 7449960523)) (node (node (lf 117110136316053) (lf 3490127) (lf 117110136316053) (lf 117110136316053)) (lf 7852171301) (lf 8781650092016033906830) (lf 9372026984762366017710)) (node (node (lf 120956816408724) (lf 3473785) (lf 120956816408724) (lf 120956816408724)) (lf 4228341803) (lf 53332555817037) (lf 68727732019261))) (node (node (node (lf 92918464454791) (lf 3326221) (lf 92918464454791) (lf 92918464454791)) (lf 10920940888539839889416) (lf 106115624272048) (lf 7047258149)) (node (node (lf 25840603750411) (lf 3227955) (lf 25840603750411) (lf 25840603750411)) (lf 105015105904783) (lf 12175328513094859710474) (lf 68726792478797)) (node (node (lf 118208171548823) (lf 3244383) (lf 118208171548823) (lf 118208171548823)) (lf 7986470967) (lf 16443416773) (lf 8389566549)) (node (node (lf 105014032031895) (lf 3359103) (lf 105014032031895) (lf 105014032031895)) (lf 68723570860077) (lf 139103322218709) (lf 69827243728991))))) (node (node (node (node (node (lf 90117) (lf 69826975096895) (lf 90117) (lf 90117)) (node (lf 122608365592727) (lf 3539327) (lf 122608365592727) (lf 122608365592727)) (lf 35738221912093) (lf 139103053717709)) (node (node (lf 84122371432581) (lf 3457297) (lf 84122371432581) (lf 84122371432581)) (lf 92919941079177) (lf 1613893) (lf 7852564517)) (node (node (lf 43433863667727) (lf 3506485) (lf 43433863667727) (lf 43433863667727)) (lf 8781505959783715651750) (lf 129206375243915) (lf 68727060930637)) (node (node (lf 118208171532423) (lf 3440993) (lf 118208171532423) (lf 118208171532423)) (lf 12819308727) (lf 778327) (lf 68727329169461))) (node (node (node (lf 13221568645) (lf 9445881521099197104318) (lf 13221568645) (lf 13221568645)) (lf 10773348927599102173188) (lf 69823350956079) (lf 53332689936415)) (node (node (lf 1138699) (lf 3522841) (lf 1138699) (lf 1138699)) (lf 10994736874783114616842) (lf 125908377247941) (lf 16577847527)) (node (node (lf 113811198697607) (lf 3375425) (lf 113811198697607) (lf 113811198697607)) (lf 97318390276241) (lf 1695823) (lf 69826572574767)) (node (node (lf 101165338640532) (lf 3424615) (lf 101165338640532) (lf 101165338640532)) (lf 3825655849) (lf 16577650839) (lf 135805122822326))) (node (node (node (lf 9597689991) (lf 1157564758318907584) (lf 9597689991) (lf 9597689991)) (lf 25841275035655) (lf 140200686117047) (lf 140202833862863)) (node (node (lf 5167521803) (lf 3309861) (lf 5167521803) (lf 5167521803)) (lf 7315234859) (lf 12027736550504854511622) (lf 57731139051561)) (node (node (lf 29139004497941) (lf 3342663) (lf 29139004497941) (lf 29139004497941)) (lf 168229171806260) (lf 131406606491851) (lf 140203907735759)) (node (node (lf 102265185853578) (lf 3539313) (lf 102265185853578) (lf 102265185853578)) (lf 106115288703129) (lf 6376104027) (lf 13946297033705294348346))) (node (node (node (lf 13745036271621) (lf 3547567) (lf 13745036271621) (lf 13745036271621)) (lf 127005875364007) (lf 35738356260921) (lf 17181712604)) (node (node (lf 9887797121271134765060) (lf 3309867) (lf 9887797121271134765060) (lf 9887797121271134765060)) (lf 11142328842320922066958) (lf 110514274869385) (lf 109412288176133265261412394)) (node (node (lf 954862087519248516) (lf 3277139) (lf 954862087519248516) (lf 954862087519248516)) (lf 12148056213) (lf 1761493) (lf 1657386792662171752)) (node (node (lf 52228882915343) (lf 3244411) (lf 52228882915343) (lf 52228882915343)) (lf 94905178124558541550600218) (lf 53332555767885) (lf 14020088513050675347548)))) (node (node (node (node (lf 1138821) (lf 14093884496544902398014) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 1294366) (lf 999903581552459918) (lf 999903581552459918)) (lf 68723570810909) (lf 1135030266232471756)) (node (node (lf 110511187370117) (lf 3277077) (lf 110511187370117) (lf 110511187370117)) (lf 101716168319113) (lf 55530236715013) (lf 15369543845)) (node (node (lf 113809185431691) (lf 3506487) (lf 113809185431691) (lf 113809185431691)) (lf 8781505959233624260750) (lf 1679437) (lf 68726792429613)) (node (node (lf 963870386419851398) (lf 3539297) (lf 963870386419851398) (lf 963870386419851398)) (lf 12819292327) (lf 6376054807) (lf 139104664330421))) (node (node (node (lf 882795696851320965) (lf 141304359002337) (lf 882795696851320965) (lf 882795696851320965)) (lf 125905692598437) (lf 69823216705567) (lf 69825364451359)) (node (node (lf 614411) (lf 3326235) (lf 614411) (lf 614411)) (lf 129204361732267) (lf 1026937276696404100) (lf 15503777959)) (node (node (lf 7600842263877932630150) (lf 3506497) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030833297) (lf 61029271330887) (lf 61030076637231)) (node (node (lf 17044376608779) (lf 3457387) (lf 17044376608779) (lf 17044376608779)) (lf 4362543157) (lf 712777) (lf 974953))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (lf 56627600613383) (lf 105015911243935) (lf 122609976598687)) (node (node (lf 1946296325) (lf 3227943) (lf 1946296325) (lf 1946296325)) (lf 11068532865973856059428) (lf 127008023060679) (lf 7047028777)) (node (node (lf 10182981059645284720644) (lf 3244363) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12483739828) (lf 122609439662223) (lf 140203773485231)) (node (node (lf 6241361947) (lf 3252619) (lf 6241361947) (lf 6241361947)) (lf 864792845495992472) (lf 6376087627) (lf 140204578791611))) (node (node (node (lf 22541666230281) (lf 3178761) (lf 22541666230281) (lf 22541666230281)) (lf 1035927981128999046) (lf 175926223028284) (lf 194620672491620)) (node (node (lf 43431850270731) (lf 3408175) (lf 43431850270731) (lf 43431850270731)) (lf 105015240155307) (lf 13490487432) (lf 16846250187)) (node (node (lf 47830836387863) (lf 3211609) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 696389) (lf 141303419363505)) (node (node (lf 10551816850382935736334) (lf 3375485) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12550758555) (lf 53332555702301) (lf 14020088509751603462204)))) (node (node (node (node (lf 73733) (lf 141304358985967) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 1572928) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 1826911)) (node (node (lf 110512261177481) (lf 3277079) (lf 110512261177481) (lf 110512261177481)) (lf 828759099802173576) (lf 11953940565910847266820) (lf 7047274535)) (node (node (lf 96217938927759) (lf 3178813) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849709) (lf 6241755205) (lf 1957999)) (node (node (lf 1677893641) (lf 3260771) (lf 1677893641) (lf 1677893641)) (lf 16577388711) (lf 7986667591) (lf 8523800679))) (node (node (node (lf 4764803079) (lf 141304358772929) (lf 4764803079) (lf 4764803079)) (lf 99517413499013) (lf 69823216607263) (lf 69825364353055)) (node (node (lf 11476787339) (lf 3359007) (lf 11476787339) (lf 11476787339)) (lf 102816082649227) (lf 56630151028807) (lf 62129454243881)) (node (node (lf 149534722342920) (lf 3195205) (lf 149534722342920) (lf 149534722342920)) (lf 132504104607889) (lf 12322848423038629232654) (lf 69826438094895)) (node (node (lf 10404369013426366930954) (lf 3244399) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 35737953443865) (lf 696393) (lf 860217))) (node (node (node (lf 13356032135) (lf 3293443) (lf 13356032135) (lf 13356032135)) (lf 56628540137479) (lf 140200551833775) (lf 1008928926440472734)) (node (node (lf 5167620113) (lf 3375401) (lf 5167620113) (lf 5167620113)) (lf 11812577450) (lf 118211393151111) (lf 7315742795)) (node (node (lf 117108525703317) (lf 3391821) (lf 117108525703317) (lf 117108525703317)) (lf 4094074917) (lf 1071970524325265550) (lf 131407143362735)) (node (node (lf 10478164998020038606868) (lf 3408249) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 4094124075) (lf 8255135771) (lf 2072701))) (node (node (node (lf 79791760533807327459983364) (lf 3178765) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 57727112241161) (lf 141300197744825) (lf 15705358564)) (node (node (lf 25840603766799) (lf 3522863) (lf 25840603766799) (lf 25840603766799)) (lf 105015105904807) (lf 43435877294091) (lf 68727060930667)) (node (node (lf 10256777044239291965446) (lf 3473755) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 7986421815) (lf 14832804037) (lf 17181843632)) (node (node (lf 10551960982613777367054) (lf 3473789) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 35738222026797) (lf 68725718491165) (lf 139105000128732)))) (node (node (node (node (lf 565253) (lf 141304358887615) (lf 565253) (lf 565253)) (node (lf 55528894308389) (lf 1835104) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211759) (lf 53332690001999)) (node (node (lf 7379454313395251101828) (lf 3408153) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 25841543503883) (lf 112713432342661) (lf 7986798663)) (node (node (lf 113810124955787) (lf 3244351) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783057) (lf 120960038027460) (lf 69826572574823)) (node (node (lf 101715094462601) (lf 3424613) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558569) (lf 16577716439) (lf 140204310323415))) (node (node (node (lf 2617434119) (lf 141303419248833) (lf 2617434119) (lf 2617434119)) (lf 1026919682362613892) (lf 106115691405471) (lf 105785658223678075989245982)) (node (node (lf 13624500363) (lf 3490079) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 56630687948871) (lf 62129454227529)) (node (node (lf 96766755192968) (lf 3211591) (lf 96766755192968) (lf 96766755192968)) (lf 8855301943827497287824) (lf 100949364644899552838074382) (lf 132507192090799)) (node (node (lf 102814874558603) (lf 3441009) (lf 102814874558603) (lf 102814874558603)) (lf 106115288719529) (lf 6510157849) (lf 69827377979483))) (node (node (node (lf 22541129293831) (lf 3416479) (lf 22541129293831) (lf 22541129293831)) (lf 96218610196615) (lf 9371810785588751548574) (lf 141302345490653)) (node (node (lf 5167751173) (lf 3506473) (lf 5167751173) (lf 5167751173)) (lf 25841409253391) (lf 1646665) (lf 7449960491)) (node (node (lf 99516339626117) (lf 3539279) (lf 99516339626117) (lf 99516339626117)) (lf 7852171285) (lf 712789) (lf 9372022478413690945710)) (node (node (lf 14765236378) (lf 3539321) (lf 14765236378) (lf 14765236378)) (lf 8254906427) (lf 68725987057755) (lf 68727731888189))) (node (node (node (lf 110510650499207) (lf 3211535) (lf 110510650499207) (lf 110510650499207)) (lf 10920940896786378440712) (lf 1153027620231119024) (lf 7852630117)) (node (node (lf 43432789794827) (lf 3277107) (lf 43432789794827) (lf 43432789794827)) (lf 131404458746027) (lf 12175328519691929477130) (lf 68726792478765)) (node (node (lf 100615582834823) (lf 3293535) (lf 100615582834823) (lf 100615582834823)) (lf 3691307031) (lf 14295802005) (lf 8389566517)) (node (node (lf 122606218076311) (lf 3383707) (lf 122606218076311) (lf 122606218076311)) (lf 68723570860061) (lf 123709890928797) (lf 69827243728959))))) (node (node (node (node (node (lf 90119) (lf 69826438225983) (lf 90119) (lf 90119)) (node (lf 855771350710796430) (lf 1179664) (lf 855771350710796430) (lf 855771350710796430)) (lf 68723839311917) (lf 121510330736797)) (node (node (lf 92918464454789) (lf 3490065) (lf 92918464454789) (lf 92918464454789)) (lf 97318121824393) (lf 46734412161093) (lf 107598678076773038304034852)) (node (node (lf 81605370723245044522893318) (lf 3522869) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 8781442908838841073806) (lf 129206509461643) (lf 68727060930605)) (node (node (lf 118209782210711) (lf 3473761) (lf 118209782210711) (lf 118209782210711)) (lf 12416639143) (lf 712775) (lf 13724936101521842143284))) (node (node (node (lf 11074183301) (lf 9445881518900173848766) (lf 11074183301) (lf 11074183301)) (lf 10773348927599370608644) (lf 69823350956063) (lf 69825498701855)) (node (node (lf 122891) (lf 3244315) (lf 122891) (lf 122891)) (lf 10994736881380184383498) (lf 117111747289221) (lf 16040911047)) (node (node (lf 113811198828687) (lf 3408193) (lf 113811198828687) (lf 113811198828687)) (lf 132503030833321) (lf 52232104534087) (lf 62129856700463)) (node (node (lf 101165338640520) (lf 3539303) (lf 101165338640520) (lf 101165338640520)) (lf 3825655833) (lf 1108007568553853078) (lf 7986913385))) (node (node (node (lf 10134560903) (lf 3162371) (lf 10134560903) (lf 10134560903)) (lf 56628003282983) (lf 106115691307167) (lf 123710025097375)) (node (node (lf 3020136459) (lf 3326245) (lf 3020136459) (lf 3020136459)) (lf 4094009381) (lf 118211393167559) (lf 7584161865)) (node (node (lf 46732801155093) (lf 3424585) (lf 46732801155093) (lf 46732801155093)) (lf 1499317) (lf 122609439694991) (lf 140203907735727)) (node (node (lf 1286173) (lf 3178869) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 6241869899) (lf 13946306040904549089338))) (node (node (node (lf 22541129293829) (lf 3424519) (lf 22541129293829) (lf 22541129293829)) (lf 127005338427527) (lf 1441187619047702584) (lf 843877)) (node (node (lf 1171471) (lf 3326251) (lf 1171471) (lf 1171471)) (lf 11142328850567594852366) (lf 13490503876) (lf 16846282987)) (node (node (lf 1237015) (lf 3293523) (lf 1237015) (lf 1237015)) (lf 16443154597) (lf 1753300) (lf 202317723713644)) (node (node (lf 52231030431771) (lf 3277179) (lf 52231030431771) (lf 52231030431771)) (lf 12819325099) (lf 68725987057749) (lf 14020088513050675347516)))) (node (node (node (node (lf 1138823) (lf 14093884496544365527102) (lf 1138823) (lf 1138823)) (node (lf 999903581552427150) (lf 1376296) (lf 999903581552427150) (lf 999903581552427150)) (lf 68723570745373) (lf 1135030266232471708)) (node (node (lf 110512261111941) (lf 3293461) (lf 110512261111941) (lf 110512261111941)) (lf 6789194545579406164104) (lf 55530505150469) (lf 134155788124324)) (node (node (lf 87420906365063) (lf 3359035) (lf 87420906365063) (lf 87420906365063)) (lf 97318524526761) (lf 5167996997) (lf 68726792233005)) (node (node (lf 1253401) (lf 3162467) (lf 1253401) (lf 1253401)) (lf 12819292311) (lf 6376054855) (lf 134705544077493))) (node (node (node (lf 1105927) (lf 141304359002305) (lf 1105927) (lf 1105927)) (lf 99517145063557) (lf 34638307647519) (lf 69825364418639)) (node (node (lf 2885902347) (lf 3391773) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 1026937276964839556) (lf 1108016365720617126)) (node (node (lf 7600842271574514024582) (lf 3522881) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 106114751733905) (lf 61028197523471) (lf 69826438291535)) (node (node (lf 32437673631771) (lf 3178861) (lf 32437673631771) (lf 32437673631771)) (lf 31339638497305) (lf 712729) (lf 974905))) (node (node (node (lf 11208351879) (lf 3227907) (lf 11208351879) (lf 11208351879)) (lf 30239724199943) (lf 140200551866543) (lf 140202699579551)) (node (node (lf 3020038149) (lf 3260711) (lf 3020038149) (lf 3020038149)) (lf 97318390292645) (lf 118210990497927) (lf 1925227)) (node (node (lf 10182981059645553156100) (lf 3260747) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1482805) (lf 131405532684431) (lf 131407411798191)) (node (node (lf 4093878293) (lf 3277175) (lf 4093878293) (lf 4093878293)) (lf 833265998702641304) (lf 8255168603) (lf 139654890217658))) (node (node (node (lf 40133852274697) (lf 3211529) (lf 40133852274697) (lf 40133852274697)) (lf 1035927981531652230) (lf 175926223028280) (lf 1892581)) (node (node (lf 17043571204103) (lf 3440943) (lf 17043571204103) (lf 17043571204103)) (lf 97318524510351) (lf 1663051) (lf 16846250155)) (node (node (lf 30238650327047) (lf 3342681) (lf 30238650327047) (lf 30238650327047)) (lf 4228325431) (lf 958549) (lf 17181843694)) (node (node (lf 10551960965571011592206) (lf 3391869) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16845856939) (lf 68725987057693) (lf 141304224768245)))) (node (node (node (node (lf 2483101701) (lf 141304358985951) (lf 2483101701) (lf 2483101701)) (node (lf 24741763391493) (lf 1638472) (lf 24741763391493) (lf 24741763391493)) (lf 35738356244527) (lf 53332690034767)) (node (node (lf 110512261243017) (lf 3293463) (lf 110512261243017) (lf 110512261243017)) (lf 828759099802157192) (lf 11953940565911115702276) (lf 7986864231)) (node (node (lf 113810124972175) (lf 3309885) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783081) (lf 7315628109) (lf 69826572574827)) (node (node (lf 10330428896601853558792) (lf 3309923) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16577388695) (lf 5839052823) (lf 8523800663))) (node (node (node (lf 1543626759) (lf 141304224686305) (lf 1543626759) (lf 1543626759)) (lf 125906229502117) (lf 96114251527134608856891422) (lf 105785658228184424664186958)) (node (node (lf 13624270987) (lf 3408159) (lf 13624270987) (lf 13624270987)) (lf 1053937981860438154) (lf 43435608825863) (lf 7047274537)) (node (node (lf 97316511015049) (lf 3260741) (lf 97316511015049) (lf 97316511015049)) (lf 7084346957107568115856) (lf 12322920480632667160590) (lf 110621361574202983892762670)) (node (node (lf 10404369013426501148682) (lf 3285391) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 4362543145) (lf 5704851481) (lf 1693418338862825528))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10847144912192706764806) (lf 140200551833759) (lf 1144036915261587614)) (node (node (lf 5167751185) (lf 3408169) (lf 5167751185) (lf 5167751185)) (lf 11611226276) (lf 127007486173319) (lf 7315742763)) (node (node (lf 99516071190661) (lf 3359055) (lf 99516071190661) (lf 99516071190661)) (lf 7852236853) (lf 1071978770998050958) (lf 140203773255855)) (node (node (lf 121506572230805) (lf 3424633) (lf 121506572230805) (lf 121506572230805)) (lf 4094124059) (lf 104576584825608357357895706) (lf 68727732084845))) (node (node (node (lf 79791760605869319544422404) (lf 3260685) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 10920724715757726105608) (lf 141300197744817) (lf 1876069)) (node (node (lf 43432789811215) (lf 3162419) (lf 43432789811215) (lf 43432789811215)) (lf 96218744414351) (lf 50033081278475) (lf 62129722712141)) (node (node (lf 87421443301511) (lf 3244381) (lf 87421443301511) (lf 87421443301511)) (lf 4228309031) (lf 16443482325) (lf 2007157)) (node (node (lf 86441664369572064459407374) (lf 3506557) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 35738222026781) (lf 105181121517887267174711324) (lf 140754468896988)))) (node (node (node (node (lf 2483200005) (lf 140204578693311) (lf 2483200005) (lf 2483200005)) (node (lf 55528088969221) (lf 1966192) (lf 55528088969221) (lf 55528088969221)) (lf 35738356211743) (lf 69825498701911)) (node (node (lf 7379454317793297612932) (lf 3424537) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 58827026571307) (lf 125908377215173) (lf 7986798631)) (node (node (lf 113811198697611) (lf 3309887) (lf 113811198697611) (lf 113811198697611)) (lf 132504104607919) (lf 13758972100) (lf 62129856897103)) (node (node (lf 101715094446217) (lf 3457381) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558553) (lf 14967038103) (lf 140204310323383))) (node (node (node (lf 4764917767) (lf 1157564759124345056) (lf 4764917767) (lf 4764917767)) (lf 1026919682631049348) (lf 140200686117051) (lf 123710025162959)) (node (node (lf 909820593553129611) (lf 3522847) (lf 909820593553129611) (lf 909820593553129611)) (lf 3020251173) (lf 56630151012359) (lf 62129454227497)) (node (node (lf 11812348046) (lf 3227975) (lf 11812348046) (lf 11812348046)) (lf 450613) (lf 122609439695047) (lf 140203907735783)) (node (node (lf 102815008776331) (lf 3457393) (lf 102815008776331) (lf 102815008776331)) (lf 106115288719513) (lf 794649) (lf 69827377979451))) (node (node (node (lf 40133315338247) (lf 3449251) (lf 40133315338247) (lf 40133315338247)) (lf 127005338443943) (lf 9371810785588751483038) (lf 140752589668572)) (node (node (lf 5167751197) (lf 3522857) (lf 5167751197) (lf 5167751197)) (lf 34637770711055) (lf 4899528713) (lf 8255266891)) (node (node (lf 117108525670533) (lf 3162451) (lf 117108525670533) (lf 117108525670533)) (lf 93091568025198314593222676) (lf 745557) (lf 1974385)) (node (node (lf 14765236372) (lf 3187075) (lf 14765236372) (lf 14765236372)) (lf 3959775259) (lf 53332555816989) (lf 68727329366077))) (node (node (node (lf 92919001325703) (lf 3375377) (lf 92919001325703) (lf 92919001325703)) (lf 10920940896786378424328) (lf 140750441922744) (lf 7315693637)) (node (node (lf 25840603750407) (lf 3309875) (lf 25840603750407) (lf 25840603750407)) (lf 131403384971407) (lf 12175328519692063694858) (lf 68727060930661)) (node (node (lf 118207768879239) (lf 3318163) (lf 118207768879239) (lf 118207768879239)) (lf 7986405415) (lf 16443416725) (lf 7852564565)) (node (node (lf 122606218076303) (lf 3408255) (lf 122606218076303) (lf 122606218076303)) (lf 35738221977645) (lf 139103322218701) (lf 69827243663455))))) (node (node (node (node (node (lf 141837671120900) (lf 14093884496544902529118) (lf 141837671120900) (lf 141837671120900)) (node (lf 999886538786652302) (lf 1245208) (lf 999886538786652302) (lf 999886538786652302)) (lf 68723839311901) (lf 139103053717661)) (node (node (lf 110510650499205) (lf 3522833) (lf 110510650499205) (lf 110510650499205)) (lf 101716705222821) (lf 55530505183301) (lf 16443547845)) (node (node (lf 87420906365067) (lf 3424567) (lf 87420906365067) (lf 87420906365067)) (lf 8781505959783715651726) (lf 128656552321162) (lf 62129722466349)) (node (node (lf 963857191877664902) (lf 3490145) (lf 963857191877664902) (lf 963857191877664902)) (lf 12416639127) (lf 974935) (lf 139104664461525))) (node (node (node (lf 13221666949) (lf 9408965512754617893054) (lf 13221666949) (lf 13221666949)) (lf 99517413531813) (lf 34638576082975) (lf 69825364451407)) (node (node (lf 221195) (lf 3277083) (lf 221195) (lf 221195)) (lf 102816082665643) (lf 125907840311429) (lf 16040911015)) (node (node (lf 6420178585566483398790) (lf 3440961) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751766673) (lf 43435743043599) (lf 69826438324303)) (node (node (lf 101165338624136) (lf 3359083) (lf 101165338624136) (lf 101165338624136)) (lf 35737953542185) (lf 6510272585) (lf 974965))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (lf 30239321546759) (lf 140200686117039) (lf 140202833862815)) (node (node (lf 5167620107) (lf 3162407) (lf 5167620107) (lf 5167620107)) (lf 7315234853) (lf 127007486189767) (lf 7584161833)) (node (node (lf 46732801122309) (lf 3539273) (lf 46732801122309) (lf 46732801122309)) (lf 1532085) (lf 131405532717199) (lf 132507191861423)) (node (node (lf 1946378261) (lf 3211639) (lf 1946378261) (lf 1946378261)) (lf 106115288604825) (lf 8255152219) (lf 140204713140459))) (node (node (node (lf 40133315338245) (lf 3457287) (lf 40133315338245) (lf 40133315338245)) (lf 819750800968704134) (lf 1441187619047702584) (lf 876645)) (node (node (lf 17043571204107) (lf 3391789) (lf 17043571204107) (lf 17043571204107)) (lf 11142328850567594819598) (lf 110514207752328) (lf 16040943819)) (node (node (lf 17044108140551) (lf 3342675) (lf 17044108140551) (lf 17044108140551)) (lf 16443154581) (lf 1744981) (lf 202317723713640)) (node (node (lf 34636696838159) (lf 3309947) (lf 34636696838159) (lf 34636696838159)) (lf 12819325083) (lf 53332555767837) (lf 14020088513050675216444)))) (node (node (node (node (lf 9262121092) (lf 14093884494345342271550) (lf 9262121092) (lf 9262121092)) (node (lf 8191210140077751713934) (lf 1409068) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 95507501207548606221221916) (lf 1135030266232406172)) (node (node (lf 92919001391241) (lf 3211543) (lf 92919001391241) (lf 92919001391241)) (lf 828759099802173604) (lf 55531042021381) (lf 1892455)) (node (node (lf 96216999387271) (lf 3391803) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783085) (lf 6241755211) (lf 110016382146554406048989228)) (node (node (lf 1677910025) (lf 3195235) (lf 1677910025) (lf 1677910025)) (lf 16577454263) (lf 7986733143) (lf 134705476960436))) (node (node (node (lf 1543577607) (lf 141304358904033) (lf 1543577607) (lf 1543577607)) (lf 125906229469349) (lf 69823216672815) (lf 52232641437727)) (node (node (lf 5033517067) (lf 3490077) (lf 5033517067) (lf 5033517067)) (lf 129205167038635) (lf 1630279) (lf 7584161895)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 61029271330831) (lf 69826438291503)) (node (node (lf 50029859676187) (lf 3244397) (lf 50029859676187) (lf 50029859676187)) (lf 3825639465) (lf 6510256201) (lf 958569))) (node (node (node (lf 13355835527) (lf 3260675) (lf 13355835527) (lf 13355835527)) (lf 56628540203047) (lf 140200551866527) (lf 140202699514015)) (node (node (lf 5167521797) (lf 3309863) (lf 5167521797) (lf 5167521797)) (lf 96768634470564) (lf 127007083520135) (lf 7449976939)) (node (node (lf 86321931657349) (lf 3293515) (lf 86321931657349) (lf 86321931657349)) (lf 4094107701) (lf 1071978770998051014) (lf 140203773452495)) (node (node (lf 6241361941) (lf 3309943) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 8255135819) (lf 138555311341754))) (node (node (node (lf 40134926016521) (lf 3293449) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 175926223011896) (lf 1925349)) (node (node (lf 25839664226311) (lf 3457327) (lf 25839664226311) (lf 25839664226311)) (lf 97318524477583) (lf 50033081294923) (lf 15772246187)) (node (node (lf 47830836371463) (lf 3359067) (lf 47830836371463) (lf 47830836371463)) (lf 3825655847) (lf 696341) (lf 16175186096)) (node (node (lf 10551960982613777399830) (lf 3416479) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16845856923) (lf 68725718556749) (lf 140754468946164)))) (node (node (node (node (lf 4630585349) (lf 141304358985919) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 1671244) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 69825498701915)) (node (node (lf 6198790635083801870468) (lf 3326231) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1400875) (lf 117111747322053) (lf 7449927751)) (node (node (lf 113811198713999) (lf 3326269) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 12249124504285601153092) (lf 62129856929871)) (node (node (lf 84122774184073) (lf 3342691) (lf 84122774184073) (lf 84122774184073)) (lf 9076653869361651826838) (lf 7986667543) (lf 8523800631))) (node (node (node (lf 2617368583) (lf 141304224686273) (lf 2617368583) (lf 2617368583)) (lf 125905692565637) (lf 96114251522628260181950494) (lf 105784551419033653416149022)) (node (node (lf 11476885643) (lf 3440927) (lf 11476885643) (lf 11476885643)) (lf 1053944578930204810) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 96766755192968) (lf 3293509) (lf 96766755192968) (lf 96766755192968)) (lf 8855301943827497320616) (lf 12322920488879339945998) (lf 140203907735787)) (node (node (lf 87421711769739) (lf 3375473) (lf 87421711769739) (lf 87421711769739)) (lf 4362543129) (lf 696345) (lf 2056315))) (node (node (node (lf 1122313) (lf 3326211) (lf 1122313) (lf 1122313)) (lf 10847144912193109417990) (lf 140200551768223) (lf 1843297)) (node (node (lf 3020136453) (lf 3424553) (lf 3020136453) (lf 3020136453)) (lf 11812577444) (lf 1035945575462789254) (lf 8255299691)) (node (node (lf 117108257235077) (lf 3457359) (lf 117108257235077) (lf 117108257235077)) (lf 3557072917) (lf 1071978770998018190) (lf 9372026984762366017742)) (node (node (lf 10537353364) (lf 3449251) (lf 10537353364) (lf 10537353364)) (lf 8254890043) (lf 1810525) (lf 68727732084797))) (node (node (node (lf 84122371432583) (lf 3293453) (lf 84122371432583) (lf 84122371432583)) (lf 10920940896786378440740) (lf 141300197695665) (lf 7315726437)) (node (node (lf 43433863553039) (lf 3195187) (lf 43433863553039) (lf 43433863553039)) (lf 131403384971431) (lf 12175256455500821782538) (lf 62129722712109)) (node (node (lf 100615985504407) (lf 3211615) (lf 100615985504407) (lf 100615985504407)) (lf 4228309015) (lf 14832803989) (lf 8389566565)) (node (node (lf 87421577519247) (lf 3539325) (lf 87421577519247) (lf 87421577519247)) (lf 68723839311931) (lf 123709890928845) (lf 2089087)))) (node (node (node (node (lf 10000343173) (lf 9445881521099734106302) (lf 10000343173) (lf 10000343173)) (node (lf 10773132750418941878276) (lf 2064508) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 69823350956087) (lf 53332690001951)) (node (node (lf 7379454317793767399558) (lf 3473689) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 32438747488267) (lf 117111478853765) (lf 6912794663)) (node (node (lf 96217938911367) (lf 3326271) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849681) (lf 14765629642) (lf 62129856897071)) (node (node (lf 828746454143238280) (lf 3506533) (lf 828746454143238280) (lf 828746454143238280)) (lf 4362543159) (lf 16577650887) (lf 139654554501334))) (node (node (node (lf 4765048839) (lf 1157564759124345024) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 106115691372719) (lf 140202833862871)) (node (node (lf 1946296331) (lf 3178789) (lf 1946296331) (lf 1946296331)) (lf 4094009387) (lf 12027736550504854519879) (lf 7047258185)) (node (node (lf 11812348040) (lf 3260743) (lf 11812348040) (lf 11812348040)) (lf 483381) (lf 131405532717255) (lf 132507192058063)) (node (node (lf 86871888846986) (lf 3482023) (lf 86871888846986) (lf 86871888846986)) (lf 101717107875993) (lf 598041) (lf 68727732002907))) (node (node (node (lf 22541666164743) (lf 3482023) (lf 22541666164743) (lf 22541666164743)) (lf 127005875314855) (lf 9371806279240076607646) (lf 15101313244)) (node (node (lf 9887652997286160580612) (lf 3244331) (lf 9887652997286160580612) (lf 9887652997286160580612)) (lf 11142112669538808283150) (lf 57729259986953) (lf 8255266859)) (node (node (lf 117110136348821) (lf 3195219) (lf 117110136348821) (lf 117110136348821)) (lf 12416622757) (lf 745559) (lf 1657386792662171752)) (node (node (lf 1302559) (lf 3195259) (lf 1302559) (lf 1302559)) (lf 8254873643) (lf 68725718605901) (lf 68727329235005))) (node (node (node (lf 110511187370119) (lf 3408145) (lf 110511187370119) (lf 110511187370119)) (lf 97318121824421) (lf 140750441922736) (lf 7315693605)) (node (node (lf 43432789794823) (lf 3326259) (lf 43432789794823) (lf 43432789794823)) (lf 105015105872015) (lf 129206509478091) (lf 62129722662989)) (node (node (lf 118209782161559) (lf 3375457) (lf 118209782161559) (lf 118209782161559)) (lf 7986405399) (lf 1098999269653250196) (lf 68727329300565)) (node (node (lf 105014031999119) (lf 3473791) (lf 105014031999119) (lf 105014031999119)) (lf 35738221977629) (lf 123709890863261) (lf 69827243532351))))))
set_option maxRecDepth 524288 in
private def p699673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2641df809a85a302e428f834501622de405b800d00160e445bb8095012e0c941694095817202c405b800b16de054c04a86630afe1274271823b0aa61dac1684391801a002c5b780990136054c0d183250afe0e44254822b051d2de6195813c96ef06dc2b18663105e2dd632a865e93271ab4339485190a2264a5b9ca1116e303dc2118ab081430124272409f8142002404f4b6f8afa07725b6c561111e2dae4f0895e90a719ac429800696d311a45808b5e96cf184c32f4a8781ee108c5434b6581022d8e2df8a1496c30d9411d48d1942a16fc503485990b223425afc80d101e1ee43dd8b5d8f2a1e4c57b4b5b854e0c025acc42103e12d5e3da869d04ad2d561a182a511f2272c46f4b5386262872044c07d0112003a5a8c1a3140d1916322865e969f13bc2788af78ac219ac57b8962969b1c943b14823904628825a5c40708dd2b0e56e8425110a2b0c2364b4981aa2d1e16b8a0e968b090421782e696870a6421482e496832834240847f087629124c9c9930cd52cfe4c8866a967b191450c4b3b896214e259cc3c306952cde21d81b904112cd611f86ac966704f409f810710412cc63018564965f189421281f0965b0edc509488d80fe022c007485590aa2232595c4c3000e24ec4f088489653069c5034b2780de04ca47fc8ff0ac221644b34b2591f60d0a58cc007020a21244f0887a8e770c94154873b0e822c62518c5210a3e008c5184825904a2882523ca470685294e18b8a52964706f41f8410d820e043245ec8631179215e003885910ad1d3e3a78a209097212c49d4b218d4e19ca58fc45106952c761a1866b11f62bde4da899295eb0c5c57a8a6a91d32bdc4744b1b88ae193c1064a47800e291c47d4307860e284258cc67304560b4258bc1b703b12c563928766932b023c18b8136903f207c510485390a625f44ca4a37946e285a52bca57141928f6212842114792c4e45c8957937e255a588c115027104de089813695a31f9c56887ea928b275c4a24b0f83ba2822582ca13076e2c12583c30d06120c1c12c82a706952c1650d83990282281c5828b07012a069a586c05d161703c40994a3d947a2842584c621101d2c1e2dc8a14960b284c1da8a0c9607199439a4b019506248a555c13315561962560cac102952bfe27f851c95fb22cc43e48478686216447f403583de07c401a8007108a2124423884b1112223c0a5855b02e115be2b785a912bb25740a5495593f6255257dc00710e62be64ee884495ef27ec491458b8b1605c257ac42114212bce53e876495e31c843b34ae995d201dc09f42ab85562842577c551143129de03b8a7695331c8c3b2410d821a003a410c07915310e5641088230d460e52576c2e70eca2bae47489fb136d2ba609e813f020e29da573c31b06660cb45088a1d141a1c8c572c6c70ec12b8e34f8254946f28dc50c4ae182660b9456fca9b10f91dce3b98a1c8edb1db450e48a193122282454c97d11512b7607a813295b7248c459c9fb11652b660728103027a0c7c5084ac983662b242b04ad7941a09645084ad584860b7a426c84d000d2a1e0998a8708c9110e21e844306952b4e41b877295a31b443e24acf800e06cc563cac7109925d639c873f0ce522ae42c88aa9227244c20845f592ea17d2566c9cb12c12a7e39e8a9e95971d143b84ac992c22b1e4e588a4958b1964546846c9587262449548f591ea0d0a547ca8f08dd2b0644588bb948e001a430c86111751d0e32487430a9d2afe20e816d03e525762b0888913ba257255ec1a1070e069a55dc7410e7619ca55cc09514192ade2378ab595121da2559c7f70ca12ac62358aaf950e04ca556c5a30b360822555c985155326fc4414aa7826611bc543ca8711052a964c5846b125b218c49648d9937e2362551c84712ba1582550c76514fa196254fc7370ce52a76172897f153727ec4744a99810a003a54bc92d0cb2218c4c54a958ac6182a549c65914fa1da24dec9bf13792a4650c874314392a3e53a87ea951b24ac4c3c989130d2a2e2358a89937a2a1e4df8928913b275c44e41c7838e28240d4814103ad2a164e1827b11bb218c46e4a8393f627e2540c9ef13d929fe0438a1494fb26f44df898494f720845104a798c2618841058115143129de041800e94eb27b44f7892494e7023c506487590a221d2538c6c90ed129be20984251416044c1064a6d893613aa535c40708d529a62b28a610bf6287c2038a0894cf190c3aa81170aad29961678a0e88a711342294a639452142405d830a94c317e42b2419f833e281a229c4530695121624484851493001c524856094bf0ffc1fa834294bb043c084800e94b701ac52cca0d064a1dca52bc3310ee51d463a587510ce5133e27584e90932126c33984cf001d2956015800e888f111c508495393de254a529c117027529463b88a1c949f26543354a4d85320b92525c00710aa214a524c963148f26d44274a4587760f041a54a438e762842520c9ef115928fe45989fb12fd28f63a28a20947713a4275849709321594265849b099a19cc0078503017928e615482d0946f13fc28f4395872a05e43d14a358afa0d9c3c7425d941a09745084a338936153c518c501001d28be262849d0ac928b65068a0f04560b5a515c4990a4128a605a8508944f0b5416b82ed057128962a78557016a141a511c7070ed1) (ReplayFast.packedGroup 6 0x28141888a108cab148c3fb81df0ca904b616c852303be04b219ac2d908c209bc09782bb06690cee16c826f025e1d74230833a827b04f4502413b8276281209fc13f140918263048a088bf3286c2fc8a1e8c0f287c3038a088c03282450f86011435298650f8a611435181650b86051411180e50b8603143d17de50b85f71435196e32d8a1a8bfb285c50d85fd143d183632b87d3038a18322ffca17141217fc50d460b8fa6195c285860a8c1f1f4c0e286570a16183a324ca210c92286231eca190c7a286a31fca210c7e286a326ca210c9a282a329c65703be148c3294ab38cae148c559464b9416192c50c464f943228843278a0a840308045054647943628843238a0a967b286c59e8a0a8c83282c3208a1a8cc7198c50d465f8cbe286a32ec65d143519863308a1a9473284451c8a0e8edf1dbc50e46118fa607142858610907f1f4c23087f70eba20fa420c7d30fee118432b8840863b2844509831d14390c5618a8a128637284c502831b14210cbe5098a1d065e2832199ca1d140a0ccc509474d8e9a1d4c33946518ca208320eec1510c0e07724eac9d713a92ebe38287070c13287c3048a16841308240d2820d0162223218aca0d062a28425d6c7c9110611f25d5c6610cc618f45304ba98bfa198a5d3c0f716852e963ca879316d713042b08b6b127509660bb8259077e0e5a0d3c3c502a2069a5d1c7790eee2d72456c1d3032a22b44f7889a974310345a34b9f848a090c42945518a021542479c76110b6270c5a2886390c623ca5cec425173703d431981f2973313142a841a18342281a5cbc9c1110b26244424b9583a6032c05f8143148d27b65ba87b5076216dc47f485b8ec226e442d89ed171b1fa43f58b7f8f7a1eec5bac7790ef623fa5b1c5f70ac923fe47f8342840b0814105859d03112d6e2f4865896730d2c1f2847895ef2bac1724ae9854e10e41814ab98086258e059800e91a3015c14948a3876a11b2441c3bd1671217e209842110bb0814505484f85a60fac0eb47a19106217c4948b888ee304640de844b041511fe5ad8a10887b1204522843d08fd1cee43188a28a4306b40d58a4689cb05ac427408f92c61582043c08f140e021c5b142d181321fa2047c08f140a0b4453b813d01660b4a189c35f0475081e1038a0a860b0824505408f811e17dc50b85fb01a6282216bc83b0cc10b4604785fb141217dc5cd8a16834710945354087811e17dc50b85fb1412021c5ca409f9572281a043c08f00f6021c048800f140e0b5c50c81a310762cb404f41a38656068c16b85630ae60b4432a8660813f027c50942d786561cea04fc5fb1412158c5308a1f080e0cac2fb8a170ae6159c29182d1013e2882168c82f0ee22e1426c84e4813f0cac0d18a0b0bae027c319842516d219943848af68347041c09e409f86561ccc50881090279023e0d18b79011d025638482d0811f068c04f86631076284c0478a0d076a02545048835143e101c50280d3142e281450c80570a42147c011849716fa026c284804716ee1b9c3778a1106260c120d1c1a30086148428f8023016a003a0d1c09f0cc60254504882f142e2e6c06981a314090b3e5748a0a8347158c5ba810d15d2021c468409f812a282404f8b7f0086003c0118521142e2e6c5c6409f834628443a3809f0edd068e04f80951412068c1678a168347198c41d8a13011e28341da8095141220d450f8407105e28842118467124e217446b809f00ae148424b8a150d9609f410882d6813f198c0478095141220bc2b1832b0ed628140698a171462011402380490aa613fc290857b092e128c04f867303461e843564b7f812a28245bf8a1717322e5c5cdc32b17292e660858b94972f2dfc50b8095059e28225b9c4e514290b3e09e8b94811f0254504808f14322dcc5028b97140e02245bf82ce972f023c50c8b97142e2dfc5b78b62972f0254504808f14322dcc5cac0d314092dce19288210e77042c09e408f811e281c39d8b6295ef11a4492885b13da1fa43f5877716d218b404c438f871e1ab23d0c3890f411cee39d8523064a158c04084e509b21a943b7473b8cc6023c5038b2d064a02545048835143e20ec509840700ae2d8c049849d140a2ddc5088abb0edd02663dc87bb15ed023e04a8a09011e281404c82cf81a6285a04cc0951412198c41a8a1f1076284c203882f1442015c04c8a070112023c50282cf0e762dca04cc3250ede063429183250a42147c01184970dce1424514800d027a02625c9c42310192e462b08b6b1191213e2b08963136a059c4278006971f12041e1844308fd2e3601082d69717101c5c4c3b508dd2e1e2908a16970b1a94272430986122842422c845000d2e0e47482e49703002c006809c96ff140428f4b7d8016003404d4b1f9422112c58f4b7b88fe284a443c863110d11462288a1096ef03dc5534b6f811a02040074b65868a0d241c18b07057102861828a10812b028404a81dd02a605745038b65001d2cb641d8b2c958f15442ab86e70a0d02865638b79012a07740a9815d0af6027c050800e86170c2c5084ac7812a010c007801f03b9025604a81da895307cc0f88167159d0e46563800685a31ddc3f542cf864a1dba0afc6e70edd02560dd80950696057c0ee409581622de405b800d00160d14168839116ee025404b832505160b3a1c8c00d0016)) (q (ReplayFast.packedGroup 6 0x15262a48a188997132c50a44c7942a131c50c44d189a228623aaca1914221d54510481d903a28823e4ca210f92287a22aca2108aa282a1deca13077a281a1e3ca0714260f1c50643c3940e0f0c50943c5940e0f14506419b8336281a0ccc199140d28ee50a8a3b142d08de11b8a0e8457283c1158a0c846308c45064235846a283a117c22f141908ce1198a0e850f0a1c506428f851e2832148c29114190a361468a0c844f28341138a0e8453283c1148a0c85270a4c506422d845a28321e0ca0d0782284a1ddca1307762832522ca0d148a284a52bca0714e62812517ca1d14ae281228ec51d142d05ee0bd8a06899b133450a417d82fa281a26ac4d5143101ee50a807b140901fe50a807f140d01f6503807d141901de5038077140906ee0dd8a08837b06f450541b7941206dc50542f185e228422a0c541143107f60fe8a0a8a97152c50c410994220424502410f9422043c502411194320444502410b9432042c50241239432048c508411d9422047450c4107940a041c505411994220464505411f9422047c505412194320484505411b9416046c50c4113941628440898a048bf7286c2fd8a088c87286c51086431431131650c84c5142913fe50c84ff142d14fe29f8a188a7b14f450c45438a8628622a2c5451431151e2a38a18945728645178a14899328542648a1889a7134c50c41179432284408b8a048e7f286439f8a1c94532a445104747943228743a38a10824b286450881251415045650c8a05022a282a3a2ca2114221d1450e4135826a281218bca11141a0c5c502432b941e28141958a1c8643283c5098321141920ee5078b5314210c665088a1d06322832198ca1d141a0cc4502476b8ed6287218fca11143a0c7c502432d942628141968a0c864b283c50e8325141911de23b8a128a3f147c50b451b8a36285a41cca151456285a40ac8151441205e40b8a209027204c510481990322882415ca21143620ac50f482d942628844168a1e905328745108829143d20de50e8a1f106e284a418ca1d144220c4509482f943a28844178a1a906b287450d8835143d20ce5098a1f1072286a3cfca13143620ec50e475d9426286c4198a2085771fdc3cf423d857608f23acca1114ba28123abc5230eba1fdc3ab44d789b6135a26cc52309b10b6616c875d0fee1d623a8ca210ea228422a9c55314310c0e1818a10899f28542678a16944b142c5128a188f9f1f4c3e748278a4628a23adc2d90a461fdc3ad47d18fee1f420e2c827144107060e281c0837f077c0e281be83af075c50441d983b228220edc1db14110ade15d82b6855f0abc50742ab8556283a17ec2fd14210b361668a0e85f70bec50842eb85d62842176c2ed14210ac61588a0e8553283c1548a1085670acc50842ad855a283a15ac2d905760ad215cc2d905711fce3f98a1e8fdf1fbc50f42f585ea284217bc2f714210bce1798a1085030a0450642838506283212dca1104b62832135c26f04d509fe13f8a0c85df0bbc508426584ca2842136c2d904d9098e1318a1084bf097c506426184c22842142c2851419117e16c81df0fee117a134c26f05b209a2133c2d904de099a0c5c1df031506260c6818888a728842298a108797063423083ca879b09bc0c683cc879309bc23083c8854f28441538a0e88e311c4509444d94421134508445b88c21fdc0ef845a85f30be450842ff85fe284221cca110872284a21fca13087e284222ec2d903be1fdc230845c8407080c505481b903628820ffc1ff141511d623a8a1288e711cc509445985b211843fb845888af28845058457142111462288a0a889f28842278a0a8897282c2258a108893284c50584491441111e5098447144111165098a0b088a2842220ca130882282a21dca130876282a2a7c54f1431155e2ab8a188ab3156450c4a67943628845028a1114ce2862253c4a7142d126650b8499142928ce50b8a1914662852251c4a3142d125e50b8497142912962528a16893f127c50a449b942e126c50a449d893a2852250c4a1142920f63e986570fee1d7441e48438eba195c3fb846110850a5614a8a0c834b0694503447988f2284a273c4e7142913ae2758a1489d313a450a4a27944e283a16ac2d5141d1fd63fa8a1e8fe31fc450f42d385a6283a240c481142511f623e8a1288f711ec509409d831a136c137809c89c7138c50a4081942a02045064093942a28140498a0c85170a2c506408b942a022c503419d833a281a048ca15140a02445034a7f94fe2812041ca050106281a046ca15011a2832144c2891419027e04f8a14810b28340428a0480f3281403c8a0c812f09bc0c6812f012d0ce616c875d025e09bc15d8338866f09bc23082d905761d7419b423b84de08ea11cc26f057608e228cc519142d14162828a188a07140c50b45078a16141a531c52314c62842284c5230a11140650b85011431026e09784db04de026a0c3c18d03be061a094c523025e077c094412785b2077c097812682570b64291812f0255082e1058a0a841f083c505420d841a282a09cc139140915562aa8a18895b142c2564163838a058a0b0c18d02c112ae26d84aa8307060c5054185830a282a0bcca0b02f2281a191ca0f141a0c8c502430d9422283c1868a0c8653283c509832914390c9e5098a05064e283a187ca0f14260c3c5084311941e) (q (ReplayFast.packedGroup 6 0x2ec260ecb5102c6306e0d2801f16a1306608d8554982f058c0cf4c15887611041a54c1396e613a401184ac9823189421980f303e12f5e2dc8bd6981b0e641494bdb84fa249c46bc9d711ad2f5e5ed82d30bae2f5c2f5851f170e126437780bb092e2fbc15c834717f71e3c3f94bd797b60b4c2eb8bfb0fe22f5c5f74bfb97f62f6c4148423168e0b4c14b85d70ede1c4c3748c1100ae2b8407b8c0d12e930463b786e918122d1a606c6890fe60fb43e84c0989d213ac352868b0ce52f6e2f485d717b630165c3876f181e25d25edcc050bda17a416985d7181219bc377851b168e00a45ed4c098bd20b4c2eb8c0d1812146c607c68b168d303660285ed0bd20b4c2eb8c0d17fa142428d4c0d968e2ff401482b909560fac2bd81d89817147c3778c0981761422603c68b095530162f48bfb0bae2e1c3b9876f0932210442748ef937e23ba601c53709da147a600c21114c92be64148af897ff203c3d6846c97fb02ec28f4bfb85a61dbc2eb86e914de17a42f6851f01762f5415c4bf9838607625fbc2ab04b60a9c17d8a45051e089c115834b179e19ca5fac439087e0d2a5f9c0b103b52fc605982d297df1bb41f682b897db0aac1694beb968e08a45f1800e97d3096c522829297cf0c0c55d8be58456299248fc921123d2cce522843f08f50e3e12d8abb0ce60e3c021804f05260e24356438f81422ccc1c74be385520b4a5f0c229168d2f7e522828e84df1a241374b6d96da05c21c7cb4705a6089c114822b054e0aac154834b001e19cc56b8293157201241c74bdd945a2aea5edc4ab17b315ec5874bd7816e076a5eac3eb03b52f4e149828f00422ae25e8c16516a52ae61818ab906112f3e3518293179b01141cb4bcb81ea14da5e4c153033d2f1e3818764978b115c1854bc38d4e09aa5e0cb970ecd2efe3a3876e977b28a42ab4bbb8f761fa25dcc64f0aad2ede3278554976b108c2354bb391ae275c4dd44d589aa19ca473c9ef11cd2ec614d8b9e975f16e42754bad82f20c125d5c17904112ea63db87f297332abc4514789847e0b9a117c789045e12643464b938ee620d45c985bd078a0a541b18b2897271dcc5c28834971f218c5014b858b7216f404f4b8180a209b25b3c22716cd2df6023826c96f3181c2b24b6f8b7213a25b3c2ab14c92d963998b9296c710842354b61878a2d4e0a8819e9683218c1734af9909e2942546c1b7041529e61138b4694bf2a342374a2185220d7c1494a1f906a1dca50ecb39052926be55d876e932319ac4d789cb1321286e3c9880e938b20a453c47858f0a001c57c89c491f723ec52f4a198f26201a50bc7d10fdd2846051800e91ef278447b834294170d8c14a4a09816e075a503c9750ed915f61b3857d02c11fde06a80d10e9b18240ed465796f6120421c8a448ca328643a68a108a471fdc29186570ca2282a0eeca09140e077450f4a15975e2822104ca15140e08245054a139426288450f8bad140d283e50c8a1f1756286a506ca17143e2ea450d4259940e283450882591415069e5048a07034e28322a8ca170aa22862137c26f16c10c4e1378312810f2874507808714352cb650e8b2d14352aee50e8abb14210b5e50e8a1305ae286a59cca1516de283259bcb6714352b1e5048a13166e282a502ca0f140a2de450e4a9f94322e6450a4975943225d450e450b9432142c563484f94422a7c50e4205941e213c504418d831a08145054b1f963e282a591cb2314152ba65088a1315d2283a23fc47f141d23464688a0c887b284c510843d1419296650e8a59141d2cce5078b6514192cc659c8a128ee328443b88a0a9637284c5a08a0a911b28544468a069107281c4418a128113281c0448a0c962f284c5108b8f140d191650d8a0b0c8a2862588cb8514292c1e50b8b631435136e13784db031a2e02097c26f09b604bc5be415f82be2872582ca0f14222c1c5064a3d947a287257fca191442284458d8a0a946328645188a16904328144108a0c94ef281453b8a0695eb282c58b8a0895cf28145068b3314152b665028af51419118632b846116090e565108a07072a282a569ca1915fe285a167ca07059e2812529ca19141a28145298a10932b281c5088a0d140a26545054137940a284409b8a0a959728645028b1114152af65098ae714092ab650b8b31143d0436502810d141529a65348a1a8e872874510874314312a5650e8ad9140929b650b8a6d1429110e509844314412a465568a0a94f328845088acb143929ce55e8a0694df287450f8ad3142529765088a6f1409296e5028a7914151f4e32b850b0fa62a52521ca1d14b6283a3a7c74f14311d4e50c875314211cf650e873d14411d0650e874114211d2650c874914411d2e508874b144120465218a1c8e73286439c8a1c8e6f288439b8a1c8f971f2c51047c7943e1f1c51041d583aa28220adc15b141105760ae8a088f371e6c510479d8f3a28823f6c811144106e650481b914151e1e3c38a1e8f131e2450f47cd8fda287a0fbc1f7141507ee0fd8a0a83f307e45054301860228420c0c18114151e2e3c58a1e83bf1f4c3fb87cc8387077c0e1415782ae281a0a7ca07029e28220a9ca0702a628220a8ca0902a2281a0acc159140d05560aa8a0682ff05fc5034175940e05d45054197832e281a0bbca0702ee282a1dfca0d077e281a2a6c54d1431) (ReplayFast.packedGroup 6 0x344637785089a1f13142734d0d8e3e1c645274d0b8f921fc2684c5e70bba1582683c4990a353416091825b06111d263a787490ce5340e0f881f3035606b40b48a469a030b9c13d8cff91ae23b266bc701042e335a088c1110216003a67ec65914fa1d9a67dc9ef0cb91cd639a898f136533e63128658937f147c2808cd313de2ce44df8b329393153c2ab85011672272267bc56519eb180c4ef4cf38d761ac44284cf18dee33be38c876499db04cc06080cd01da22ea0ddcb0f03b605440dd834a99d70444085851d19d3008c0074ce7827a04fc088810b19cb29fc0074ce3827a04fc085882099c303cc66fc76719bb2e5c0994cdb96ea27b44b289db11fa0ec4205814306b9336637e877719af1d844af89ba99a7147c6698cd58a3e28dc28084ce96430a54149868b1641334e2a1853f0dce2e1c5188499092e011433985650d461692668c211004a09f41cc8b28999333244df854f098a2c1c28f49bf99a215044df4cd1809e13a2664c63d0a8a3322667c4970a3524162158904999b1b143b44ccb94da003a664cb071903323428d4905835a2412603c7770fc524161fd87bd120908764b2808f149e087445d4bf78a3e155459fc63d160d2cce4f785570aaa13242628501001e2c1c4fdc49b170d27be31e8b0713c315944efc497170d277624d851d0a82139a4ebc029180d272e007814f165127262a08545136226fe51984e6936b26ac2a084e893631324274499b892e139a132c309060e09944cd8b469357147428f84970c1926a60108b46934f208400786c914fd26960ac8564934729e458249a1854e291423c499f8a3e15542a98599194926765a388830626053c102499b854e2f8c1558673046e08d4007834b02460984184426384ca098c007823306950e3e192838e93330c3c5fb497d90662832490c3151665245e490891690f3248443c4871924221c2462c9211189239649088e4912f248444b496592fa25924bdc97d12f5253e4be894e928325f44a0493792fa24da43bc97d10ed21be4be886e912b25f444a4997936a26c24a6c9b5129924fe4da893e918326d446048e1936a2382466c9b51199263e4e58b3e9213272c484434393960d0a426c9cb109926264e589c8927b272c49e48cb9396232a488c9e11221241e4f08906800f2784003494993c2277a499c9e1129124be4f08932921f277448748c793ba231a1aec92f06b922c649788b080832624020495993122562457c989115d26364df898c92cf26fc4b34865937e21924b8c9d712e1257e4eb895e91f3275c47c484993ae2122371c9ef0dc51a164f786848bab27bc2ea43e393de0f8a434c9ef10d125ce4fd8972921727ec485490393f6240a371c9a90dc526364d586e292e7269c37146a1934a1a824b8c9a30d411a164cc868492df267c3424967933a1a124b0c9a10d09257e4cd86848cd7265c3354911931e19aa487c98d0cd517564b885d4921b25cc2ea490b92de17522b0c9670ac124264b08560920f257c2b043e3921e0f8a482c91107c5240e48683e28703242c1c0490192120e0247cc90707010d76482835c90d324041ae486792060d721a1c8f906850106434804090cb219c020484990ca0102003c849000d2f9e6408448871f00341c74bcf86322f9a12fc25f179d2e9e3998ba698bb317409f4a5b8c4a296a5b3c30d16cd331e2dc8662952b03d454a4b3386922cca662c83b17c529762118a5c96b303cc5ac4cc38c422cda2b7c5bd0add33062de8660997f20b458b4cbd905a10f232bc3150cad32ee1918ae699730c8c09e4cb7861e30ea65ac8290ee5283e190843c88a320cc507425988a20962659c32116352bfe0928afe95d30c3c5744a2f905228ba658c32914dd32a6222830688830ef42208ca8975b19345d64caf911a133a656c11f001d32ae0a98564995305dc1cb4ca787de076a652c6050ac9328e58781db1943053c64fc1b7001d32760a88b0e9937046c0074c998a02154a64bc483175d3206209844303e205446404c95848209ea649c66319232c1c31e8660991f252c27d4c8d892e1592645c2431175322614c88fc990f084c13e4c858f2a203a641c23d052132060d481d898ff0f1c2404c7d8b72283a63dc5b90cc131e62de866293f327ec4fc4c778cc217ec63ac63f0ac927e64fc880e98e729dc09d4c71827e04f40848a769123272c4484c6f823a003a636c07d04b60a4a635c29d0f721ca44068b8f05c931a6280888c98cf126c273484b8cd61304425898e98cb25044be88ce98c709141208b1c98c3111c1814935936a24d262fc4e70522288424d823c966b1e4459a4c5d94fe043409e4c5b98ae316653b813e98af042c09e4c5592fa16cc4b2c9650ac1314e3bd87ea98a3190c2ab4c4f8902220c21d8b7a989b305423c4c4b854e0b4a624c14f03ad30ee2408c3b1105311e194848116f6220c622c3e505a5310e1e3829298832cf40908556987f06e452248d180d6234261ec7b90fc530ee21c8b7a98731d1c5284c378c6207ca61ac51b03b230ce01384aa9863091413d4c2f808604b25d8cbb105c930b633186610bf630ae32085649853198c33085fb184f18f42b24c258ba2172c0f648fd91fa0d0a024cb7309d6012426c4c2382a22d42610c3a104f523d64ee88f4908b27744224c1f892e2dca566c561159a252a5d8c2e7053a)))) (q (q (ReplayFast.packedGroup 6 0x203a5c7cbb1171e2d7a720c27d04f6085c5cf4e3f964a1dec3f34e3d90c2280271dc8f51112052a3fdc7fb0f761f542b087b5075e211a71cc8070f4e1f9a71bc5b1011d38d610a8213148d38ce3bb870b0fd52cd61738b35101d38c607280f31b82155a683c133095e317e02b84e880a304b42dc87730ede1c4c02888370846341c31080f71b6e03443048e2b0a3e015c27686e70a6e1d6c4ad86a50d4e24b44518c5e9a0f25d424c8b73098a14fc5568d069c5b0b9c5ddc8ef117101463b988410ede1c4c0968051177638a2626c88d036e075c0a8819d18992eee31080f71c56016c03580650182215c7178981131626144bf8e2d1502218c4ab8a8308662eea717c6590b521792716c0c1117603dc0688981131626144bf8a8110c6255c5418ba7168a2eec592841308121dec10983af10d205046ea4e2b82662aac43e8c038bae25546014e298b7236343b74e1f8bae2e1a6c6c5bd12ea12646c6851d111a386a028c77310821dbc0968e1f00ae38a406880570b7a0f1c14a829308f21a9c1c5875b04da19bc004805116c208f2714c5b90ede25d4713c49909d5389626285649c3f16e43b988410ede04b470f85bd013e0f1c14986a70eb61b9c07b86211556388e2eb851e9c43192c54f4e1f8b721dbc4ba84990b7a027c5d74e1d9672386e29f84e69c3310542354e17963e2c1270ac41f08d9384e0658a4a9c230a5c1694e0f85a6383614b82e49c171eec6b8867b0fcd3826237846b074e0e6c20c88fc9c0f11ac237841f08320e9c4234e05896612d4527821704fa09e41b782569c07223c0b84c8996da25946448ad49c032c7c08c83069bff082c42e817915650ea620c83a89bfb05440eb49cb8112272a05ec1b701790ea61d488fc959b2b3427d4dfb855202226fcc47f069537de13e8211168d37d60038a4b111e23f40b887bd0f2a202a6f9c39f083611b26f8c44f08aa0d2a5f4cbe117c60b4c00782a717d137be113828c9bdb02ac57d4deb97c62d1c5f082d30456003c15582a7071e0d2a57dcafb01c537a66d282569bcf235c4404de58f7a1f9a6f1c00f011208a414a4de1906229426efc39f1bbb10742364ddb88de11ac1d5839f1bb3105c59246d98a7214cc36c8d2095f319b457c4dd7829e375623c81d70372220a6e9c14f161d2eee399862118d62eec1724bd183e62f441a54dd1878e11e25ddc2bf1775373e4238d089b9b0a744284dcb994a076a6e4cbd9170d371e0bc864b04193716253800e9b8705d40074dc18c9615926dfc88308f136f6115828e9b771dec6dcc7bd0f722c726dbc66f0cda1d6a2f2c5e50bb615825ddc84d12961884399853709f628643858bba9b6b0a74171443d906210f26d9c25b023e0c226d8c46b08de106420f83ab164936be0dc834a846311ac2378419083e0e641d58b2518da0a5445d8231142136b610683e7040d36ae0608a4a9b531bac51a87f29b4f11ac237836d082a0eac47e4da5800e23226d1c2a707e136860a8834a97bb2f743b74d9f8a06003a6cec76f052a366e11589749b33278c3e14d938a021552096c12d1b2631726cbc6410cc136562ff8b869b2704b46c8c5bf059d363e1f582b69777176c5dd4d8d8a0235ce4ba8d4789321472096cd47025a35da396c72d143504b66b9812d1b05362e09d8a6d0eb134e61bd8170825b35cc6a28d731a8e04b450f84071a7210941db813f08d2015c03d809314fe248c493800f11662a0c46b80a30b5a1dbc3898ce70c66040c0f981f116ca203c50d8167035e1ee42db87ab1b13087413e4bf3816a345a096c5ff19ce04fc09e807b17e604b26c3c7bd1019361611f80a09b0704fc09e8d8194fe1d62699cd33034935fe2de809093bb27740884d479ae6351a2cbc733020610cc3128d37124622cc54d8a83165e07cc17282e716862d9440785d30b2e00ec14e837b0f8605c444b89e89afb06cc260893f114d35ce6b98d7b8b7e31c26bcc0fb035607c26b9c5b91ae635de3cf87729ae734e46b985bf0b5616cc09f8733020618cc219805714ae1b2c1da8d531a02248c121824111662a0c0f881f316ca174c5b649678e16259a6bac9d714c935ce2df8c5a9ae317845dd4d6f8ef217c43f54d6d8a1214726b5c9a9027d35a64968d529acf19bc336875b0edd3596004800b0259358e0138b869ac321043b94d438842350c14e872b05c9320e5108c829abf08a45324d5d8a3a14246adc0bb05a5356621081f103e606bc0d581ad011e23841528d5795aa0b7c1208b6c9aab105c20e89d1908e27443cc4d538842228a6a8c115176d34e669c8773105e1dbc6a7c84f093235226a6c92d08dd352e20284030c1135262de8091175d351e2de8d45812204fa6a1c4051712248c54d88b3124a2a0421081f1035e06b4047890913c61f143f487e70e162dd442882410e620b9a6a0ca290edd34fe36b87e89a7334e43b94d3d8e8a1dba69dc13f027a04244104d398b7220ba69bc40316c534d610a827c9a6706841e181629a632c1c697c63f0cc134b638287649a571d7421e4d298eba198a693c5630caa197a692c94f11c5348e21c847e9433292c6908a4f0f762862690c85712a213ea25ec98f097a213268fc4970aca18fc32e4d1d8d8e2bc268dc30913320c0268cc04d00960e5a5e6c0471799345e2748d15801e13342b24d1380da13a2674c04319d1) (ReplayFast.packedGroup 6 0x228c5b4892512461de42f88a8115061f9c3f5872d0f7226443874c8b81ea18cc212873314d6248c4598a9b15062e740f882e505ce2d9401d81ad03561ee415288df01962132602c051191617fc6024e838cbe18f4740c5651cff054c5874c8b99162efa73bc8f5048e2112645c12d00a21e7c17c80f3105e109441a8a6b0462322c73b876e9cfb1ca45cf4e77924e235c4918a9b0e2625d4172829714ca084411583b500de39da73dc5f7034206941b081629cf3022412d822b0521365631e8c83810e159217ccd9519060be45c385bf093226ba602c231180939de365827c9ceb13247358c409ce7125c275429f800e0a7c47b4c8385f216fc11880510bfe196c6418e731cea0b4c15482ab054e14240e0851d099e33a41034e759906014458385a10ede259c55d4e739906014432d8b070bfe08c4092874717ee155c28085a105a6081c738c2a70381320e028879f106a17fc203812d105e08c4211846b12462a6c64180f70e66383a737c7b90daa1fa2641c76f046201442ff8e6f190625d2737c051160e13143b78e6b92ce25d272ec153034207ec0ec42f980a2365411882f9170e397c25189ae85f317fc583865b02f20b4c15482a70382081c17c83049b2b01441188d950bfe191460582d29b63125c72f4d9580a21e7c4178423025a20d4535892312aa365432280f70e66147c2768b370a6d36563b780510f3e20bc211812d106a29ac4918a9b04621c4c6ca80f71c1d36560288b07046225d45908c83945a01443cf882f084604b441a8a6b124e235c11883b500de1b2c6fb4b21898a259e24c8b72902324b4233423180a208c4417877284631dcc118876e85b7009c0d0423192ce04b47358e5d00a220d420282db0e2636c402b806d00ba019c6418811157608c4491895501a2365409885ff16421a2c253851f078a0efc14884ed0696096c29b800f0c2618cc3b84c838e26108c07b8db7176a248c54d82e7047e36541488029190536c63898967025a39ac72e8051106a101406880c1019a36542ff851f09da2dc455d84a31cde04cc43e8aa912aa24a429a8db1096a22ea737c0f51cbd39ae735876e9cdb0a7437d87b90dc539ae72e8051106a10143a38bb512462a6c21189750e260b6c096896701a236542ff868b094e128c28f8501001e39ac173823f052216fc03e4e6b81e6397a702c291052a0e1413642db80a20b6c50f44f78a36153c2528c2685b7259c02886cb025a397403783b5080a2e2449388d704fa085c10a89291552251449282db150e04cc06080d11b2a0b1c15e80f10bfe120c525851f09c216ac46784ed0b6612cc2968e0501321b8a16dc9670d9639741da84051712249c46b892315362494096896700de09f410b821504f62a042028bbf0ede108c12182410e262ec407482db10ae390471a89510df61ee43718e391cc213da734c6fb1ccf1ee43f44e65813e0a4a731c4af0a6939863dd85c90fd1397e615865e92cf397c0968e5d00a21dbc3b9882f106a10144b38e610e26108c5da80f712462a6c4aa8a8305ce0b9414d80f70e26034406685ff0a3e13b4373875b0d1e330c407853b0f2e00fc6d2cda504a9259e72e80510ee620d4417876f0e26397c09689671cc32aec24c8d9581a236524b3c405171224a449388d712462a6c1da842301ee2e9c17382e5168a090c14d8e351cc2015c032827309d62ec4241877712cd398613e80cd0d822ec2664ccc91665397e09680510ede03442ff8cd29cbb01446bb4e5b8bfe198a72cc59d1caf16646338d329cab19843208b070cc5394e5c4892912562aa44c38d3d1c5e186c728c5b11ca134f60608d3d00b6019442b4e519c5e18542b04d3d826603040668a0981e2215a028c051141234f25dcc125177135760928bb6941328243b7463b8c7625e64848978941304b42dc80510ee620c44148a290e6e213c24c8d5d0b7a101450484eb076a015c5bb4e4f82a20f22726c5d71a96081652f865880a316f42dc8051040a1dbc55d8499025a13ac4468be3170e392e06886089c8f175c5554baf860e01341814205840a01442de8bae9c53002c0068096975f16e45d78be311192ebe2dc876f157612645d74c6f8936048c6374e0994963822626c3c302a20da25ffc41308e607cc0b281a4840b1dbc10286210b72014455d849917fe387c32c4bff8b7201443b98841040a2ffc55d8499025a18843898cb10b7a3132658c98512ae2f2c276851c989b31342754bff81a204b25a9c7bb100d282604f84ea840b2efc028c205025a01445eb8cb10ede108c3898e290c4219644c5897f125a2a0c5ff43e7840e08341f381c091a31ccc07b862108461964555898b130a218c496895705ce0b945358539007e02a40098afa840b08143b786e900a20b4a102ce2900a216e43b78db70ee604b45eb875b0d4e210439980f70c4219644c5898510c6255c29b84ed1c8e2d1c169851d0a3e0a5c24b849b194a081411d831315560b944688057086605e45a9420585a635cc53c8161040a0a4c5048b38840b08145224e4992861302723c6210e6603dc32c898512ae14dc27689aa9c7310a41f1c7bd07c535ce04f8c4299171dbc4ba84991ae614fc5b947fb8ff6102415f8b2519160b8a3fdc5a90b622d147198e39171a1fec5d84e458e662a6c4aa8a830a7214dc4258a19048a0a6c1714e438866)) (q (ReplayFast.packedGroup 6 0x684072810d02822d0c17382e50022074c12186df053621342e98d98802f0ed421187330c42101423389251246249c54188d716ca203c3dd87b917461eac00b470b81ca2ec200bc80f0f2a16c40478b5f126a1c2c10b868504fa005c24842bf8b720afa468c3f311f90afe46884a50c42014475b8423057e13b428f85d71c962a5a75bc8d103060144194832f1d6e01ac75f4ec3994e1f4275fccf51c962e1c24c80d1193a1e3c3fa4eb7894a03dc39986211c5523462dc84a501ee1ccc310805111a20ca41978eb70a3e13b429b895b12aa221c4bf8ebe9d8306e40ed4ebf9a7a38ba75bc4a501ee1ccc3108eb69d732c8c1a54eb78bae38ac32c8057130a255c2748eb5895e14e261acacb14ee14040db8af502a630d2503cb870fea1a1c5034eaf80ba394e077813296df2e145b74e45842e09f26c6c17914ee33960db820698df1c4c3b644d580f63392252c5b9030636343b644a3929e293a133c2670aca129425184d5001d267e28e8c6f133d38c6091800e9a2f003c03d8d169bff04e46e2c1a1029e04325d3c4cd174d23463998621084603dc46885d70a3e13b429b895b12ae24b44ff846b0fb62d92468c62111a21964202898b125a2ed26dac165034132660a781a08bab1eec0d785d497f718940798aaa9357042c280899f9356267a59ac4c70992003c24d8ad30ce608dc30689938aea1a324a4c5010a3a09c62b98564830701443b582711082060c18c883b063e16e41da8cf511a618842de8e4d170e147c24d84991292223468b49498c42393405a80b90aca367c274805701a22b0c57a8e531bfd234e67b84c509a6140e2de888d16dd134e08e8c98830716e40c14269801a328a133c4d109a63714339418384e2108c42080510ed633d459a851f09da234c3108733057e0cac19885650b02060c6a98103124622cc54d8955150607c40f982e505ce2d0c29d8b650e5a174c01d86df09821f0c4a4893a830733d428f8b87093612644698565021a367c39986210846228c4918a8316ca203c3db879117f6099c284800f0ce201ec0c1826900a9099e006850304ce264a5fdc34517f5367e26584cd1b3e19ca15fc7330c42108c07b853712b6218c49682e508d6228c15f832491a72e1c24d851f19ee1404469800e9ab313145d3c07b09d12cd6138842300a2175c59a8621174e2a5e1928a9711452e9e59a862104e2175c6a58b99952e2ed25c7ca6d02192cd61388841155a1604304805119ea108c3b584c5171e0c9419588a30df6248c4598a9b15062e6431285bd0b622c846ac86cd0e522cd25ccc4c51b823aca5c7c4c501a223562de809116dd09c62dc805104e2147c5c383330652125c24d80d103b602e4007856511a716f473647fb83060832138c5b904e11bee07b8e3087c710a414c83f907c509c62eb805108ea0c74199832f08ee20dc194876b1d5e32942c082710c4a10cc0798c6b0ff613145b984e90906146402b899f19d2028c0668db50b6223545c7872f131e02644a584f90df61eac3d78ba68df72e3c397809918d62e7c72086fb11a627fc4ec89f31536202c16f87a7057e3a5a46ac7770e161b045cc88d51c8136d63128433075e0e8c2d887ad0f6232c45d3cba7101532c63de87bb11fd2cd659a86728ff703cc312843318d61ccc715865900b601944c0897f19623914241864b8eee1c2c5cc4127898a155c2a780b5024e146402184e684e332942c085d71d6a184c32585990e6613a402b85bd111a028c13887fb0d6a1b042d887ab0f5e02644038ba793fa2a043f182c90fcd1fee06680f70e662e9c4ed89f71406361c3fd842f048234023fdcebb11a62a6c3fd4d878852361a5d3c0f70e662374431827d04f62e9c5a28eb884e303dc39983af07463adc4318ebf174e1ad43608271164a36d44284eb78746280c2d887ad1d6e10a44074ebf819a03dc39988dd10c62e9c59288bb048609e475ec2bd05c53aee13e827b1d73090c71a4eb7875e1eb442388070f76158275acca50b7a2eaa759c54f1d6314645b946fb91b23904394829d0f721bec4c64eaf80a20ccc756c0d106513aae3068ea9892e307c29e851c9d4f06b421381f09d4b1e4c3cb82569d47019c5254ea19a62198a74fc7770fc93a7610983af04f903a607780e911753a6e31e8a9e9d33060c02a4e978fce1ed43c980989a0707cc0b38d029d2b19344124e278eda389c4274c9587463252685c47d1a16220a749ca290ed93a4632685649d1f1cc4122853705c602bc27d4e8d834229cc0c54e8b919a095a744c07f1d0b047c0ba85229cdb01fc26684e88a4706842918e5382a22c7a6bac4051ca531966d884ea981f12c43ca8539101e2564500412d825a23f2605cb5f0e5e293a602c5ff0cbd2e6636082170d091c3e209820c84631ca4736415f899201fc274412d8536292a028c7730462014438785ff170e04b40af42f980de2e620afc76f181e2aea096c051105e3014399812d0f3e1c3c2ff851f09da0be4319842502be0edc236892312aa2f2a3adcc650981057e096823100a21e7c17c882f084a301438785ff170e147c399876f1d0a057c3ad86a51a4e3a1c6058d749d0f027c2744e8581ea228c4918a9b1c1d1c3e096823100a21e7c417883505f23014645876f17ba04b411880510f3e20bc41a82f9180a322c55d86750e26101c3198425076a) (q (ReplayFast.packedGroup 6 0x28dc5c383b50ed620bc6a98e6b1246249c365806f1166235c13d8c9504fa16cc2d5824300322bec05381f103d618ac2df8b6c940f049c73d8a07024e37fc00b8e7b19f601bc3658e2b0a3e13b41da840708de249449388d704f6090c05f80cb11763a4c73ac5b30b5639d273dce2b1bfe005c09380510a3e14042768a37170e0ed43b5882f106a354c492892711ae39ac365806f0b5609ec2d98243017e032c45d8e758baa023a735c26713de2ccc2678043146538ae00b8645024f005c02885ff024e1e4264dcc6f05c9049e00b85ff00a2134400b8b0700a237fc2fe85ff1c56326c569863f024d0b6e00b82db160d392e2df8170824f049c3304e2b824e005c6cb8b069937005c0938c929917048464d42db898a39ac3b641279bfe005c2ff85fd00a220bc16d81271c961344569c3351915049e02880170bfe17f44178dff05b6196c3b58b0715a61e440d1892711ae248c54d89251502109420383b5024d2b4e00b86ad0bfd049e2c085d7024e03cc365806f04f632545c68ad30e5239bc17242db9bfe005c2ff85fd080e014416d8e4b076a38ac731c06f16ee1342725c0170bfe1e440284e2b85b6005c41780511bfe17fc26885ff0bfa101c5c4892711ae248c54d892515020ed458385810bae108c39980f703620b941738b8d1cde392c03580cb15a602fc7154e4b960e17fc0bc8c1900ae223456980a3019638ae3608b9e983317fc5368e7a95a709f405f80cb0cfe2e7a16dc0170bfe014435682db0f23034419246ad80a21346068883a85b7005c583865b1c561b2c0378dff076a17fc2fe84071712249c46b827d042227542d9827b12462a0c4928a81105e16042eb8423192a09145c6867f1d2e02643ba85bf002e2c1c32d882f00a21dac2ff817909a214645fb8c19024233a416d800e89a308fc569868d0ce613443568791101202fc0658e7c9c5701443b580171cea13145198b729c4f190c32e4dff9bfe005c3cf86628bab178431585d49bff014419480171b3303442ff4d4f952e05c26a4c4571d29350e09c814f0221341e13d827d048a085c5274c9f8ae20d6c4ae485f910e04ca0d8c41b04820b9a0c1c64d0362060a39bc0c110ad12963268e808307363409c404d82ea0c1200bc5b9002e01343a2818310521db20c1c01700a2013418e831f10760c643a28d75133e01ee27f85010b7a32ba026c01700f620a402884a506620cac02681830eda1c4c42787370cea20e424c8609155a352c28e850909d6209c05c8091076e183442f846512462a6c06b8bb102061934103460d8b422dca0d8c179057d01ee0c18051094a0cc4026860d0362147c5c3849b00f6040c21086231aa6322649188b3142307c42e8c1a903b501ee086813900f6003c05c81da8363060c02884a506622844306832b080a01342eb8ca50b02327c08184210c46354c49289231a9223542de85b1150222cc54d8955174e146424d8499095e132c2d084e31c6607c40f9800f0ce606940d081390d9a054405983c90de20dac3db87e70ef632240d885d1164a14ec3988850993f183465284a50b7a02440bc8dfe9423129400b8d4e8c1b060c02884a506560cc402680171422188c3068b87093616f44d54a11880a2e244918a9b0bda35242d485bd0b62126c4d581031a8526ae08689aa8c1b183424b8d489357024409c481f817e215c68486590c2a16c42b044a5802e207c414804d01ee12943b6481f8306013407b801700a226ac28f8b8709da125c24d8499103e366450883250b7a327c6a98923125225545548d070a65327e7488c9e9b8b0edc2374d9980a2060c0268017103e184c31185bd193f15947368c9f1779284619a85651b3e2dba40fc5a9103d26ae0c1804d01ee005c02885d71b322aac32c8057131624b40098dc5194a26ac19285bd00b6354c0bc8e6d15f6326450849ab880a2d8c32689aa9b8b101c0688b89064936660c1804d002e014430986230c36207c65285bd02f22ef40ea8d59836e332e44681a0977b05e41828b359bfa37c24d5c3350b7a027c0bc89ab13bb07540d049ab834e37c4182481f880e034405f80cb064a0ed45c48b771256016c4c388571ca1129600b80510e261dac42784990a3a13b47138057026621f45b989551cc5013600b8a29009a1db44148017145226ac2528b87092e126c2b28d59001d129600b84a50c923aac65244a5802e28a44d58051094a2ef4264800f14fe29b2252c13513b9013600b8a290eda20a400b8a29094a147c5c38a370a02125c24d849904ce159400786730c921e6c356804d1779129600b84a50c923aa42b247438a3a14f45b944a5802e28a42528743167227242648cca8e87005c51484a50306014419a881f194a13147588742903f005c5148b351d6512962808949024e30620c1c0510666060c07b84a48e7b208c2cd881e894b060c0288333002e20c43b68713109e1cdc39e84990a3a142441380b91c4e015c5b980490b42166410386231c55060e00b88311d25005e2dc8051002e1294310831d10760c640c183b51c9a2e1c24c8abb0ed92a5e080824305cd0afe09a8dc4802f16e402882bf06620cac19984a50306005a2cbc139170e126c0864017802e108c31088a312462a0c5b287b70fe2188421188a312462a0c5b28a9b124a290400b87330bae18245568d4b0b7a02442cb81790272) (ReplayFast.packedGroup 6 0x270c46e823f08f20e64600827697b30a9c187844508f22dec44185bd106526865be830f088a26845ec830f088a0c046548ad704ba096c0078be50ce61b945b38eb896fb047c08c800f16fa2f625f9c05705212f661148bb5861e2d1a50ec6c514392df6089812501ca0c3c2228b7d0226046408f800f024a0394187844506920d1c008847916f620cc41686c7079a2bc44e189c1110e261c6eb813300b616a440f4b7d96fa270c4438dbf00d604ca5d3c83316f52df668e882d16f52dc621288a2933b16dc0a640498b72012247cc3050332075a250c6170c3a2592093cb7d051d01262de80491082049c47c883b0e82181c6628565111a1dbc2758e6d1576128400747d390762efa3a0c0d3002d09c617b82908093049c00b831d106e1f4c5df831d0ede1d0413880488d4304646564127802e175c09388410846035416d862101ee1ccc32c8aab1316015c431892d05ce228c236823f064a303216dc0170bae108c2de80d505b624ac4c386590c26034c31286070aca13140bc85030c1f046c67242db914611b4192809f07323672093c0170bae20dc30786a105b623e4194876f1b6e16f409342db8e6603dc31084330cb2262c4c2897f117a255c5418b9b03e22f2c29c8d87101e165401e84ef09e61e4c6be41278c1e049c16d899d078d1a8635088f915a70ca43b742db85b611e254ac05b1495240646c89009467325475d495f911a2ca247cc0d5002d1a8600b88370c1e175c389876b12ea19d4350862501e610cc32c898b12fe22f454181f1101a203c6c387b90f761e4c4c788a5018606ca350c5bd0d411e46264808109d11a86307870b01aa1a84090811b168e08dc007475b874609043cb88f88e1737042a4849d16e51a86093820b05b737f460a412783aa06e46ea888303f22d42038c3b304f9014610882d4802f005c038866300e20144093833105b60ccc18f832b002e175c2fe8b071a961a8469783b508461ccc2338925150238cc2d98b690c261982350c017192201c6028812706620b6c19983b5063e0cac00b882f106a108c2028467124a16cc0388b870906192c3508733166e2da2350c12700e20b6c2df80170a3e14042c9ca770cbe151409c407180a2049c19882db0d96005c41a8333076a0cac202831f105e108c233892713aa16cc2d58925150224b42eb8e331d2e01c43998b690c4e023c73487330d962e8c42884b3048a1a82038c017106a014409383330656101419883b5063e20bc21184670cb62c1c2ff82db0d96249c46b876b0b2614742aa854f026a044408585a10022009c13381a10d9a01c43ad459385b616fc0288127063e005c41a882f06660cac2028331076a108c233892509da08c42808a810bae38cc2ff892315360b6c53b8acb027239d4072811110a200443978bb085b7005c2c986630b260144093833306620c7c19580170e160b6a3adc0c51c811c2e2eb8d4b0bfa17fc2fb86ad1a6e24945408e3312462a6c08184211a621ccc06b8bb08d5b30ac330459380a2049c1998331076a0c7c19580170ed620bc41a8423080a119c49289231536255454185930bfe147c5c384ed1b62120c24d82310c961d6c3998a950c662a5c407872d0a761e54425459380a2049c199831f002e20bc2118331076a0cac41a840508ce248c54d89250ed6164c5c3848309361ab43ad87330c961e4402b80690e1604e23c8c051024e0c7c00b882f0ed6164c5c3849b0eb61ccc41a833308460cc41da832b080a119c492851f09da08c424b892711ae248c541865f1a2e184c051880f01ae1eac720475b82222cca356cb870936125c28f809117e604e22c9c017024e01443568b07174e1604199832b106a101418f882f08460cc41da8467124a2a042eb8e330cb617dc4918a9b0ed6164c24d800f014618343998a9701ae215c2db8b690c4e1582356cb07012230642d084e88c1b131451945938a3a13ac3068b7314fe04d426280d71a2e1ccc05c8bb10206081a26fc3b7084203dc399863308da248c4598a9b15062e740f88b4305ce0b945b2872d02ce05a414d85d3066b09540d988a9119d049e00b8335024e198a268cd1f170d0cd619a81271bfe005c028882f106a147c5c384ed090613442c98319064a1014399842301ee2dc45da806700ba249449189270182215c1188a9b12aa0b9429b8535057a0b0c313858d0966137c2b0866b0ef2257a2c9c593066a134400b8127170e20bc6ff86ad01ea109417c46ad97b2397a2c9c4d1002e20d419a8dff00a2101c3c883b51cc5134600b812700a2147c2768b87106a20bc19a8dff09a20c6419280f708461ccc2028db116c618cc49188b3153625545418b9d05ce14ec396880f00760dec12a85930eb513462688017024e01445c3851f09da20d441783351bfe1ab441d8db10c6603d4212840519122e22356c0f708461ccc6d88d530c66248c4598a9b12aa2a0c5ac8a9705ca14ec4078b651b0e1cb405685930f7635f2268c0510f22005c41a8dff024e01445c3882f066a13445698db0866b049c19a8051064a005c5c380d1140d0cd619a8127002e2e1c3568a078cbe18f45ec8564866b37fc1da8127002e014419a8e2b0842281c7358cfb0d96228c00b8cfb00de03cc49189271536235c13d827d0486006457d80a9193539ae5038dff1c5610840798017024e014419a851f0a02))))) (q (q (q (ReplayFast.packedGroup 6 0x304a78dc3b308dd23461fe88d09e330edc2364f17840e082c1c681889e2b29fc5654f1383ee075a788c33115cd0c663a383188083059c02f824301fa0102786c96513cd3c2e0058f0d111a3c242628f0a9e1b16f4786431986321dba787cf0f0ac93c3678484c5002e3c342b2849f09d603540434f0f8bf6197a53aca750fd13c3678484c514fe3c2e275849f0ac9291e0618a469e1313a40118b729d2720a47494f07848609da782c5a9011d3c0e201846a9e030e9c1ff84689dff11b4235839b074e0f545924efd8266030c77dc05b1175375e00b8049114624a44958aa9130e04cc061805b0b62215c6eb4ef78bc61962779c14f001629dc5944d458a6214dc01c84c0840b10f4024820510521094451892311662a6c5418d45063e0cac7798ef70b7a3be62dc88d51a87024426484c51a863a3277bc625009210947158b6502061ccc2d885a90ba62b241724d45887a351277ac3fd11f93bce06e8016840b10f40248205080a0cac6a24205802e17a402483b508de24ac4c38659087a005c02483b508de249454085e9040a1fa4386832b1bfe1dba64bc31f0edd08161028dff0c46187c30c8613002e17a402483b508de24945408095124e235c49188b312a6210421e85bd0b6216e404889651546279c4988ef30fd6325c77b87af0f8a0d0477a8b6c9def16e42d88049002e325c3e2841707c207ac072855509da145c00d8492992f005c36e8c970a2d081600b85e900920ed41024ef5805e00ec13d4ef3802e1c347674eeb835a25944f387c49dbf23f406d8a4a9d9f0cac62d443d802e01241da843d10521094312846d124624a449588b31552261c06786590bc617642d4808f0ac2363c0f98133005e030c42b443d802e10f430c861f1d9e033c6c78e369d9f005c02485b112ca15847678929155204cc061805b019e215a767c8a31712107420b8bd1880223f221ec0170bd2012432c898b125a228c5c4841d082e100447e8b25019e363c555805b0783030c52540499d9e3bac024831d078220dc77943c180922f4418e83c117ea16f46e843c18b7a012418e8bd11dbe0f0400b8151087a11e43128b5b0826262c45e81f31bc305945a84bd180920c7476f8ecf002e378477a883716b6262c45e8ef700ae01ac06a82d3054e220c23c8413087e2f4277bc5e915553bd6024831d1de716f461d4de1863a3782024c5bd00913bbe0358ec880933b3c00b80d51dbe3adc3128ecf1dde0ca43b9804903b619640d4898b117a3042778c1db03ae19e60a9860a842709ec13a867904262c72564c0ad07ba2b22777c32917ad3bb604f81a49dd322ec42b889312a23ba40b84eeb81e603d418e8bbe9d8f10c47634d8f81da363a774cb450e6613f2773c36302c50abe15783f09dcb015c14a4ed9970a3b62771c89702e2211c770c1ad03d53b7e3a08ece9dbb188c32c4edb8c32196276cca51052a08ac427443d865e10f23f7c2ab060d0eee3f787f106ca1a241dd4ed78e1a10346dd4ed58e261dba393c7b90df21c9a4c6cecb0cd61ee4393c4f10e4e26324b1c13f027a010c01089629da71ca45af4d458b7a35126ddc0950fd236ec3f54db98f2e36e2768c3330ee537863128dff1bc13b3e2de83331a8b16e46a24ecd8e5e390a765c7090df219aa764c0f302653b1e21588fc9d6f0ca44188b169cd73adc3868e6a9d731c3475c4ec58eb205545944ebf873211f275dc15116513ae609682cb1d6f0fe40648a469d6711f464e84429d630b9c575caeb0ecd3aae18d8c3a9d53044409c4e959066198a0dfc00f037e05d2740c1790ac939f672f8179160d39ee0f58adb14d539ae16587e901920f7c5234e69862204da552caa50cb104b614c812c9cc70f740568a469c57108408181f09c03074c23588af125528fe51f86589bff18943118a288d2f1a5c13e827906de00fc261872504ad37f641586628ff719343fd4dd78c4a16a432c85d90ac136de3628a229b1f039c45d4d498e0e1d924d0c7230e4204920aec18d06362684068815c8eeb20cc320859b94c2198a1c4c7750f690bc6389876282bb166c3008445031a0c54419847d1b1e2c3c6ce81b90c020d841e68389070e36dc0ae8c2b0aca08341788d490fe21f446eac66f146a1fd26dbc57d0fe9367630081da9b1f11144418d318372076468bc14f03321a8442e459b9342063418d85bd0b35339602b81a48b37111406880d50fee18240dc8ca3161e327408f817502a60d2c106856504c2166c2204cad824a083264dc70119231af43b44c898e2a1bdc3b24bd9967a082a5bec59b0b460832353c349068e003408c82b31c022f0c18043bb8aea1e3a15bc05900c6292a0c6c18d07760adc2228479174e11142de8883077a0fac1808ca9178616e4023805309d106360c687f713410eee22289a1031a2e9c08f8119001e16f40688dd6856f111423c8ba70b7a0f1a0c6c445022611e415b8a45031a1a9c42e418d87760f1c5228113088a0634353c1bd104204ea0c6c113031a011409d42b7888a11e408989a10d4e2df418486e917b221741c38c89056e36fc006818c99130e1c089834705660f346394b7d8d4e11144d0847902260e145be826b0ce22f640c68c0190ba066c09d4bd9816e363a353c44508f2044c1808ca9070a1a9c1358b7d808e04ea4d0cb7d061e2f646548713088a268418086c70ece) (ReplayFast.packedGroup 6 0x3b8a29ec6910066214a290c36d0bda19644c5892d110e0994068830d0a42101c53581a308de104c1cc853d0ea21d541158ee515b914f6186899f17a5148606982650a4214f400b49a39346312c52249a3861a29e45fa899f13460b4a4d9c6f31ccd12f625e8c8e93470c3417e82a9134608a468d800e93470c34147453d907a195a290c26501a20c3429087510456267c53282a717bd1486223826501a20c342908a79133e318457482ab148a14f44cf8ae90696291418684470f3a34645f5499f861a096c5f5453d9b7a19ca290c30d13450dde0f8837703d90e9e3678d3e85eb0bd45324393861a29e2132c36d01a6005c06580d1017e3cb429085ed1e6619644c58985110e23744de83a70db2234c798884510ae22fc13287150e3619aa132c30f002e1b6422389b300ae01bc36387690d9e19ac347871d136a267c183830904ca140427f82a704d6003c3e783930936071429e84e69367111c187813301ca0c2411f86c706a309ec13c83510449234e6868a951d911b6635e861f8dfa1da21d3c5ed0cb2262c496840714d611bc20e8417074e23f45928a4b1b1e3cba290c0d31e5a005c1b680cb017e3ca4290861f0e4616e4469461f8a42034c79685bd0c3e33dc26286491cc6153a290c0bf0196034c00b836d1e52034407a87210a421c942de882d1cca0c3c625888308f5148607a836d01a6032c05f8b0310ae148445c88b312ae25fc32c85dd1a12161436c4521819602fc5818007111e22ec42b80f501a60db46e7806b1dfe342432c898b125a14840b8841d13653bfe2af8eff0cb2262c4c2892d12ae1b642ca852183e607b420e852103920e9c2374eff83963cd26e7c0f506da2aac0e58f351a112c0e07a836d00b62b74555887d1552072c0e888b3125207c40f6846f157e105c2c483a71b9d26ce77f81f08c3f034c00b836d0196034405f86c900de187c4d980ed02662aac43e8881110a179c0e585dd0b4e22cc4a289c103da023c3b4803d132e1b3c79b87109367005c03786c90c3e21144268857135a26cc79c898b130a221c4de8ec90ed21b3c58187109e7319642d38d089e6f19f42704e318aa6134c7184f358b1207b2799c5ed0cb233f44c286b30d7a26f43b286f30cd6215c798c0ed1e5f016c5554f2d817e032c069801706da1c4c7944f2b81ea03cc3aa4f298d8e1d9c67e89c30b523424443885701da3c9e02d81329e4b1b841524e1d8a72387429b4ee3917a218c75382e30daa0a9270ec6d31a42157c4228007135a24ec38886650981264e0f8837702e1187e3b38cfd138616bc2d385dd110e023c6c7813286db034c00b80cb01a202fc311861f0c4a3b8c38989b10e9203cc33a8e1d1e461b24037899302662cac43e88811536235c173827904f60db42138351044a23045924f2389321474280853f1e3f16f444684e69c3b188c31287490b72126428e85011c393b8e06985b900f53a6e0998881110a235c4e0827904f61da41a8867f04492cae34f803f1655264e03786c90c3e18647648881110a25144e084e10b5e25943b487670cfa343203dc6230c2601ec4a44267899213142638267001e15943398b87046e264a4a4c54f0992131428e851f093625240074e638a0213fc6574e03864229e214fc2e705ca09041218e63053e380c0f5460d8aca13140be860d09cd399622484470e4a188c363844708860d3422484130ece33f475889c30b52175c1208243117a2f9c7718d089a83111c1878b7a992f1c843198538977f1c941738767047e1b147324b358e8a294641d8a5095a71bdc38b8762944b191c32e49b18c4a188c3aa478d9d0208323a0c1f916f20762385cdc10a0b080c0ac8b508a0712742b2443d887a2efc00b80d5107512760a981d6887b1d1c64b4269802e03540efc1df1a82077c3b982690f3e16f40ef877304d21e7c1028ad312ea3c2c00b8c5b0e161274791811b087a081c1058179032e066c60a85650f1a08d41b4443d81a606da134c43d1e1609a424ec00f05b722344d8426983be09a43b789751e4e2dcc345849d14ca159405d80b31d3509a60ef8773087a3c2c00b820510820b3c16d80d304d2140a21ec1df0ede10f47858111140910f678580171e3e16f459e843d001e1324090850a887b16f44ba8e291e4e13a20efc5050656005c0ef80d314520cac5128741087a1db2546c11b15191d063278a29144a3c2c281811b036e2cd41054503801e132428145058652077c1958f0b002e108c3a088a312522aa40678f2b01a614142748b731e4a2234256857b0ae62bd2282c4c9001e14140db8f2909d6075c2bd84ac8a0b3ca42824f2b81e6375a794c0571d9206dc0ed81d7032e15dc6e0860e9e4b13a45b98057111a12747648dc101a606dc3078d95832e075a3a0cf2503be1d04512cf0b144a304c26484c5001e15940a980870bf63a3457a4c139826005a512c0170cde3c9c2748d9514493c9e2628c830a093c963b58c290e831d041954f238a0a13a2790cb3d0cc1077e19580170b7a077c3b580d318513c7e2118f1d876611b44948aa91ddd28ae3ca8591101d141651584ea83bf16f41958f0b002e1db441a882f1e3a3c7c26484c5001e025c2b284eb0af615cc24e86730562141437881df07de034c0ec4f1f865616f42748b731c52021c67485650c7a155a78ec0170cda131c609c4e9010e)) (q (ReplayFast.packedGroup 6 0x1b1c42b866b197b1c6c3b3487f81a602fc06880cb032221fa657c49b0116139a647c4f90ba931864b28ec697fb0894462866a97d304745994bc193de197a43fc0ed002e1b1c5818d1d0db21d9c09987130e361c8c43f8a4f166633244a7811d09f222342ea85b70b5a2592581c01700de1b643b3871b0e2a19ac52788c510ae24dc0768b271d36220401f88d9928a227e270856b09291f6639086d197822b721b2c30f054e29921a8c90f173e22fc1a8416d8de6214a03fc19101a6032c06881c9039a01fc3688b0317d20c3c0b684470eba2dea0b6cbe900520fec205801702ce016407686c7077205b40ca88f5164a227c44c88bf137a236445987d903d607b4402876084cb1b1c5ba87b4805309941b2802897df38b40f54be982ce01647778881113a0ee40ca4b0380fe034c06880cb03220724368816700b203b401681cd06422fa4099887d110222cc44e81eb032a104c219839916052fa61908bea97bf04cc4cccb970ed11b4601686d106422fac19083c709021d7423c802d002e0e84136899917a701746704999813e06941c68c4508bd09b600b86c51ae60e2c13686ab1d0d1b46076801700b61b446498cb70e4a090c764887d11022a6c46b82e7082611f41cc86c704f51b4602d80ed005a005c419875d07f6102c363816d11ea2c9445f89310da20a5c4cc88b917a60e8412182e310c623b44e188d70fb21d825e9c30f05520a9c007888308f2104c5fa81eb02aa37824ccc05b002e2aa44de88d9164e1f643b0872305520aac65747d98dfa1bcc1a8824b10a11b4600b86c70eba20cc02d80ed0da222e43ec88d90dfa0b4c1a88243061d1b46076805b0da2005c36381eb00763a6a368c75d08661b423ecc0170d8e22d445c8aa9137a2c9c3b087150e361c8c428830f0eee299410886850ad612420b6c16d048e0e8c218879707020dfe43081ea80ff07240c880d30196034405f884d1496237c03f802907f60db44cc837f0da11a0e18783c7044e10b65fa847886ff00a4079842d07422f4c4788a9b11de21844db89ff03d60ddc1bf861316621a0c33087d910121d725e9c42d0db60b94120837b06fa0a9419083c703d61b7c24088610eba28044044999817e032c52580d301a2064403f802906da0fec42688df039205a44cc80f3085a07ac45c88ef0db60904598c32105a528fe39287648db70b7c17386db0549268e079872517963c94172499981a201fc368c30f05a501fe06980d1032202fc0658a4b1332215c0e681c906ca01fc1b6468395ca005a119c683044901fe1b2801700fe08cc368830f05560a9c5a3834b0422089c11a86c5074601bc339827d0d1e235c4dd86d90ece1da4367866a8da30a5c079842d07422b84037832114f22cc21d0c0170e461c943ae8c9284670e64119806d02d2065444f8aa91d920c3c1538b4706be0d2a119c3c711061b2403782a71d92379c64a407f8da20a5c03f834b054e0f94079842d04662d1c190824105be23c443081eb06ee05940b48613111a198423b81a4846710b414b801704220b3423c839904660f1c12086c705be33fc13b4233885a005c0b481eb117222dc477889d05ca0654389872500ae332203fc017068e380c4d1830f168e0844119836306be003c51f807f00d60e840ca889f11b21b1c13e407f80fe2ca2581c75d08f528fe0b2816900fe067a4d1c29701e60ae421682410dde0b7c28f851d11e217dc24d8861001e07ac0b2816900fe34ca368c29701660aa405d82ad01e610b41a58e0304820b7c478888510c207c43098b270cc2147c3ae8b070c662a7a1b2c5fd10661fd43f883ed06960d945a386d1061d26661b5836d0bfa20cc13289218fe200a4368cbfd17dd00a641985fd0fea0b4c16a802906410db61fd840b11f9099618785fd10662d1c3fa8921005309bc0148b868323032c06880bf04ca06441b6830d18962fac53c82d3069600b41b58a4b0a422664581452187ea0ffc47e436d832207240e8836d0a4228fc5ac419186da06440798521084211ac491892b1166261c0f881cb0cb1148607980d3002e0344290826506da0c841698297197a1c8c21982e511e221844c38bd303e106460688265061a2f7c4d18bdf0e2614841b680d3002e032c06880bf032203d40768f2b0ca221142128675135a11ac4918929150626f440687650da21c420c8c191084a11ac4958861130e2cbc5e9c1cb19f106465ef826501a20c346258a7906962b5c3a8822b14ca0aa45e98bf303212f7e0688265061a29e41b680cb16062f7c209845308d6248c49588b3130e33e42f381cb0bba2cbc0f78d8f0b12023a5efc0d104ca0c34625834b15ae0c0c1548bd3052616f41df419186da04cc555887d1552072c459892903da11bc0b28399032206925e9c0890b762ce2581c30d14f2267c5f48be115732fd455c452181a60db429080170dfa17b432c8985137a1a4635c87688a43034c00b836d0bda19644c289bd131622f444389811502032c05f852101e63a9c09986910eca1c8c68687190e3e292c428802f13ca07b40d781c90f8a1fa2348c0d3017e0344065801706da148407985ed0cb2262c4438133117a3a9c4c08a810de61a443918d0d0e3e292c428802f13ca07b40f981af039210b43e28e3e8d23005c37985ed0cb2262c67e86910d5e19aa54ac4990e911a4647288570062) (q (ReplayFast.packedGroup 6 0x312c1a58ad7077e0a320c5c0170d8a07bc203826d061a062c1298b4684db1b141da8b8900de249c49488d7155226f413d8b270db21d9c3b4869901da05b2129c407002e1b14108807f076a2e240378bda8317101c21281a3125226f43b3876913a61c6c37e8a4f149603b402e8ab080ff0c3411482270456114c3a88163001e0aa403f830313ae2b5c14082830ac615ec0c5819e82c7114c3a88b05061a2ebc15582a70ce60d2c3ce83bf1a3101fe113845304561d44582822900fe02d40b185f70a3507be20380f3084229ac558892900ba26f452581e78ece1da437e8d0c80ff089c1158453061a1d44154830305020a0c59440298322034c06880290cce09b44cf807f078e0c843418a651bf60a320e7c5e10be2259203fc5ad0b6e12440c88e2d0eba032c05f82530c5606bc03f8a4b01da059c0f6407f81a603440c880291c5a1d7412987bb035e18ac0e7849100fe032c05f81ef02ce05a4426894b03ce07c42158ec708f61dec45789f50fcd079e3dd81af0c56005c07a890503ce27f440687150e3613e4527890b13d6382a0f7c1911c5a1d7403f81ef03da10ac76381310702050c4564253839e12440c88e2d0eba09b406980d10052199c03f8017019602fc2728965011e363c45d8059074a094c4fb88b10e76074c0ca81ad0701094e04788bb12ca238c46184e513660a8c1bf8381032a228412984311d8e2e345ba86fd0442219a1d2c1c702863b1c0f54381874a0ec447e42538e7622844d987a7171a1fac3f48797074a0e043bb825301311e9e37e8a4f0e361abc66d41cf89220644716875d01a6005c06880290cce01fc06580bf0bc2072c0e784e512ca023c4618d8f117634fc0f6805908621ffc2158ec716ea0ec40ca889b150221a43f286fd044112460c88e2d0eba034c00b80d1005209b4333807f019602fc45a88b7150222742db89050f4e18ac272808f092222ec37987b9136601643f281cf0f620652482ca81002e03d40768d8f191e023c2f089b28f4f034c05f80cb00fe03440c880290b6e218450088b5150238b43ae801704da199c48284910de61c543dc88070f4e1f92248c8b7113a13944b28aa3011e238c49888bb054601641bf849111fa0ec461b44919186218400b833d08621e5c1d2838104a6087c52785bf0dfa1ddc35c849112dd24164308a0111722aa445a8a810eba005c014899f064215743dd85e10baa26cc7058a7917ea28645af84311209286600b87130e420c0c099806d1b9d24165af8807143210ac3c9805902ce2412716c0d301a20644014866704da195a6dec6af149d310e0b381f2972b1bf45c689f3137a268e35c875e920b19ac527884712ca0ec40a181af11590dfe21581ad06fe241223dc1e102ce13942f08b9484db034c06881910052199c00b80cb017e310c1368a0f08f61c8c21980f30c661f6458a8eb10062270c4db884d117a218c4aa88df1d4e268a6a3c2e505ce0a9446f898f04a2213266dc9db14062d7c315896516ba230c40482210faa1ef466d83a50f6911ee0c880d31886324a136cc4301a6064406880290cce283c62180d3017e034406581910052199c00b832108661c8c6de86fd0de61abc4c7866b11be215c0168d47078e09b423d4e0f8c6205ac6f3c80f1c7a07ca6dec0d3002e1c8c2198dbd0f2a18c44078de19bce27fa6dec0d3002e1ae43578723086603440c8802900fe37846de8d6f13e6379e4de87649bc3034c06881910052310c03f89fd15020b442eb86629b7b005c35c86af01321eac4044d3f8bc2072c2f884e503d50b466b782d0988734fc069801703221d743918433017e034406580290cce310c0798dbd052e0b94478888512b2373c58a8c9715ba1d9435c86f30a79373e4df89ef160e13145b984e90a322ce40598a9e9b7b034c0c880d10052199c5984d4781e601640b3813315c221f415288b31dc134fe069801703221d74391843301e6034401486670642270c4318e0e988703cc00b83211a7e1d7436284330e463ac43b3823f1386221c764805700da310a69fc3210b7e31fa630c6f30ec924863628b14805317f44198921005130de0a18194808319ac5278857128212fc0204b038936146a43fc75d1d41199e0c886670eba034c750466781a6005c363807f0196034405f887f1372270c4db8a81117a23745418b030cce1bcc3dc87151ade35c43f2877b18c21e543d4808f1df630da630c807101218c46304c3784f609f411288bf1cee2114551842b01da00ec61b4b0390fe270c44389b901a6064406580bf160634fa647c84d10ae252c64785609a7f2b740998ec901da363c426894b09f2175469f8e751a3622342808be91a8e194269fc5b71a7d33562628b0719a92c0e43f89b7150625544dc8a8101a6005c03f8191019602fc02b806f0262016c5818d1b0c6614dc50c8d210dfa35c268dc4e9098a2c1c5e04b03802e1c4c3908cc890ff034c00b86c713a621fc02d806b1605274e37987150ec121fe06980171a3a1b1c06580bf10fe213442b8a4b1176252c27c8b03077216dc68d866b0e361e4c3b089d30b5a1ed404787d50ef618ac2ea8ec713fa20324e9c9d30baa34fe2d6808e9a37034c36c80169a13235c4ea827b1d4a1ed2581c0d3017e034406580170d8e2c0c0c88d1d1a121bf43b087130e462fa44468cc89a13034c05f80cb002e) (ReplayFast.packedGroup 6 0x204c0c38765138626dc44388bd10c62a0c76482e70062292c426800711c6229444782e5102e0d041ef83dd101220340f5858f02e1205e15286df101220342c7837d0c5605c40d981ea830f035401487030c02061a409c0c300061c8c21980f3102e204c78c8929155226f476487670eca016435786b90dea214a40bc2e515c22a6c02c89b714961d9c3b286af0d721bd45274813852e035406180030e4610cc0798817102621f444288b3153627040f587670eca0f7435c86f51a8d205e06a80c301e6204c43e88851536270417387670eca1bd43ff48139dde2cc23ffc69302ce05a45258da50d7a293a3f6c2e705ca215c6a3803b07ba07aa3e5c5630ca91e8636287668f3b18ac0d94677984e197a2c4c5ff178115660d7862b03e111763ca8e0e80071c8c21980f3094621f444288b31536270417282e7000607ac3b286d506f600043b386930cee244446486c704a9000e22e862b0e4603cc21984a310fa2a6c17382e5110a270400183dd0ece1d9434986770daa263c45288df03660344152445d8e4603cc21984a310fa2a6c17382e5110a270454188b3000607c4143c3dd101a1d9c3b282870ba61b7c33b8851131e279446f87c30e0a0a921cbc7230866189422e8397094621f44428a831382203c3d587668947004c764445d8e4610cc07980a905ca23c443080a718210e5e07984330e46189422e82bb050e0e5c121800710ae223c25182e50ab21d9c4e18887117a3bbc0f9858902e1156613986bd1d9219ac44286d513821d92251c8f1153622144db8ec904e61d9a22ec6250e4610cc0798eb105ce23bc4ff87ab101d0e5e3128723086603cc14382bb1b4a00c401d8ec915fa07ca15dc37d06f6379a143c6930d3a1d9c4078a83136d061e3d08211074a00a40ed8b0f06c61a2401287f50fe60fbc25181c306960b4c05c80b1030e0aec0b0856502fe0a1c363823b0cde1f4441688151026205c1da833b061608fc13b88db11ae261c4dd87690a2a19642dc8623098a156215dc5bd02a50a1e190828704fe210c3f68817072d061e1f781c3001a0d8c1a58025106620ac3e8866f0ce208ec143830d051209fc22e879d0ac6054c0c382bb072d1e760b0879d0ac91e8616a87a10f4f0fac25147a18052076a378c9590a7113962db84e4874b00a430486f1074a2f5416a43a58c121e841d287f28f43182465346898d1228d2378c0290c121bc40e180b90a3d1e760bf81a48de300a43a646978cde36a233ec055001d199e05c81c2894702dc0e143a58d1228d458742a3896a12cc6f442838daa214a0c8c721050505ee544876482bf1b4c03fc4a309f500a606980d10322005c01480bf019601fc0bd82a3125226f40af805718be249c4ea88d7074a1b1c33343a5802e317c02b8d1b162a1da43b386cf0e3a0e94333c491005a11ec58385a118311246422886b00e90e961da805b000e215c464866b0cf619fc3da827706fa095a0afc0d3005202fc06880cb032205ec151892915522b7403f83a513ee248c54d89250cce057c42688df13de005c24885d70bfa2c1c2038581098a32bc00785010aa214742a780e5023a126438984210e920b944d98c8f054a1de46f2466781a6005c01480bf01a2032c0c8817b054624a45548add00fe27bc1d289f712462a6c459802d01da12442eb85fd160e101c2c084c5195e003c28085510a3a153c08e84990e261084173824d0e9200ec4d98b9503d606b46a3449199a628c466442a380fe0a8c45d802d092211bc2368407084a17f441584d089230ed404f849114d6108430fc30d17d514ae3e586f089f308ac33944918bfa11ee275851f0936003c05c80bb016a28ea1d2c887125a2b741d283b5013e346a1d2c46f08da101c21285fd105633ea0bdc029019602fc1db817b13861cec49682a308de22ec0e680590317059c0ca417b8052034c0c880bf01a2032c03f801702f6015c098805910ae292c45d82a3124625540c583a50e2e1c8438e8ea1105619ac35c861e874b215c00b87650ece19dc357866b0de6283441586331c39062e00b818b19921c4c3b28767074a1bcc6de417b80520edc06980bf01a2032c0c8807f02f6221c4968add08de101c0c5417b8052034c05f80d1019606440bd43a5802e1ae43b086fd031509b620b841d1649062e4f785fd0cbd05ee4ad807f002e05ec36386af0d72062c13687650de61b4c2fe8a0d137e20ac141c633179509b600b87130e2a1c6438b864317d2272459c8cd482f701fc00b87690ece1b3c0bd818b0dfa17f4506882b15e22f020c5ca4f10a2292c15180ed155d05ee38980170e361c7c38e8ea119922ccc5f4882b01ca2ce420387a1026501fe2df80170d8a062c2fe807f02f6251c4e187670ed21c4c13686cf050600b4076813311022aa446b89290546233449f89970e2219f433f84e1095e12d425c84d314621a5c1bfc00f045207ba151cddf11f6376a141c6cf002e1b144228007117626b4447893b0e22199433e84e10b6616ac261808f01ea2b7429581af10fa22cc4c981ec82f7221c496813301da363c525817a80ff062c02e8a4b117601fc4e1892d02f7376c6ef852080ff01bc02b85fd002e1b143b3826d061a07bc53c8c4b00fe08a41a58af1077e2e1c28f89d70a0215ec007817b033d09b62fe8017162a1c8c3218253905619720f7c30d14f2)))) (q (q (ReplayFast.packedGroup 6 0x22cc54d8a83072218c4315808f0bde1de404a87eb0fce1be43fe87bd1a8d0e4645d88a71126292c471843303e207cc1b886db03660dec2af817086e30d0419f8df4800300a400043358f3e0cbc63f421f8006005c05680f302662aa4494887d116610cc024862517f63044236846b03e616bc2d385d907aa0d3c1b888fe800302b42dc8391000212143978729066a000c05680f3086630a400b8133155224a444388350f3e11b42358ddf01aa0eac1fb8847164a19ac76588c1090e1afc3bb821f12c10e46079813310fa2a6c219839105be02a41c884df01e610cc001813310fa2a6c16f84850e520cd455489290caa1894614879f0ba60f4c235465589be03cc2198003015a04cc43e8a9b05be12143948335155224a445981f10b720f7461485d3802e1e7c23680d507562d5226fc335000602b40798133155224a42dc8c291be61e7a1c8c4850e5e000c00b80ad01e604cc43e88b30866137c2e9834106f60e0406783908ba716ac2e982550c56233c0f988951c95137e00180c3002d12160018017015a03cc0998881128a21f45418a9b116610cc57082e70152137c318862b090a07ac2d98ac8890b00ec24284c706f6174e12a88c90b66241a26fc1f103e60f7426f88a5036616262e9880c89bf00ec1bd88cb109a095424484c78d261a7c27043358006005c05680f3026621f44aa8a9b116610cc319873317362f2c29c81f115c20b9c27984ef096a12cc1ee837b066909a62f98ed6815b00a413480ad0006005c21980f3019e375a254c01701aa0c945eb82d30cb20a5c54e4269815a09a40018049086603cc3d0809f002e0354192876f098e25d4273868b169109a60018049002e189407987330caa2f2c29c80cf0186143c5fd85bd00661242056c003015a162413487330c66005c21980f30caa2f2c29c84f309de12bc7438f1909be248c49488b315062aa42548a43026512a63998633000610cc0798835165a2b0c0318d870951195639986330006005c21980f312b6255c44388bd10c624b44ff813303e60b9c6ef872d019e030c0178da48b131e7c1978772815b09a439986330006005c219858900ae02b43cf86610caa16562cc84e88b1303cc7648ae110fa02a44598a9b12aa07c40f98a9705ce2f2c29c83dd048a13bc2ca8d7c815b1ccc3198003002e10cc07988a3076a3c744918ac311662a6c4aa8a8300b601940f881f305ca2f2c0a280ad0dc213bc7744269800609a42c4481789d2003440b45898006162421980f310a63c644918a9b1132005c06a832518261dbc11587131c1a299244cc003002e131444c80d519052266001801701aa131e26484c7064a1dbc6cd8e0490a7027c74388498992205e262829e8f43005c78c892312522a6c554813301aa0c943b7871312ea0b9c115823f17e516263cf8c28872f06945948153029e15940be800e830f0f1c4e581a5165205f465541458f2a18c440740038e4610cc079814505ca2a6c4db87a1072e061c2c4843301e61c8c0a282e5153626dc4788959110a000c58a8191192e1d9476486b901561b4c29e47ff906630a234ec6b90e021d8214fccab1d1905160c380f3028a0a7c36286c7013e3a1c27584af092e1a74764887d12aa325c712469d853e1b140c381450d8e027c27584971d0e02a40018723086603cc2488031005e0b9c47888611736389214fc0a9030e000c391869d05320a7c5e9879d908a21cc01480e2853f1a741e983dd067e0514054818700060e5c391843301e61e7414f89b7162a16260148588853f10cc4598a9b03e218c414f479d81e6027c3ce8ec910fa2aa4459892903d611ac0b283c703491e762488031005e2fba34ec723086603cc75881450152000c391843301e63384018884d000e22944478767138626dc45e8a8300520e045158d38897f054c59442bb8bfe26fa143c24304822e7c52588bb164a238c1d7869d0549051605480030e460a1c14c829d097e051415d806b07722e7c34ece410e02235c4dd8760828b03cc219872308ba000c35786b90ffe293c33588a914960164126884707621a745018145113222cc4244145876206540a287ab12ca18ac407438183d61e740f942bb897e0a1c14e829901521c8c21980f30576016401d8251070222a440b89c3117a21260f581f300521e7240bc72310a60a1a1c0c381149e1c043b089c30d3b1cec45e889a857712fc07984330e4602a40018a4b0d3a215c22e8da5057618ac450469d93ce12fc143829d05321c8c332869d1092205c4ff89bd10a70b0c3b048178866205a424c705049e1d844de89d8902f3b34404862b0f8512fe143829d01521c8c21980f305ce2a6c4db87670e4603cc21982e711e22184476845d00061b1435786b91222293c49d8a4b00b2059c5cd84bf10910a1e143881700d60c8470848178152061c00183970e4610cc079881711e2214c173481790c200a42ff8afb03b6059c40b485390a621f4764485381e610cc054818700060e5c4598852914316dc2b04853805217fc57d81db0076205e0d481ea850f205c07984330e46061c1cb8f19124624a44598a9b150626f4173828710a5226e0f581c703290a1e0548723086618cc1438e2a90a720fc6494817830e0e92409c0571a25093e1c08a4f049e1a7447e877b0f69163e2db8964830f000c1cb8723086603cc01480c301aa) (ReplayFast.packedGroup 6 0x30d25fec32718b52fee00b8a15170d150e28f85430cbd2a2e382840515161d825f5c40d035a0a6471c4039807e00e417347ed8fda17f428f47ed8866005c5f58923125222cc54d89bd05ca1d844e986fd0cd602a43f64beb884629aa51bc3270279129e583865e8047129c08a80230271129e2a485b9094d12ae17382e5048a3732253c02309562fec4bc8549002e1b14389813f1d5204e4193831b01ca151c28f85d7160e17f42c0840d0e0a23cc2534979865a04fa255c09d004612ac2fe8bea89572fec4bc842500461c4c2a4801717fa304436481a3124624a454d89bd0ec2274c37e8b950a92005c011871305b219bc27f8a370a3a17dc255801115c230de17382e5186302a45cf4c118046005c529832305b204ec3748d5f02212ff64bc87130a92005c38281a3125226f4362876092f3008c4bc4bfb804617fc5f5c1390a8e147a5d9c42114d525e675484a70271216e12b88590cd5008e011855300ed007613d827d048a0d5c00e8bfc8e1f25e431a45bb863604f2011c0230a0229dc2a9c5bf0a91008e02b87130a92005c28f85d719d6008c52b8a770146027458385fd0bfe04f42c08c930aa61b24389883f076a1d243aa881b0cea0cdc6e38d53124e24a446b89bd04fa09ec3b082450de600641a845538a92005c364832706361d74382840d10b62af45d98c94813b16e42a44023804616ec2a4402399d6147c2eb80570e26152400b85f7160e17f42ff8c270b022bbc2d0813d0cc21c3c01183270eba0cb418d8705081a216c1208a84804704f400b8023013a0c5c65c87050aa629fe54487608e1f1b1400b4023804614722a9c40308d634dc387454d862e0a422a4c55317d629fc2a6854917d3147c1c8851c950b1b1c1dc8a850ec129fe53f8111183e2fa253fca7f18cd2fbe3598c3097d32fac57788d5184d1d0e19382ad14c9154e5f5851f17d22fbc2a9874297df2fa42aa8beb89fe140426a84ce97d3044453f849b09ce152c2a08948963b1c6438f8b1c97b706bc7754553892e14642b284c50aa52f5e70d851c8723125c28c839087c3327c70081ad0f8a278c484877f131d052e2068a4115021fac6b787e91c661dec527885110aa27940a587c507c2074a5eac6c70ec226e44e18a8110c62f4e7198bb09783398c2a94b958622045c09d44a78e92151c253851c86e71ac4527434f8c4a10943908765138626dc4e0892d1506261c235846d1612203467c834f06e6161c2e383d717292e6e18b8a5702752e562b488fe96830c8c09f4b339c0e11b478083f516652cb63b287670db21bcc5964b338736211a596c6b30cd5169e55a85690b8e169c2b04afd81fa090c7584af395e62d6a570c0e502712ad63648cfc955f1b8414d84fa953b1c141694a7d8eca29f445a4a478d921d9a521c1030a6d28ee0a981511be21e324e8c241048a2742395c4f10e5614da51ac24305c528ae1cd84658836119250cc9fd13de159459481a502ae05dc0df81bd0695283664c8c8a89af1a9426b49fd93de12fe25f856493eb2a243b349ef82f206924f5c3dd03b127663b389d7951211b24d6c9a51651265e59481a502aa370a4c9cb1f041a082c0bb8dae92eb0e7c70a496f82a2054c58f8dc10f19251e31280011316261444389bd1912242c3488a4f128e03b448281330826109402d805912c30f1c3fe4947819a36aa485c71b1141241645e888701da04cc01781f28d231c0434848f19392155426488f089bf012426f48fb900e1e4c3ca84c091e304742a08b03001d23be33588e98f2e211a46dc6590b62177404748b58bda1962457c6430cc122b6678808f12ca226c3808d0d10a22286357876691371da43b286b91a1922662ed8eda902f01243cf47fd862a11e23d0c5ff1d051ca638a8a4e8d070c3c1e3868308f22fd40d38a3901111bc618785ff03b632745fa847911060fac16946938e0a1da2345c75d0cab31dc3314631800e24ec2c284c088571c8431987930976203c2098431085612141cc8264885b0c541e381a708590b6e40b85d305b60a7a2e9c4c509d1137e3cf80ac890b0c3c23c43dd8bf615921c8ca9f0ac90e0644289c1066b1b1c3b4421f8d8e2ad445140ad863a1dca000c003002e03cc21980ad000201bc10f838101aa0cd21c0c2f90f3d0cd619a80ad000201bc10f802918510cd6056800100de000c00b80f3026621f44aa8a9b116610cc3198733152e2f2c0f88ae1018613c41ee82a511be033c4264001800216e40564001805202b4000805d00da019c0018017086603cc1c88335090a18cc6148835080a0fdc20084df018622ec2e988a70701121600180ad000201b41c88335005201740338017086603cc2428c29106a10141fb840109be07cc06185d39496238c47e837b1be623a436d44df9166248c6f98a46890b02b402e80670006005c21980f30e66030c525848511c622e44ab88ef17960b9406a84f107a60a921c8c02900020e4461487330c6600a4056800100ba01b40338003002e10cc07980c301aa121445c88b312ae23bc4918c470a720b9c23284b306de3692242c0ad00ba019c45d88a711261ccc319806d0006005c21980f3173607c424281b30abe13bc0b88bcb06f62d044ad448586820f740b882e509621bc44784391815a017403680670006005c21980f3106a1e7c23580c301aa249449188bb1502)) (q (ReplayFast.packedGroup 6 0x1b1c23e830f12060c1402688f90336066400785b90056034c24d470d88760d241a381b907de06f41f585b9111a34e438683c708ee34ec69f8329061e349c48180bf0196355467e87671386221c2d885a91aba185c6afc08f01d23c9c45d4d5d90460e5453d81a10d461e8c2b18aef05a935563898723104534fe06881b89a771b1c756470d911a257c67881a50aca055c0df47058e1a1c1400b4d39837234d61f580d105a5349e2eb85ed0fe1348e2dc888c9a33022444681bf1a27026c021820c99e70d1c679865e9a17008416a4cfb808604aa678c56319e133ce58385f719e305e460e48f9910606e447c4ceb8bf2197266cc7f519b211f2671c32108f133860ba8ca299b715dc2b24aa38d8e34d24b4c5c1154625a266cc78b18293356182820d01620702669c299082a0b92668c17902ea2de46514ccd848a1ad413d4cc98c52259265cc32b18b9329e30a86588b5f04cc2d780e9011d327e3998b08893b06e424e4c8f95ae0d2a5e7c83b179e0a441548b3891e71b1c47946698cd23a3a306c1970c19135e08d84d6981f18b46074c838042334263fc0cf1df90f0e1e18eba98ef20b4685418383060b3a5dec64d1779317e0068e78988f1ae466c4c35999a1e7a618c5731a4d309e3928a46982303d464b4bf781aa04e25f9c0d3161d2fae20282d28eb710bc3ad4bdb8bfa37f25eac06b17e523562dc88d4943b1b1c50e4bc3884a35524b7c40517111a9e092896e8897112c3534b178eba2c5a5dcc7551ab92ede3aa8bb8967f0c3c6914b33862e34ea3e8c3ef0fa12bbe0128ee695b30fbc0e14ab5836e365442e4a5b9512275a529c7130e4a281e154830693af1da43b387030e4a008a481c61319fa1c8c392864e90cb05dc0db885c8fdb0834183830102ee2f0a3f3c5eb1c3d135e6e3864f041602e45db84d715dd1e0e086885c8ea72f0c183470f88462b1231ac31118e1178621285b58e4227622d3c9d70ed1164e3db83ef07d2296c40645538dea33ba2a4c42108d9151642889e4874f1bcc1d387648a871acc38e87668a83108408181f289730cac09f43a18e421b24381875e82ab05540cf41b583a6029c0da435b9d020692126c17b08d5073e11381628397189404ec7231bc2390a011c09d004617fc2c981111ac62c3a0a5c5ff1b92309a011c0230296154c09c824d14ed06ae1888b468297150c1d08407002e15240a586c901ca045408881170a8a2ecc0088925124624a454088b3153626f42c885a70e461c7c0e7855f06b612e40d681ab0396215c4f4866b0f8a1bf43f444b98a8239ea1adc061048605bc25c8864839f005c08b814b0a921b242a183a1080e039408a81110a8a2ecc4928923153624a44de85a70e3e1c8c2c888b315020d6c2f085f1039e1c3c4f38a4f1d4e1f141f0c6fd1d3d0d6e00b81170296152436485430742039408a81110a8a2ecc4928923153624a44de85a70e3e1c8c2c8892711ae2a04008835b03560f8438286fd1a1a0d440308a4a87c306bc20387eb0fd22f6c2da83e086b7045c00b814b0a921b242a183a1080e039408a81110a8a2ecc4928923153624a44de85a70e4622cc54081f11c020d6c3f587e90ae21734387435b8742045400b8543022e2ecc49284070a8a380449188b301ca07c40a585490d92044454d8929137a169c39185911502004438286fd1a1a21dc4bd80e10c6a02a42e682df12061f9c1ad8c628b4f005c2c880110ec20b9417386fd1861164638c86f30ec10e862a18549002e052c2c980e5022a044408581170022169c20687050b7e324c1d0875d08662f542eb85908b4f04441938d6a8b271524011813917ee14042df8a768b23164c28f45438bfa152428f85010b7e164a2a0c59103e108c632184f68297154404e82310c86301411886430a862084529854102962b2a2a0c32319c5052e11886430a86208427b80170b4e29ac49188b3124a150438284030a921c6438f813901ca044400885bf02951d3e3bb8e330d771f94358c5c70f89052e5408d6f0b56197c2eb87e902962f6c2e681f08b4f08c43218543104204e42a2c1150842045a2a0c0170c8613dc38284030a921b140118761151626e44e18413150224b42378399076e197c27b85d7160e1fa40d287b70b46071227bc82b0bfa1972118c4f7027208c408a44f799c6008c09a8821049b14045fb423199c6008c09c8ea9002208c42a084f6846303942a484ed0a8a197c18b8423002e1c8c19185d7160e17f42ff8d4b0b022b64382892512462a2c0628a8117d608c454d86bb0d621fac3f48cf306e60b9c04c8a4b0f06093459244f789ee2cfc2a745418272338c18b83230a92150428f801708461c8c2fe86c515150dce35d83728a8f1aac14845438046042c6c940238a92005c36280230e9e1a3c38980170a8e02742a185d7160e17f42ff85810e0a10343b089b9150238cc1684543813a150a2a8c32d19c5151e2a98c5b0aa62ff401187530d4a1d3c34787130646169c55a855102723aa4072854700221fb42ff8a070a35154601186a50aa60c8c2d3813514ee154461385f70a852ad608a8b3d1596154453b45a780461d4c3a7855317fa108c3528713002e1d9c4e189b7125a2a0c6a98115159629dc2a88613101a005c01187530e9e2ff46a981150d4a2b2c53b85510c26108c33687130a922ad42d385d71666) (q (ReplayFast.packedGroup 6 0x43408a8a770ade306c0d0856515de0f1c2c082d70e4a1edc330883308ee299420687050d4623ca3dbc75d0cc11a8e2eb865e886b0fb4068843508760fb40ab81bd03fa07dc02686a308ee0fac06987b70342009469985f70cbd00960128a648f6f07f468c802114c91a8e60d8d19034910d60ab804d03fa19820abc04d086a30ac100856f02ae12f61f6804d01a639520abc04d086a2cf461582010ade191c30983ed0f3e196c4d084bd02ae15ec351800f0e9b02d4386c0d30a351a8e0728043009e047c2738921136e255429b80d309da146a25ec1a116a2015c0218399078e11dc3638d1d1386237413e80d1097915be083810d14ee055c0d04435809a10d432f44bd842229941b280b3025510d621a843b060a05e41f6804d160e034c026810714ee0b3c3308477165110d621d830502f2336c026865e87db01340dc82ad158e05e41ee81da855b30ac320815313d5013621d804d055a06e4624878319a23bc414142ad809a0ab4197c333059d0ab61f6843b009a0ab4197832d064e1b1c21a8767136e16e44aa8091097a15bc351820d034203940868115004e188475a84e68d4702440ba86a301ba29b2351c10d001e06f4105456f809a0cbc193856f0cf30374011456f897a01342dc8091065e0c9c06e8ab30ac605e472b44bd809a0ab42dc832f08760c9c1a4882d0f9212f432680dd155a31da25ec091104629ec35187a30b3e13a221ac43b0e461c9441687c90c9e3552197c04d0b723172156c3ed087601341e7832f01ca043408a80110e4a112c23c8b7b07320f1c41e86c713ae270c4dd886313aa0ab417282e306ea091421a8919123623dc4c4877b0f6a16a43cc42ad8d8e275c4db8955138623744dc8a81148200442f68297153a0ab4532821104fa09dc1218241097a0db443785b900e512f63f587e90ef61ddc36f8c62855b1c9420682ac88971c941938d2d081a26e44db8a4115022554156432f87da10ec02683cf08960cb419386c7081a275c4dc89b71482254c5408955097a0fac105885d01ae03743098179004616a4392832e897b17b4026844b064e1c1420683ed065a1b1c4eb89b915021fa43db804d08762c8c53b813888970fb421d804d079e11e41cc83c70d8e275c4e188dd08960b4c0628a3300ae04ea225c3eb18010fb621d804d063611e41e3844b14ee04da197c5b9012217b471987050fd235bc06282ad020222ec42b808f1272173c24985650a62145c257899a855b1c142f687eb0ef635bc2d482ad0c2a24242b788a503690ab638285ed1c661fa406285370a721b742e780dd0979013602680d1065e0ab400b804d0e1a10ec3fb83ed107a005c23e8c4f0672345c0eb43ed975a32941f68564865f0ab438686790e9a19e438683c7055a0a0c21d885d060a06941e3847d011202cc1f8832f102919e6068804c8a0709043cb842f12023252197c3c708f211f441e832e87db054c0ec42ad81aa0132090c5a90b622592026c04d002e034c386804d002e10ec0908b7b1de220da0c6c4ef09e62922026c43b02422dec386818d107a2eb4281843b024211e45bd818d107a0f1c363870d0bda0fb4105843b024211e43868b7b078e1b1c0c6883d0bda0fb4182819b01a616e40268767172e0ab21f6c8151206368a026c713087611e41e38349009a26d43928119054e0c0c007826b0d56319a156c0e501a604cc032805b00ae2c9c2f686c70ece33f44e089870b06207c5368c8a831b10ec0908479078e1c3465f818d0e460ab4166820b060a03940bc8998859b1b1c3b389c3110e240c2ee85e70b5202fc0658d5e855b10ec38682cd07e20ab40ed81d716f2053c00785b91cd90b3609083ed05a50486386843b06520c8418782cd0242082c18281790cf21f243918af316f23b02579c0e513331f9c47cc0d319ed1f9e5938b97148d19e638682cd0876048418286790416039419483ed061e0c843f38725191623e457986c913322c9a579c1790aca322c045895f893e13aa47cc70305aa00842dc89b48fcf1c34166843b02420c1433c820b01ca0ca43db830f06420f3c3f386fd0de623e44e186c70ecd23e644388630266016c03280bf173e213417188df05491f9e2f687651372270c540888711ba1fa43f181330816016c03280bf108a22ec45f8b2504820e8c3638777044a09da33cc28303ae19e4760428382f2329467042738bda22d467e8aab1316261435986bd00b601941398863137a0b8c3b280bf0505048619083290d8e0482137c70315e50486194830f1206048400582cd07da0c841a483470bae06ec2dc85ed05aa1f9c13784770fe91f9e67888f882430c3c19083290242175c363890282433b0419083290d8e048421d870d0fce05e418783290b72240c2f688f98bd633da3f3c00f0c260c3c42e80e5025637040ab81a100ae33a43f38aaa82430c3c19083290e1a10ec016817510ba048439286c70ece27044c388f91d8216a4065881e91f3184c2eb8cfc859b0c3c19083290e1a10ec1f882ad059a11dc47c895f03ae053c007817510ba010c1cb495f8e1a10ec1a38d271a720c140bc85b912bd34e648186c919e2257e66d895e9a4f1c3421d86c71206082c026800f01a62e1c6748027165123e638683470bae076c2f685eb0b7233c467b42cd8e1a0b342eb8d2703b50b3621d870d07e20ab416683290642) (ReplayFast.packedGroup 6 0x3c0ea88650aca04645488339050a110211ccb51041a0c140218ca08413041c0268883047211e4190843504d20e845a88c1b02a630ac6898208874305e40ba83a0886b0134441823908fa05540ab883d086a328c2ba800f036e2eb47788ca48aeb01344418ca304d2306c010817902ee15941a5844b8aea313221ac269001a05d41b1c043086908e602688830895055600b8157009a220c0aa832909021e7c2f48eb7020e193423c8c15088a0d8c59480570b7208e40ef436386c62d1a326c04d1106055419484790adf380c60a444b982a05445a881f983f2075a21dc9e90f890fb602b82cc86d33b4c60542cd86d20692134cb29034a05440bb834a82ab005c06a810782aa066c1348107009a220c1668478865f19343c64155820e0134441847902aa09a4166c04d11060c9c06e89fc82ab0cbc0ab82690e06015c048807714ae10ec1668179059e0c9c18d8a711372270c4dd8a8111ba32541f686611e4230b4323872502a90fb60ab870314e226e454089bb0eba1c8c0aa83a187ba328a166c04d01060434083820d1856220c5a8815906960dac52b8091167a0cbc13481570c8e0e844dc8a8113761c84166843b059e28dc0aa831a84d3041c026888304d20b3c1f6808314ee04d42258783041a02e461585f716a215ec28d444b865e09a4167832d0d8e055c011831b0e4a0c9c3828761138623741f68057192a3a7404889b7150626e4540817905062c1c2068d6f094e34a46b886130b56361c47f43ed84d20134441820193de2c1c09c81a50402197a134c107009a220c1348283034a0b3604183ed14ed09a60cd8269020e0b32134c1570bda008c197832d064e0c6c3638705081a1c943af89b913862a0443187e91c6604e4072810d0022112c1ed8bb0820f09a40268883182a041c25bc19b027109a60268883182a09a44f789ac84d3111419784490e46055c02b809114ae10ec52389b9138626ec54088dd192a0b3c23a83271b2e198c1ee8b0702ab103438285f304d22e343c98245096e25c2083c10714ee05520dfca570349055e026888302ae06fc0cd856f03491d0630b85cf1019180e36e87c28adf06fc0ab804d02ee0d2c0bc819b110626b225ec177132e0d2a1f6c1b70f050e562d4856086d305e40bb89ad06950b360268dbe840729b44d541bf809a06fc0bc817706962694101428992aa14da101c1bf19a2080c0bb804d069605d40bc88830aca1e2c1b48b2900420a2404d80d3092e2ab42bf4203837e05dc026834b110611e4166815104050b360ab85b9037e05e447c41bf837e20dc0ae882d0e46013444183950826305423a83ed059a12f4072860313861d9c362856e8c07218c17280d11c2115be363856e859b055c1f681bf072a11d460a883702ba20b4391804d110616e4166856f813e282c0cf44bd87da06fc1ca8475182a0134441820716a20d8c1f380b701a2299221dc6c70d8a027a1f6c395182a01344418c22872b06fc41b815d009a220c1ca820d060a02c41f68c1b19150fb667d81a4872b06fc41b815d02ae0e540fe843b07da03dc6e385b911f110ee1ca81fd009a220c0db843596a2069460d815302a2003c2b2834b16fa2f321cac04d1106055c0df883702ba20b4391885d01ca0e521f6c1bf106e0574416872302ae01344418395872a33940994395910a27043b385b90d8e3bb20dfc04d110611f460a804d110606fc0a88b51040705e43a041bf989e06fc02688830406159466c80d30c05080e0ab8c4f037e080c2228c1508920134441817916a2069460d836706c6015c3fa85d70472322c1f38207016e034416a42398c4203dc5554203989e111460a81bf02ae013444182030c262d440d2870b06ce015c07b8e470fe906fe0268883037e11f20ffcb510aee30720dfc327065a01344418449182a06fc0ac878b06d22ca404182390cde285a0dfc04d110606fc0ab415583fe055408641bf86b6066e2dc809082af20cc026888302ae30ac2fc8cd882af20cc67586ac809b0e5421a83ed009a066c25e879f0ade1edc187872302ae03dc68e89b712aa034c0df86130a6e13b432d851e837f10d41f6804d033612f423b80d319e5055e02684bd03361edc23b815707da10ec1a38b3d17b208340de83eb1432342c0df47b7886a03441f64775960e19122b7c19b097a11dc21a83ed0876034467144bd897a10d21cac157009a10ec323875d041a082c1f783948337013458b843b16f610ec6e8856f02ea05e40cd804d0f3e10d40ab83ed08761dd459e8bd9037a0fac0df85650fda034439186c70ece270c46e87b700de257a3dbcc8314c91dd62b78179033601343cf843507da10ec68e89c311ba034c58384790732319406886c700de37da2b7c43502ae0fb421d8d3510b9066e026879f086a055c1f6843b00ae066c106885d0c262cf432d81bd07d61c84446808908f21b2c68e8399138626dc46e895504f608fc18080f70a6e13b4069851e833710ec0cd8478886b055c09e804d086a2cf432387750f3e1c842b78c2b0ace055c1f683cf065a0c9c18d86c7081a1c143b089b913862a0446e8d710272015c0488c951d3a211c2d585608eeb10ec5bd8435009a19041f683270cc60374583456f809a1dd421ac04d0cc210ec0ab820b068e06f453b8a1908ee31ca0abc3ed009a03940ab81bd07d607f40fb84350226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1240bf81c30e060b6414285b9067219641f38380867303cc311833900f50e0632c85b90bae076c58787a7029e0b5441c823a86731c4c3a487e709322f5c634851c85b30f1c1908e03088611e2142c98b110e128c7648985137a22f438186fd01e61b1c593805b0ece2bec3898d0d014e01ec44a81ed06ee16a40b841878086055c024817f038632fc19086c7030e262c4c28887137a128c3b48767074a030c37f88d2837720b416c41878086055c02485a902fe070c65f83210d8e03cc2dc85b1030e21f444288b313821da43b38713037618644b28d0d0dfe01ea0ddc1c302ae19642eb8be718ed061e07983a518fe023c30c85d90cb105fe0e18157008601240bf86c70b6216a40c38769138627044438987050a32fc19c81ba850b22642b0808f070209cc67641bb8386111c0218157009205fc36381870ed227044c3882d08fa220c3e482850bae2de432c89b10e79061e021815700921c1450a8cbf18ee0ce4223417f82fe2e140ab417f808603541e381570092070c2168b29030e06940a9856502fe16742d081bb0bae285421f85b9085510fe3118725154110ae3068a9509cd070e0ab8043009200040e1842b170a10b2215c0d5128e16e467c85690bae16a4215843f09d231a428f443f898a13242b2829f092e2234280851a886b134c0078123178110ae3638af1138626dc44389551a7a06442e285608387070c0218001090a0fb61878c4b1105070e021800102ae01245fa843907da251c18781c287db055c0218cf907cf175c64e41c382a200045f181c303ad0e0638286c70ed216c44e1808f00ca221c6764367921217d218ec447090909ce02d873683ff0c24059830282af010c0ab83c7005207fc000875d141e03542ff8eb283ff010c0ab8029085a02240ff843f037617fc06a868283ff25840abc0430052055a0cbc75d020e34a20abc68b02ae010c00084df03fe20cc0cb80f50e4218cc68e89c3136e26ec44389551506275409981911822019402d80ab000e24ec47d87b90b9e18c469080d50855065e02181570002065c16d888d04e603541878be284e717fc2808ccf0ced07fe02180291cb6010c000836682af010c139800102ae205c0ff4157808609cc0008157063a0d9e06a8cb6863b010c139800102ae0c741b380e50d9201bc06a8c35061e270c46e8381073211cc441827b047e11fa1c0c197008609cc000848517ea10e40a881d7165204bc0e1415780860d9c07380ed01ea1b240cb8273000201bc3788c9310661c143b480cd1372270c4dd884514962a0446e894512623a740ab83a311fa0fe43de87b10fc9055e2d5827b04fa16cc595821702ad0d9e3648197008609cc000806f164e220444288d713820d9c37885ff193a2fd41c08705058e20cc75f827c87031d8c61a872119250d9e0218b2704e600041c0831d8e061c1c4198cb682ab18040aa42738eba065c139860105b331dc3fa8b0f06ce110a142c44718ed09ce3658043009a03d43ae8273164e22144e089210d2632da139c01701aa3ada0ffc31d1875065e014804282af125427041558eba1fc463b881d0cb9041e6978a60809b1d744574043809a220c139804308921d7423e4043809a220c1f6804281372c4416c404384e610d40cb8107009a220c0ab817913de190460d8155013604bc02183e682ab07fc0268157110627bc142843502aa041c446844101ca03dc2808e2088831b1c3918cde83ff065c069810682af09cc083819702ae034c253415992a213f20abc273009a220c61581570a0a30520abc107050a09cc59e8c2b032e0134441815716a206940ac857b0aee1d3467d4157820e0a141398b3d01ee184c0aa872302ae10d40cb804d110605940bb834b069a11f432d8d1d01a626dc4dd895515061d6c29b85391b0e02fc06584ed164a1c3445d84b51b61056608382731856065c026888316a221740ac81ff0af6070405c870c850b01344418445050a12120accb51041a056461542738b7216bc0058197020e032c05f815502ae10d42ba864d08820394645872504e6160c30a86c70b62023c58a88bb1386016c42f4441809a220c2208157020e05540cb8435017e032c2ba864d0e162eac2d780d30bda08341058177035202e41a58565069a26b42b380570d8e1e0c3b389b91386290444388dd026632540778a4b15820db40e947838e261c944a4470b8c26193c39282728c9b11042d7800d020e065c0688435061e32dc1548119195220643f64575888216bc0cb8107019602fc06980d1086a05540ab804d110615d4242800b0e16140464582730c262fa2139c273116a03bc4c28857137a2cb2220c5af020e065c06980d102ae17b40aa8435009a220c2248c15088a15d4220864d0e1703dc31082728c9b002c2808c8b0e162fa2220c06f0d9211022d7c04d1106348c25ec4bd034915d60aa804d11061c8c225c445090911063918cfd0ece185c30e89c30196221c2d74435850a15bc142804d1106338a142c10701a2065a141c4450ff904160038857149621ec3358d0d0e3a0412104c0bf1c25065e0838209009a220c0cb8c1502a22d4406a8282832f01344418269050a05e40bb8175032e0d2c2b28435001e328c010844a886b06dc0eb4285809a220c1348b5118360a141b1c269001a0d8a142c04d110611e40a8834b02a608240aa81071946) (ReplayFast.packedGroup 6 0x1cc085813b012216e43ae864318f5042e0ab810b18b10b6616c8154863b18bc59d42d985b20c7219cc71f0d3e3ac218ec0730d16055c77c804285b301cc34582b500921c1402181570e4a040c3118765136e255429c84af11a90ad60ab8327027a31640ab832717e1020e3f587e90ef61ddc4288b25035a0f6c0f8407382ae020c193807318e10a3629c8537096a12c406c85b3031902be05782a484331bf44d1407382ae010c0248073010607d452b81be83eb040c21987210c661b1c57e8eb113ae091412089c3136e218c4aa8a8305ca14e429b8d87028a203436e80af054a237c49e8343109a263c26082190916311a041c0730e42010c31980490e0a055421981030eca027463589c3136e1e543c9879710c6255454182e505ce2d0c29c8537101a00e42e78b7f03ea020c09684090a1e23ca0fac23f053601240ab83c7065a295c14682551b4a0844464893312222abc2468c4680e7055c2a8815717fa010c0ab86c70092008c3818769137226dc541815508661c8c0a2807303ea175c2f485ef0bbe259411e8287966e0da211ec4870c9507d621986c70e462bf43818769136e2a0c0a289bb13aa270c43189b9150207d4315823d0fc61fac3fc84090b661ed41d18cb0847b1ddc3bc808f095603e411e41f588661b1c39187030ed226dc541814513722a04721880d0f2e2e3420485b3196101ce01187030d8e024421987230ec2270c4318073027104b638186c70e461d844e1886313720b941738b450386090c631812d091a192a039c7230d8e039408882e505ce070c5a180110536090c143800710da01ca0dfc327027d051e36387210e0a1d844dc89c3136e2554541814682ab055c18d8c70828f218c319843302062a5c7218d87028a203463582e5168a1e4c3dd8b7f0536020c29d8ba5109618c4247864a81070a6c71a8aaf1a42252c1a1890908120ebc0a3835c8093010c0ab8155010606fc0fa83270666012408186330d8e1c8c2198afd0ece3ac44e189b7048a218c4aa8a8305ca070c5a18537028a203414d85cf042508f606d88ba8093055c0fa845106ee01247798111096d084e36387c313c621344c789090efa123c66b41f5837e05540218083086601240ab82130902205c41987230d8e18943b38afd138626dc45e886312aa2a0c72181450f2e07d42dc8ce683eb10cc312880d02060b9429b80af07be1d0430189e313ce22444548171036607d2109c1bf010601240aa804302ae084c240881710661c8c36386250ece33f44e185b90bd622f4048802302062ffa109c04908f106fe0248157065a11e40ab8a57009206940df804902ae010c779832d056a16e452b808302aa0e3422f8295068e0f94169823d1ae619b45c041bf81060554021815714ae0cb402481bf071a117c1f4829504262ca215ac157065a0124419848084271a2457785770fe5066e1c582928107055c18d804908f22fd404180911d8a04ea041c1571d5616e4419404982ae220c1e383bd0092020c53b807703360c6c21c875905661d4c180419b82ae012453b80a3078e0244365805711060f3c1cc815504261c8c52389c311ba28cc13e82110e8501260ab819b0972066c44183cf078e055402186c7009220cc2288cb70c661c84219810315e2270c4db886312aa2a0c1728537101a1b7c05785cf0c06067615288e513d101260ab819b17fa010c0aa862500920f1c0ab86c70336220c390819d0866040c57e8af119fa3ac44e185dd0bce16a412088bd16da07ca0cec3271895066e02483c702aa010c0ab819d04261b1c74a83770c4a066c16c85e70b7216a419c8c708427010c0ab81bb902e3b420cec04902ae0674199813e833b175c1e381550086055c363819b01ba17f20cdc62519fa0b6439080228093010c0cd86010092055c1e381bb0d8e28543b489b7150625544e1886311ba22f40aa86250b6216e45bc85810c12220c1e7839904260c6c23884330e46164c57082e5052e0fc40d481d50339084e673813b0e42039464b853709de13c448389091276278c3e1880d100e23ec2188793006600fc10941bb878e010c0ab819b0c0201243638155064e04ec07281bb18920b4c3ac8111052e10cc3918af715e106ee0ab832700861e9c169419b8336055c23b813e833b36d40fa419b9106076c1f787f082ab055c65f831d06360c9c41681bb16f205540a881d5088611f4441819d0f920fc439e86e9056a02cc09c415582ae32fc199832d0d8e0c7419381bb142a1da44e188dd063605540d08b5100ae29dc1cc888301460f3c5194155863a06ec5bc882d0b3a168c0aa8a1314f5055618e815702aa110c0cd83c283770c740dd415582aa0c7665f8377105a0c74330437782ae0ccc021832d0d8e0c6c19385b90b6216a406e83398046188c08187250ece33f44e189b70bba218c4aa8909120e14dc29c894b127619a45578a3509810c760ab8cbf0666010c19686c7064e184c0cb85b901220b6401186530ac6396216cc5eb0e0e2a4a142c07b0cb1070e14e871905c9055e021802902ad061e2d486590c3238da0bfc0ed01ce292a0abc1c302fe055c1f6831c82af05fc0e1804302ae01240c3828505b203cc36387691386270444388bd130e3b242518b270b52226402d833918fe38da19cc5a901e62bec05383391c5e07b41bb889702e10a160c3804302ae)) (q (ReplayFast.packedGroup 6 0x1c843b389c3017e032c443892d161a38221d3cbbd1b950e067538bbb05b10c3e066817e85db2cf465642eb910a270436c4249848230820dac5090a3d06ae2bd8c32830b1d7432b41058bfe17f402386930422061420380171666041478d87050d8e249c18888d7027e015c03841858c6a1c14082410f880e0edc5a5892512522a044de87eb1ae235bc3bb808f05a21a2c0c24105802e101c5998b89125226f419a40478bfe043c023810501a22ed20c2c6af0ec1041608985ba808f17fc02380d10bee043c61585ff160e04140bc8185163e2d1c10682ed05a906160bc834719aa0b541758b46820b011c2fe85ff0bae0614492892712522a0446b8aa9137a032c0da81ab002e011c2fe810f0bfe0c3c2eb806b076609243648b27074e1b6405f876704f600dc082424980d604942fb8c2b160e16042fe85ff0bae005c54f84c50a02155c5db86c70e26194433a8248836b0c3c00b8185124a032c49489bd15522a041d381ab0db202fc24a84aa83570c345a34185861e3712023c0170bfa17dc0878c2b0bfe0c3c58385d70046044c599813d02720c4438281ab0ee206d422b820b16fa083405c8179030a147426d834b09321d4402341b58b021c840da8a6b1e3605e452e41b5924a24a45208a81137a26cc3f487eb1ae21d843de83ad0d661af445580990ae206d20d5ca7709aa3c6c5448a70821f17f458386930356008c00b831b027a04fc072810f021233a44d3851d09da209c37386eb0dde299438286f10c661c841c087688de3111c3ae873c83571a4c2ff85fd061e1bc40d585fd0e2b005c5c48929137a1c3638283348e17135424d875902751bc63498b328dd30edc3628ab68347068c21286330e4227e44914693805217fa187c40d080e0c3c5d0424987721a4c3b089d30e0a092413d88d7124e2d2c22283650dd109261dc87050e16280c4fb89db0b6e08fc3788b4b080e249c74b88d70faa1dec065827d044a22fc48787930492202420c88f48e172374496827b169608fc378c445167e1ba60e08bd88d27270c46e892d04f62d2c11f844517b207040688b3e8d171c5438d8850808f0d141a381c50f9e1bb4338830b008e09aa342c2a505c51a0e2db808e8d03090c02f827a8cf319e40dd87250e4622ba33cc0430e4616f43ae442d8db210b433587191659118e231841f083209f41a98b248cd3101c2f98a6b0e0629d230cc62f0a6d166e41a8d970b3518362118c9e852b16f43064127824e0a52306c6190c1a010c1da832507323b62326cc8b147519061fb8e188c573abc1e0461980860ed41928d608c1b010c4208399076a2e1419282950456213c3b745f5861a31b46f145ed8c66290a2f3c759173516561d585948b5f01f40ba81a48b47264c08f8119139516561d880428b27121c342457592ea12c4235846f08320eac42344c7928a235c35b84c704f115a61cd846c8a8f03ac05585368a0b03dc66e8b1489fb108c5844009801208a42a38e0487e31c943118103084215245628c0312450ea61f888d1075113ee3908d488783033c1e044f984b6020414944df8e2e3182269c72505c90e761ce8ddc896f114c58244b187ee100442344ab8cd61c74596449590f2038442b848f80b22c2a246c71d0e2e2142245c9530a2e122c4a98a810a2e1a043f1448b819e124a242c3f1075211f61fb8bd087530fc423583a908dd11de1868a2d0ca111ce47a891288e30d141358b6688a31f443f940bd855202f2224c5d70cb1110e0108096888300dc13d42b185a62d1c15884f8887f194405044398d6609ec34c8766885b1acc38f876688571bfc648442786222f8a1f8c39d1c290fbe211872302f611b21f6c42313b10fa6390862119f90f9e05584fa87cb1c7438b8a4e87c71c8407a8cdd0ec90f1e30a85db0cb10ad63108b5a82ab0ad413e815504f50f0e02e8ea2875f0ebc33c812c84df036c0648a4a83c71c8c312826e8327193c546412d80460ebc67383330e0e0c6c1de804307721b1c0dd8c290ffe1d743918abd1372270c4db88dd10c62a0c1e1843303c604e40728b4305ce0b945a2812d04860a6c71a8e9d0ef610240c9835c83c710cc39186c700ae135413e827b192a2a8c0518217048638d45d88d8703c60f8a1e1cce7185211d40118115167a3c54546800f0992142a1dec32d19cd0ebe1938ce6875b1acc35e866a87470b9c1ec82e28717255c4de85370eca13b450a851e870314dc1bbc9591381042e08581bb8b7a010a085c10b0375058605880b303b6075c53285fb028f089c0b0410b8216051c0248092828f051c085804909aa04f405883770bfe076a1bbc1470216012426a813d01660b4c051872500ae040c021838b1386237443182d906ed051e1c089c300920c9c196838b10fe051c4be438b8e0e1b1c5a6438182160c9c196872500ae040c02188dd10c60b6402484d501460dde1dc86c714650b662138a4c856b0eb464341bf89de18a429b415782c2075a085c10b037d055610b8c628217010c2df8979027e0ccc36387250206010c03988330eba1c140a3863308662af44e189b7013a2bf446e886312aa1e4c5a182e50a7204b414d863100d23a72039c66307ba165433040498b7e010e0218157037601240218073056a1c1416c810b02aa1c941bb875d01ba3a821bbc62314f9042e16c807302160ddc026410b82ae) (q (ReplayFast.packedGroup 6 0x6c2038701040216e42ff8b0f02a21cde186861f168e08ac0b14201806e03d400b86c5084a18cc5788201138617fc45e8a108e03006c3808755061a187c5a38123044e12da380c407002e20fc2dc8c288a5719946d241e7884203cc202846b1562248c494847f153626f40f381c306e50c3e235852b12521c0437b89bd061e293c1b98cbc8a5710942358929137a32243b48373061f11fc1878ab088ff03041e14465882e11aa0ffc751061a114c0b18129055202d40ff825d15ae19cc295834a8567114c18383090566323a100c623069e15a439087e119f900de100801b006e1cf2100c5b9003600dc573847f002e119418b86f108461c8c3628767138624b42338399076e295c10044658b7e11fc00b801b006e16e457383170d8a275c4e1892d059a395441f864708c9149e5708cd288cb006c01b8a5715ce005c362831713ae26dc4aa89b91502008c3928cbb0e0a11fc2d584a70cbe05e44f785d70af21fac3f483cf1b5a2dd417580e50b9a14da1ecc379164a23dc42889190f2610da166c39f08c900de02485b90e6e11fc00b86c5006e131c37886c50efa24a43208df308de369c1d58771108e22144e08782806f16e416685fd002e1cdc23f8037048e1b143db42cd8b7e16e43e78775002e1b1439b847f017e032c16687d51372270c4dd8a81110e24b44a28b0d026611ac2378209108a0e7c48e8931086e0f6c1ec83e107ca227c2598527149e1bcc37147d58196005c3b487d10dfa24dc1048b0d096a236444042cd8e6e02fc2dc87cf0eea005c362847f00ae0f0c48e87d1138624b4235846f07320e7c21b83cf05991f463b3876909be1c7437e8a4e8eeb115c0928dc70ee91f3e00b85b90f9320fc72a47b795e2270c443892d161a11ac237897508320eac10488fc8f071d9c3b486fd01491df655489bd0ee2079c1b986f319dd1dc675782088ec729e43aa8125096d1d4e2e583e688ab191c1df817708aa08e44fe42c78c8e28ea03ecca300fa05d45b082c703721d362bc82688e8716bc0d28ca302f232923a0c5bf0e29131e2118723098d15c644b817288ff11fc2b8801b0e7b0cb4573457188fe006c65d84031a9616fc0ed81b7104206e42bc84bc85070a0c4cf8a45167e047c08c800f04520d9223fc049002e1cdc36285710b7e11fc2828b15138624b46f980bf0786148223fc4030036187c08f825b061a11fc63645718e6e101c2b847378b7e16e42ff801b0e2b328c03e86bd077e27f223fc3c50af22c7c23f4711861a1b266d9861e8d7b076c58781b91b4115e61df83c506950b1e58f811f10b909e61868c6c814b1c6438f866a8037005c3648049076a006c0528279058e008c2dc85fd075a20ac66343ad884a1af457842c784f2029400d8049076a005c364806f08de0e94493892911ae26f413e82c70ed109e60528049076a005c3648279004617842dc801b17b509e6052801b0092005c364806f085a08564e182790ed1029600b80a50046012410a8c27136e2a0c00d85b90bfa1bc45c3865f1cbe184c2bc8ba916c908562df83ad014a044c011801b00920ed400b86c90b720b3c378831115e2270c4dd88dd125a25142338419083e04e40118049076a005c364805714ee09f474e8aa3014608521d6c0a5003601242df83ac8de3191c27b43ad82260eb42018d4b19a22c3c0ed8ca302a605440dc80770aca264c1a5859904c3098402a43ad9cd2109c53b421782a63a42052c017014a1bc403786c90a0902962df801b0b7217f412380170092029437885b900360eb43884215842e211c10a8939113d1c462fe86928de3006c2b8c5b9006d029600d80170b7217f401b80a5125226f468e8246814b005c024801b0b7200dc2fe83b5048e34744e1888711ba01bc364827d08da2c3459384630032029445d42479056289201bc5fd0c89006e02483b5002e1b2400d8037048e15c44eb84210d7b20444e14571803615c4359c3111af515c601b87150091091e0248247002e00dc1da801b0d92275c6a689c285d71fac3f485cf16e9091e00d80370092005c08982470dd21c14188813c848f005c024801b0b720b3c1888705066a270c46e86c9076a044c123827d0422011c331883f0c8e197a123c01b0ae106d60898e69156a29da01bc01b004601241da80170d92101420380370b7217fc58780e70357108439289d881cf0c4409f813d003e1d6201bc01b0092101c01185b90bfe2c3c0ed81b7036a19bc0d58b868037012400b806f0d66039c01b82470962101c1fb84010b722c9400d82eb0b7e1e82175c0f50e2e1c7409982eb0cd51ace02480170d6600da0b6c7990f6900de03783b50d922e24493892911ae2aa44de827d04f62c9c19a86d90872006401b80a502d91ace0378049002e1b2420385b90bfe16fc34985050c891a4e5878ca302a6054408f868b9856264a2ddc9910e2115ee1d9846c8ad3109439084c793ea11aa216c887125a0b241d283fd07e633b459243ed87aa172447f42c9883a15a213cc2c90749091e76480f30842221455889c1096210b200dc8cd00de1b243b389c31376221c46e801b164d039e03786c9083a0e6c23689271252235c55489bd04fa09ec59387690db210e400c824701ce05b200dc0ed1b1e006400d8279098e095a151c72307d9085613e827b08ce08541ba82a28ae3015c09c43ad8d92) (ReplayFast.packedGroup 6 0xc403a8255118e21aa05ecdf3002e1bcc320866b108e12c4059c3ab08dd00362de80b300860ed4006801b0122010c13380170a3a126c4d583f10ee1003600d851d092e126c68a80b300860ed400b86c704ce028c00687250a0a2c544ec806500b6270c20d84151496211449688fd1b4e21cc1ff80e2801b005c13380b30d8e147c2eb83e90036147427184af017a0032224c6a909b10a161da80170d8e262c4c2888711ba24b44de8133114611bc3b3876900b608241f285210cfe0dd413b40bd84ce006c03d80f5050a02f44c289570d610cbe6528605065d003608c800c817b099c00d807b01ea3cc455580650f390036154800d00162f1405e86ab09b209ac2b185a1068a0e1460b40b3889212bc00d851d0a3e125c24d84e31a2a2d042de85d704ce02cc311861b0c2a14022b4c0ab0c91140600b804304ce028c28080e50162046439286490a6a256c4aa892d136e37cc3b387b30b6211bc4b28521074d140605180170086099c2b4850101ee192429a895b12aa24b44db8df30ece1ecc2d8846f12ca158429084b10c11192607b801b02be270c44388630266004c2d88491159a00c437082e282bf005c3b387650d5e1ae40af40b3802e099c32c898512ae02cc2d285f5078a1cda2d2c72501ee14e2059c0170b4a039405985390e4a0c3416945a5802e169407a85390e4a14061868501056516962b4853901ee0c3422b8a068ad31c941868be28a7f024c5a044498b7a006c04f8b4104ce188425780170a7e15a44aa851f12fe112229fc4af04ce005c39086210a7e147a2b4c721182214e407280f71c2e0f142fa453f8bae19644c28957182214e407280f7061a385c280c2271471099e00d82670a023c8c3a4450180360e44280853f09d2006c39a42678ffa099c28084ff0ad2205400d8497093612642b2800f0ce619243cd85570096169240ac7fd04ce140400d8f1e8e6b16f444646958d2a1cd23fec56900361ff22b4c81504ce005c0118817000616f42b4481780362dcc00d849709363704645855684cf140427f801b04cd205600b80230036252428e8497093637040018e31003638923fec9490c9215943fcc4970a390e4600d80230a3e147424b849b093219440008dc119160e423f6c649194a32023f3c01b09fe140459c84ce8fc3004c07147d58036027c021801705460e643a147cf8036398a3dbc14310cd1e8603180591a411e0e5c1846a8efb2c541bbc3770a69156e2ad81728eeb12bc4aa85328ee30c4400d8d8a8e7b0e2c00b424d880a1c14126470182fe04ca367c31b0036360a359cd81027d1ac6055853289571bcc37e86230fc20fdc20086591316261449689bd0592211c2554569803632bc21a44f58036197c4ef8c2a88c3101c78d8929155226f423044b3803611fe04881130271118626f85430db2123c21fc209149d0b0600d8c5c842b32640a78f12814f292c1f24067837620cc32b401b8036012201bcd050c3d006e01b801b002e019c01186c516661c943b389c3125a2d8c10a80670046005c00d80370b72029c599872502061b143b389c310c60b6421084d3136e2a0c4aa83fd05822f6c319809d101a17b43cb85cf155e253c47e421580ce006c19180170d8a008c01b82d3052e10fc08184210e4a2bac26940a7802e019c00d80a7080a1c1410a83170dd231c210ac017014e1b143828769136e25544e1892d10c610140338023006e006c08184210e4a3ac40e182d9059a119c1d58b25119a253410a84b3096a0952053c0170d8a019c01b80a7087e296c5d9443f80ce1aca053c0670b72006c1918037014e2cca1f0c1ad08c2074a187c4250e42203c406872d043236e2118c17b1a6d085601b85390a6a18a41f341e781fe292a0a4c6330bda361c05740a7804617fc0ed813f027a02c46174067806e005c053806703ce0524496843f16c5052600b803700061b144e1823080cf16fc01b80a7002e000c10a8029074a16e40338148842b00dc10a83a484632c541184215806e029c21080f3002e006c20383f7080208544e1888710c624b475784a31bbe2bec59280a9119a0b9416f871f04a908562038017006e029c00186c5162a16e40a4c6431809029e1f08037042a052410a83e1002e1b1401b86910ece1da436780a701ea1c741f288511bb624a455480c1078604ca053c01707c200dc10a830f014e08c2187c425061d08561f080a7002e1b1401b843f042908c62dc8230887f0fcc1fe8887125a377c59288fd08fe33b21f0c0a7074a00da13cc3c51bdd080612d830d024609e42bc82a717ca10fa053c0170d8a00dc2df80a7080a1c143b48149819a03044e18887125a376c45d805d19d9029e01b82010e0200a4033c03701ea005c36280a70ed2270c4db888712aa2c34099806715f602ac0a4871709ba14d20a4c037002e1b143b489c3125a377c235841708de0eac42389e913722a042b484f50eee0f8435887ea814f00dc07a80170d8a006c37e86f3014e107420b84f5124a24a455489bd02661d9c3e880670e3a2154428866b164a23143bd83ab044221a42d9814889eb00dc07a80170d8a376c237894d10a20eac38e84b311fa1d9c4e189b7110e25540998535078613d41f340a7802e1b1401b80f508d62ac4491892900ba019c45989bd15f61f4405381f10c5218bc62a4701806e16e401487a08403)))) (q (q (ReplayFast.packedGroup 6 0xe642bc846f037210143fb40af801a005c390800b01a202a600580430036027c0d380a90232047c00789cb1932053c1cc81f71c9a0762054c457065e264c72e8e90809f07ec0d0400d8f9e006c5dc8125072215543fc8dc0801706ec006871304ce005c02780a90d8e1d9c4e1892d015e354c2de801b1356006c24d800b1ada1b9c28e40af801a006c0278311084e0b4c26a82fd027502a6027807b803614fa027c00d0e26099c00b804f0d8e1d9c4e1807b0152038a03dc2670c4616a40af404f801a099c00b804f0e2616f405e404f861a003400d8b4705a62f8c5f6861f044e08ac17b82fd054e2ce427c867306961a941c38054801b06ec2de800d04ce005c03d86c7076a06ac027863480f7013c00d8091168100362de801b009e00340488c671355013e00b801b009e01ec05786c70b7a010c2d485b102be262c4e187670ed20bbc36c83a4815f16f4133804f01ea006c03d8017008616a4142815f0e4a02bc4ad898b138614e45e587650d5e1ae413542858036027c021804f00f6003413380170b52057c50182850f56139c24c839303fe1c84212880e850b013c00d807b008616a40af89c3131616c400b82670ece2bc43b482ef072619d40ffc1ff096d057e00b826701ea221c496802902660e940e889431c5e17944c289bd02be137c107c6af0d7219aa0afc267002e006c67e815f0e3a00cc26041d19bbe12c405984b108ca211a0afc267002e255c4de85330fa202ac43b87e0809f099c00b804f0d8e057c054c72501ee337c032805b002e099c58a89c1130e26dc4aa89c310c603dc392801b0b5216c440f8afb015602a42a3805305c6185434f8b6a82bf013c071c5bd041e038c02183b5002e1b1c13385a90b62057c4c589c313b634743b385430ed20bbc33f867b0f6a074449388d7050a09dc4e6837d007e3a2a0e8c3b5114611bc1bc83d1086e1e644c4891a82bf16c42d4820f01c6005c13380430d8e0ed412c801b110e237449688a308de0f440af876719fa26dc4dd89c10bae25544ea89870a8e074407280f1068a130449d893f000e236c032846306050d16332869f0d3609dc13d87b506a601943ef878483a3005c3638cdf00ca016c0e88afa82bf010c00b801b0e3a1c84296813300ae019402d84c11276250c003891f014602fc21b83a7072e0dac1e486bd06c2057c197420f802e010c1da86c706ee1d9c4e182670c2a186c310861304b216c41a2856101ca03ac078820f0196215a1bbc2670a5e005c38e86150c36188402183b50d8e16c40478907091a271c1a289c313b61da433d82850f6a235c3cc892706f2228a1a2c2670c2a186c2d88561123e1884309801700861b1c1da8259110e24b409988a308de015c032805b07a2215c21b80bf06d60e9c10786bd03aa057e0fb81a081c7010c1da80170d8e099c071876719fa270c4db85a90b6223744aa85390a62151c07885c50ac2215c032801904f9038e13380170e42010c36383b504b216a407180e501d603c40af86590bae0c0c46d80cb11750c0e252820e85df005c133871d0e2e0f942dd83c712c9057e13380170e421c7438b83b50d8e262c4c2898311ba24b44de89d5114611bc3b4815f0cfe0a1413e89c700ca001a0afc3d10b761f7420083d90f69038e2d885a904ce005c39087170086038c32c85d702be256c29985c501562b32142c67f0cf61ed43cc837d04ed057e00b826700861b1c1da8259110e04cc032805b103e328c587811f0ff632aa071c26713162614142888712ae04cc299806500b637b2027c5bd04ce005c0278725017b02bc35786b9017a038c4c589c30eca057c135c2670a4a1b4c32c8a4f0b76176c090415f802e099c39280bd01c6270c3b2895b015e1ae435780f7003614dc30d86151c6e24fc42884c10daa00cc01f813315be0b8a05ec01704ce1c9405e815f0c3618542b4415f802e1c942d28955136e25fc32c80ab0b8a057a107c32f038328ec58740e3802e1c94021801b125a37cc03ac0f7110e218c03a8132815f099c07b80170e4a010c00d8505162a270c4db8863125a25546f9801300ea02f429c85cb0156124401882e307461b840578d2507cd01d60098033092201d4054886b05c6231c571404f8036027c1c98e170232047c1bf400d81c6013c00685bd04ce005c3638043076a06ac31a400d809e038c00684ed095e16f40e041ef864e0b020e0c01b002e1b1c13380911cd204e439280e506ee1d9a027c04f002e038c363800d09da12bc133801b00f603d42de85330086256c4aa83b5125a26dc237876909560e92027c01704ce12bc00684ed01c61b1c02985bd009d014e39280f70ef9013e0718043076a005c363800d04ce006c12c80530382083c02780b5001e2234536405380a607bc688830280a7006c02986ab04d613641c285991755083e18582a91a21070617780530d5609ac26c8349068a05dc2cc8993041e02e40e04259882616d422b41ef8176046405040e38b7a006c04f8b4101c612bc00684ed017a0c3400d809f04ce07bc6258a79045608a41a58e171b3e0964027844881c7003427684af04ce006c03d80f50a66256c4aa888712fe00a409985a900260e94728887110f201d400287e0817b005c021826700361c9407b853512b625544438863125a26dc0998df3162a1d9400986af0d7202f42dd86d505c6) (ReplayFast.packedGroup 6 0x2c2ff801b166605f407a800d014e0704415863f1a3e1594275851b00ae13b40998c1f0eea21f2006c00b0bfe02a40be8b33003600340f6c63f13c1071612980a7802e0edc202846f12522aa44de80cd091e030434880a71a590706009815f002e18cc2128721071624a478c41ab8016006c15d400d82be03d400b8013003618cc2128721001a3c6422e86af0d72248c494895515062aa46088191101a123c36e884a82fb002c00d89be82bf002c2ff80b5801613d2054c00b1809019600d800b002e012e3238c2b107e33d201ec63f0405004e00d809f001617fc32f8e8709d61664646400d802e1d9c66f89b712aa14dc29c8013015600cc57d400b8b7a012c0548623002e002c00686c700860ed4726803d016a0194201846f125224ac4de898719361d9c2d4848d11b5019600d80910272374c3ac403d809602a4311801700160034363801b01ea01944ad898b138616a432c8c9b0ece2b4c2a185b1091a19ac0478d3d0b92171443e85331166212c01e81ec815316f4011804b002e0034363804300ca270c3b387690e2605f4014800b0e0a006c0af80a9086905f600b800b001a1b1c03289c30ece326c0258d53014a24a455484a304e63b220afc01b09362fea032c00d076a012c005892d0592228c237896f082e0ff421688fd00ca016c6d540a98036131467b404b8b7a005c005800d0d8e010c1da80a90096100c2378929137a1d9c392812981a2008a025c00b001a010c00b80a9066e0ed4363801b18ba012c3928b150a0a27644e1806500b6030420d8415125a292c77a846e8097006c021801700160034363804b1916126c0a78bfb161e1da430480bd938624b44b7404b802e010c00686c7076a02a4151864f00960702054c00d00860ed400b800b0d8e006c05480bd080611bc4948aa9137a326c2a18ad30cd634f423f40bd8152010c005800d096635d43048b0f001602a40068043096635d40a7815102a61a844c986131d22005c005800d0d8e006c68e872107d2270c4db85a90b620d9c44389551506171c2e28d3d100e14c429b89430f2603c426040a98016008c06881250d4e2c3c025c043002e002c0068ca5142a371c209821e801b003402580a9037602d601180170e4a040c0058421016a08c420182c30f0502d601180170e4a040c0058623071624a445c89850b5216c45b18ddf1c5619641fe83ec815316f4025807d862e31c2025c00d0016005c02580f300fa188c39285bd0086099c068826b0b5219642d883670b9217147158b130a6d01f62de800d0096010c00580d10f9e01f42d885a90016005c2028b63125224ac4de8987113222b2025c5bd001a00a4006800b0086057c13381ab01ea188c00d826b0b5219642d883670b92171403e804b017a1c4c3a58bcb0a12256c0518887117a04cc0f680cd005e1242025c6090036027c00680b5104e04a417e87c7009602a42b1866f0fe61a5c3c783c5033d02a633886530aca02a45e483bf0f4502f603e800d017a194c2cc8b6e817b182400d809f05de02f424d84991b3e05f423d40bd85de006c04f822d0cde08bc28484e708a60acc2cf80bd04fe071441287cd0d1908b6177801b013e0a14177801b013e08b427342fd88a611340a88bf8845b006c04f8d9f0b3e053c01580a9045a114a177c6090036159424b81530afe1e1c3c58453017a2b5c12e87a3015219ca05ec0bd14c505f612d817d00a90a1633984cb09cd09ae00680f50c46010c00b800b0036262c4c28887117a255c4de80c102661a440668491006600bc48285390a6607b420b83e5184a22a40d942678016005c13585a91ca20f1c2d881d1011e24a44de826684d7002c20280171316261449689bd1bb6099e348848d1a5906ae07a8623002e002c1a784250e42251c0d585a90b621c1467c83670b92171c5978e3d1019057e006802902bd080e73985648357005c0058425128e16a42d88f0319f224a42ee89bd12ca3224348890b149d057e3e7801b02be1d540d588f11392131465241ab80361fb20afc7cf001a002c00b89471c4633e2057c081099a02ba05ec6ef061502be12d811f1d3100362de800c81531d2c37581c4801b006c006809f04050036006800b008602a40578403017902be054800d0086002c05e8d4b015d02f607b80170e4a002c021801b019a030405e87b316ee11bc2488923125200c454d89bd05c60b0c3b240bd8016030406685b10b5203dc00b87250086006c2828b150922270c4db8033125a25546d385390c2a2592057c01b013e1af41df8742815302a405e80ae823330243c88e04817b034400540af8c9e1f3c00d80af0a3e1d245908ca4815f006c4e48555098a322c6528b02815302a400680430846002c06887d50f661eac2368b010c1902a600580d10f9e005c00687230016010c211824d00fb182428f400d801a006c18b8c5c801b005c05786b9001a002c2d485b100fa034422b80170016006c04f80a902be184c30a892901c6023c4de80bd091a28543b2407d815e1ecc006800b00861884726807c815f002c00b80af0ece270c496811901a2057e22b801b013e010c00580a90c26038c1cc80bd1a9611ba08cc017001600341f485d700fb034403e40e3834e168a05ecd310af102be00680170016010c00d809f0b5216c405786130c2a023c2468691138624b406881a70b46)) (q (ReplayFast.packedGroup 6 0x2a6c54185591af23a9c54b84d3028a2d9450d86df042606743e1408d8016020c2fe80658cc6019432f408380fa0ed400b86c7004a108c0098725001a002c203883f08ce2494491892911662a6c54189bd0ec2164437e808d0bee1ab43198103034615640f88d87186e2e8c04b8019038e21a203ec0250846005c0098725001a002c03e85fd0106026c2018467124624a44598a9b150626f434e80a70c66040c2ac82d916ca286c0e185450f85029e022807d001617f400d80930b2d026e022807a8107006c022809300160e641db81a50cbe0594309807b18ca0094009800d0a822b6c69b407d8036011404980250846005c0098725001a002c203883f00fa119c4928923150222cc54d8a83011a175c2fb89b30d5a18cc08181a30a82286c17387970076095404188c90dfa2442046c017107e002c331407d80160e641db86630cc206942ce8b06808b011404683b500f901160058045019a1bc2046c00d0026009407b80170e4a101c2378b77124624a44aa89bd162a086426f80cb017e1abc29e8a4f0b4a14d44a7875280fb002c02280cd0c8e006c1cc83b7013e2ca40d2865f0aee39f2023c6c7076a0a8a022c025008a002c2fe800109e901160128001011a0112012c00b004a21fc0058047004a2f6a034c00b105617f400d8d1f09d5011e00b800d080e01a45c48929137a1c34023404b847e0c2a023c00d009601a42038b89124e235c1da8047004a006c005810513f620e43ac8751008e0c4400b86c7003604ec02b84d504f60aa46c24069808e2cca025c00d080e005c02380250016115c32381130582083418b83110d8e0ed4382804b1e36249c49488d7137a0bc400b804705820c5c363802508ae044c00586470416006c09c811300ae135413d80b7047e2f12025c00b02f2129a023c0cd004a002c023875d1ca9011e00580250c8e004c023804b1b320712025c00b004a191c27b8047076e005c0068013080e11bc4948aa9137a123c26f804b04321d9c357843e8097005c009800d008e1184389871d0096005c009800d008e0edc203846f125226f426f8aa9091e1a8400880bf092a082433586b90fa1012e0128393096d011e006800b004a191c22b801b0cbe2c1c6cc81791756083466a86a1068e0d2402383c90451009604d86cf0096003403e80a7002618cc00b8721084a0edc7818923124e24a44598a8311ae26f46bc8a1b0d3a02a401286f7149e030402f80691495030600b86c7001a004c6bc8e9d1546079c68140a98136006c049831702760034009807d0c66029c212804b1e06248c4598d79013603943ac855903e60044272404b8136002c02585fd00360c4428f8b871ab61c2a053c09b0016012c2fe801b012227ec3ac81388137033403ec04b001617f432f8e55002e01940ae404b8096026c053807d0d9e00340098633081a1c1400b8721084a0edc0d18a8b0f2a1ae408785f116d101f6053809b00961c140098043004a01f2053c09b001a012c20687050026005c39082c1062e0c6c3638a7f1711026e00680d10097004c00b8721001a012c1888c71058218cc04d8425080e0edc2348925124622cc5418145101e20343cb8b7f0f76003400982c10c6635e42db808f196221d40a188690032038204dc31100361acc51b404b819a012a04bc79311dd012e00980170e420034022808d05060ee403586c71a3a16dc66f89c3136e032c05f80f111ba2a0c45d8a4b04f616b404788cf1d4a012a046c00d0026005c3908407076e11bc4948aa9137a123c26f890b043210fa022c00b002e1f24021402395d229141868293051e02341138ab88027002c0548045002620cc72a80a7028d004e054800d0046002c04b80130eba00a472a409782520032009c0450046000400980c10722006c022801709fe146404d4013801602a4022802300022cf400d8e550086046c03583b9002e1b1c33c80131c5203042eb8b070bee160426286fb1882153c04b844309fe00445a382d508ea0a5c15c83eb060a0594281814b0486057c00b811b0152003401180450cf223cc104836c82bf046c00b86c7004602a402183b900d60114006867902961bf437980bf173d052e13d8cff05c5051e00585fd015220cc32e404580460034014811b0152010c011800b088a0bb400980450886011c518411b8036002c3f3817d160e18f426289c90722259c3a440a98152008c066c029001902a600580170046003400d80a90d8e0ed40608b070bfa131420384e91712015c49388d704fa0844023833b01a22d1a060c00b0c8902a6005801b0fce05f45838e210236322c59c8a6c8097189c5a9400d801617fc02580c1001a1b3c08584f4801b012c005887f002e03043908043001a1b1c03586d102bd012e02580c1001a0ed400b86c70bc202a400585ff003607b2025c0a90016006c00b804b18590306054800b0295009600b86c7084a1c8453f88a28027002c00d8d1a801b005c006800b003621fc0af8013035618cc39081c11666195c07a8833004a34b4382873d07c626dc06680c113fe01644aa8857182206444a188fb0f761ee43d04025801a002c43f81ab02be070405487cb062a004c2ff81db161e1e9c5328025028d0706000810a801b02a4309801302be002c2ff800d08423c6449188b3014e174471540a78016008c0008642801b02a4309801302be) (q (ReplayFast.packedGroup 6 0x2984322420f8516211c10782ed8ece1da406b80a48587089c161827885b30bdc5f242c3861a0bcc532402397ea089c18a8a6505e60bec011400b8856002a0f1c1e300150b06334800a85770f04005426f84de002a15ac59300150ace245800a85633bdc005423d847a002a14dc2b500150a3e27d800a837f06fc005428d851a002a145c553001506360c6800a850b2f1c00542839de2002a13fc72b001509ce393800a84e33b7c005426b931a002a133cbf70015097e5f9800a847331fc005422f9b76002a116cecb00150866735800a84273ae400542099b6e002a101c507001507be305800a83db184400541e78a16002a0e3cb4f001507165a4800a812b025400541ab8a1a002a0d1c51500150676287800a8303144c005417d8bde002a0bbc5e3001505b6288800a82bf13bc005414b8bbe002a0a3c5d900150326064800a818f031c005414589e6002a061c0c3001504ae243800a825313c400540db81b6002a06cc0d90015033e067800a8237122400540dd81ba002a082c5e9001503862f5800a81af1bfc00540d58df2002a069c6f500150346383800a819b145c00540cb8be6002a062ca2300150306256800a817f1c2400540b58e06002a058c6270b11026e3d6880a810736b42bc407d8016177c2f787db0ac223a4404407b803a0122036c0f709a501560058aa9137a015431585530dfe34341b98766803b16e400e405580162aa44de862b0ed2154c1b9401d8166020c005801d00aa105420d807d0d8a1c0c3b489c3110e01b4200862b11f901b603e801d00aa108c20986e900d215e403d40558166015403e86c500da020e300874080db002c59e87030ed2270c4968f190742020a02ac07d0d8a007405980550826108c323809b00da141204dc09b041a0c1405881b9025615e41b140b381a6002a02ac0b3003a01f43628b15138624b478c8054816701f4362801d162a270c4968a6b003a01f43628b15138624b478c871507ba365c41f807b177a06e42bc407b88aa0e8403d8c231be102a657c80a7945a0b4c5a386730dda0eea03ec00b01aa01f204dc1791e1d025e4178a5881130e8459e80838106183c2bc8089141a36b2046c00b171a17bc65888090f521f9203ec00b0b7e034c1d0807d064a1c542fd8c2b16a216bc4e581d517e2081a03fc00b0a1e14445c6407d8016034c03e807e81072cf4307808913f901fe034857900f605dc1348239010e30aa03ec325188a15e203dc06906960e84611406983720e84156830480cb0e0c53c83ca80ab180438a404587fa02ca014c8350c023b0c3f8401d8016035400e402581aa002a00dc30d044e08a400d8b1f0d4237e200ec017061a29e4625834b168e006e56b8b1f061a08ac11486a11c2e0c043a8865105520aac3ab800f0d4a060412f828b00a9005e1868bdc8027002c27887b912e500361868abb045609c4532400b803a002c4be801d0086004c00b80250e4a003400580290d8e0ee443f801b0e0a10343b080d71372270c54088dd018a35bc6b8803d8d0216b4524401b803a006c01e8327146e04fc5f884d4807b009400b80290d8e007402180130e4a03dc0358cde80530034022803d005201ea01ec065002e0094022801d03de004c0058e550eba00f42eb8043001a1c9406580bf00d21bcc3dc84df1372270c4db8a81110e2a0c4d987e3091e102c1fd87a511762c94217880880d3011400e81ef001a02fc06580170d721abc0128013001639543ae80430cd621444628495044221f44428a9b12aa2a0c034842f08522c943bd83b108161eda034c01d03de003400b86af0d72293c10480bf0196004c01280f7001639543ae87251a8e00e46c385350c4e01fa032c013004a011400e81ef01ee005c005801b007a2c1c1908043001a1c9466f80cb017e015c03286cd099e204c26582b080cb00740f7804300b2292c47180170026009458a89c310c603dc005801b1caa1d7439280650c620ce434f84290d09019600b8013004a2c544db8955003a010c02985a50b961e82022c01d003601140498978808b0344006403d80f6009405a80170006002c00e875d0036134200ec00b00fa2f6c03483b5002e1b1c03e802500261c940058065007a2c1c2c0801d020610846a98923124e24a44598a9b13aa26f404b81b105ce1d842c882450dfa21444e6808f0ada05b200ec00b00ca00f45838581001a101c03483b5002e1b1c01280130e4a2e244938929113a235c4de87610b221bf40468681008a015c5f78c95003a19ac2b88194808b011400d8082811b002c0228065007a17dc00d80911cfa3062032c01700d21b1c022802500261c9438283370ec20b046b489c2807b0034203801700d21b1c01280130e4a019408184211aa61e0c491892911662a6c4de809705ce1d842c882450dfa19ac42888e5007a02343178682811b004c0128103001a3a9c6bc82a4807b011400d8091007901a603e808d003601140498068811b023400b800d004a2ecc49188b3012e24a44de89551536249454080130e4a040c20384210f06006c022809301361c1454581c305361a746b786af10a213a4257807f011e18bc29d4097801a009400981af0c5238aa01ec07d0036002c01e865e811b006c022809301072e3c09c40658016019203ec025002e004c392800d084601f4041808d0c66040c6a989231166) (ReplayFast.packedGroup 6 0x2cc01b800100ce01c421185bd1be611b4451846b07320eac04f8025067100de03880b3013600dc22b82470336029c494892b137a085a053c0b300ce01c404d8025006e091c07184570336029c4e189c1125a261c0908915123a047c1da846f07a20ab208fc4570336013c04f85a90b62047c2b040a788ae066c053892b042f261c09081e986ee035c18a83e511410486090804f828e329a01bc0b3004a026c03880670b7a00dc02789c3125a25d423688a308d60e641d5809f0671013e01b80b300ce01c404d80250b7a0abc02783b51a3a1a9c58785d7158a16c4250404f813e085c0d38b1e806f02cc04d806700e200942de8843082600dc4938929125627544de8987055e085c0f483b50d8e04946e3876716f220041c487f4806f019c20f8419082602cc038809b004a16f402789c31376270446e89d5130e00dc1da86c708de11cc1aa83530f6a09f413b85a90b621e4c400880300b633f412b8147172100de04f803703d223f41a682c3042a1a82161c30d05b2385a027c067083e106420980b3013601c401285bd042e0ed468e846f024a1a9c6e3847316f20d3457a81d9132622340274217813e00dc30f80af1d09038e23688a30732027c07140a788ae066c05383b50d8e002c2a1846f0ed20b0c18140a7813e029c08fc2c308de0e64071cb29042e038a053c30d08ae066c17680d701a6187c335811f02ea36cc347820d1032029a176c7690eca1abc35c87170cd50b0e1e88917123e0ab6208833d086d067e0fc819e83d318842d485b106da196201bc477006d0776748878c8337193c092878d03ba264a04dc071019e026c6c7819b1256261c2d482f68337026c07a80e503d202cc012824700ce11b445183670732027c23b83cf0335026e0f48025019e030c123807100ce026c09982c31256261c156821f04720d3a161c1e9004a033c061824700ce228c156c49103ff00b430f409b83d202cc012824700e2019c43e8aa911662a0c494846d114611ac1b3809f061a0f5c1ea8a2d013607c43a881ff0c46114c16182ff04f107a6067807105da24ac4c385a9055a363c0f48345030d0ab6176892b130e24a44de80b300ce01c41238025055a109420981ff0d8e08e43b4834f8346061a176c067082e10742128413004a033c059834f01ea03b46c7817f05da09b46ed88cf076a1b1c1b1835506a60dfa1a7c0b300ce01c41238025055a105c20e8425082604cc0ff83b50d8e08e402d846f04da0aec1aa8353119e0dfc005876707ca0d3a1bfc9c3137623744ea8b5704ed07fe176839303fd0ab620b841d084a104c4408aa9110a27544948985138216a41568623056219640a381a312ca0dde3b487650d720f920cdc2c3061a00dc0cd845a85ef061c0a382f685870c3417682c3096d0dce49589870b5224a44de862519f20abc158836d828e25921b3cddf08da11ac1d5847286c7376c1a9834f8d8e0ed415687690ece276c18a88dd0d3209da1a2c2b1028e023a176c755006d026e312809a83ff0c340ff8c5f0c3d07fe3a881fe855b1d5401b83b50d8e002c23787670ed211cc1aa80d30d2a1ed2123c5bd00e100de186803680e301c4059860100ce0ab41768247008e1c5219cc269079e11ca176c0b3055a01c430080670186091c2118f1912522aa44de82af05760adc72942ad80e202cc3008067000620ac1a7814188423c644948aa9137a3b2425180c300b20adc42b889b062a1abc176408198560ab40a9804e80e302cc3008067010205044158345067201c41a7c65d1cfe31d2038c6c7076a01ac0998bdf154e2204554888501ae034c46b8929138210e403888a3073a21441a98dd88283020403380b30c0206f434980b300ce02040de86c7076a1804147806b0e42347466f89d91386030c067825f01e2107c39d814102e622ec44941bd8d8e0ed421288a3043e2764067892901ae034c38d8aa9149e0aec0bf8f26810302cc3008081105606f412f865d02a631d20dec08101660d140128601105606f21a2c82b0c02289219cc0f51c4d06f61868be317c21fd43f8857d15b20762040c0b30c02019c06180cf004a0c3419c87151b3a2c3c1db808103720504147848f057622ec157889313861cec49689751e3205cc20c81bd11fa1a841a6822906962b5c5ea43398166033c061860100ce1094197809f0672097c0ed8153035219dc07a863315ba07c424888b90066255c64b432f884a3c644948aa9137a0abc15b8700855f242c19741bd80ce25d478c83a90826106418688fd069a2c140de801b17a90a3e3008644810322144e08645051e0c3430f825b01020aba0b9c1950b5a05ca19cc42510fa2aa4459892908da0e6459481a502a605945ce8676865f0c543b487650d721ca218ac0d701a6293a185c6c11c89019e0598067037620dc0aec6010cc5019e02185bd02ba1b1c033804300d602cc28287fe82bb06ec0ae430381a619aa17bc177011d057603380b30ffe20cc0ae81c1804a283a0aec1c1004a32ca033c1bb0086019c03580b30ffe20cc17b815d15ba22144e08d1d004a3502011c31508ee008c01b42fd8c4a109456242fb90761dca17bc83501590bce2908da685e31abc35c8a4e85b306f4157c01b052109761d583ff08dd06f61868ad704b6097417b82d90ce62994372847104520d2c00781bd055d0b6618682d885df))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4018802d006e108c39980f708ce24944918a8115362d1454b82e7019e0914043806b150d021e0408087111a397c05185d710ae08b41174075805a057400080750fa5057603a8031167a1f4c0ae83251e16322c3c88f0f001e356c710416d967a13a40b1c4c51e1d05760ef8075806e10041fb8031005a01d4000815d02c603020b2cb2511ea22ec444816701e5058e1db84251e322b0c491805911662e740b48162818320ec04f84eb1862187c5f08c5f0181057607a8425076a228c56189231252015c03588b315522e7411c8165164a06940d0836b1c9d02060408f0f0cbe05e44f781a102a207541e48383060901d603a815d001b00341c98b1e801b0c945f1800c82bb01d4192803708020fdc01684230e6603dc0618d6700123c64491892915362aa41738133047e015c15b8293144223f41b583ca8013027c0044075806230b401b840107ee00b41da807502ba039407580f102da228c493889d11ae033c45d8a4b11162c94461818701d20466079837b023103a6074869307422c7c32d820702a235620c3c05700d60204787899302f205440d0416d82ba03c4016803707ee100420f8163857623f20aec02d006e0fdc2008075006230b406180cf02ba228c4948aa90266015c03583a101d206940d08361163d05761da803708020fdc209841f164a23d4460823911762224440805b113a235c07480f30076046613d82750d820892079c99d032903a634983a1009e196c05bc20d19321a8203ac4230e6603dc451892312522a6c55481b104722c92018c025005a00dc42082fb005a00dc4208105052a108c2368ac51252185c30e8aa914b216c4067808f01d208e2016c0b3005a20c43b98025065100b6016882f0ca900b6012802d0fa600b401b8105006203d431186591316221c4968075107602dc53c8452816f1d1405b883b0726187c12d84f9175e2f3c1e582ab04560e3a05bc83b013e187c12d8c5f04f2058a03acb891146019e11c840104d900c6016883b0e8a115c364802d006e16f422b883b0e8a013c0188457168e0b4c5f18067054e19b41318269061208541894067968e2fb43398235046e1a844c9404f811622343508ab480633a440a981a103f60a0a016c037020a0a5401680f3084215245628929125637fc5548987030e08e4018402d805a28a40ef8031864a1dba016c037052a041407b8067006200dc14a8067064a03dc20d804f155204cc06180cf0b7a00b2004c74d09d613a424e8009018100b6248802d17c20b4c00780b7050500c62de8ac508da027c30d8923125224ac54d8aa9130e04cc0908e510186033c47188570e9a00c41e786da809f24a44c2804f08dd019e07b810500ce2b14236861b0c2a24a42d88aa902d9019e07b8105083610540338aa90472279459284010ef62e24492892b1502261c1e38ad080cf24a44c28b89009f0f1c2d884b1072900de01b80b3023220a40ae806700ea013c210819b01ee188c0cf8d53076a24a45628aa90b5216c40a3816d8472023a027c0370166026c2de80b3006e013c209811902da3a44123888d036e36541824247848e2de40bc89dd1759091e414876d109e1fd434384ea809f02cc01b809b00ea066c07b8067033e228c494892b1552261c11c85b1009e3c120cfc037004a0464054c829064a02a20cdc0371d2604660338075006e02cc00084230136046407b87330c4212a41da88a30e1e248c0ce82888233009401b807503be04620b6c6071cfd046601b80b300ea000404d83250ede16f439f8739013e046208fcc8b041a2a346e1409b906a30b203ac037004a20ec4e28025006e026c03a8067023e228c494892b1552261c06787d30c42013c15885a9011e08e407580f11175047e0128037198a20ec59c861f04b60a4411589ae813700dc012809b015f20a459a409b806e104c04d80250fa602cc662807500ce106420f80af131605b4496811e82db02cc03380750826026c0128037198a106420f883b08e60d342de888d038a2fb4625834b097a29cc68b868903aa1142006c83b1672187c0068db2823f11bc2de8399076a17d2057c621024216f432c88fd111a175c1a68b0f029e054c350800f0f1a05d474481a50b3202bc13083c8813700dc0338425147a20a40128a5080eb00dc059860100e320d4331403780ce02cc01b809b00ea270c44388bd10c624b46f980711e3211b4451846b07320eac04f802508e60f4c1ea806d033e03cc0f58ec9094600bc061849080e3019c038803700ea270c4e08987136e25544318887013602cc2098421082a00942de819b01ee1c94090804f0266238c06180cf0b5216c42b08857006200cc1718f250a6901d604d803700e202cc07185bd00ea24ac4c38121042e193c08f819b03f2183c66540758166019c038803701c605b42de809b1be611b4451846b00ea0e641d5809f014e11cc1ea8247033f047c0cf819a848f03cc10b898b110e22f476481eb005e0aea10bc5a90b6225940a38eda814f03441f98691014d05b604d803700e2019c05984130842106c2de819b00eb038c07b8725162a04843b286c71316261403a895702da14d20cdc193111a047c5878b7902f2068208fc64f029e1932071c89b01ae0c5468688a0814f2c743b2409b806e01c403387230846026c4918929150626f415787670b621eac250880e8137) (ReplayFast.packedGroup 6 0xde43da404f80b600bc1db8007006e02d435786b9009e26e44e18887125a019c23788e3149e0f941fb840508021f6c09486e311fa37cc06182a080b700bc0038037016a016c03481e90eca019c3908089010d016e01783b7000e00dc05a87691372270c4dd8887125a2754247806708de3c641fb840111fa0de43da85b70b5a1f5c06180cf10ae063402d4087809e01a600386b90d5e00bc01b80b51372270c4a98887091e019c5278129019a030c0678857127216dc249404f806e001c01783b7006202d40f487650e261c9422b8067155224a4027846e80cf123c15d404f880a1c42019c4eb0ae607b2017c043000e00dc01780330bae04140658c290cbe20fc3214033805e01a40038043006200dc05a80330aba1de42b5804f0ed226e44e18953150224b406687e303a2030c36e81588067027c02180b50066013c3b489b9138626ec540892d13aa07444b685c10b02161c03387b108da11bc2098421084a101c202830d0eaa341414f406780861fac3da8407073212fa027c0430f661ebc0338852806702d42d480330ed2270c4e0892d130e074444c8560806716a405a86af0d721ebc01988991302262c540892d0fc607443df866a806702d42b0808f03a221444928929150226f43f186d70ec900be0348007008600c401b80f500ea021c04481330186033c248802f006601ac027814b02fa06744b4862f0a65013e021806b015a325c03a8087016a013c3b489b913862a0445e892d03a227a44b6808b0b8215743bc87eb0fc60fdc3e2408b93d202b464b80b50abe18bc29c81f30e3a105c33587c5180d013e021806b015a1abc35c87af0116157402740ad8e2e04a429a404f816a19ac4c781d113c624944968a81009e0fdc3f5408b8f5e1ae4357804300d601d4043808b0a6618bc314896880d702d44ad8955125a26dc035408b82be04a40e3866b131e18bc0e889e3124624b4459804f082e07ca044c0b51552221449489c100d5021e0828edc80eb02d44c58985125a26f4035c1d105d901a6018809f01661d340dc849d03ae053c0348dc1191636b40cc835a80d302cc018809f0e9a00941a486bd0bae12741e781a7019e030c0038043006e02d40f7806907420f742098b1f1be206942c080f70e4a0e6414289b9138626dc4dd89bd12a62a04431892d12aa2a0c4ea806d05ce119c200806b00ea25a40438779019a1ed4094837d16a901d60af86270f7602c4486406b816a1ae43d78c3d1a8d019e2038a8e809f02d44e189f70eca1f8c39087c48063001c01b80b50d8e1da44e188dd009e0ee4035827d0422221c0188eef019e009403a8bb480a71dec11240318062013c2de8b3d01663c3c26285d31c52079c7848c8a809f02cc01b80070086033c03a803100ce00dc0038043019e01d401880b300a6013c05a86c70ed227044c389c3125a26e44a981050cb2228c06686130826120c08f808b029e29cc594802b06be0f22029c5670b6230ac33b83a100a60f7203ac0b50d8e1da44e1892d110e087c5c4840104da363c11c404f833a02cc0218031000e00dc05a86c70ed227044c389c3125a013c033cb3d07423c3c029c60f111a174a027c6590b52172c2b085750c7500c60038037016a1b1c3b489c311ba00c402183b900d609f41088025176a033c0618007006e02d43638769138623740188043077201ac3408bef10ae250c00385b70b5a06342608052806300dc00380b50d8e1da44e1892d11ba221c0278031016a1b1c3b489c3125a221c07a821f00ce2e22027c3b500d6123c78d8f1904f60aec1fb840106ea23f2018c037000e00c402780b300cb20fc616405b92720aca027c037000e00c4323805b08ae02cc02783a1016d016e01b8007006202d43638769136e255403a8007006e02d43638769138603dc4318725036200c4003872501ee26dc4aa89b9006e02d402d80650aba057c2e0853712d6173449782b280cb26dc4aa89b91502254c01b8007016a021c03280cd0ef204a43f587e307ee12c421d40878ad6019203ac14b02fa01964b4805b8b0616142d24031816a1b1c3b489c1130e270c44385b1078e033c2d48e51011e08e40758a08805b06ec59e82d6800f001c01681bb0f3e02b4000800d816630b2003c025000d002629988050a69001e0598007005a002400087d28013001c0188b3d0fa6002419280891e161e44787800f098a2a343078c1300ca0e34336822b024d002600381df0fa5001e03a8031005a00dc0038001084a18cc07a800901820edc234892512462a04459895515062e74396816702d605a40068b390146033c03f88571c9214ca006c00101ea18cc41d84e9095e3b5429c400981ea18cc21283b517122b0c49289230186033c035805b150222cc541884d10ae2e740f8872d114a08b473083710365001e003800d000e0c9403a802d006e108c39980f71ace00241db8f19150e249449180c3019e015c02c8a811536255454182e7047e0a4c51083cb06d613a46d284af0e5a14d4316807e800f01d4018802d006e0ed404380e900d62e2455380c3019e249c49480f1108a001c44e8889111e04641a0833f02e603cc2ad814c8233001c464888f108a22fc444884d11be235c44e88bb054209cc0ae81191649057646b889d067a1dec0b98d0906ae1ad4360885b04e903a6616808101161a840744087876a)) (q (ReplayFast.packedGroup 6 0x8346d6820708b20e0c5a881d50c8900de1fb8401076a000c365806f11ae251413e827b192a33342d5824309622c944a188c10986138409580368013007401883b500061b2c0378001001a002401d882f154e11bc02980c3019e249c58c88d7088100ee004801d0062003401d8b3500a70ed400186cb00de2a9c23780cf01e2249c15d80548013013c00080b300620074006800300a620bc0048747024a2cf42aa8081025e01641014053801a00ec59a8009809e02cc00e803100061b2c037800100a610041fb806311fa0aec58684b501e221f444082f912aa251400481ab09c1018e06783b500061b2c0378797083e25d417c892701e2235c4ea82bb04fa1ed4461823280b320ec5f6403b907630e200ec00100f6000a000c01d000600040378ec9155224a46a980308003000c2dc8025003a00040068096800b001401d86da803b0164001800d016600742dc805d905e30a200ec00d009e010c00e83b500061b2c037802510762b7444088d704fa08440e24059809e010c00e83b500061b2c0378025019e10945b882f9124e03b40bf805591ae233c461827d1a120d64119401d801a013c00e8025107600940e2861f0456073a00ec04f008610940068025003a0c6402a846b009e010c06180cf016603d43198059084a24944918a81116625545418b9d03e21cb402e88bb10ae37d4453822d067e39840d9405d8c6603d400184b502de01fc2994059884a0d041cf879708d2248c4598a8303e22afc40587bb159d0156006804f004a0c64021801d00b20e7c02a4059809e010c0068025003a10041fb80cf01862c940ff88ba80ab18cc07a804f008610940598025001a000c3cb8055116e21844ea8a010e5a202c2d985ab0fae026435f87b480ab0dac0218633084a20ec0f881a903ae0544625834a806f046c112401d90762e4c6f5400d801a00940598031003a00dc02c86011b3a013c5878693036e06e40a7815106760b4c15c866f04762d1a029c6010d2500de018801d001a013c0de80590166180412f815318ea014a00ec031016600940068003003a00dc000842100aa24a445c846b06ce0f545ac86130b72014e059803f8c02094a01bc003001a00dc2dc80b30c0237f201bc059001a02cc30080030062007436281db0352014c3ec80030062007401b8025007d014e0188037084a033c061800300ba04c41e188bb055e224c4e188bd125a07ac0f88ddf0b1500fe100861e805f20cc58d400d80061b1405a800d005e00c43b489c3137623744ea80cf004a007403783b504f609f401f8bef192a090c15d88c3139e16ac3cc87b50eee014a01fc03100b202cc012802f009e0e8400186c5016a1da44dd801d076a16cc4e188dd00de09f413d80cf018625144db895513722a044a9800d0c8e115c57f820d01ca197c78785d70b0200fc0958063044a10046294063800622fc4628845096a092c056866a807f000c27080cd007e0632017c0b500061b1402780430ed2270c4968ddf0186033c0318bdf02fe363c01740639bbe000c02e83c3117600be23e8dda801b000c031804f0086016400680030d8a02d43b489c3125a10940178ddf08d616541fb8b2511fa030c06783c31b1e2f7a031c83f009101662dc8002809f16fc00140318092000a017c4250b4d009e31184211589008e1ff83f50037211c592866b091a034c3b24013813e214c0b64007823a281a001c01b002600c40038027005e000c0128022805f01ac013c01b005e001c01380378186033c1974027816600dc003802f003616f40a08031004a0c340098027009e039408e81230266003c1148bd5061a0bd2027c643061a1d542aa8557096e13142648347044e0f743338a6503b20aa40ad800e804f033c06183b711022aa444e89291bbe3c642378417080223f415b8164803702cc0128013005e00c40038037009e0c84659801b107a15bc59e8a8d08f22ce452281b903b6082c0eb83dd1916009c687404f8166004c0178037000e016401280130062019c0318007009e04cc07782bb00d2016e54480e2809f004c02d80b3009d01a6009802f076e0094018803708de0fdc20088fd1be6019e186876280c7004c059805b005e00c455489291e32104c0c98b3902d9016e2de802e80b320fc2de8c28809f015c0b64013809e00bc0188037000e02d400980f500d20f8c390863300c6016414289c3136e26ec4438955150627540338c11032206fc061812910ae0bc44a1863111f61e4c25d87bd13da10c4407401b8642016a009c04f006e006c06585d7000e021c39082851386221c0178031091e019c00980c3019e00940ed806d187e112a009c721050a26dc05a8013052e0094598401b806e001c02780870e420a144db89b9150200bc4e1888700ce2454044848f0062030c067802500da112c52283650502006a036c04f00620c8400382f111c600dc0438721050a26ec4ea89c310c600bc07b856f08f229141e782a500da0b8c217852b049d022639080b50f7226cc00987e307a61dec01280b3081d021e027806b805e00c4034c5bd0eba070202dc5bd1a55013e0178007006e016c0a5817d00d21ae4043804f01ea02240358133091e019c03180c3033a0f9442b86190ac1021e39082851386221c4968067090901a61db80b50ed2270c4dd8887125a2754033846f1e320fdc20087df11fa) (q (ReplayFast.packedGroup 6 0x7c016810500ca0124202806b013316f4037406b8c4a2e6421e4065805a044c2de80418b7201ba016c15b00d6007c0208065087a00b42028423076a119c4928923124e2a0454180cf0b6616ac11e80990296241c4b289770c6e0da2067cb3d01e630b4098876b02c6155a032c0490082056c032404982b60124096404182b601ac00f80cf080a1094089843d00820ed423389251246249c5408a83029208f42d985ab0132175c0a58965050d026636585ab0b66235c00f87050fd21fac5c687b90f7602645d18241192a1cbc26e89708293024416d40418226033c212801f080a01ac1d98f1b1246249c4958a9b11ae036c0a485bf087a3c2c0ab8057025e33342d6830b014600140208857053a03f456a4157822202fa0a4c5bf003e1c14067840500d63c6c4928a810fd61fa449388d70766044c21e8e330ef23c2c08880bf00ae33342d680988227033c212801f00d61c1410f40cf808616fc0a440798222019a035c11300d603040b0406b803e0144035842302b901ae06181310b7201440898b3d02b600dc07a80d300f2033c03581b7151a183c1c6845903120d1c2b1815682c303cc05b411382c203040894161803e014401b842502bb1c8c1264037818600da0adc0dd003d056627480bf098a152c787414d81da044e08980cf00a900060008526829300041d7414180020ef2073c00101cd04fe0008d42825b0004096413d8002179a085c001021504ee0008634827300045cd413780022e5209ac0010a9904ce0008f1082630004673412f80021352094c0011de5049e0008d8c824b00040c141238002235208fc0011cd1047600082be8233000476741118002044208bc001166504560008d508227000462b410f8002316a086c00118e1042600082ce81ef000465d40f580022b2a079c001022903c6000810c80ef000403b40ef800229da076c001064503ae000831081d300041964079800201e2048c0010121024e000809281bf000409a40d58002299a069c00114ad033e00088208187000418b40c180020cc205fc001027102de000813c8167000419340b180021d62056c001063d027e000832a812f0004199408b800228ba044c0010635021e0008116810b0004089407f800204da03dc00101bd01ce000810880d700040424067800204ea02ac001027d007e000801f00aa019c2dc8cb880cf007c02a80b500ce1c8c3b289c1130e01aa037c00101222b2a035c00105362b2c2dc80011afd01662dc800119710156000801f00aa0cac50284b91352043202ac055003e016403240678002016400f8311022600c40348a0500021b1405a87210ebe270c496801f00aa019c2df88a31329019e00084130b7e06d202cc00100aa019c2038059003e01ac1958d9080d71b14263406780020c4402a840700b2007c6c840598002007c02a8cb900c602d465d84230e460ed43638a7f08cd007e00f80550b72210402c80218002008202cc0010c4a041421280b519f2078c4c0898512fe0c4454089bd1506339c187872d067a1004117402186561dca00fc00100b20cac502801f17e2316200fc00100d6019c02c84b9140a0cac037801f185e359426d8160803f0004088801f004101be000806700b212e4502832b01ce1d64010c02100db29943d381d680d70004033805909722814072832b00aa1094673809100c6024c31987331aa6117449188b315362a0c71582e5016216dc5644067800201641958055084a101c0338c7118b61ccc319806b00da02fc03783b514ae12e2037c5b316d101b621281030e66303c319806d13e6255c146406d8196101c04a8d6f171a0e7c5b4406b8002024425c40678b7e000402a80590656339c20380cb084a0edc2348925150202544918a830c661cb42d682d101aa293c2c7815f0ba901660008055084a02d441f805900ce01ac362806d0e461d7c4e189b710c625545418c290c66040c0fa809d0e5a09fc64b8aed09a61e5c01c814904aa232c46f406d8002015441f805900ce01ac36280b5084a01a431987210ebe26e44db8a81150616ac406880f0f721eec3cb8ba30b662d7c4b28cb1056a11f410d80950bce175c6e9406b80020244039406780b2015441f80b5084a019a034c001062200da033cc290e4205ec78c406380020c440184059800201540658407107e109402c86630c6a19843918bb30c260b04492892303da1ee43dd8a811506159c04a8b5d101d016605a8055019616b4087405580020c9c1698963168d014e0638a4a80a300042a8404f808600ee2df8030806f000408b813c806300046c140298b7e00960008c5c803b000402183270b7e00360008093027d002635b86c3001239bc33540098d6e1b0c135400582fa052c2b0400391ee0d0c44788df000a05c2000c0030b7200940068001001202cc4178c2c8013002400e8031076a000c365806f084600dc07b87330052119c49189271536235c172827d052e0142014c01d0012000c3658031006e03dc0378423076a1ccc680824305760904059800d08fa20d430080291baa097a01bc001000600740378031076a002421180b30d96003459e80c3019e013c1d0859b0c1e00ec0728c8b029e191410a85d70042075c0dc8a2705aa1b3414b803708ce24944938a8111ae02546668350806f108c20083f7006e23b456a82df0576090447e403b967a) (ReplayFast.packedGroup 6 0xa42df87ff0216056a014c0dd008616f40598043005202cc00088330902010c00e8ba707060f341a3845f005f16fc031401d805e030400e80410b720092020c00100e600be02081170e4601440688765138626dc4968955150600bc03c85b909fa188421180490f5a119a03cc01d00f20004300807d01a6020c1df86bc810733440d2407d800201e43008117005e108c3918051008203443b289b7150625544e1892d076e119c2df8cc300930fcc1fe84230002286c5b2880f0f2e1e544688847128227a40248d44805f0074000802e80f3045c391805101a21d944e1892d003a000401784231e0500be02180e9005d0146028801d00f1014608b805101da0074046802480a303b400e8001005f16f4017404180fa0074028804080fb007402880f300022cf417780d302f2020c4f7407981da0422028c5bd00a2037400e8001051d014608b805101da023409840518b7e050200ec01d000201442dc80738182287a028c07d003b045c028801d00f200040398601166e0074028811701a20fbc3d6809c80f303440e587ad07dd014603c805101a2007408b83b707dd014600e811700a202361db806480e7045c391801d00e60344118407380e601e607680790c66043a03cc01d022e1c8c00686c500ca1d9c4db8a830f5a390a006c0ed001901ce00e8117076e019406e805080cb1b14151405180a218cc08b801d0e4610cc78c89231536024c0768065047e0b9c072806680cb024c0768291045201e2028c117003a1c8c2198f19125226f44918a83153622cc1db8a1b00ca390c406879700a101ae06b89a280a3045c391801d08660a8c14586b90cd62164472825505ce0b8407c83df0549007600080e914de045c00e810b00a1019607e8c42803b06ec08b801d01a2010c39184330002019431981030eca02741c08aed138626dc3c98797117a218c54181f30ab2070c40681670f86095446589e280cb00044198c7d0281013e1cc8129027901260af8602807b0b2c06d82228073051407d402d829e04f200fc0930186002405880730452287409a83850795002604980c300cd00060008009029605f400f803d0092108c016873301b60324027892315362a0c54b88bb0072023a027c1550003002400f8049005a1ccc3828001124624a44aa89bd153206742f681328003057401e801f080a0124211846700021c141db80d3009e2a640608054809f165401e8049084600b4399801f080a1c144dc89b715022a0c2d5808c8003007c0248705000224a44de8a9900f9000602780930012007c01e8049084600b439984050e0a119c03e85950eca270c4db8863150600044238005007318b46424009803e00f40248423005a1ccc20287050072044c03580651502036c06487e90fd61ee43de80cf1246249c4948a9b11ae2a5c13888571c6a16543c08009173e09da067c01f007a101402481130846033a032c065022501ae089802d0072007c01e804908461ccc2028705073628ac4928923124e24a45408a9b11ae036c06487e9152e2d143dc8a4b10ae0394004806b1a0d044e016803d0092108c00f84050e0a055c540816102c6248c541811282c7007c01c81570e0a00f42028a810fd2036c0b087bd00920324016842308ce165459288bb020200b401e804908461ccc00f84050e0a303c5c64161803e1c1401e840502ae2a043f5802d0092108c399815d124624a454189bd153204cc71987790c662d7a0aec01f007a012420282cc82af007c01e80490846101438289251372119c54c80c1076e034c02a4155803e00f40248423080a033a089cb8d045e18b4396407d8182003201cc01f007a012421184050e0a00e40328a810fd21fac3de807d019e007c01e80490192108c016873312462a6c54b877b04e101f600f803d080a00e40248423005a1ccc1cd8a2b0482248c4938a9b11ae2d1417080e5057a02fc02b827480cb007c01e80490846101449280ce8073007c01e8049084600b439984050e0a024c027806511ce2a043f487eb0f721ef406d80bf001a03940608aed0eca270c4db8863125a25542698467057a165410988470072094433585390efe18b465840658126007c01e8049084600b439984050e0a23ac49289b908ce2a641cc80c102260a4c0728788809f024c00f803d0092108c0168733080a1c1400680bf018203943b28aed13860dbc4084049809202b4027810c8093045c024801f0e0a00f405e8a70809f16fc024c01f007a101402781050b7a01940488085009202b40334049809e01240168721050a007c382803d080a04144dc8a810fd61fa44e1892d076a16a4233841f16fd013e02780ad0061013e016803d003e012420283b5107e1b1c1d680dd185901260618030807b06ec024801f02ae00b43908285009e032406d89c311ba010c03e817d02960ee4363803c80fb01f4027802d0e42055c00f82851376010c36383b90b5a270c46e89b915021c143f489b3171a1ef40aa818f0eb501f6016804f003e10241fc872102ae0a144db8a83138623744dc8a8111ce010c36385ad02ba01f4002842f108d0576021815707721a0400f8409058a036c13b82410431056e0448030809f02240274157808616fc096c0e90019044e049806681f703ec29b40cf876a119a024c0971aed00b601685b9009101ae02b826680cb18942128aa48093)))) (q (q (ReplayFast.packedGroup 6 0x191c32f8081012200ca026c065138624b402a40478002024442480d4803300040108035076a011c0368c2d105e02d436380651372270c4db895311ba218c496895500e20064233804d01ca0b7405f805715090136000804700da30b44178021006a01c403289c3125a0ed436389b912a6237443189b712aa0064233841300f210541668a81016a191c0264079800203cc0c9812f017d006600080710d0230b441780b5004201e403e80bf00ae04bc124827d014611f400c8a4a80fb000401080e501e206c4008847d126e25044bd8a4b028a14d429b858d098218e42e186650aba01ee24980cc80f30004616864701e602fc0978193036e183c40d81db14d2168462840718002191c22b8085017e082c0db812e80db000402380350042000c02a8925124624a45408a9b137a0194417809f015a30a4331840501b6108408185d717a501566a9896f01d5011e0108035000601062038b89125226f403280dd013d00d600080210006030406180ed080a00d402380550af2010422781b90c8e2eb4787404180aa0e6401084210082119a02ac00101260694594815318ea197c1ee85a11d0d011e00180c1008200e401083b7006a000c0768405018202d406182cd08ce105414289b912a62a04023404d9e1e197c2c085d705d61fa43f585370b9a2dd2023c0010c8e024c787865f09d616042eb848305d6033201cc021000603b40608047018500d6001800581ba03b2001c003000a16fc084402d80020b1c0a780f0800b0094001c001007220ac41780b50042000c21080050d8a1d7c4e189b71376218c496895513aa3c6401683b508ce0fdc200810f02060c7457681bf03622744132402d8002008401c882f0006108400286c5105602d43af89c3125a3c640698863021e040c2698aed00e208fc03c4005800200e44178021000610844158285138624b478c809100a9000e0008039105620bc05a802100621b143af89c3125a000c4b78001007220bc0108003006200144154003800200c401c882f1056008401b806d000600b40184003800200e4417882b004200d406e8bb3125226f40328003001900d60008021007220ac41780b500621b143af89c3125a2e2c01a85bf021d00e601c80498002041c3314003804210843628767138624b478c8863117a34dc12e8ddf08d60fd408781030b56000c0e481ea807300e400086470cc100e63b9802100920ed402686cb016a1d7c4e189b710c624b44aa85b3171601ec01c842108ce30a4081831d037e06c4258856080f7008405a86cb017a1d7a01cc02100920134002c069016a1b2c3af89c3125a2e2c2d989b712aa26e44a98b890592074423e8877000a16ac2b0862902be00e4066811b00f500162d5800480931dcc0108049084202d43b289c3125a2ecc78c8c290206008405a87651386218c17282e7047e034c496807100f330342334071852e2faa036c405016a1b143af89b712aa270c49689b915022a2c02281d11bbe105c47e85ab000a1fac5ba826f01fe06fa024c049009900b62df802d027a08a40364035816a0084362875f136e25544e1892d117a26e45408a41080e032c6b787eb0fd21dec2df807108d20e7c03c81ad0f82074c06c80c712ba18bc01a40798272039418e81bf16e901c620b841d04da036406381391c7622ec07281d3096a079429c404d809a00c43b98001004201944e1892d17661952032c0b515c9013608b800d0ee60084023c4210499010649489bd0509007e049801f044e288417a8066804300840008196804300043ae80430042191c660402180021d7401080970ee5008602185bf004100a60008040804302d409686c70ebe270c4db88dd12aa011c0008021020606fc02183b90d0200a43ae86610c2631d401c827f0a72159c2b984af09ce015c2d68ccd1b11011e000875d0083111c0448b7a8053000469440218002013200ec0d114e1000601085b9003a000402080210b7a33440128091023a02fa00ec0470042007401483b501c20194310870e80cb00842dc80410131011e01085b90082021402380ad00ca02440334047808202140108029003a0004023806519a202440378c990a4606840d28151163e264c1e4859910ca0e1433e40658b7a0082020c0210b72007401480210082354c4918a83153622cc03284250c4a0ed417e85b10b7a16a40a38561112e01c430687330a821e5c6a74071827e048a020c021003a0104102806280cb00840708021005200741da82fc808300840148425003a0dcc451402180020084020809b003a00a41da807100ca01c402080010042180404285bf19a201cc0a981510d1501ce0d08af501dd01c60208001004218040ed81b7025e197c0fe80be808300040108601008201c2028c09f0fea2c3c3448b4680830144391804080a30004010860100e20144014801d084a034410f40518002008430080e7161d00860008051106a03740104063815a1dca028c06301ba0142031c047003a00a41da806480a3007401486c700a201a457889c311ba018c1da825900e608fc13d8057023d01ce075808506020aa4077807e80c716fc0234051808e007401483b5084a019410f80d101d601262df810c808f011c06e8062808f007402380288083007401484250d8e0ed44ec4029808616f400080291066010c6608c790bf230aa014c0010086) (ReplayFast.packedGroup 6 0x1d944dc8a810fd61de43bd89c3125a0b3404a801b12a6002400f809101b616a43a683cf164a0bac49a807a803b000400280110012007c0488457010a006c00981dd14e62ca40d0817502720f241af8b0f03ae15cc0db8a548037037400340098022001c06880151316261449689bd1bbe01143b282ed0d22211c24683f31bb5001e002801f01220024003801900060044002800f002a040c2108027131626141cc83b510c626f40768bbe800f000c008801f003a008400389c3138224b44c38df302420bca003c00300221c940f4806b0ece0484357898b125a09746f980071c32006a010c0050122047a00ec011002a262c4c2892d137a0074007c0050275002600880050002007c04880090042004c07b8a73165206841e4817503f2075c1af81f7036e0774007849f0055008600880750029002600280030022007c048840700120084090811f00b6369a010c011016a007c4c58985125a26f45c58a3f000a03b4048807e8013004420380b5002a26044c28a81137a1fac00487af0ebd00260088003080e02d400a898115021fac3bd8095131624b4520871d0e2e00243358469073e0f844234013800a054c009401f8b72000a00ec00716c500660028cd10032004c0d04019800a054c2b18cd116f201ca00acedd0005004e0028001029e3a440788a3a80230014021400b800220a402840078e4a01ac3b38df30d5e008a002c5bd000700040028003105e31ba002c003000a010c00580070e4a03cc0088013066e02da009c00b0006001c39280f3000a034c05f40118002001400180070e4a00440058647008601bc0098407024a3c3a009c00b0006001c3928005008603dc1da8011016a29c402489c308262042003c00701ba0004002800b0c8e115c04283a10419002e00280430006002c3928421002200542028013076a0cdc2338929137a00740984013800a000c00587250022005406e801300020014001800b0e4a00440218015080a190c21082091372270c4738a81125a119c16683ab00321a8c7194019816a02944628847053200f200ac00300161c94002810f01da010c00c8149000202d4002800300161c9408780ed0d8e010c1da864308421c6438f8a711372270c4dd89531502237449689d508ce16cc1fb8401002a04ac3bb85ab0f6a0ad432f89d10bae09ec06687e300c2173c055821c802b1c640528c63118a005200cc0b50d8e0ed45c580cb080e24944938a8111ae1fac04a877b014a343446280150486008200ac27b04ee0054112400b800200cc00280430016001c0688003080a00641da801f008e0cd44dc89c3150224b423380091c660604325401f80020064363800500860ed4003840501a2000c38982091372270c540823d11ba24b423384130012190c043804080131c5c24680088033000400380050086101400580d1000600dc0618717006208244dc89c3150224b402785b308ce105c004848d0b5638cc3a7814b1e19002e06e80078276001600080050006001c3928713022a03cc628864701e616fc26284c9017e04bc05c8f16800f001400385bf00e1001e06e8001000a191c22b80850416000c389806901d6294c7388306800b00040018005000e1d7401487251851001e0008003000e190c00287130b7e04c432f83dd098a174c06f8c50800f0004003800b1e36006420280328033000c392802e8017000c39280070d8e24a44de80c5005d001e00080050006001c3928643029a002c202803e8017000c0038725000a053406886e901260562004c001082e2794136877b0d761faa003c0c3007500160008003000a1d7433c8028800b002436383b9000a354c49388d70d0224a44de802101c5001600080030012001432187130016104c06e80870aaa03ac00380190405002e0018009000a15ec49388d701ba000c389808707721b1c075800b04f608fc05082a90b7e04bc09b400b80ae019a002c3b90e3a00141ff801f083a09b4290848d0016270c39d81cd0042017c0c5401f843e15ec18a89231166007a002c3b90d8e3c6c4928923124e24a452088b3113a26f400581e90ed2123400f826d0286068c010805f0009007e00f802181b2014a00fc0ff02ce16dc2d68cc903e5002606e80090b7e03b4098400981ba00040018725030a0024008c0010065002600083b700061c94061871d0196101c2df801f00121ddc04a89f713e216b42db88b1125a275423487b5083a2f0c3cc8143138e074c0d78906801316fc0498407019602d41db872501861c7438b83e5091a243c49b88bf001209b423489251246254c54088b31ade0364033849301ca03342948d028013101c06583b70ef6050c00487eb016227dc008822106b90066000874b0fdd00160e981e10329000e00080330002001401a86470032000c2df802d0742068408e8073024e0f72002c001006a191c002882f0cc1001600c80210006001436583b50196101c05a80651372270c54088dd125a02543f487eb08ce0f6c3bd8039066e0b3459288c101b2031c45d82251e0d012600080f501de01dc26b403981ba03aa01ac00100420064001803500720ed4024809f015a10142108467124a248c11e8a9b01b62ec4081805c809300e4010804d000501062aa80bf00ae03bc13d80bb009500d602080048033000400c80339056012200cc001004200d400c809100da)) (q (ReplayFast.packedGroup 4 0x1e000800300220014003800b001204140bb81471052022c00b80630c46354c0818421124616a44598a9b0a8238ac5648d56801300040088007001200544c5892d001e1014414808b002e354c031400f802200544c5892d001e2d8c009400f800e007c0568117001e009200ac0150027001400f80910016004c0d08f13017d005e002801f0122002c00c400f80220ed452f801480170374004c003000e00242eb810501c2002a004c003000e01640088001000e00544c5892d0012003c6a980a9002200140018015131622f43118e2b03520a0a004c001000e027c65a80030022188c00a898b117a00242108d79130a255c081827f1d4e24b443189811502101c04a846907560e7c59288e110a20a9439882e90d3e14e2004c001002a262c4968007015e00445c58016800f0014001801f0122001c08280e10032000c003814702ee00242d489648013004400481e9138624b46ef804511fa23442324009800a0044001800701c2175c00f809103b62c3c0d4814f0026188c0048e2b117222cc4de897f042e07a2004c0eb0162019a003c005003e0244004801b0032004400e8725000e03443b289c3125a218c46e89b9150210143f580c9059a1dec01083b50d8e119c20a82710486040475e8276804300440018005000e101400e872501a2) (q (ReplayFast.packedGroup 3 0x7c00240018002006400f801d017d000600580031316261449689bd0042006c00080ed000e009c009800f0732165410780150056009403340078006262c4968985137a00a4000c021005e008c0138009000e0002001c00b003e0044014800301c6270c49680170019004606e801f003a00b42744007814e0042002c005000e01ba017c0450021000e10b8002805b0014003813e805700140944029800a001c08c40279be60042012c0070221008e5b180108043354c008401d800a024200dc00501a50006000808a8033001c04340179146004200ac3f50021004e2358010801f11b4008400b88420042004c4050021) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok699673 : (runProg 6 (evenMask 217) (s699673,get4 s699673 0) p699673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  intro h6 h16 h24 h40 h44 h60 h64 h80 h94 h104 h109 h116 h118
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u70 := (R u6 Z247 6)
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
  have good : Claims4 f s699673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3229,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z768,Z3885,Z768,Z768⟩,Z1513,Z2371⟩,⟨⟨Z177,Z3394,Z177,Z177⟩,Z1017,(R (R Z1658 u80 80) u94 94),(R u49 Z2530 49)⟩,⟨⟨Z319,Z3564,Z319,Z319⟩,Z1195,Z1901,Z2747⟩,⟨⟨Z555,Z3759,Z555,Z555⟩,Z1366,Z2170,Z2964⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3260,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z906 u17 17),Z3916,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1561,Z2390⟩,⟨⟨Z193,Z3437,Z193,Z193⟩,(R Z1063 u17 17),Z1754,Z2600⟩,⟨⟨Z344,Z3613,Z344,Z344⟩,Z1238,(R (R (R Z1976 u70 70) u104 104) u118 118),Z2795⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3783,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1402,(R u105 Z2211 105),(R (R Z3048 u121 121) u124 124)⟩⟩,⟨⟨⟨Z113,(R Z3313 u124 124),Z113,Z113⟩,Z941,Z1585,Z2415⟩,⟨⟨(R u6 Z250 6),Z3493,(R u6 Z250 6),(R u6 Z250 6)⟩,Z1104,(R Z1789 u33 33),(R u60 Z2643 60)⟩,⟨⟨Z459,Z3649,Z459,Z459⟩,(R u25 Z1261 25),Z2016,Z2820⟩,⟨⟨(R (R Z669 u73 73) u109 109),Z3831,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,Z1431,(R u44 Z2245 44),Z3115⟩⟩,⟨⟨⟨Z151,Z3337,Z151,Z151⟩,Z979,Z1606,(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨⟨(R u6 Z270 6),Z3522,(R u6 Z270 6),(R u6 Z270 6)⟩,(R Z1170 u24 24),(R Z1841 u40 40),(R u49 Z2700 49)⟩,⟨⟨(R Z509 u73 73),Z3701,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u89 Z1317 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z736,Z3868,Z736,Z736⟩,(R u25 Z1466 25),Z2339,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3233 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z3897,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1518,Z2375⟩,⟨⟨Z181,Z3412,Z181,Z181⟩,Z1027,Z1725,(R u113 Z2557 113)⟩,⟨⟨Z329,Z3577,Z329,Z329⟩,Z1199,(R (R Z1923 u97 97) u109 109),Z2751⟩,⟨⟨(R Z562 u73 73),Z3763,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1371 89),(R u44 (R u41 Z2174 41) 44),Z2990⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3292,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,Z1568,Z2397⟩,⟨⟨(R u6 (R u1 Z200 1) 6),Z3447,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,Z1071,(R Z1761 u97 97),(R u113 Z2615 113)⟩,⟨⟨Z348,Z3617,Z348,Z348⟩,Z1242,Z1991,Z2802⟩,⟨⟨Z618,Z3803,Z618,Z618⟩,Z1406,(R u60 (R u44 Z2229 44) 60),(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3319,(R u65 Z118 65),(R u65 Z118 65)⟩,Z945,Z1589,Z2425⟩,⟨⟨(R u6 Z257 6),Z3500,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1115 6),Z1798,Z2647⟩,⟨⟨(R Z481 u9 9),Z3663,(R Z481 u9 9),(R Z481 u9 9)⟩,(R u89 Z1277 89),Z2020,Z2827⟩,⟨⟨(R u6 Z679 6),Z3853,(R u6 Z679 6),(R u6 Z679 6)⟩,(R Z1442 u124 124),(R u41 Z2283 41),Z3135⟩⟩,⟨⟨⟨Z155,Z3347,Z155,Z155⟩,(R Z984 u81 81),(R (R Z1629 u16 16) u64 64),(R u49 Z2495 49)⟩,⟨⟨Z303,Z3536,Z303,Z303⟩,Z1174,(R (R (R Z1869 u104 104) u108 108) u116 116),(R u113 Z2720 113)⟩,⟨⟨Z518,Z3725,Z518,Z518⟩,(R Z1340 u94 94),(R u44 (R u41 Z2118 41) 44),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z744,Z3872,Z744,Z744⟩,(R u89 Z1486 89),Z2343,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3238,Z35,Z35⟩,⟨Z883,Z3903,Z883,Z883⟩,Z1525,(R Z2380 u109 109)⟩,⟨⟨Z185,Z3425,Z185,Z185⟩,(R Z1038 u116 116),(R Z1734 u33 33),(R u49 Z2578 49)⟩,⟨⟨Z333,Z3595,Z333,Z333⟩,Z1230,(R u6 Z1934 6),Z2759⟩,⟨⟨(R u44 Z575 44),Z3769,(R u44 Z575 44),(R u44 Z575 44)⟩,(R u89 Z1381 89),(R u41 Z2183 41),Z2999⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3299,(R u1 Z91 1),(R u1 Z91 1)⟩,Z925,Z1572,Z2401⟩,⟨⟨(R u65 Z231 65),Z3458,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1078,Z1770,Z2634⟩,⟨⟨(R u6 Z354 6),Z3632,(R u6 Z354 6),(R u6 Z354 6)⟩,Z1246,(R Z1998 u40 40),Z2806⟩,⟨⟨Z634,Z3814,Z634,Z634⟩,(R u60 Z1410 60),(R u60 (R u44 Z2235 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3324,(R u65 Z128 65),(R u65 Z128 65)⟩,Z955,Z1596,(R Z2429 u109 109)⟩,⟨⟨(R u6 Z261 6),Z3506,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1144 u70 70) u118 118),Z1808,(R u49 Z2686 49)⟩,⟨⟨Z497,Z3670,Z497,Z497⟩,(R u25 Z1290 25),(R Z2025 u104 104),Z2831⟩,⟨⟨(R u6 Z691 6),Z3857,(R u6 Z691 6),(R u6 Z691 6)⟩,(R u25 Z1448 25),(R u41 Z2294 41),(R (R Z3157 u109 109) u121 121)⟩⟩,⟨⟨⟨Z161,Z3359,Z161,Z161⟩,Z998,Z1637,(R u113 Z2511 113)⟩,⟨⟨Z307,Z3542,Z307,Z307⟩,Z1184,Z1874,(R Z2731 u118 118)⟩,⟨⟨(R Z536 u9 9),Z3735,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1344 25),(R u41 Z2127 41),(R (R Z2890 u104 104) u118 118)⟩,⟨⟨(R Z748 u16 16),Z3876,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1497 u94 94),Z2348,(R (R Z3208 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3245,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3909,Z897,Z897⟩,Z1557,Z2386⟩,⟨⟨Z189,Z3432,Z189,Z189⟩,Z1044,Z1750,(R u49 Z2588 49)⟩,⟨⟨Z340,Z3608,Z340,Z340⟩,Z1234,Z1955,Z2791⟩,⟨⟨Z594,Z3776,Z594,Z594⟩,Z1394,(R u105 Z2207 105),(R Z3025 u57 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3306,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z932 u81 81),Z1581,Z2405⟩,⟨⟨(R u65 Z238 65),Z3464,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1094 u81 81),Z1774,(R u60 Z2639 60)⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z3641,(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,Z1250,(R Z2002 u40 40),Z2816⟩,⟨⟨Z647,Z3827,Z647,Z647⟩,(R u60 Z1414 60),(R u60 (R u44 Z2240 44) 60),Z3107⟩⟩,⟨⟨⟨Z146,Z3328,Z146,Z146⟩,Z967,Z1601,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R u6 Z265 6),Z3512,(R u6 Z265 6),(R u6 Z265 6)⟩,Z1148,(R Z1817 u97 97),(R u49 Z2693 49)⟩,⟨⟨Z501,Z3686,Z501,Z501⟩,(R u25 Z1297 25),Z2029,Z2835⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z3862,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,(R u25 Z1458 25),Z2331,Z3167⟩⟩,⟨⟨⟨Z173,Z3380,Z173,Z173⟩,(R Z1012 u24 24),(R (R Z1653 u80 80) u94 94),(R u49 Z2526 49)⟩,⟨⟨Z314,Z3557,Z314,Z314⟩,Z1188,(R Z1894 u33 33),Z2742⟩,⟨⟨Z545,Z3753,Z545,Z545⟩,(R u25 Z1354 25),(R u105 Z2151 105),(R u60 Z2958 60)⟩,⟨⟨Z762,Z3880,Z762,Z762⟩,Z1509,Z2367,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3230,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z769,Z3886,Z769,Z769⟩,Z1514,Z2372⟩,⟨⟨Z178,Z3395,Z178,Z178⟩,Z1018,Z1712,(R u49 Z2531 49)⟩,⟨⟨Z320,Z3569,Z320,Z320⟩,Z1196,Z1907,Z2748⟩,⟨⟨Z556,Z3760,Z556,Z556⟩,(R u89 Z1368 89),(R u44 (R u41 Z2171 41) 44),Z2965⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3261,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z907 u17 17),Z1562,Z2391⟩,⟨⟨Z194,Z3439,Z194,Z194⟩,(R Z1065 u17 17),Z1755,(R u113 Z2612 113)⟩,⟨⟨Z345,Z3614,Z345,Z345⟩,Z1239,Z1977,Z2796⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3787,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u60 Z1403 60),(R u105 Z2212 105),(R (R Z3049 u121 121) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3315 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z942,Z1586,Z2416⟩,⟨⟨(R u6 Z251 6),Z3495,(R u6 Z251 6),(R u6 Z251 6)⟩,(R u6 Z1105 6),(R Z1791 u33 33),Z2644⟩,⟨⟨Z471,Z3651,Z471,Z471⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2017,Z2821⟩,⟨⟨(R (R Z670 u73 73) u109 109),Z3832,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,Z1432,(R u41 Z2277 41),(R Z3130 u57 57)⟩⟩,⟨⟨⟨Z152,Z3339,Z152,Z152⟩,Z980,Z1607,(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨⟨(R u6 Z272 6),Z3524,(R u6 Z272 6),(R u6 Z272 6)⟩,(R Z1171 u24 24),Z1848,Z2705⟩,⟨⟨(R Z510 u73 73),Z3703,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u89 Z1322 89),(R u105 Z2101 105),(R (R Z2863 u24 24) u40 40)⟩,⟨⟨Z739,Z3869,Z739,Z739⟩,Z1471,Z2340,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3234 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z3898,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1519,(R Z2376 u109 109)⟩,⟨⟨Z182,Z3417,Z182,Z182⟩,Z1029,Z1728,(R u113 Z2558 113)⟩,⟨⟨Z330,Z3578,Z330,Z330⟩,Z1200,Z1924,Z2752⟩,⟨⟨(R Z564 u73 73),Z3764,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1378 89),(R u44 Z2177 44),Z2991⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3293,(R Z87 u70 70),(R Z87 u70 70)⟩,Z922,Z1569,Z2398⟩,⟨⟨(R u6 (R u1 Z201 1) 6),Z3449,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,Z1072,(R Z1762 u97 97),(R u113 Z2617 113)⟩,⟨⟨Z349,Z3618,Z349,Z349⟩,Z1243,Z1994,Z2803⟩,⟨⟨Z620,Z3806,Z620,Z620⟩,(R u60 Z1407 60),(R u60 (R u44 Z2231 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3320,(R u65 Z125 65),(R u65 Z125 65)⟩,Z946,Z1593,Z2426⟩,⟨⟨(R u6 Z258 6),Z3501,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1117 u24 24),Z1799,(R u60 Z2648 60)⟩,⟨⟨(R Z483 u9 9),Z3665,(R Z483 u9 9),(R Z483 u9 9)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2021,Z2828⟩,⟨⟨(R u6 Z680 6),Z3854,(R u6 Z680 6),(R u6 Z680 6)⟩,(R Z1443 u124 124),(R u41 Z2287 41),Z3146⟩⟩,⟨⟨⟨Z158,Z3351,Z158,Z158⟩,(R Z986 u81 81),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z304,Z3538,Z304,Z304⟩,Z1176,(R (R (R Z1870 u104 104) u108 108) u116 116),(R u113 Z2724 113)⟩,⟨⟨Z519,Z3726,Z519,Z519⟩,Z1341,(R u44 (R u41 Z2119 41) 44),Z2875⟩,⟨⟨(R Z745 u16 16),Z3873,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u89 Z1490 89),Z2344,(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3239,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3904,Z894,Z894⟩,Z1553,Z2382⟩,⟨⟨Z186,Z3427,Z186,Z186⟩,(R Z1040 u116 116),(R Z1736 u33 33),(R u49 Z2579 49)⟩,⟨⟨Z334,Z3598,Z334,Z334⟩,Z1231,(R u6 Z1942 6),Z2787⟩,⟨⟨(R u44 Z580 44),Z3771,(R u44 Z580 44),(R u44 Z580 44)⟩,(R u89 Z1382 89),(R u41 Z2184 41),(R u60 Z3004 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3300,(R u1 Z92 1),(R u1 Z92 1)⟩,Z926,Z1573,Z2402⟩,⟨⟨(R u65 Z232 65),Z3460,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1082,Z1771,Z2635⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3633,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1247,(R Z1999 u40 40),Z2807⟩,⟨⟨(R Z643 u9 9),Z3821,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1411,(R u60 (R u44 Z2237 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3325,(R u65 Z130 65),(R u65 Z130 65)⟩,Z956,Z1597,(R Z2430 u109 109)⟩,⟨⟨(R u6 Z262 6),Z3508,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R (R Z1145 u70 70) u94 94) u118 118),Z1809,(R u49 Z2687 49)⟩,⟨⟨Z498,Z3672,Z498,Z498⟩,(R u25 Z1293 25),(R Z2026 u104 104),Z2832⟩,⟨⟨(R Z694 u16 16),Z3859,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u25 Z1452 25),(R u41 Z2295 41),Z3158⟩⟩,⟨⟨⟨Z163,Z3372,Z163,Z163⟩,Z999,Z1639,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z308,Z3543,Z308,Z308⟩,Z1185,Z1875,Z2736⟩,⟨⟨(R Z538 u9 9),Z3738,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1345 25),(R u105 Z2148 105),(R (R (R Z2892 u104 104) u116 116) u118 118)⟩,⟨⟨(R Z749 u16 16),Z3877,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1502,Z2349,(R (R Z3209 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3246,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3910,Z898,Z898⟩,Z1558,Z2387⟩,⟨⟨Z190,Z3433,Z190,Z190⟩,Z1045,Z1751,(R u49 Z2589 49)⟩,⟨⟨Z341,Z3609,Z341,Z341⟩,Z1235,(R (R Z1972 u70 70) u104 104),Z2792⟩,⟨⟨Z599,Z3778,Z599,Z599⟩,Z1399,(R u105 Z2208 105),Z3042⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3310,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z933 u81 81),Z1582,Z2408⟩,⟨⟨(R u65 Z239 65),Z3465,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1095,Z1782,Z2640⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3644,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,Z1252,Z2003,Z2817⟩,⟨⟨Z652,Z3828,Z652,Z652⟩,Z1425,(R u44 Z2241 44),Z3108⟩⟩,⟨⟨⟨Z147,Z3331,Z147,Z147⟩,Z968,Z1602,Z2464⟩,⟨⟨(R u6 Z266 6),Z3514,(R u6 Z266 6),(R u6 Z266 6)⟩,Z1160,Z1818,(R u49 Z2694 49)⟩,⟨⟨Z502,Z3688,Z502,Z502⟩,(R u25 Z1298 25),(R u41 Z2085 41),Z2839⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),Z3864,(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,(R u25 Z1460 25),Z2332,Z3168⟩⟩,⟨⟨⟨Z174,Z3384,Z174,Z174⟩,(R Z1014 u24 24),(R Z1654 u94 94),(R u49 Z2527 49)⟩,⟨⟨Z315,Z3559,Z315,Z315⟩,Z1189,(R Z1896 u33 33),Z2743⟩,⟨⟨Z546,Z3755,Z546,Z546⟩,(R u25 Z1355 25),(R u105 Z2152 105),(R u60 Z2959 60)⟩,⟨⟨Z763,Z3881,Z763,Z763⟩,Z1510,Z2368,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3231,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z771 u80 80),Z3893,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1515,Z2373⟩,⟨⟨Z179,Z3397,Z179,Z179⟩,Z1021,Z1723,Z2548⟩,⟨⟨Z326,Z3570,Z326,Z326⟩,Z1197,Z1913,Z2749⟩,⟨⟨Z557,Z3761,Z557,Z557⟩,(R u89 Z1369 89),(R u44 (R u41 Z2172 41) 44),(R Z2971 u57 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3262,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z908 u17 17),Z1563,Z2392⟩,⟨⟨(R u6 (R u1 Z195 1) 6),Z3445,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,(R Z1067 u17 17),Z1756,(R u113 Z2613 113)⟩,⟨⟨Z346,Z3615,Z346,Z346⟩,Z1240,Z1988,Z2797⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3792,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u60 Z1404 60),(R Z2221 u108 108),(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3317,(R u65 Z116 65),(R u65 Z116 65)⟩,Z943,Z1587,Z2417⟩,⟨⟨(R u6 Z255 6),Z3496,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1112 6),Z1796,(R u60 Z2645 60)⟩,⟨⟨Z475,Z3654,Z475,Z475⟩,(R u89 Z1272 89),Z2018,Z2822⟩,⟨⟨Z671,Z3842,Z671,Z671⟩,Z1434,(R u41 Z2281 41),(R Z3131 u57 57)⟩⟩,⟨⟨⟨Z153,Z3343,Z153,Z153⟩,Z981,(R (R Z1627 u16 16) u24 24),(R u49 Z2490 49)⟩,⟨⟨Z300,Z3525,Z300,Z300⟩,(R Z1172 u24 24),(R (R (R Z1865 u104 104) u108 108) u116 116),(R u113 Z2718 113)⟩,⟨⟨Z512,Z3704,Z512,Z512⟩,(R u89 Z1323 89),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z740,Z3870,Z740,Z740⟩,(R u89 Z1484 89),Z2341,(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3235 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z775 u80 80),Z3901,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1520,(R Z2378 u109 109)⟩,⟨⟨Z183,Z3418,Z183,Z183⟩,Z1036,Z1731,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z331,Z3589,Z331,Z331⟩,Z1228,(R u6 Z1931 6),Z2754⟩,⟨⟨Z565,Z3765,Z565,Z565⟩,(R u89 Z1379 89),(R u41 Z2181 41),Z2992⟩⟩,⟨⟨⟨Z88,Z3294,Z88,Z88⟩,Z923,Z1570,Z2399⟩,⟨⟨(R u1 Z211 1),Z3452,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,(R Z1763 u97 97),(R Z2626 u116 116)⟩,⟨⟨Z352,Z3619,Z352,Z352⟩,Z1244,Z1996,Z2804⟩,⟨⟨Z621,Z3810,Z621,Z621⟩,Z1408,(R u60 (R u44 Z2233 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3321,(R u65 Z126 65),(R u65 Z126 65)⟩,Z953,Z1594,Z2427⟩,⟨⟨(R u6 Z259 6),Z3503,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1122,Z1800,Z2681⟩,⟨⟨(R Z484 u9 9),Z3666,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1288,Z2022,Z2829⟩,⟨⟨(R u6 Z688 6),Z3855,(R u6 Z688 6),(R u6 Z688 6)⟩,(R Z1444 u124 124),(R u41 Z2288 41),(R (R Z3154 u109 109) u121 121)⟩⟩,⟨⟨⟨Z159,Z3352,Z159,Z159⟩,(R Z988 u81 81),(R (R (R Z1631 u16 16) u24 24) u64 64),(R u113 Z2506 113)⟩,⟨⟨Z305,Z3539,Z305,Z305⟩,Z1177,Z1871,(R u113 Z2725 113)⟩,⟨⟨Z529,Z3732,Z529,Z529⟩,(R u25 Z1342 25),(R u44 (R u41 Z2120 41) 44),(R (R (R Z2887 u104 104) u116 116) u118 118)⟩,⟨⟨(R Z746 u16 16),Z3874,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u89 Z1491 89),Z2345,Z3185⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3240,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z3907,Z895,Z895⟩,Z1555,Z2384⟩,⟨⟨Z187,Z3428,Z187,Z187⟩,(R Z1041 u116 116),(R Z1737 u33 33),(R u49 Z2586 49)⟩,⟨⟨Z335,Z3603,Z335,Z335⟩,Z1232,(R u6 Z1944 6),Z2789⟩,⟨⟨(R Z586 u16 16),Z3773,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u89 Z1383 89),(R u41 Z2185 41),(R u60 Z3005 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3304,(R u1 Z99 1),(R u1 Z99 1)⟩,Z927,Z1576,Z2403⟩,⟨⟨(R u65 Z233 65),Z3462,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1091 u81 81),Z1772,(R u60 Z2637 60)⟩,⟨⟨Z385,Z3637,Z385,Z385⟩,Z1248,(R Z2000 u40 40),Z2813⟩,⟨⟨(R Z644 u9 9),Z3823,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u60 Z1412 60),(R u44 Z2238 44),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨Z139,Z3326,Z139,Z139⟩,(R Z960 u17 17),Z1598,(R Z2434 u109 109)⟩,⟨⟨(R u6 Z263 6),Z3509,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R (R Z1146 u70 70) u94 94) u118 118),Z1810,(R u49 Z2688 49)⟩,⟨⟨Z499,Z3680,Z499,Z499⟩,(R u25 Z1295 25),(R Z2027 u104 104),Z2833⟩,⟨⟨Z704,Z3860,Z704,Z704⟩,(R u25 Z1453 25),Z2300,Z3163⟩⟩,⟨⟨⟨Z165,Z3376,Z165,Z165⟩,(R Z1010 u24 24),Z1641,Z2522⟩,⟨⟨Z309,Z3553,Z309,Z309⟩,Z1186,Z1886,Z2737⟩,⟨⟨Z543,Z3745,Z543,Z543⟩,(R u25 Z1352 25),(R u105 Z2149 105),Z2946⟩,⟨⟨Z750,Z3878,Z750,Z750⟩,Z1503,Z2354,(R (R Z3210 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3253,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,Z3911,Z899,Z899⟩,Z1559,Z2388⟩,⟨⟨Z191,Z3434,Z191,Z191⟩,Z1046,Z1752,(R u49 Z2590 49)⟩,⟨⟨Z342,Z3611,Z342,Z342⟩,Z1236,(R (R (R Z1973 u70 70) u104 104) u118 118),Z2793⟩,⟨⟨Z605,Z3780,Z605,Z605⟩,Z1400,(R u105 Z2209 105),Z3043⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3311 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z934 u81 81),Z1583,Z2413⟩,⟨⟨(R Z244 u70 70),Z3467,(R Z244 u70 70),(R Z244 u70 70)⟩,(R u6 Z1101 6),Z1784,Z2641⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z3645,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,(R u25 Z1256 25),Z2014,Z2818⟩,⟨⟨Z658,Z3829,Z658,Z658⟩,Z1426,(R u60 (R u44 Z2242 44) 60),Z3109⟩⟩,⟨⟨⟨Z148,Z3333,Z148,Z148⟩,Z969,Z1603,(R (R Z2482 u104 104) u108 108)⟩,⟨⟨(R u6 Z267 6),Z3515,(R u6 Z267 6),(R u6 Z267 6)⟩,Z1165,(R u44 Z1827 44),(R u49 Z2698 49)⟩,⟨⟨Z503,Z3697,Z503,Z503⟩,Z1314,(R u41 Z2086 41),Z2840⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u94 94),Z3866,(R (R (R Z723 u70 70) u80 80) u94 94),(R (R (R Z723 u70 70) u80 80) u94 94)⟩,(R u25 Z1464 25),Z2333,Z3176⟩⟩,⟨⟨⟨Z175,Z3392,Z175,Z175⟩,(R Z1015 u24 24),(R (R Z1655 u80 80) u94 94),(R u49 Z2528 49)⟩,⟨⟨Z317,Z3560,Z317,Z317⟩,Z1190,(R Z1897 u33 33),Z2745⟩,⟨⟨Z547,Z3756,Z547,Z547⟩,(R u25 Z1356 25),(R u105 Z2153 105),(R u60 Z2960 60)⟩,⟨⟨Z765,Z3882,Z765,Z765⟩,Z1511,Z2369,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z3232 u64 64),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z772 u80 80),Z3896,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1516,Z2374⟩,⟨⟨Z180,Z3399,Z180,Z180⟩,Z1026,Z1724,(R u113 Z2556 113)⟩,⟨⟨Z328,Z3575,Z328,Z328⟩,Z1198,(R (R Z1922 u97 97) u109 109),Z2750⟩,⟨⟨(R Z560 u73 73),Z3762,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u89 Z1370 89),(R u44 (R u41 Z2173 41) 44),Z2989⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3263,(R u65 Z70 65),(R u65 Z70 65)⟩,Z920,Z1567,Z2396⟩,⟨⟨(R u6 (R u1 Z199 1) 6),Z3446,(R u6 (R u1 Z199 1) 6),(R u6 (R u1 Z199 1) 6)⟩,Z1070,Z1757,(R u113 Z2614 113)⟩,⟨⟨Z347,Z3616,Z347,Z347⟩,Z1241,Z1990,Z2801⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3801,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1405,(R u44 Z2228 44),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3318,(R u65 Z117 65),(R u65 Z117 65)⟩,Z944,Z1588,Z2418⟩,⟨⟨(R u6 Z256 6),Z3498,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1114 6),Z1797,(R u60 Z2646 60)⟩,⟨⟨Z479,Z3660,Z479,Z479⟩,(R u89 Z1273 89),Z2019,Z2823⟩,⟨⟨(R u6 Z676 6),Z3852,(R u6 Z676 6),(R u6 Z676 6)⟩,Z1437,(R u41 Z2282 41),Z3133⟩⟩,⟨⟨⟨Z154,Z3345,Z154,Z154⟩,(R Z983 u81 81),(R (R Z1628 u24 24) u64 64),(R u49 Z2491 49)⟩,⟨⟨Z302,Z3528,Z302,Z302⟩,(R Z1173 u24 24),(R (R Z1867 u104 104) u116 116),(R u113 Z2719 113)⟩,⟨⟨Z517,Z3706,Z517,Z517⟩,(R u89 Z1324 89),Z2117,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z741,Z3871,Z741,Z741⟩,(R u89 Z1485 89),Z2342,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R Z3236 u64 64),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z776,Z3902,Z776,Z776⟩,Z1521,(R Z2379 u109 109)⟩,⟨⟨Z184,Z3424,Z184,Z184⟩,(R Z1037 u116 116),Z1732,Z2575⟩,⟨⟨Z332,Z3591,Z332,Z332⟩,Z1229,(R u6 Z1933 6),Z2757⟩,⟨⟨(R u44 Z574 44),Z3767,(R u44 Z574 44),(R u44 Z574 44)⟩,(R u89 Z1380 89),(R u41 Z2182 41),(R (R Z2996 u121 121) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3298,(R u1 Z90 1),(R u1 Z90 1)⟩,Z924,Z1571,Z2400⟩,⟨⟨(R u1 Z213 1),Z3456,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1077,Z1765,(R u60 Z2633 60)⟩,⟨⟨Z353,Z3620,Z353,Z353⟩,Z1245,Z1997,Z2805⟩,⟨⟨Z622,Z3813,Z622,Z622⟩,(R u60 Z1409 60),(R u44 Z2234 44),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3323,(R u65 Z127 65),(R u65 Z127 65)⟩,Z954,Z1595,Z2428⟩,⟨⟨(R u6 Z260 6),Z3505,(R u6 Z260 6),(R u6 Z260 6)⟩,(R (R Z1142 u70 70) u94 94),Z1801,(R u49 Z2682 49)⟩,⟨⟨Z496,Z3668,Z496,Z496⟩,(R u25 Z1289 25),(R Z2024 u104 104),Z2830⟩,⟨⟨(R u6 Z689 6),Z3856,(R u6 Z689 6),(R u6 Z689 6)⟩,Z1447,(R u41 Z2293 41),(R (R Z3156 u109 109) u121 121)⟩⟩,⟨⟨⟨Z160,Z3357,Z160,Z160⟩,Z989,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u113 Z2507 113)⟩,⟨⟨Z306,Z3540,Z306,Z306⟩,Z1180,Z1873,(R u113 Z2726 113)⟩,⟨⟨Z530,Z3733,Z530,Z530⟩,(R u25 Z1343 25),(R u44 (R u41 Z2121 41) 44),(R (R (R Z2889 u104 104) u116 116) u118 118)⟩,⟨⟨(R Z747 u16 16),Z3875,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u89 Z1492 89),Z2346,(R (R Z3206 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3241,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z896,Z3908,Z896,Z896⟩,Z1556,Z2385⟩,⟨⟨Z188,Z3430,Z188,Z188⟩,Z1042,Z1749,(R u49 Z2587 49)⟩,⟨⟨Z336,Z3604,Z336,Z336⟩,Z1233,(R Z1945 u40 40),Z2790⟩,⟨⟨Z593,Z3774,Z593,Z593⟩,Z1392,(R u41 Z2186 41),(R u60 Z3006 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3305,(R u1 Z100 1),(R u1 Z100 1)⟩,Z928,Z1579,Z2404⟩,⟨⟨(R u65 Z237 65),Z3463,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1093 u81 81),Z1773,Z2638⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3639,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,Z1249,(R Z2001 u40 40),Z2815⟩,⟨⟨Z646,Z3826,Z646,Z646⟩,(R u60 Z1413 60),(R u60 (R u44 Z2239 44) 60),Z3105⟩⟩,⟨⟨⟨Z141,Z3327,Z141,Z141⟩,(R Z962 u17 17),Z1599,Z2435⟩,⟨⟨(R u6 Z264 6),Z3510,(R u6 Z264 6),(R u6 Z264 6)⟩,(R (R (R Z1147 u70 70) u94 94) u118 118),(R Z1815 u97 97),(R u49 Z2692 49)⟩,⟨⟨Z500,Z3684,Z500,Z500⟩,(R u25 Z1296 25),(R Z2028 u104 104),Z2834⟩,⟨⟨(R (R (R Z718 u70 70) u80 80) u94 94),Z3861,(R (R (R Z718 u70 70) u80 80) u94 94),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,(R u25 Z1454 25),Z2329,Z3165⟩⟩,⟨⟨⟨Z172,Z3378,Z172,Z172⟩,(R Z1011 u24 24),Z1650,(R u49 Z2523 49)⟩,⟨⟨Z310,Z3555,Z310,Z310⟩,Z1187,(R Z1893 u33 33),Z2738⟩,⟨⟨Z544,Z3752,Z544,Z544⟩,(R u25 Z1353 25),(R u105 Z2150 105),(R u60 Z2957 60)⟩,⟨⟨Z761,Z3879,Z761,Z761⟩,Z1504,Z2366,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3259,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z904 u17 17),Z3915,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1560,Z2389⟩,⟨⟨Z192,Z3436,Z192,Z192⟩,Z1056,Z1753,(R u49 Z2591 49)⟩,⟨⟨Z343,Z3612,Z343,Z343⟩,Z1237,(R (R (R Z1974 u70 70) u104 104) u118 118),Z2794⟩,⟨⟨(R Z612 u80 80),Z3782,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u60 Z1401 60),(R u105 Z2210 105),(R (R Z3046 u121 121) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3312 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,Z936,Z1584,Z2414⟩,⟨⟨(R u6 Z249 6),Z3488,(R u6 Z249 6),(R u6 Z249 6)⟩,(R u6 Z1103 6),(R Z1786 u33 33),(R u60 Z2642 60)⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z3647,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,(R u25 Z1257 25),Z2015,Z2819⟩,⟨⟨(R (R Z666 u73 73) u109 109),Z3830,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,Z1428,(R u60 (R u44 Z2243 44) 60),Z3113⟩⟩,⟨⟨⟨Z149,Z3335,Z149,Z149⟩,Z971,Z1605,(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨⟨(R u6 Z268 6),Z3521,(R u6 Z268 6),(R u6 Z268 6)⟩,(R Z1169 u24 24),Z1828,(R u49 Z2699 49)⟩,⟨⟨Z504,Z3699,Z504,Z504⟩,(R u89 Z1316 89),(R u41 Z2090 41),(R (R Z2861 u40 40) u64 64)⟩,⟨⟨Z724,Z3867,Z724,Z724⟩,(R u25 Z1465 25),Z2337,Z3177⟩⟩,⟨⟨⟨Z176,Z3393,Z176,Z176⟩,Z1016,(R (R Z1656 u80 80) u94 94),(R u49 Z2529 49)⟩,⟨⟨Z318,Z3561,Z318,Z318⟩,Z1191,Z1900,Z2746⟩,⟨⟨Z548,Z3758,Z548,Z548⟩,(R u25 Z1357 25),(R Z2169 u108 108),Z2963⟩,⟨⟨Z767,Z3884,Z767,Z767⟩,Z1512,Z2370,Z3227⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p699673 ok699673)
