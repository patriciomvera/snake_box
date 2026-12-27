import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s688111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391749) (lf 57349) (lf 57349)) (lf 7969822190145161576596) (lf 69823216705583) (lf 121510330736797)) (node (node (lf 84122371432583) (lf 3326251) (lf 84122371432583) (lf 84122371432583)) (lf 10805813393) (lf 56630151012359) (lf 7852564549)) (node (node (lf 86321394720901) (lf 3227987) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 12322848423038629232654) (lf 9372022478413690945710)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 12148056213) (lf 66526426882121) (lf 138555311341754))) (node (node (node (lf 10000343173) (lf 3375377) (lf 10000343173) (lf 10000343173)) (lf 102265051635850) (lf 140200551866543) (lf 69825364451407)) (node (node (lf 6198790635083801870468) (lf 3309875) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 125905692598437) (lf 99135754527523827993837576) (lf 16040911047)) (node (node (lf 43431850270731) (lf 3473761) (lf 43431850270731) (lf 43431850270731)) (lf 34637770711055) (lf 1071978770998018190) (lf 139104933028021)) (node (node (lf 99516071190661) (lf 2031736) (lf 99516071190661) (lf 99516071190661)) (lf 12282290327) (lf 136903762043081) (lf 2089087))) (node (node (node (lf 2617434119) (lf 3326231) (lf 2617434119) (lf 2617434119)) (lf 1302559) (lf 2105505) (lf 140202699514015)) (node (node (lf 10403029131) (lf 3178821) (lf 10403029131) (lf 10403029131)) (lf 96218610196615) (lf 58829040082955) (lf 109412288176133265261412394)) (node (node (lf 96216999387271) (lf 3391851) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 102762974726248130400518164) (lf 1117028512710705334)) (node (lf 10256777044239291965446) (lf 12416622761) (lf 9150562459341049888920) (lf 9445881521099734106302))) (node (node (node (lf 22541129293831) (lf 3490077) (lf 22541129293831) (lf 22541129293831)) (lf 8191210140627843104918) (lf 125907840344261) (lf 1153045214564941984)) (node (node (lf 42332338626565) (lf 3244363) (lf 42332338626565) (lf 42332338626565)) (lf 6789194545579406164104) (lf 12249052438445024641036) (lf 69826438324271)) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (lf 1532085) (lf 103367511432038939215052822) (lf 141303956283609)) (node (lf 31337759285257) (lf 12819325083) (lf 68725718605853) (lf 17249018081)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (lf 17044376608779) (lf 69823216672799) (lf 1135030266232406172)) (node (node (lf 110511187370119) (lf 3506477) (lf 110511187370119) (lf 110511187370119)) (lf 8264866511433774596240) (lf 118211393167559) (lf 16443547845)) (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (lf 1351104630041640972) (lf 100949364644899552838074382) (lf 17181819056)) (node (node (lf 29138736029701) (lf 3539327) (lf 29138736029701) (lf 29138736029701)) (lf 7986421815) (lf 66526963769429) (lf 68727329366109))) (node (node (node (lf 11074117765) (lf 3490065) (lf 11074117765) (lf 11074117765)) (lf 1279072873654468620) (lf 140200551768223) (lf 52232641437727)) (node (node (lf 7379454317793767399558) (lf 3473717) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 810742502202318980) (lf 119310502125705) (lf 57731273269289)) (node (node (lf 25840603766799) (lf 3162467) (lf 25840603766799) (lf 25840603766799)) (lf 11142328850567594852366) (lf 185823505596500) (lf 134705544077493)) (node (lf 954862087519248516) (lf 31339772715033) (lf 136904298930389) (lf 69827243663455))) (node (node (node (lf 9597689991) (lf 3473689) (lf 9597689991) (lf 9597689991)) (lf 34636696838159) (lf 1613893) (lf 1843297)) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (lf 1035927981531652230) (lf 12175328519692063694858) (lf 16846250155)) (node (node (lf 113811198713999) (lf 3285391) (lf 113811198713999) (lf 113811198713999)) (lf 97318390276241) (lf 14564368533) (lf 66528440393817)) (node (lf 118209782161559) (lf 16711622825) (lf 6376087627) (lf 141304359002361))) (node (node (node (lf 40134925950983) (lf 3178789) (lf 40134925950983) (lf 40134925950983)) (lf 88521357631641) (lf 125907571875973) (lf 876645)) (node (node (lf 24740957888517) (lf 3391821) (lf 24740957888517) (lf 24740957888517)) (lf 828759099802157192) (lf 121509793849541) (lf 61029808201775)) (node (node (lf 149534722342924) (lf 3187075) (lf 149534722342924) (lf 149534722342924)) (lf 3825639461) (lf 14564384919) (lf 9445854497302812229816)) (node (lf 10330428896601853558792) (lf 1532077) (lf 53332555702301) (lf 3162371)))) (node (node (node (node (lf 1089541) (lf 3424519) (lf 1089541) (lf 1089541)) (lf 50029725442059) (lf 12819325087) (lf 69825498701915)) (node (node (lf 110510650499205) (lf 3440943) (lf 110510650499205) (lf 110510650499205)) (lf 55528357437477) (lf 127007083520135) (lf 7449944167)) (node (node (lf 112711552966797) (lf 3424599) (lf 112711552966797) (lf 112711552966797)) (lf 1351139264859242508) (lf 131405532717199) (lf 68727597867109)) (node (node (lf 46731190509573) (lf 1294366) (lf 46731190509573) (lf 46731190509573)) (lf 7986405399) (lf 66526963769417) (lf 1711436586065690716))) (node (node (node (lf 7231862348606289805445) (lf 3227925) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10537361557) (lf 12819308721) (lf 140202833862871)) (node (node (lf 1812062219) (lf 3522871) (lf 1812062219) (lf 1812062219)) (lf 1368103) (lf 972888033719779464) (lf 66527500509225)) (node (node (lf 25840603750407) (lf 3309923) (lf 25840603750407) (lf 25840603750407)) (lf 7010555477762724118670) (lf 5973385285) (lf 69827109511255)) (node (lf 47830836387863) (lf 66524279119913) (lf 136903762026649) (lf 69826438225983))) (node (node (node (lf 10134610055) (lf 3244315) (lf 10134610055) (lf 10134610055)) (lf 10551960982613777399822) (lf 46734143692805) (lf 193520556818524)) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 57728185999399) (lf 128656552321162) (lf 59930564993069)) (node (node (lf 113810124955783) (lf 3228021) (lf 113810124955783) (lf 113810124955783)) (lf 11879653521) (lf 16443416725) (lf 66528305946681)) (node (lf 963870386419859607) (lf 4228341787) (lf 8255135771) (lf 17249067257))) (node (node (node (lf 22541666164741) (lf 3326247) (lf 22541666164741) (lf 22541666164741)) (lf 88521357598865) (lf 1630279) (lf 1925349)) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 58827026571307) (lf 120960038027460) (lf 16040943791)) (node (node (lf 88520417992841) (lf 3342715) (lf 88520417992841) (lf 88520417992841)) (lf 7852171285) (lf 16577650887) (lf 69827377979499)) (node (lf 10330573028832560971784) (lf 1482909) (lf 68725718556701) (lf 3227907)))) (node (node (node (node (lf 4630683653) (lf 3490059) (lf 4630683653) (lf 4630683653)) (lf 10404369013426366930954) (lf 17114325175) (lf 53332690001951)) (node (node (lf 92919001391241) (lf 3162419) (lf 92919001391241) (lf 92919001391241)) (lf 10773348927599102173188) (lf 48933166964805) (lf 7449927751)) (node (node (lf 7527046286980976582788) (lf 3318163) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 792728653582860428) (lf 1071978770998051014) (lf 13724918087123332661300)) (node (node (lf 10182981059645553156100) (lf 1638472) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 12416639127) (lf 103972048106303450790821912) (lf 16980599005))) (node (node (node (lf 2617319431) (lf 3211543) (lf 2617319431) (lf 2617319431)) (lf 10537312397) (lf 1515697) (lf 140202833862815)) (node (node (lf 5033385995) (lf 3244351) (lf 5033385995) (lf 5033385995)) (lf 30239321546759) (lf 50033081294923) (lf 7315742763)) (node (node (lf 87420906365067) (lf 3457383) (lf 87420906365067) (lf 87420906365067)) (lf 8781505959783715618958) (lf 7852499029) (lf 13798732086115580952630)) (node (lf 30238650327047) (lf 12416639145) (lf 136903761928345) (lf 14093884496544365527102))) (node (node (node (lf 13355901063) (lf 3375389) (lf 13355901063) (lf 13355901063)) (lf 122606218043535) (lf 11953940561512800755716) (lf 141302345441441)) (node (node (lf 42332338626571) (lf 3424585) (lf 42332338626571) (lf 42332338626571)) (lf 10920940888539839889416) (lf 59928551710789) (lf 68726792233005)) (node (node (lf 7600770206283894702214) (lf 3277175) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 483381) (lf 6376054855) (lf 13872496543863466033208)) (node (lf 13745439023113) (lf 1564859) (lf 68725987057755) (lf 17249050873))) (node (node (node (lf 40133852274697) (lf 3457321) (lf 40133852274697) (lf 40133852274697)) (lf 15100813471) (lf 56630687899719) (lf 7047258181)) (node (node (lf 112709673787531) (lf 3490127) (lf 112709673787531) (lf 112709673787531)) (lf 102816082665643) (lf 120960037978252) (lf 17114718415)) (node (node (lf 792713258540826760) (lf 3473789) (lf 792713258540826760) (lf 792713258540826760)) (lf 16443187381) (lf 1777753) (lf 69827243499579)) (node (lf 119307280507017) (lf 2072733) (lf 123709890928797) (lf 3293443))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (lf 7969822190145161576584) (lf 69823216705567) (lf 139103053652125)) (node (node (lf 92918464454791) (lf 3391789) (lf 92918464454791) (lf 92918464454791)) (lf 15100813469) (lf 12027664488512367419398) (lf 7852564517)) (node (node (lf 95117487743109) (lf 3277139) (lf 95117487743109) (lf 95117487743109)) (lf 59926403964965) (lf 12322920480632667160590) (lf 17248936113)) (node (node (lf 15944596496389) (lf 3408255) (lf 15944596496389) (lf 15944596496389)) (lf 1499191) (lf 48934106505241) (lf 139654822969530))) (node (node (node (lf 11074084997) (lf 3408145) (lf 11074084997) (lf 11074084997)) (lf 1286173) (lf 140200551866527) (lf 52232909873183)) (node (node (lf 7379382255801213173892) (lf 3326259) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125906229469349) (lf 12101532535098123534344) (lf 16040911015)) (node (node (lf 17043571204103) (lf 3490145) (lf 17043571204103) (lf 17043571204103)) (lf 11142112669538808283150) (lf 712789) (lf 136905641205973)) (node (node (lf 117108257235077) (lf 2064508) (lf 117108257235077) (lf 117108257235077)) (lf 16577388695) (lf 119311441666201) (lf 69827243729007))) (node (node (node (lf 4764917767) (lf 3375385) (lf 4764917767) (lf 4764917767)) (lf 34636696870935) (lf 12416589985) (lf 1144037465621446862)) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (lf 100616656707719) (lf 50033081278475) (lf 16040943819)) (node (node (lf 113809185431687) (lf 3457387) (lf 113809185431687) (lf 113809185431687)) (lf 11879702697) (lf 14832836821) (lf 1144050110474928310)) (node (lf 87421443301511) (lf 12416622745) (lf 6376104027) (lf 9445881521099733975230))) (node (node (node (lf 40133315338247) (lf 3359007) (lf 40133315338247) (lf 40133315338247)) (lf 8191210140627843104910) (lf 112713432342661) (lf 1153045214564909216)) (node (node (lf 24740957921293) (lf 3260747) (lf 24740957921293) (lf 24740957921293)) (lf 828759099802173604) (lf 12249124496039062568972) (lf 61030076637231)) (node (node (lf 1224988445433233416) (lf 3473785) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1532087) (lf 14967054551) (lf 141303956054201)) (node (lf 48929945329673) (lf 16845889723) (lf 68725987057749) (lf 2105593)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (lf 32437673631771) (lf 69823216607263) (lf 1135028616360984732)) (node (node (lf 110512261111943) (lf 3522861) (lf 110512261111943) (lf 110512261111943)) (lf 1351717) (lf 127007486189767) (lf 15369543845)) (node (node (lf 95118293049477) (lf 3424597) (lf 95118293049477) (lf 95118293049477)) (lf 11068532857727317475340) (lf 131405532717255) (lf 17181819056)) (node (node (lf 46730922074117) (lf 1179664) (lf 46730922074117) (lf 46730922074117)) (lf 4228309015) (lf 53332287332377) (lf 14020088513050675347548))) (node (node (node (lf 13221601413) (lf 3522833) (lf 13221601413) (lf 13221601413)) (lf 10478164980977407000588) (lf 9371806279240076607646) (lf 69825364418591)) (node (node (lf 7379454317793767399556) (lf 3522869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1026919682631073957) (lf 119310502109321) (lf 66527500738633)) (node (node (lf 43432789811215) (lf 3195235) (lf 43432789811215) (lf 43432789811215)) (lf 11142328850567594819598) (lf 1761493) (lf 1135041811574325428)) (node (lf 1237015) (lf 66524279136297) (lf 123709622493337) (lf 69827243663423))) (node (node (node (lf 10134560903) (lf 3490073) (lf 10134560903) (lf 10134560903)) (lf 52228882882575) (lf 46734412161093) (lf 1585320401457348696)) (node (node (lf 13624270987) (lf 3162439) (lf 13624270987) (lf 13624270987)) (lf 1384489) (lf 129206509478091) (lf 15772246187)) (node (node (lf 96217938911371) (lf 3482023) (lf 96217938911371) (lf 96217938911371)) (lf 11879686313) (lf 14832804037) (lf 66528440164409)) (node (lf 100615985488007) (lf 16711622809) (lf 6376087579) (lf 17249067261))) (node (node (node (lf 13745036271621) (lf 3309861) (lf 13745036271621) (lf 13745036271621)) (lf 88521357631633) (lf 125908377247941) (lf 876647)) (node (node (lf 42333143932933) (lf 3440973) (lf 42333143932933) (lf 42333143932933)) (lf 1400875) (lf 112713566560397) (lf 69826438094895)) (node (node (lf 149534722342920) (lf 3219847) (lf 149534722342920) (lf 149534722342920)) (lf 3825639445) (lf 14967038151) (lf 1153058410315055288)) (node (lf 10330573011789929414664) (lf 1532061) (lf 68725987057693) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 3178761) (lf 1409359877) (lf 1409359877)) (lf 50031738724379) (lf 17114325179) (lf 53332690034719)) (node (node (lf 92919001325701) (lf 3457327) (lf 92919001325701) (lf 92919001325701)) (lf 55528088969221) (lf 1035945575462789254) (lf 7047274567)) (node (node (lf 6346382602072256233604) (lf 3211609) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 11611234469) (lf 131406606491847) (lf 68727597867093)) (node (node (lf 46732801187861) (lf 1376296) (lf 46732801187861) (lf 46732801187861)) (lf 93696104730989123407757334) (lf 53332287234073) (lf 14020088513050675347548))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (lf 10537361549) (lf 17248542905) (lf 123710025162911)) (node (node (lf 2885804043) (lf 3211577) (lf 2885804043) (lf 2885804043)) (lf 30239724216359) (lf 118760746303624) (lf 13282128667113555558440)) (node (node (lf 43433863536647) (lf 3342691) (lf 43433863536647) (lf 43433863536647)) (lf 8781505959783715651750) (lf 7852466261) (lf 69827109511223)) (node (lf 30238247673863) (lf 66524279119897) (lf 136904298930377) (lf 14093884496544902529118))) (node (node (node (lf 11208351879) (lf 3277083) (lf 11208351879) (lf 11208351879)) (lf 10551960982613777367054) (lf 46734412128261) (lf 193520556818520)) (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (lf 57727112241161) (lf 128656686538890) (lf 68726792429645)) (node (node (lf 113811198697607) (lf 3309941) (lf 113811198697607) (lf 113811198697607)) (lf 1450153) (lf 9003002018649834291348) (lf 66527500640313)) (node (lf 963870386017198214) (lf 3959775259) (lf 104576584825608357357895706) (lf 2105599))) (node (node (node (lf 40133852209157) (lf 3375401) (lf 40133852209157) (lf 40133852209157)) (lf 10805829785) (lf 47834058006599) (lf 1925351)) (node (node (lf 81000834017453136196747268) (lf 3359055) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 32438613270539) (lf 990904631520952460) (lf 17114718439)) (node (node (lf 97317584773261) (lf 3391869) (lf 97317584773261) (lf 97317584773261)) (lf 11363716797751741415444) (lf 14430036119) (lf 69827377979483)) (node (lf 84122774184073) (lf 2072757) (lf 68725718491165) (lf 3252619)))) (node (node (node (node (lf 4630814725) (lf 3244301) (lf 4630814725) (lf 4630814725)) (lf 10404369013426501148682) (lf 12819226783) (lf 69825498701903)) (node (node (lf 110511187435657) (lf 3195187) (lf 110511187435657) (lf 110511187435657)) (lf 10773348927599370608644) (lf 57729259986953) (lf 6912794663)) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 999912930287337614) (lf 13724936101521842143284)) (node (node (lf 86321931657349) (lf 1671244) (lf 86321931657349) (lf 86321931657349)) (lf 16577405111) (lf 123709622509769) (lf 17249050845))) (node (node (node (lf 4764803079) (lf 3227927) (lf 4764803079) (lf 4764803079)) (lf 14832345237) (lf 2105529) (lf 140202699579599)) (node (node (lf 5033517067) (lf 3326271) (lf 5033517067) (lf 5033517067)) (lf 56627600613383) (lf 58829174317131) (lf 8255266891)) (node (node (lf 96216999387275) (lf 3506535) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526761) (lf 7852433477) (lf 140204444672215)) (node (lf 47830836371463) (lf 12416639129) (lf 9150593986187843240136) (lf 14093884494345342271550))) (node (node (node (lf 7305658333200028598407) (lf 3391773) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 122608365592727) (lf 11953940565910847266820) (lf 1153045214564942040)) (node (node (lf 24740957888523) (lf 3457353) (lf 24740957888523) (lf 24740957888523)) (lf 10920940896786378440712) (lf 42336231399437) (lf 13429720636300764741676)) (node (node (lf 7600842263877932630150) (lf 3342711) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 483383) (lf 7986667591) (lf 113643491687329514818043960)) (node (lf 31337759301653) (lf 1532075) (lf 53332555816989) (lf 17249050849))) (node (node (node (lf 40134926016521) (lf 3506473) (lf 40134926016521) (lf 40134926016521)) (lf 88521223381137) (lf 47833655336967) (lf 7047258149)) (node (node (lf 95118293049483) (lf 3539279) (lf 95118293049483) (lf 95118293049483)) (lf 96218878664843) (lf 1695823) (lf 17114718383)) (node (node (lf 792721505079378060) (lf 3506557) (lf 792721505079378060) (lf 792721505079378060)) (lf 1482917) (lf 53332287348809) (lf 13946306041455445753914)) (node (lf 119309428007063) (lf 1135009372759752860) (lf 139103322218701) (lf 3318163))))) (node (node (node (node (node (lf 90119) (lf 3424517) (lf 90119) (lf 90119)) (lf 7969822190145161560200) (lf 34638307647519) (lf 1008927826794610844)) (node (node (lf 110510650499207) (lf 3440941) (lf 110510650499207) (lf 110510650499207)) (lf 10805780625) (lf 12027736550504451858438) (lf 6778560549)) (node (node (lf 112709673787525) (lf 3293523) (lf 112709673787525) (lf 112709673787525)) (lf 59926403964941) (lf 12322920488879339945998) (lf 2097390)) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (lf 4228325431) (lf 66526426882073) (lf 2072701))) (node (node (node (lf 13221568645) (lf 3440913) (lf 13221568645) (lf 13221568645)) (lf 10478164980977407000588) (lf 140200551833775) (lf 69825364451359)) (node (node (lf 7379454313395251101828) (lf 3391797) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 125905424130181) (lf 12101532535098123517960) (lf 66527500755017)) (node (node (lf 25839664226311) (lf 3514795) (lf 25839664226311) (lf 25839664226311)) (lf 11142328850567594852390) (lf 745557) (lf 136905641205941)) (node (node (lf 117110136316053) (lf 2080894) (lf 117110136316053) (lf 117110136316053)) (lf 9076653869361651826838) (lf 136903762043033) (lf 69827243728991))) (node (node (node (lf 4765048839) (lf 3408153) (lf 4765048839) (lf 4765048839)) (lf 34636696870927) (lf 17248493729) (lf 1144037465621446814)) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (lf 1035923583082487942) (lf 12175256455500821782538) (lf 16040943787)) (node (node (lf 96217938927759) (lf 3506539) (lf 96217938927759) (lf 96217938927759)) (lf 11879702673) (lf 14564368581) (lf 2039929)) (node (lf 100615985504407) (lf 16711622837) (lf 6241869899) (lf 9445881521099197104318))) (node (node (node (lf 22541666164743) (lf 3473695) (lf 22541666164743) (lf 22541666164743)) (lf 8191210140627843072142) (lf 125908377215173) (lf 1153045214430691488)) (node (node (lf 42333143965709) (lf 3293515) (lf 42333143965709) (lf 42333143965709)) (lf 792726454291169416) (lf 12249124504285601153036) (lf 69826438291535)) (node (node (lf 1224988445433233416) (lf 3506553) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12483739828) (lf 14564384967) (lf 1153058410315284696)) (node (lf 48932092846101) (lf 12550758555) (lf 53332555767837) (lf 17249018081)))) (node (node (node (node (lf 1138823) (lf 3358983) (lf 1138823) (lf 1138823)) (lf 50029859676187) (lf 11732696719070832541726) (lf 1826911)) (node (node (lf 84122371432581) (lf 3359023) (lf 84122371432581) (lf 84122371432581)) (lf 29140078370853) (lf 113812943986823) (lf 134155788124324)) (node (node (lf 112710479093893) (lf 3539285) (lf 112710479093893) (lf 112710479093893)) (lf 1351139264859291660) (lf 113813078204559) (lf 2097328)) (node (node (lf 46732801155093) (lf 1245208) (lf 46732801155093) (lf 46732801155093)) (lf 3691307031) (lf 48933972287513) (lf 1711436586065756268))) (node (node (node (lf 11074183301) (lf 3178773) (lf 11074183301) (lf 11074183301)) (lf 1279072873654419468) (lf 1564849) (lf 69825364353055)) (node (node (lf 1138699) (lf 3424567) (lf 1138699) (lf 1138699)) (lf 1026919682362613892) (lf 118760746303684) (lf 66527500738601)) (node (node (lf 43433863553039) (lf 3228003) (lf 43433863553039) (lf 43433863553039)) (lf 96218744414351) (lf 1753300) (lf 2023543)) (node (lf 17044108140551) (lf 66524279136281) (lf 136903762026697) (lf 69827243532351))) (node (node (node (lf 11208302727) (lf 3522841) (lf 11208302727) (lf 11208302727)) (lf 10551960965571011592206) (lf 55530505183301) (lf 1585320401457348696)) (node (node (lf 11476885643) (lf 3211591) (lf 11476885643) (lf 11476885643)) (lf 31338833174565) (lf 113813212455051) (lf 68726792478797)) (node (node (lf 113810124955787) (lf 3178869) (lf 113810124955787) (lf 113810124955787)) (lf 11879686289) (lf 16443482325) (lf 66528306077785)) (node (lf 118208171532423) (lf 9150418326558640242840) (lf 8255135819) (lf 141304359002337))) (node (node (node (lf 22541129293829) (lf 3211559) (lf 22541129293829) (lf 22541129293829)) (lf 10805829789) (lf 125907840311429) (lf 194620672491620)) (node (node (lf 42334217674757) (lf 3457357) (lf 42334217674757) (lf 42334217674757)) (lf 32438747504683) (lf 121509793849485) (lf 17114718443)) (node (node (lf 149534722326536) (lf 3244411) (lf 149534722326536) (lf 149534722326536)) (lf 3557072917) (lf 16577716439) (lf 1153058410180837560)) (node (lf 10330573028832560988180) (lf 2072763) (lf 68725718556749) (lf 3195139)))) (node (node (node (node (lf 4630618117) (lf 3358987) (lf 4630618117) (lf 4630618117)) (lf 50029859659787) (lf 12819292335) (lf 53332690001999)) (node (node (lf 110511187370117) (lf 3506479) (lf 110511187370117) (lf 110511187370117)) (lf 55528894341157) (lf 1035945575865442438) (lf 7047274535)) (node (node (lf 7527046286980976582794) (lf 3391835) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 95119232770189) (lf 131405532684431) (lf 68727597867061)) (node (node (lf 46732801122309) (lf 1409068) (lf 46732801122309) (lf 46732801122309)) (lf 12819308727) (lf 66526963769369) (lf 1711436585663037532))) (node (node (node (lf 1006706695) (lf 3293461) (lf 1006706695) (lf 1006706695)) (lf 121506572230797) (lf 12819243169) (lf 140202833862863)) (node (node (lf 5033287691) (lf 3473723) (lf 5033287691) (lf 5033287691)) (lf 25841275035655) (lf 118760746287240) (lf 8255283307)) (node (node (lf 43433863667727) (lf 3391845) (lf 43433863667727) (lf 43433863667727)) (lf 8781442908838841073806) (lf 5973385237) (lf 69826975031351)) (node (lf 47830433718279) (lf 66524279021593) (lf 123709622395033) (lf 14093884496544902529086))) (node (node (node (lf 13355835527) (lf 3293467) (lf 13355835527) (lf 13355835527)) (lf 122606218076311) (lf 55530505150469) (lf 193520556802136)) (node (node (lf 15944059559947) (lf 3375433) (lf 15944059559947) (lf 15944059559947)) (lf 57727112224777) (lf 1679437) (lf 68726792429613)) (node (node (lf 113811198828687) (lf 3211639) (lf 113811198828687) (lf 113811198828687)) (lf 1450129) (lf 1761367) (lf 13872496543863466164312)) (node (lf 963870386419851398) (lf 8254873627) (lf 1810525) (lf 17249067233))) (node (node (node (lf 40134925950981) (lf 3408169) (lf 40134925950981) (lf 40134925950981)) (lf 123705863954585) (lf 56630151028807) (lf 15705358564)) (node (node (lf 86321394720907) (lf 3408207) (lf 86321394720907) (lf 86321394720907)) (lf 32438747488267) (lf 112713499443340) (lf 16040911055)) (node (node (lf 6493974569610265067656) (lf 3416479) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1515701) (lf 16577650839) (lf 69827377979451)) (node (lf 101715094462613) (lf 1417373) (lf 123709890928845) (lf 3260675)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3211535) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 87421711769739) (lf 17114325167) (lf 53332689936415)) (node (node (lf 110512261177481) (lf 3227955) (lf 110512261177481) (lf 110512261177481)) (lf 99517413531813) (lf 12101460469257547055112) (lf 108203214782563847118569510)) (node (node (lf 17043571204107) (lf 3408225) (lf 17043571204107) (lf 17043571204107)) (lf 25841409253391) (lf 1071970524325265550) (lf 139104933028069)) (node (node (lf 99516339658901) (lf 1687630) (lf 99516339658901) (lf 99516339658901)) (lf 12819292311) (lf 136904298930391) (lf 16980549853))) (node (node (node (lf 1543626759) (lf 3277079) (lf 1543626759) (lf 1543626759)) (lf 14832345229) (lf 1450145) (lf 122609976598687)) (node (node (lf 80396297311661228071944203) (lf 3350935) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 10847144912193109417990) (lf 43435877294091) (lf 8255266859)) (node (node (lf 113809185431691) (lf 3539303) (lf 113809185431691) (lf 113809185431691)) (lf 11879702701) (lf 5704818709) (lf 140204444672183)) (node (lf 47832446984199) (lf 16711622839) (lf 8265118743802991411352) (lf 140204310388959))) (node (node (node (lf 1122313) (lf 3440925) (lf 1122313) (lf 1122313)) (lf 7010483411371519295630) (lf 11953940565911115702276) (lf 1013431976714764448)) (node (node (lf 15944059559941) (lf 3539273) (lf 15944059559941) (lf 15944059559941)) (lf 10920940896786378424328) (lf 59929625468997) (lf 1957999)) (node (node (lf 7600842271574514024582) (lf 3408249) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 168229171806260) (lf 5839052823) (lf 13872496543862660726840)) (node (lf 48929945346069) (lf 1532059) (lf 68725718605901) (lf 2105597))) (node (node (node (lf 40134926082057) (lf 3522857) (lf 40134926082057) (lf 40134926082057)) (lf 10805813401) (lf 56630687948871) (lf 7852630117)) (node (node (lf 112710479093899) (lf 3162451) (lf 112710479093899) (lf 112710479093899)) (lf 1053944578930204810) (lf 61028197556239) (lf 16040714415)) (node (node (lf 792721505079378056) (lf 3539325) (lf 792721505079378056) (lf 792721505079378056)) (lf 1482901) (lf 66526963769431) (lf 13946306040904549089338)) (node (lf 6789122479188201341064) (lf 1564735) (lf 123709890863261) (lf 3326211))))) (node (node (node (node (node (lf 141837671120900) (lf 3482023) (lf 141837671120900) (lf 141837671120900)) (lf 1269787) (lf 69823216672815) (lf 1135030266232471708)) (node (node (lf 92919001325703) (lf 3457325) (lf 92919001325703) (lf 92919001325703)) (lf 15100813465) (lf 12027736550504854511622) (lf 107598678076773038304034852)) (node (node (lf 112710479126669) (lf 3342675) (lf 112710479126669) (lf 112710479126669)) (lf 59926403915789) (lf 12322920488879339913230) (lf 1949872)) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (lf 3825655831) (lf 53332287332425) (lf 68727732019293))) (node (node (node (lf 10000375941) (lf 3457297) (lf 10000375941) (lf 10000375941)) (lf 1279072873654468628) (lf 140200551833759) (lf 69825364418639)) (node (node (lf 7379454317793297612932) (lf 3424565) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 125905692565637) (lf 110514274869385) (lf 66527500754985)) (node (node (lf 43431850270727) (lf 3539297) (lf 43431850270727) (lf 43431850270727)) (lf 11142328842320922066958) (lf 745559) (lf 139104664461493)) (node (lf 954862087519273109) (lf 1515577) (lf 123709622493385) (lf 69827243728959))) (node (node (node (lf 79187223900077411688054791) (lf 3424537) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 52228882915343) (lf 1153025970560958624) (lf 1144036915261587614)) (node (node (lf 10403045515) (lf 3293509) (lf 10403045515) (lf 10403045515)) (lf 1035927981128999046) (lf 12175328519691929477130) (lf 16846250187)) (node (node (lf 113810124972175) (lf 3244397) (lf 113810124972175) (lf 113810124972175)) (lf 1450159) (lf 16443449557) (lf 66528440393833)) (node (lf 118208171548823) (lf 12416524441) (lf 6241869851) (lf 9445881518900173848766))) (node (node (node (lf 40133852209159) (lf 3522847) (lf 40133852209159) (lf 40133852209159)) (lf 8191210140077751713934) (lf 117111478853765) (lf 843877)) (node (node (lf 42334217707533) (lf 3342667) (lf 42334217707533) (lf 42334217707533)) (lf 828759099802173576) (lf 12249124504285601103884) (lf 69826438291503)) (node (node (lf 1224988445433233416) (lf 3539321) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1482805) (lf 16577667287) (lf 1153058410315284664)) (node (lf 48932092846089) (lf 16845856939) (lf 68725987057741) (lf 2105569)))) (node (node (node (node (lf 9262121092) (lf 3383707) (lf 9262121092) (lf 9262121092)) (lf 32437539397643) (lf 12819325103) (lf 53332690034767)) (node (node (lf 92918464454789) (lf 3408175) (lf 92918464454789) (lf 92918464454789)) (lf 24741763391493) (lf 118210990497927) (lf 1892455)) (node (node (lf 112711552835717) (lf 3359063) (lf 112711552835717) (lf 112711552835717)) (lf 11068532857727317475340) (lf 131406606491851) (lf 2007157)) (node (node (lf 29139004465157) (lf 1277980) (lf 29139004465157) (lf 29139004465157)) (lf 7986405415) (lf 66526426865689) (lf 1711436586065756252))) (node (node (node (lf 13221798021) (lf 3195157) (lf 13221798021) (lf 13221798021)) (lf 86322065875085) (lf 2105535) (lf 123710025162959)) (node (node (lf 2885787659) (lf 3506487) (lf 2885787659) (lf 2885787659)) (lf 1026919682631049348) (lf 110514207752328) (lf 57731139051561)) (node (node (lf 43433863536651) (lf 3260771) (lf 43433863536651) (lf 43433863536651)) (lf 131403384971431) (lf 1744981) (lf 69827109511271)) (node (lf 30238650343447) (lf 31339638497305) (lf 119311307448473) (lf 69826975227967))) (node (node (node (lf 13355786375) (lf 3162395) (lf 13355786375) (lf 13355786375)) (lf 10551960982613777399830) (lf 42336097181701) (lf 1585320401457348696)) (node (node (lf 13624369291) (lf 3260743) (lf 13624369291) (lf 13624369291)) (lf 57727112241189) (lf 129206509461643) (lf 68726792478765)) (node (node (lf 96217938911367) (lf 3195253) (lf 96217938911367) (lf 96217938911367)) (lf 1450157) (lf 14832803989) (lf 66528306077753)) (node (lf 118209782210711) (lf 1531963) (lf 6107521051) (lf 141304358969569))) (node (node (node (lf 40133315338245) (lf 3260711) (lf 40133315338245) (lf 40133315338245)) (lf 123705863954589) (lf 1026937276696404100) (lf 1892581)) (node (node (lf 42334217805837) (lf 3490125) (lf 42334217805837) (lf 42334217805837)) (lf 25841543503883) (lf 121509793800333) (lf 16040943823)) (node (node (lf 88520417992845) (lf 3309947) (lf 88520417992845) (lf 88520417992845)) (lf 7852171301) (lf 14967038103) (lf 2056315)) (node (lf 10330573028832560988168) (lf 1482925) (lf 51132995575837) (lf 3219847)))) (node (node (node (node (lf 2483200005) (lf 3391755) (lf 2483200005) (lf 2483200005)) (lf 50031738740763) (lf 12819292319) (lf 69825498701911)) (node (node (lf 110512261111941) (lf 3522863) (lf 110512261111941) (lf 110512261111941)) (lf 55528357404677) (lf 1646665) (lf 7986864231)) (node (node (lf 7527046286980775231620) (lf 3539291) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 11611234445) (lf 131406606491791) (lf 66528306045013)) (node (node (lf 10182981059645284720644) (lf 1425454) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12416639143) (lf 66526426767385) (lf 16980599029))) (node (node (node (lf 1543577607) (lf 3326229) (lf 1543577607) (lf 1543577607)) (lf 14832345243) (lf 17248542881) (lf 123710025097375)) (node (node (lf 2885902347) (lf 3506491) (lf 2885902347) (lf 2885902347)) (lf 56628003282983) (lf 1663051) (lf 7315742795)) (node (node (lf 81605370723245044522893318) (lf 3424613) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 8781505959783715651726) (lf 6241820741) (lf 13798705064517816729654)) (node (lf 47832447000599) (lf 11511308765289750364184) (lf 136904298930329) (lf 14093884496544902398014))) (node (node (node (lf 11208417415) (lf 3326235) (lf 11208417415) (lf 11208417415)) (lf 105014031999119) (lf 11953940565911115726917) (lf 123709890961569)) (node (node (lf 24740152582155) (lf 3408201) (lf 24740152582155) (lf 24740152582155)) (lf 10920724715757726105608) (lf 51132458688581) (lf 59930162339885)) (node (node (lf 6420178585566483398790) (lf 3252619) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 450613) (lf 5973401623) (lf 13872496543863466164280)) (node (lf 1253401) (lf 11585104751532957843482) (lf 53332555817037) (lf 141304224751841))) (node (node (node (lf 22541666230281) (lf 3424553) (lf 22541666230281) (lf 22541666230281)) (lf 10805829777) (lf 43435608825863) (lf 1876069)) (node (node (lf 95117487743115) (lf 3457359) (lf 95117487743115) (lf 95117487743115)) (lf 10994736881380318601226) (lf 120960038027404) (lf 16040911023)) (node (node (lf 720655664502898824) (lf 3441021) (lf 720655664502898824) (lf 720655664502898824)) (lf 12416622757) (lf 9076798002144061472918) (lf 69827243630651)) (node (lf 101715094462601) (lf 2072749) (lf 139103322218709) (lf 3285391)))) (node (node (node (node (lf 9463472261) (lf 3244303) (lf 9463472261) (lf 9463472261)) (lf 102815008792731) (lf 17114325151) (lf 69825498701855)) (node (node (lf 110512261243017) (lf 3277107) (lf 110512261243017) (lf 110512261243017)) (lf 95119098552453) (lf 12101532526851584983048) (lf 16577847527)) (node (node (lf 25839664226315) (lf 3440993) (lf 25839664226315) (lf 25839664226315)) (lf 34637770743823) (lf 1071978770998050958) (lf 139104933028053)) (node (node (lf 117108525703317) (lf 1835104) (lf 117108525703317) (lf 117108525703317)) (lf 16577454263) (lf 123709622509721) (lf 1153060609606975708))) (node (node (node (lf 4764852231) (lf 3293463) (lf 4764852231) (lf 4764852231)) (lf 8117288054694580748428) (lf 2105521) (lf 140202699579551)) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (lf 100617059377319) (lf 58829979623499) (lf 7181262891)) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (lf 11879702697) (lf 7852433429) (lf 1144050661371723990)) (node (lf 10256777044238889312262) (lf 101717107875993) (lf 9150593986187843240088) (lf 9445881521099734106334))) (node (node (node (lf 13745036271623) (lf 3473693) (lf 13745036271623) (lf 13745036271623)) (lf 8191075032088930599054) (lf 117111747322053) (lf 9445746397716005191840)) (node (node (lf 24740152582149) (lf 3162443) (lf 24740152582149) (lf 24740152582149)) (lf 92919941079177) (lf 59928551661581) (lf 69826438324303)) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (lf 1499317) (lf 7986667543) (lf 13872496542763149099064)) (node (lf 31337759301641) (lf 2056379) (lf 51133398229021) (lf 17249050849))) (node (node (node (lf 79791760605869319544422404) (lf 3309867) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 123705863938201) (lf 47834057990151) (lf 7315693637)) (node (node (lf 112711552835723) (lf 3195219) (lf 112711552835723) (lf 112711552835723)) (lf 1053944579064422538) (lf 12322920488879339946054) (lf 140203773485263)) (node (node (lf 792721505079361672) (lf 3359103) (lf 792721505079361672) (lf 792721505079361672)) (lf 2007221) (lf 53332287348761) (lf 140204713140459)) (node (lf 7969714099905612644488) (lf 34638576082975) (lf 139103053717709) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p688111 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd744fd821a957f2a04539c3b914e52af620b8a808e471c8c4d04abb88ea1a942514ab98da611342734ab7801a028a55ac529120625240d687f5000d23d623a8473152e296c47a89c509c92ace106820913ad2ac622687f909ce235e4e288d6952f141454b8506955f2abc22383ef08252abe1dd8a80955b11cc2ab84a289f313e44cd4aab81ca05b219cc339132d1fa63f48006814f002c00680a695530d3c3864aa780160034052482b901620aa552c0970116003a19ac335132d2a8e28d85210d861342550c1af035a26fa54fc7110f2929f6361870694971fdc53e40ab94960942054c0ab001202a2498c1c110e314a441c896b11fd13663368931000d135e26c84d6901f04ac316880e8ff3165c35584a4893b1fec24e87f9089e001a3ffc7ff10e12a761ae81c11537226c4b5883895331ee43dd87710ee623ce398872f0fc1203e0b28821101e23cc283850508ea2a5e2398a5a85f30be41984a95900e258a549c505145f059c51788f295230af41ae886d12d6226a100c201040a012c547c01f001d2a360438093001d2a2e100898c94b712e425d87e18a5219b452d89028ecb1f843b244d78892135c2a9870f0f292a2613c84468d2b1a6c34a84a2950f1b641884a858566101c1954a8385da10041944a8187d20fbc1b24a7f87e60fb41b283c114e529f6497866c94f7105c1de8446925b24b433646378c6e267253cc3c306c929de208821f04c129d625c84bd13ad29ce20b844694e305ec0bf8139010517fe2ff852c812b022404a800e906b1fec41a48a3914614a43ff890694df1bf43844a6d913e0d72535c45d033229a653488c4865f0d2c197434386861c2a418c957106129a63fb8832935f267427c84f7004a26ba533c8d910491f1e3e389a4937f26fc1ae4a5989ee296426684cb0b421242047c139011d299640588668ffb001c3ff87fc94c71274251867908b91fbe3f788cc94c311c424e4a5f8d4619d252ec35d0cda227c52dc949125d296626684cb092216b42964a5788ba1292403c80711b526fe00389bf113d0cde19b89968f831f044d249318ff2246449847418e82266a3b6c5b10e3e1db252ac94b11ed05be09e814302de003c2868463095d28f61388a3c91b3258446c41fd87ba09ec10e89e5040a07f40e181c7038a003c29683650a8a0dec01842bf86760ce419b82bf05f20d92303c2230c0d294e093816a8e771cec4d246f18c361eea197c6f70de219d4150832f05c5294603184a3007e05aa527c16b149b28343284a219442065a525ca31104129261ae87ff11450cbe1978318948f14d42be8a459436065a521c91b148326044794a3d947a02040bf4a3f8a3626724f2c08113c904fe51f898c811f04fc00740838106023a3e1c7f312350e8e3e187c50d3e0e8a51fc5a5038e080251ec17b02fe04e44f2454d8a8615343b647418e82267251dc16b065228e64fe8820946f2594425c9251095215648c8854946b04ac0b54a3387b20d92518c98110c528be407882092ab255439b4a2d93260afc4cb46f98dba1be4282899c94571da43cb87c08fe31fc40034413882610641b24a298fba1c32513c4a5093a1a4c2434a258fe200cc0034a238dde1bd433a4a0f941e194a501c3eb07e20d9242bc7ff10ad0e160d78253070a07ba3b5c1b503dd108637d842106650c4e18982e2872b1f2c2bc859513421cf43b58765072a1c743cb88fd0f810a06140898a91fb1bcc501489991320d723f5c3710a7e066441687eb113223f41ae82170a5128864198a1f937e001a50ec5a1095918ee31d86f90a31286e294882d12d223f250cc1ff0732081250bc6f70de219d2427c969109d027e04f8992942b1e843214a138ece159c3b64a118caa283e0b58a0d9242282e4a588269413212443cc94b10f1281e3b589a0940b1fac47e852892f7248c4bd879094071bb433a4a018eca26824ffc76d134127f64c0888c811f023c00749fb90a2255c44e49f9923a19424fbc6f9133927d61008205009607524f9c9251245211e4b0884693e30794327487d901621f23f9c98112fd06363ba85d1043221443f9889d12020d740c685288fa71f4c4d249ef92ea25ca048c091133127b63e189a493d7183430d8263028e26724f4c417038a0eec13082010a86279e2b1852c93cb023400740998132264a4f1c84f12d220b24f0c5a90ed5277e21286330b52277433244258b52198a0eec1d903ba1292210c421084927762fb852c93b707f44c645a98b3a16a2212c42506c927660c181871381275e227844b1383001c4e0852893ab198433285630b5316a429649d3828204ec00749d193260d2c386470b8df61c2a4e7c7110ebd273642f88879296221a248c4b50966118423186750922003a485c54110ba2584485441d883a265a4e5c64d1393139c4e3c91d138b25d4474497b924a25ea4d8c9310cd91a0e17683288a7317ac4d8853911fa25a44a6467d8cfa1a0c18849c3800e1fec3fc49c1920626fe4a487f4937b1efc4d243c187720f041b249bb936e19524dcc6f1132d26de48e89b592ea216a4d9c59b0b4e14b24d8c5db0bca14a2279c5eb0ca905be09e814302de003c23184f28a7314e438d4741899613da1d1c3a3038e1d024d7c4cd001d26b624484650a5926ae23084f89353032c26949a78a32148406584d087131d7c3aa83890e71) (q (ReplayFast.packedGroup 6 0x1f5c4cf47cd934a267c3e689a28fbf1f8c4d047c9934a26843e489a28fb326843ec89a28f9726943e589a28fbb1f744d146598cb2267a3eac9a30fbe267a39fc7e7133d17064cf87d513490c063a287a10e7d0abe3a2849703ae1702154c2cb06020aa2111c301055d0466180822302be135408c4785932e274c4c5411584460c0426a815f02290a26111864903ae09040af82888e871e843a14493892e124a24ac4fb09291cae3c2872a85570b2c18082aa8a3b14744ce43338666265a248c9990922266a4d3c4d5134e26723c0c7850f011c0627d89a886370c6c27d87a10e011e0e3d087828443088c110423f847e263a17ec30105f90bee4ca82fb132d0bfe18d82fe8f3f1e7c4d1432d865a265a16fc2df13250b064cb82c113250b1e16582c685930c6c16442c38586264a162c31b05960b12215c31b04821e8421541d5848207520e8c1d7048207420e9c1d703a5069e0eb8223034d0fee111878506020fea1e6c7450596075c1e643e987d226521f6c3ed1345106620c89a4881f103c4cb4415882a265a12dc25b1321095e12b8990885326944c88429132d108e4d284231321107e4c8841f1349107620e89a48837264420d8996882f105c4c844118822264228cc51913391486290899c88db11b44cd4461933611844cc446b88d6266a22fc99b08be2662233c4671331118e4cd846313311196232899888d311a44cc42e985d2264a3b4c76913410816102898c8407080c4c647678ece2682258c4b1133112be2578998896b12d44cc44b389662662256c4ad13310c6618c8994894f129c4cc408b9332022c4c9409d9332262c04e899283f307e44c6409b9332262c04d898c812302444c5408d931602344c640979332025c4c940939326024c4c6417182e2262a04fc09f1331028616581d702be0282054c2cb03ae057c24b80a88147057c0eb849701450ab616582ac89d313a44cd44eb89d6266a267c4cf1339134626a84d089a713ec26944cd933613344ce40a582be125c16580a4822f0c0411184d5022d044e111830102be044a0acc4fb02be09040ac4157863609040af815682b70c6c27d815f02b505d60ba898a84c7098c4c8426784ce2642132c265132105de0bb898a82fb05f44c5451f8a3e26720d4c223035111be24b846e8b4326642d089a08b3b267c2ce89a0839b07344c841cf839e26420e3c991038e26321fac99507ea263a1fbc9a307ee2652085c9950216263a084c99b131604244ca4317862e26521a4c99513260d244c5433b932e265419d8992869f0d3c4ca434d93160d344ca433d932a0cf44cb410f932a043c4cd41039316040c4ca464789f61e84120864682bb0c6c27d824102b905ee0bd898a82f305e44c5417f82fe262a086c99b021a263a07fc99b01fe265207cc99b01f2262a082c99b020a262a2d4c9a10b52267a301c603131d13b6276899a89df13bc4cd45f7933e17dc4d149dd934627744cf4601933618044c745f5933617d44cf45fb9336267c2fd89a28c0b088c26a86490c09181e32487850c0d17f64cd898f0bfa267a304c7850446192426a86088f371e6c4d1462f933a18bc4cf4631934a18c44cf463f934a18fc4c84a158c9213ec50a46458c921e8412086448c7b264431e899c8c8326744d286411321096612c89908c73267c4d28639132118de4cf8637132118ce4c88633133d1996332899e8cbb19744cf465b8cb6267a331c663133d182e3c2822309aa182a4efc9911342268c4ef899e868f0d1c4cb434593160d144cb4279932209e44cf47d193421f444d247e593421f944cf435386a6264a1aac3551315190e3218264961b1e543c887150eea0d72585c91f0f8b25844af47bf8f8a0e7c3df46039346180c4cd4b098c3e194a583c16d02d201dc094833e84c309841018265018e0252582c16d02d201dc096833f93260cfc4cb45ab8b56167c2964b0380f601dc4cc85b58b6a26323bfc07902d91bfe3bf86ff0f892c0633186650c5e277251bc36d032d28ae1f683f306ca1cf45154a2f8bf616d41438664920704ac0b4487b825a2a0a414ca2f0a0d20261e283bd06c9200e389871111e51f6e3ed89dd0cc11fd603b80e302c61fd441482db101221ea3fbc713030e163c3fb47fb90b625d442247f783e228dc3af47f580ee058c411880310b608a4116820d0416061c0c28529120624143fb87fb0fea228400382b906b92bfe21f8318912f0adc15a84d88a37133428d480b9016225a57ec18704592bee095862d04a52be6244851a83ff07fc4c64af7924a20a257ac185137d2bce57787570eaa0ecc2c788a295e31e443ca87750ee62bbe389871511452a3e05f8a8e95db17d4296425d9366198a02bcae700ae0972575c17f020a023c0be48a391460d72574c5950ca52b9e12e82630ade074a572c5e70ca12b8e094861f141d2b8602e82e695bf16545074add861a0c4417682f1051a0a4452e4adb949a05b253cc3bb14f12b6612e89908a9b15344d042f985f2265a55ecabd088d2b5e405884c95ab0ef45404ad3841608244df4ab583622ad2568c9030a51097e12f8990959f09844c84acd8fce09e4331409f813e2632554c7e715512b2e0d8858503dd2a7e3698a9e959311242524a3d947a2642563c82b02d92b162f0820d04512ade0058ab6958723b44a5897895831dc43b987e093f7) (ReplayFast.packedGroup 6 0x282c0b44aaf8c1a186c30f81470a3d2aa62bc859109652a9e306861b0a412a9607a8101001d2a8e1bd82e8953706744ed4a2f891a148249cc94b12721a723d0c4e708961e82476c94b11d9257e4af8961130926de0818083001e0b0417249a58d4a1d724d1c72f0f6505d606980ef04d605d244dc96b11360d724cfc1bf15360d724ccc20715b1264632a898d936e08b23d0c4e709ca113452d46498d3e1d0a2d6c5a10b5a14b2321c4970e0913ee3d084fb0c92190c4c847bf8f7e2692130c999131a09844c845ab931a16ac4cf499d9606267a37fc99d13461bfc4d24a2b933a268c580899e9343268c4d28a2b1341266e4cd89a3133e26345178998901320244d047db933e1f6c4d1499595fe265228dc99b0a36267253fc99515aa268250bc9951552267a4cbca17132d29ee4d08a7b132129de4c88acd133d264e4cc8aa51325288e4c989a314fe26424c7c98f14ee264226ac99d15f2266224bca231339075e4ce84d51545057e0eb815f092e2ada47ec8fd13491d964cf876513410806100898c951b075c573899080af075c02b899085f30be44ca4a8195022652544cae1132529e64ca8991157e264a4e8c9d1132929ce4ca8abd132129c64c88a73132502564cc8095131929be4cf8a891321262e4c8899b15d6262a52cca79131928f64c68a8d132528a64ca89a5155e2632165c99b15da267a053c2cb092e075c0534a1d8596125c0af8aa684bb267c12e899883fb26344c8898b03fa263a197c995132e0cbc4c942bf932a265c15f8992935f26bc4cd40839316020c4c949e5931627944c64a19933626644d08a5913391d164c5899314e226421d1c9a50e8a26341d189909427265c537899c8edb26844d1876d131927d64c68a3d131505be4ce899b131605bc4cc4343932e26941a18992827f268409f89908bff266c2ff89a2811f262c04789908483263412089f48c77269431d899c9407268450e899893d326444f4898c8627265418989928827104c4d249f79406263a1cac9a5072a268a37cc6f913491c2e4d2870b132d27ae50c898c93c326844f0899e93ab284c4d049d39452268a4d9c98b13d62642210c99708422692379c6f313491bde37b89968ddf1bbc4ce46ed8dda2692118c231131d08ee11d898e8f7b1ef44d2421f931e087c4c847258e4a2682393c72713451c764d0871d13451e5e3cb89a284ab09544c843318662265a39ec9a10e7a26920e5c1cb13211c864d0872113450fc61f8898e8347068c4c6419b931a066c4c7419f931a067c4c7419d931e06744c641a5834a26320d0c1a1131907260e4898c838726340e1899083e707cc4c641c5931a07144c843bf93260efc4c645158a2a2672289c5131339122e4cc848b13391cee39d89a0884f2694213899087770eec4c643c7931a0f1c4c943c3878626320fbc1f713190f161e289a0877b0ef44d041f583ea26320fdc1fb13190f2e4d083cb13190fbe1f7899487e70fcc4d143f993460fe44c747998f32268a3cec79d134508de11b898e87d70fac4c745b9933226842dc898c854f0a9c4ca42a1932a0a844c942a5854a264a151c2a313250b8e171899285cb0b944c942e185c2264a14ec993053a265214fc995053e264a173c2e713250ee61dc899287830f044c94099931a02644c543c993420f244c944f589ea266a247c48f133102164cc8085131502264cc80891319021e4c68087132502064c68081131508764c7821d13211436286899c8a2f145c4ce413b932e04ec4c54141932e05044c54143933a050c4c5413d933a04f44c54153933a054c4cb4139931604e44c8414b932e052c4c8414f932e053c4c84151933a05444c8414d932205344ce41459322265c0a2898a8bf3267c2fc898e8e3f268438f89a28b5f26642d7898c8b6326842d8898c8c6b267c4d28635133912264ce84891331132e4ce84cb1335142e285899c8a1f143c4ce45118a2226724d6c99d135a2662246c999091a26720a4c99d132e05244c546f58dea26724d5c9f713491bf64ce86fd132d05564ce899702aa26420a3c99d1316051c4c846fb934a1bec4cb4341932e264c1a0898a86a3262c1a88992869726541a5899289ef13dc4cd44f189e2266a4d4c9991356266a3f3c9a113aa267a32fc65f133d10964cf842513411986330899e8b6b26642da899e8b4726342d189988b4b26342d289a08b3f267c2cf898c8b37267c2cd89988fc726644d9899e895712ac4cc44a9895226622dbc9a1133e16dc4c645ad934216b44cc45a7933e169c4cc45b39332267c2d989a08b7b19240eb84970b7916fe0eb86490e8a16fa2ddc649092e1d142dd47618ec226823b1c763134104464c7899b02222652083c98f1336041c4c5423d847a263a18ac315132908e611c898e846708cc4c740fb932a03ec4c740f7932a03dc4c54235846a263a117c22f131d04064c78101131505ce0b9898a81eb263c07a898a81fb266c07e898e84db2644136898e84ef264413b898a84e72644139898c84eb26444c68275133d09c64c8898b04e22632137c991131e09bc4cf426b931e2644135898a84d3263c4c882691319195e32b899e8507263c141899e84fb263c13e898c85030a044c7428593160a144c64287931a0a1c4cf427f931e263413f899e84f7263c4c6827b13151f3e4d0899f0f9e26923ebc9a11346))) (q (ReplayFast.packedGroup 6 0xcfc5954ba384fa2f3a1a4c34917512e761a48ba297270cf45ce4b91867a2e4a5c2c33d17212e0e1a28b8296ff1f945c24b7d84de2dfa5bac26f16f9277e3e88b748027078c00947d78fae277a53cc34b14f11f3e3e787e6931f09b44c74c09867e1c3251bc017146d301e20d8336980b27d407c89e4877709b460243a58776105c1d24ae78c7e2b9a602c9f70776105c2234c03829e003a600c5a309592ffe0a8800e821b03f408643a5838a0e925fec0e30bd62f42300c6010a592fee0e2826497f3106c0aa833897ef05340074bf5856624c25f9c2870b5628aa5f8c2b305b52fbe1438bd50596167c317866297872f0c5a94b578b5e2d5a5f6c61d141d2fae22f852c97d31f8c5bc4be785da22825f2c28d05b92f8e0d8861904a52f865ed83f308252f7e0dd825297bb0fcc1f684130782111a5edc44707da2962596c2e700ba0592595cb2d16552f6625b84e497af23cc3ae4bd58b562d32576c7090d4212ba4afc92b12bd219e2bc85910cc5216e1038228909b12c457681fe83b3227c327820b041224744938975117e216c433884d045a094c0ec893e97a71f8c332495f91e62a644af875c80e301c41478b5a913f08a41288a3110b1218e2268a9f1586139a169c40b0c9e0b4c48d872f0dce0f364c0889e86eb111c1ba83fb06c60f32421c845108625d44c0885b10c62c360c1822c94eb11dc25148d789ce235c252441993ee0ee420c844692ff198c2fc89738c6214b249fc1ef03e206bc0d68185030626fa497c4e514ea139a491c7330eb922c64c0872d113f25fc3dd46b393ca05f224dc17f02f604ec4f2418d83e206343dc42d38b2a187c2f5864f123a249c48d892312ea22fc4c0892512e62134458890f12ca1e543c887110e261dcc3b88ac111e619b40d88929125e15844b48949127e227c58683ad08122b2c3ae839305a6126c35947f5876a2b2c3fa4bd18b2223165b4816c87cf107446287c1067203241f382fc979f2cac1f58a58969310542078b48979b16ac3324bcb825618745e04bc9898e06fc470883b92ae20ea526c0e30bd6293448148df92d2237a5e3c5ab16f12f162c88654978728345844bc18b22283a5dfc5e7177b19445ddca0d02d124de38882910d5a0c44343888512c224da495c2f10ee21b843dc8acd06511fbe33684850fde24aa5dcc6930cda1acc4948969127d2ede15b82b314b92cae5958446976b11c42574bb38bce1952462c41d066522364a488c491072e2c411882112ea2604441888d17632a1456e4b6b8256048c5b584c8975f01dc0b64bad8ac616fa5d3c17d174e05fa5d5c0850122023c00780f702f52ea63a28ba3174f040c0474ba591ee27940be8ba502fd2416081800e91ef03dc09e817a91b7241429444db80ba02344f2809b0ca203dc2c886b1124205ec4a5811b0f0a04f447b88db0dd623a428284db09492e960818143001d136627284bd097613625d1c17d02f603dc0414ba1835e07ba5cdc273173629ca5cfc5a30a592e765c88b9b87d229625ccc6ad139d2a2603b8a88972f139427384bb097a113422784d8972b29fc5394b438d0a2d0a5c9ca7f1723111c20a8a80971f106c1398446971b26d44114b8385022e0a5b9c26d08362dca3b4c5750ed12e2e03b8162971323c4445c8bf11152e1e1868aff10452e161418b8396562dca5c0c52b16d92d6e5ad831095f32be4194486390c62234128832906560824178889696ff16a45bec6650cc617e45bdc6330a592de633286630bf22dde317852c96eb2dcc20c89f696e7111c1de89f696e314f400c819896df0bb41864a87851a2a1a450c8a106b92db625684b5009e12525b5c7fd11cd2da6506865496cf29345a94b65949a2d82592c05d16492d8e096861b02ce28343254b6181ce05b23c0c12d141d0f8e2b189bd0f8e0f8c3c04b5f8252283a47ac8f50a0d2d7600f811691d324744908975129623a446d84a308ea11cc3d04b5b85ba220c4ba887496b30ea416d489992d222623f4c9690fd12d5e22f84ac96ab2b1c4934b53825205a257cc32b05e22be25a8ca8b03522d3e101802115152d361438664968f10445a34b4b87da2d261f98364968f105c1b24b4589ca139c52d8291168719e416e4b418c3e102c0948250967f0a34188487792c221da59ec4b3096a1a84345867496771a2c2374b3987b60bfa449c94b11252cde3ec870c877f017403c83bf05cd2cd61fb85eb07e92cce2f385eb02212cc6207841506c9042e1368a2281f703ec085800e951f012454748bb917a22ea597c31505c521c643881be965b0ee44fb4b2b882a27da594c04b07492c9e0958504964b01ec03b8b238b72080a550c05d00f601dc390482782c6208c41389751296216c432822d0452094c0c2818304122a82390c5b90965004e009853514410b1e35182c6878b0f1439087d913fd2c86158805a963f16b42594b1d891a12ca340c6d30d021e5258dc6fd0e0d2c663e8870c8a73165403e86b103de07c416e875d0ebe0e442af8187052214e44988b178c22193a58ac9ab0a412c4e27584ae96231dcc3c84b0f932e1c1a581c6410a3d28964ab8a249603247457fc97511052be6177889695db15cc24a4aeb8af2164425a4ae7838e2b3a570c44909cd0436086800e95ab11242784acd9016262255fc5910b2a027a3adc71b0eb52af60968168956f) (q (ReplayFast.packedGroup 6 0x7c20ecc52b0c8903c6607811b03da03c4614859103b204ec3c2870d08822e7c0bf41d98c3e194c09ec9271242246c5328a550fe611ba078c1ed0236303c09e893302860524008840b05fe05fc48482810b260fdc6078c291212187c4d7864f124e29941288253041206b43df87f10766206c07881d883db30a46128c0f13a6187c08d85910ca6249c532892114aa246c3f9846f0f0a004409d8c27123e1f1456b891d13de26d41b9840308121ebc14085eb03da09341138229035a061406d89be83db10242018243041a08240f683b30a0107b649f81ed00ce2bd23d7c13b023605fc60c899b0d620ed427a875d096e1ebc282437395ae29942c8861f04a2094c5f181ad035e1fac2f5820d04161efc1b98af08fd70a040bf87eb183111be375840b0a0e14143dc825108ea11dc25b80b90b9e1aec27a84f7098e2fcc2a588e10022241c33b846e8a03292445088e7138611dc28385010dbe131a612c9d3185204f46138933002205240a1811b181e26bc6124c298fbe1c32613c28513ca05fa612c40b0c3e1644327892714ca094c128891f0f8a2b5c5f181af184a0a040bf89610fd7017435883b503e21fac3af4c258816187c327892714ca094c0d781ad17c60944169820b041a1efc1b9caef076606141b9830703b126be2ea85eb135e0a040bf4c238dba1c1a517c9ab0c8228ba610c28f062119ce23184f509a6181c339852b0a8612542584b9f804a008c27a8b9f0631307e22e895b8382210446447399492256c39c42ff9336008c17f4b3996720c6260ec46111f9306e37d8706983305fc0bd813b0105305e14782dc878707fc1e181a8982b0b2c3188c138b3e198a421c89f10860824105893e982322345364c0f8fa61c32606c5c117a9197629585450c8e1972605c8e510fd268e4e18bf313621dcc4d14bf38ffa239c2634b85970a0ee45404bed8af2164c1e589fe97d71f441f68b4b10121cf45034be188be1f8c29686310cb52ca60268b28933701244cd4b9f8d96134a59dc5e50bb614a2589c46109e1297e004800d0225295e08280f9001d054e0a982c1067116c62d285b08f7f193c4938a650f3309441298209041606bc4df44a78f960fcc1f687990f7e0d9202dc4f912ea016c23184a71267050c09e800e8f3f24cc3f1865a8e3f16a432d862f0c6a14b438f87838f3e0f7c3c145b18b6214b250cc61f0ca124d629d845c8aef2b442948a1f108204741048169104228c4128824d081206fa0b7c665126a198a02dc4f70e8205bc28584cd0aee016a4cdc025001d26060488085001e133427a854b0c0d25d60bd817f028604f44b5c091001d25a627b8577143125860bd817f027a020a4abc3b50b2e1fdc52b49518c5e143c296854509e1253e4a284f89283142c2448940921717c40c38713121608924a5c50b162513a62748942929303740c18163171a08b24a2c2e905ce1a2c52f405b89f212cc231846108be16bc2df800f0cea15a4351805a928716b425645778a1e142c36184f9135e118422f84ab009619d4296869f0aed10963f2842492832fac278493d84160f5e3ba83d68b0b161449dc7310eb924d631782ca926718bc165852d08be13e2286c46309ea13e428686070a8612c228ec5af096913ae28e84eb0b5e12c2087c0ff021e003a496c02f167524a6266800f0336276c10285690c0214b4492c54509f1246602982e68b5f16bc5cf491788c212ba48ac5670a59244622f85af0961243e27a84f708be181a359c2850d652436011802505ff0c6427a83e909960bfa484c2851749129e0bc8091010a003c26684f5094e14720d2c1a50a5905c619b81710d96133417e417189ee147c28e856b0c0105be0b8816e868303dc1a041fd846607f245ec7d5133520de45e8836910322f44404841917a210246dc91911b5239648c88e491a3246446848c79232231a41fc919107d238e4a488e2919f2524467486f929221ba483c9571259229e4ab88a686bb255c1ae47f192ae1fc2480c95712a1230e4ab88c2914b25ac452400792d6001a465c96b129d20be4b5882e915f25a445748bf92d2232a1b9c8bf06e502f649280bc91df249447748f9924a23e2430c92510c122de4a588b68ac325842b0481992c22062408c9611021011e4b080468fdb25843f646c192ea1b02343c9750d0d174e4ba85d28a8325d42a0481792ea205a406c975101900764ba801c91572604455480593022012400c98110011b064a086c091ff251436048b792861b0234ec93b0d3922d649e869c8d0f24d4343466d926619b2457c9290cd9174e48a85d2915b245c2e9456192221582455c90f0ac115064848540915324342a04529920e14a2453c9010a51229647f852887af22dc1eb489d916a0f5a1c9c8af07252066456839286e722ac1b94817914a0dca40ac8a906e52046453837286bb22741ae40bd903202f2406c8170179201640a80bc808f20440234801901a011a00ec80100391fb6402801c800f1fb40034ba793ea03dc13889e5174d136e26d809890c71b4c4314a4d8c3a293249bc6d5126d26863e489a0936f04ac5f6487b8dd621ea1a0c341136d07f611881fc96932d245ed4b6b816a2daa5d5cbab174d0f8e2b383e2877f01ec1df417581ce05d24d9c61f1365291e2ca8a4693d309cc4f44bdd8faa2fca5e7c7cb17c12ea63e58bdc9657) (ReplayFast.packedGroup 6 0x37c06b8921123e201c3e284a3094a1c34383846f0fba1b7424b84790cee149a465c05b0b221af406f80d70d561a9438687070fba1b7424b8527178a194c2ea85e30bb2185c27b84f915a213342368a1f0066003a293c0df01ae249c490882b100e05ac09280070fe21ff446688e10cda0bc43678771116e12dc26284f50a4e11245134747802a164402d841b18121f4c3ee8bfd10de249c415816d02d61d1c08d881a90df30243e985910ca6186c58d481b9242201c25284490f0313e4300826d13ee08dc0e78ad88e8f037c06b85910d561a9438386dd0dfa186c3298a0f123a246c09389ef0fe61ff433686cf0ee21ecc3a3878c8e372234568422f845e097a38bc6170c22228a35ec61b0f0119662c88bc50ca6175430d87408a7305ac50888250baa236456484f889d7047c06b82ef170e05a2237c0070fd2233446084870cce1cbc49a875487af001c436432f97321d7c4d888c71269076633f845c827b3024383843b065d03ce23987e0802b164402d8c0f1612248440389271056187c237813d0d6201ec5288b5f136e283c0b684a509461bf4509811b023a034c00a844908e21f743f884f90a42206c07981d90c0d04f61eb846f0b22016c6078b09124e20ac30f812915c605a402e807901a60f1c09e84a18e0e0ba4150849688df016c60780f907af164402d8c0f1612248452a89271056187c38386dd0dfa26e45e58b270256017403c807b096e05a41e380d3128a13d207cc5911612249c532861f02522b8c2058bc300ba01e403d806300de094c07180d7078e001c0d5827d1072080c4ed819f0b7615540df838313ed016e02d80f904ee0f5a1f2c7b908de1eea1ebc98b010a024452b808f02f50576246815c871f175427c43398fce0b2c2ce86330cc503e607c881085fb070415e886f107903e607c8c28821303a4586410784d605ea07cc05b04ee262c0838145083605ec07c810914ae0134025833906622b644dc827187ca0bf2083c05b04ee303c29c810900b609c413b898b181e017429c80f901060ed43588a570066041c2c9838f0c362ba4493892110fa2b5c40382dd05b617c40f781f1094a2ab414882b3030e307a1c7cc0f00b609c413b898b00ba14e40698107151e03e40418a570066013c1c783b50d62164c24b867709422474493891f13e626d457f887d15ae1f1416d85f103de0bfc0f8875f0b0a19641598187038220e4465800711361c6c10882ef08020f5a250cc0f00b609c413b898b00ba14e40698107151e03e40418a570066013c1c784970cee1b741da86b10b260b4c275885d110a261432c896712c621f456b880705b617c40f782ff03e20acc0c389310c2e1cc42ae87bb09421004608845c8cb30ed43ae875f0b0a1cbc39981d115ba23cc46d82f10d9e254c184828d0e3513ae1da8593108e21dc3e284ea871f0ed435885930e122a9c3ee85eb0fee193c48e8927123e26d443e8ad70f8a08a416d85f103de1d742c2838f038224c441c8211000d14e64c582710b261d140bd80a70236051c4cd861b0dd613d427c84b70baa1414521864a84e309c4602898a89d70bfc29c42d38bb62c5a0e8c1870bca08b209dc4d309e9016e02d8c28826b17645884105899a125c23084f480b7016c40840f1891a05f432c84b280b703c4607861f026a1c343ee805b01a6041c08280f914ae17ac3c28033010a1acc2ca864f123a247c4da822d04521c5c0c18185041608242aa81b10e62270c450856107060eb4204881908e20744590405b81e204d438687dd181e187c16984eb00b6175414282810b2a193c493891b15ae1fcc09d805d010a0274048800f076a1c1c056893f0dba100c339c7750f7104ee0bc8785028204ec339450d8e0e26e4248446f91e61af423744eb82fe05ec048878485a726a4587413581e204d4083810501f2295c04282d3050a1acc02a8051122216bc1e1c3c304050b4e09a8a570066041c08480d30b2a0b4a0c6c48d09d6057648b8496826b03c409a8285013605fa09ac15d181e03c402d813513a61654205861f0bd6193c4938a6515ae094410582090e1a11040bf805d013a0ed449f415d981e03c402d86eb026a102c30f828102fe05ec02e8085013a026c0ae83b50b2a1c3405680cb0fba13dc2ea86010c9e1554493891b14ca2b5c3f98251070a063202dc97500b61c3414087dd130205e42868932934b086424288cf10a503c607888118e7e1c323f5c62f05962542276c66109da28fa3dfc5e116211ebe46d88f3134a26c2322c75f10061d722f8c18300e607c2280c2ef01b60c3214bc7130be21e52078cc2901e203e452b829702821acc2c985010066041c0698c0f0c3e2ba448e891f136a19144e987178bd608a4116820d0d6b08244ec4645836211cc3988560852f14040788a570066041c0848c0f18521bac09a840b0c3e164432989271242246c48f8a6514aa1fcc12882530a0e14143dd87b9041a082c104855f08ea1aec3998bf3098e238441d8907114e0d740df8297030e1c5c1d988108a0303c452b8033020e042407c810501a624cc61486b30b222c6c169cc0f1852274c205861f0bd60b4c32786cf0daa247448d89b50fe608b41148183030e08243fe8a990dce19b2237c6b5061903c6078817b06e7110438642ff8766090e0c281f083db1eec3dc8a990e661dd40c38a6d0766)))) (q (q (ReplayFast.packedGroup 6 0x2e643ae895700861ccc4ad4317888a016c031807b010e0dcc35880150b2209cc5cd80cb08a21f4c18b83f50c36194c4908807094a112427a84f90c0e134c2a1854f143a27ac5404445888a2c6a228c05b025a01ec29c444580b6018c0438b3506e611141fa870d076a01ec35885910fba14e432a8bd1024a047c493891f01ba21f456b87c50fd20b7417f8b9910d20a6a222c05b00c6021c59a837300f61ac400a85911736032c3e983f50a7219545e88125023e248448f80dd100e1f143f484a3094a230423785230e621174388875485f3053c20d82731736070c56c87d304ca13ec110852b0ac60be402683c286e7021c02d806301a601ec59a8bd0862f26e438342b1843a134c11b84f6854307144fb422f838e08dc567421f892e057e0af81510a22053427a846d001d057e0af846b08da05c41318265043a070c00741718c7a14b20afc4f509f2143c30081c704c9044614786b1094612942288ad1119e121c335872f0d360b64439887913fa258c19287af0eaa0bb41d58aee81ab0c74184408781aa306c4e9805b0b22021c03186b100f614e408d801501aa106c5fe826d1036194c306861b04c61bf410f817081ab303c043806300b6274c051c5910d6201ec29c8125025a047c05140cb84e61f74064cbdb082e2d2a051c07b0d6216445fe80a3124e248448f882b100e1f140b684a3094a037c224846f09f2155430040a380f61ac42c88bc50ca617542ec85e30c2e13e429484490ffa129406f8ac711b9021e031805b00f61ac400a859101a605b4412884710ee236425184a5010e0ed416e82db168607c40f7828f008214f41c6855d183d021e031805b00f6005413980870fa62f3c5fe83ba810f018c358805b0b2201ec069816d104a236425184711416248400a80870ca6186c0aa86fd154d021e02d806300f6164435880d302da209446c84a50946282c49088770e1a1c1c3e987dd17a2194c35e8bfd0bc6176430b8497021a2b4433b8033111a233c22e8487051e1a6c16c406f896e13d2031c37300c6005453c843b00b6018c00a8591181e01bc06583f5027a2cd432a891d136a249c4158921100e044406a80dd15020e0c1588a5513de1c1c04386dd02be08bc06480a2845f01e4096861b0a0e141423b8473096e1fc457884f5128e1adc22487f90db504461f78b4715020fd409e805b00f20594117812d039612840af80a3921a028a065c05b00f2034c08780cb0222106c60482c1029e111459783308223016c59a8655124e20ac0b2812d13a2111406440cb821e034c02d807905622ccc32a89271056059408d80cb025a106c16083170661032e53c843b01931c1c2508497009a0a84171406f80c600542c88273078e01bc02e83ef166a2d1c32a891d07ea2a044da81c513b6080c0c08549044e16ec1038563159d01be00a827305620f1c0318b9b181e164402d8111027a0fbc59a8655123a26d45a383f515020fa40e2865900de28f4043406f8192032c0378994810f1c1c04384a08cb309cc56c8207044e08840c080cd019e2a2c4ca84f509ee150c496422f82ca08a408d899882230f1c13980d3022203fc087822f166628f40e1891d124e276c10189b5105606042a48165044a16ec08d82070ac6097a23cc7150eea1dc452e43bf87a2086a151cb010ca9058637e8bf882a719c4337831a8163178c2ec8528810f0ba417386a306361b0c037c4f509ee152c4964063981e005402d816101a6054c02e807900c601bc13982b1045e247449389b5105605a408d808708360efc4fb85eb016208a2043c11b078e0054139805b025a021c52f870705d20b9c37a802902260b24060841707422b62043c3c704e604340e1808713b6080c31e85490b7508be2c88bc50ca617ac306861b021a0544043415382c2164402d80d302da282c490865302a62f442e1860d104a236442380150d7a185c38687dd17fa178c08688a5140a00cc0a88839119a23045138707092e19dc22e8019010e07ae0f883ad038207aa043c26d078e021c0e1822f13b5054e00a805b083630243e987dd0c362ff437e81530219058600a805b08f2017403c83c70e8e05841518bc50baa1c3434586590fa51a2e4a787068547016c493882b02d2046c09683c704e61c1c17482e7092e1a2c15282a309ea143c266800f03860b0c132841106c90ac63ee8a2282c31d1c02d847900de018c03c80150b22038c06b83bb0ffa1f4c3ee8161178a194c2f185d90c2e14a20b0c01500b601e407183bb0fba1f4c037806301ae1ff44e18161078e01742c8891d124e247c4f7880b0f8a20741588706860b1fc4470861b0dd6141426389a30daa04d2158c6dd15060b9c158832b064e101c18288a10e2a1d543d3878c903b1aac352870705ce19b436e82b105e20c9a3a3c05b08f201e400a827300de018c20d8c0910de1f4c3ee891d124e26d441583bf13ee038c2f581690452046c058c20701622b641318007038e207450a8136877f28b41df44798b22016c3a3847902da2f4441188251416175446c89210e1a13dc27c86530fa61f7425b84490e0e185c30885e3094a1b7456886ab0d4a292c56082f10d9e1b0223cc01500b6038c13684790fa6106223cc05b01be035c3a38591119614e40928a1f08f22f1432986170c221c3456885e30fb911e63a3805b0b22232c29c81250d7a) (q (ReplayFast.packedGroup 6 0x1ede27a8a3f091a043a3dac40b0f751eb657c8acd15311ea616e82db0522225a338c82114161fcc490864f0afa162456086710f6d1d4644c882d032d1d263c787a70ea919c63a4878e898b20843d687f30ee61ee2001c6170c22187c2f58823104226d44f789fd045a08a418280030dce1ea4525878f0e262b42255c28f051a26fa182c7110daa1e5201cc039185108f602e85790965088e086848d128500e638680390fb9087e244850b0bfe2c4a01cc0150e0e1b74386805b087610bc220821f0c3604b419281530446102c1ad892b00ba0e3c0b480d701be08f401b803915f60cac4498864847b186c3fe8457123a248448d89ef14aa1fcc182422387e227dc36e82b115be2ba411e805d12420ba452a82230a0e118c5da42b193ee0714158810d047202244ed42b193ee071425586c30e020ac456c44ab898a13d454584ab13b5131611c823b09ed08f61ad805d00ee07142d78202843f0054383870d00b6125c262821f119608f4438421f90e601dc10f44c5802a1c1c386842f0882125c23084c50ce21e94205861f00b61d4433b86dd01c617ac44f820d02d21eb6411882114162bfc3f9892107ca162432747a588c214941318151029a1454288800f095e007c27a4751823604a429282628ce30f741fd8233046e13e2292c4610a2605c428784ad0a862c4a262c37f06f61a3222bc6510ca615f4058438f9042282c52089210a0e194c2388aa886b705ac5078adf149e20842ea8a410a0e141423884b7155213dc044810c864b038c4884003950a2a0c2f586110c2e2bbc3c787ad15f2000c0c789fa863b17ac1fe8b4706ce0c9418e85230afa1f0a192c5eb0a4a1dcc4258a99130626244da89ef10fa08b43c78a210e9a1d4460b431d8bd60c742c48a991306262443e8670863b17ac3278879123a21dc33840d58b1214a40b687fd104220943f980d4846b0ff45a38367046a21744428977045208b41c7828f03220c2445382ed10a2086a11ac8770f8a19c4447898301aa1ff450f88e70a52131438982350eb21cbc3d2866d0f1e0bc436788b712f108d61d58a6d0eea0bb43c7832512fa0b34445830881ab21dc1478235032208b442f888701aa0c241d582ed05e20c74524866d0d4e0b6211ac28f10ee229c50288511182115c3f682351112221c43089790452086c1ad877515e21ed43c786cf100519c64da8aff13de08a41168235071f287c52288530e2619c410d4235851e064406a830911b60eac5f3421f892e118433b86dd043e21cc1da8595017a187c2058891108e07c40c588211236058c32780d3071d062e4fe87f315f2062c54c40bd90e6165424b84610cee1b7413680bd046a13d427c850b0a1e14442ea8601095a193c2b4892704ca202c41583fd125908d64398595092e19dc36e80d3021a058c0ae81511042282c02587f3124208d432783fd0bc62a6205ec8730b2a0ed424b84610cee1b7430686110c2e234c08284f509f212dc28585110baa180425784ad0ad2099412f83fd040e224443b80bd0066000415a800f15f20b5c011888f112a1a344f78af70e1e058c183c3070f2902f61da8891108e07bc0f88877125210cc06b82ef017a225457c489191222094496caf901be058a469c0d3021a058c019848d02ba05444118825147e012c49484b704be0bbc103880c90e7125c2308917021a041427a809510e5087e24b84610cee1b7408d8129024a047c136821f0b2a0b3c27a84f90a16143c2ea8601095a15542b4826507fa1ca4425892910f11ca62ca811f024a04a43088929123e1952167c595076a09b408d849708c219dc36e80d3021a12340ae84ad00960b3c11a83fd168e212c43c88771252155429185bf15321ca44c1868d15fe0a2c06a4879930a247c54c85e30c9d212e29285d90f872a643e1864e846b2b6413282350a1e2c4a167c595076a046c33b860d0c22185c13283fd1252221444884831092212c43c896501aa0a2c147868d0ffa1c3c3ac875f0e5e0b3c33682f10649035606a82d6890724a44488985076a07c40f7892d0ffa287c4698529107a120c38981c105661ccc192875905e2258c33686a7127124b61da818b086624c443c873312c61d743da86a7158124a61da884710ee1f140f881ef08661ff450f8529107a1c4c0e087330eb110ce147818b17ea0b5a10fc26d092e118448b810d020a13d410f8095086624a248bc08902b924462f58bbc8c7b18f426a443784be10dc133490d8b2a2312465c49708c2041427a899310e7142c257487188c22c4c27c894b099a264a437c931140a000423b88c114c5090e1d782429073215c473481d8b261af240dc71d13aa17fa00ac01518511d1e39e8b4a884f265c38444238846109c1b246db841208a234dc18113b50f5e1eb82bc8d1721dc41246718eea1e3a32cc7d30e1107ae3fe8a1f0a5220f40c381ea8b77003c0cd89da8a73299c0b54451840a276c2b481d4849b17942ed8b3b10e21ff4104824c810f1c540434445924e20ac3bf41d98bb6128c25284731676281452488c103b22dba1b9c6b1076a12940f882dd168614f400c828d14d50c5e30d86eb10f6192c54285d901622bbc524808787621d7a031c30905e2292a00ac05b002a018c03d8087088a0c5c1fa870d076a1ac42c887d30fba186c32989271242247c56b88070f8a17c40f784a30b0a) (ReplayFast.packedGroup 6 0x13cc103859504e6098c0adc0bf02b50356003834f14be0d4c06a85a30d721c1424b8461096a12bc2b285bf0a86250206ac0d504e6001c1a9834f0d72034c38289ab092e118429285af02d212b425a80030a2a02541fe80c104c5000e4118003046b2bfc36740d5823e049413985eb000e0d3c1a986b901a61c1436e89ab092e19dc23085af096a017404a82d301821e945a3831d06ce184430b80d50bd60c7430b82348b47007c050448f8112168c24784b29017160449d437b86f60aa23fdc11b025228ba3e1c4730e62141c3dd88f9130d131626288a08f6f0f845eb47818dce26c2343c2910d0d1d8e27d856304c90e3e1ad816900ba0e3a02cc05904c91b3e17886cf06191d4e2a3868c85cb1b8417246f7851e0b62362cb550ca5150638985408d7310fc00344c585de270a001c5eb1046000c4f78305098919c63538a4a85a7101c2008125023e0c8418f84ab06122214444887710c227cc16b82d904520ec43a982d313f5131641189ef098a1b9c33846a3850e2e4a349c63904ea3054330456f8ee21ae43c8451b892e143623084ac89ff12242308c0082a711ac0a944c394e227da22fc5ab0561116631b866088831ff40d98a4887c31aac4e742e585e21b3c3b886c08587097c13283e105850b2617282e9072e0b221e1c07b0baa17f416586310452198c10482870fea165c1da85f08667231c22e42f98252102c0b188911042211c4fe85f115f10b0e12f851b04410ac613c873f14ee199431982ca855b1dcc2e3879083db1f8c25a415d8b3612520a9c4f909e20314269413d8fc612b2003c007102104ee02e899d00ee2d3414385fd059617d412e856f0ad60f0c23184b081ff102c316812d02c620844128a3113fa1fcc43b8afb10f60cac54283290f76157c02082ef09560b741d883b5133d01be13c825d0c660b2c5e9405380de014c030806d0ff901be06b812102d1016e05687fc80a705b40b580d701be049c3fe4039823604a45814007981e274c38680070fbd005619b80530665001e03780390c36016c00a80070e0e1b744cb89b90cee11840a98ae9123a249c490891b136a2b5c4158a550fe6057407f83f50c3605742ca85eb027503fe09e80ff132504ee02e82ff076a07c40f78183030e2a641c581ed0276034c08782ad0066048450f8a6d07a208a20f6c00b001a02820aec4af096a11c42b284ff0b7e12dc2a184f082a70054383899708c21bdc0a9809501fe13e41fa85af1702181a0a9c0150e0e265c23086f70dba016c3868aeb095e12d432985a303da12540ae8009001a0be2045c57f15a101be61487070072186c00a8007132e118403786510ca62ba42ea8aeb09e213e4062809480df0054003899708c21b740a980390c36016c4908a5503da022c08d814f0a0a0434037408b802a001c386803902a6265c230805b0c361b740f6815d0b2a09b420d892710562b5c4dc808b175e01dc1da80d303de13d40d584d3019e2b62045c26d000e106c00a899708c21e0400a8007132e118408680fd01161434257856500b213ea0f6c92114aa249c415812b164e12dc27a80d30559057620d827d08760ac20a9c03900b6005400387070bd6186c328891d13de0c1407189b5045208b448d87f312422954493882b0dba265c37b8461055a046c0958153021207440c28a9907a207b20a9c41b0bd6038c328891d136a08a4103827315b2070c0a9815c855b0594283805d176907b609581270242287c4298a6d04361ccc3b987b282bb027c25a84af0b4612520a9c5eb01c6194448e89b50452081c493882b02da2ebc526832500ba106c139811b096a12bc1318563092900ee479875680732c6c003c00700720fda003c70d0fbe00e41fa801502ba1bac02d812d0c3600e459a8651124229542838471007629f438386c503da0174257846308be249c415815300ee181c27b810f000e0b0c54040078dd604b430d86511242295428384711552247c3e2800705ce1cbc34983a70eb9054e01c870702a61c3422c899515020fbc21d8441055a06a417383a113b5116602d812d01a605a20f6c12d0c361944493882b02ca034c27a84f708be116201dc15d00720054383870d00b604b430d8b3506361a3c35086a30076293c02e872109661d8c544403b87ea001e30d86eb025a19444908a550a0a141c0f684b700ba00ec55484af0966112422f85af00d616fc2aa8607090a13dc46680d3000e130c05c890b114907b630d86eb025a19444908a550a0a12dc493882b02ca034c48741eb8d6e131a0aecc29002a00e4383849708c2016c0f58b3502ba142c25784ad00ba15e40f6864f124e20ac3db816283db005401c870702ba133424b84610a1612bc4c98095076a12b42bc805d0a22143c386805b03d62cd430f81ed0f6f034c27c854308b3181c1fa41ed82c6208c41289b5108e07bc0d583f510b610da0aec49708c22c4c27a810f091a057448b84ad151e150c5d687b683d7016c08f81250252046c00a80390e1a2cd438386dd092e19dc23085250f6e133428584af095a250c02e8095132615e41da84591386287c0f5864f124e246c56b87f303e20fd40f681850802101c45041eb8c22185c0f5445980ba04a408d8011001e012c21b820707ea03740c182250ff607c20f5c5790fd21ff4460852908b21c4c1fa87fd0a52061c0f58ad71151))) (q (ReplayFast.packedGroup 6 0xc0038353069e1ae40448021014a0c741fc80a5025a034c03d8167141624844108a3110462bfc4128a5f02b6018c0e5431d800e0f2c2168b4b062f1cf43b387970e3a23f43e0424d8b4a08e639d8a0680c7187446c85910d6212942518abb0c9a11cc23b806284470eac5f840638bb617945688b4b07062b74126867f051e018a0e5c41f04e60fb45a581c503962b62052c3f90c3604b4069807b02ce208452089fd1462297c111815b04e62f041e582390b4a071c5a780a5040508e61f683f304e62d1c1b281c509f5008600183f9011204b4001800706a60d3c35c80d302d2208451889fd1482008430e82230e0a1b7447e86f90a0e118425b847109e230042ff42238c3a04b4375840b16822c9c542850715f60ca410682090aba010c1788bc880430224003834f14be056c00186b9004204fe20f82730e0a23f43798461027e099431f82018b5e2db209fc1c5169500860448007025a034c0b48a0b1242208452089fd10462bfc0018353069e1ae4375861b10f6141c2828a8508e207ac1e585b9027e1c843b683c5004206a20f5c4b701a6194c328857d0b1217542ed88db15a213c445088e308c60a340898311015a07aa044c6b9011202c20e5c0c10441022600183f90006022435c81cb0402001c069835300f61b120e5c00301121ae40e582018b222fb4382871d092d072e003834f06a6000c04486b901aa0f2c38280fd1036125a088c4710a3103f635c87050dde125c38e878281ab185c30880d300f605b45058921104a1f1446c882315fe1ac42528655089217542f28b3b09e22b4426584cd111a1e0c089870f00221d7c22e83b1075619fc5b78a4881131ae43828059892e087c27f8b570a59000e0038353000601ec044859300b226dc03d85930d7a034c20f80d5021a03f430686c481fb09b411989f703962b3a07cc3a7101207bc0d5898e81ab034c5d78a0b1242164c27940598112001c1a980030b2601ec35c805915c602c202cc089000e0d4c0698003175e282c490882511b221dc411859300f61ae432a86c50baa17ac2f185d90c1a09b4086803302a2035420f8059162903560038353069e185c568888d119e289c22484f1096e0b9438284970cee292c22e86a9056e1bda058c9ab0e0902260038353000601ec1a780d3011204b40b388231042282c4da8aff13fa290449080b117960f2c06a80fd04fa26dc2bc811081ab18742f58ac50d9e08b4326857b0b0e14a4568883711c628dc18e83110daa292a058c07b01a604b40b388210fe629044fe80d5079602c452f81c301f20ff420f8b470dd6186c43d8367150a141c3dd889b08ea11cc4aa40b184e601ec069812d02ce282c4908823136a04342f58325045208b420f82070302056c131860d0c9a15e405840d580f6034c09681671416248441287c511b221dc41089fd0b221ac45fe8abb0946043423981c301aa107c07c83a714b20b6c16e875d079e0acc146873881f309cc11c823313b62a3c56c40d5825a0c5a044c00706a6000c03d834f0d72034c38286dd1356022407c8ae316a6187c20583cb0af220844588a068113001c1a980030d721c1424b89ab0dba0d3c139867701120f2c06a80fd0b62044611c820081ab034c03d816d1416248441189b50bd619541168579030202c61008a1d04090226069807b02da282c490882511b216443588bfd17a2194c252810d0bc6176430686170066070c0a88ad104ca22341fe811108b9000e0038353069e1ae406980030e0a1b7406a8129044618745a9882114162904490850708e20e3c0868033011202c447e8461128502260448720871f17ac192864d11fa15e4286422381aa04a400186b90e0a1b74003835301a626ac24b861f081611841c78077044617ac1e6c89f0416209a1c7c3cb0b72281c0b4872d079a208206ac0030d721c1436e800706a60d3c06980d5025a0e3c136810d01fa00cc21980b111fa1bb423085ad1286013c24840b180ee04b40b4882510ee20844fe861b10f62a1436288291526293c2c5857f0b8a02c45688a49119e0ebc1468485056e0b5a219c3cb03860224591438f800e034c0b48823136a1ae43828353069e297c2f5822d030204fc2d1832511fa1bcc23084b5095e168424a43258c360c9209fc70504e60f2c2dc8a07027e2a2c34f81c516da1d0c60e40d580061ae4382800706a60d3c37a89ab092e1184111846114be03542d185ad09690b4e133843504bd035623083cb0b7213fc4ff8a07095a12d439187250e86250400f8095035203044f44003800e0d3c06a81290006187452682d2863b1ba415b8505064e02ec26342d38d72034c38286dd071d000e06a8129000e0d4c1a786b901a6000c2ca8077076a2e2c4108825108e1f140f88b990e0a063636e89ab0c3e102c0c5400380061ae443987048007001c1a780d502520d4c35c80d30e0a26ac205800302d103560038353069e034c06a810d006606340968169104a282c423887712420b4c2ca8077076a2ba432a81f103de185430785e3016224c4219883706ae0662169c18d025a035408686b901a6123c38286010dba0e3c30d88fd0dda0b3e0a9852c831b001c1a980d5021a05440c68077145e00cc1a786b90e0a02f408f82ce831b02240c640d5800e0d3c0698a5f0bd60354096832502d2183430d88231416107c4da89210452) (q (ReplayFast.packedGroup 6 0x24fa001c6b90e0a1ae400180a5000e022421e85fb0fcd0226003834f0552001c086808902e6034c36e82f90df604b40b4882511b2211c41089fd10462bfc47e8677014a000c35c8353050609e414384430d9e08e418b85790cb61ef4503431780f604b4121831707fe1014524866d08ea1aa4251431794760cac1768bb684730b2c32b823885f3001c0b9800301a60d3c1a98347050e043c09686670daa220a154c0a500061ae400382af05520d52168ca4b12b10abe3e782cb0c62167433142a9800e0d3c0868089000e029400186b901a60d4c1a3807b025a059c41089fd10f61f9c044800706a601ec1a380a500061ae406985d50bfa0b2c2ce8425056218342b6840b104e05761e58a06821b029400186b90dde04342fd871e821b001c086834e822716a432d410d800e1ae400180a5021a05cc24b86770dfa26ac36e808901a6043e1a9828304f20a1c03d840b0252058c4118821141626d457f89fd0d9e2a0c542832b15f20adc14781830212220c336878914920ebc40a410d82de0ddc2ce851705961982044c0a500061ae40038089021a1c140b985b306a60a1c221838f140e168c34f84b30ae21252086c0030b661ae412e8665059613bc2b58a028113000c044849702260c5c52b40a58d72043c0528705135623f4376815d000e1ae400185fb02a610f45e686610cca18c415740a58552057408786b9021a0294382800301a6001c37d88fd0cee04b40b4882511b2211c4118aff136a0d3c1a9828304f20a1c358807b076a2b145658597094a07c43678abb0a7a1f82086c15d021e1ae4052870511fa19dc37d812d000e1b7400186b901a60d3c1a984330d6201ec0868167078a208c4128c1515fe211c46c83b50b2e1b3c2f881f1157612944d881870665057635c8705021e029400186b9000e23f43798461027a09740b980030d72043c05286f311fa118409e825d000e0d4c143838f02b904f631887e316d9043e00383550d72000c08787050dba17ec0698007069e0d4c1a3813d025a062c03d86b102ce20844128a3113fa211c43d83c5050609e4143862d081609441da8597127e02dc51d418b825a22f4037813b076a18b420581631042209451889fd1482211c43b8afb04a20ca443d8a8506562b2c0d680b705e20adc25582dd0d5a241c3f788e10a12173c263413d800e0d1c1a9834f0d72000c08787050dba17ec069849717aa19dc1da8077027a165c0c5828305f209e20c5c5fb14562544330413d8d72000c382849702260c5a087c6b90e0a001c1aa810f027a0b440c58433800e1b7400186b901a60d3c1a9834714be01ec358812d0bfa0f160b386610cca2094306857911b22a4c25284b715a90b46001838f000d062e09e86dd00061ae412e860d01a6001c1a78353068e01bc09d82d1025a102c07f85fd02c61ab43328821104a15e42da8847076a062c0f8413d821e000c003813d071f0d3c52f8282827b001c00186b906ee145c33085fd14be0d3a089c49700061234230813c821f1b7400180d3000e043c089838f06a60d1c1e2807b0d6203fc13c43c581a6001c1a9834700f61ac40968167104620844128aff13fa21dc3e286cf10f62a141e2882908ea2ec436a8a4b14da0ec614683b105b90f1600383530d62000c35c860d0c5a1884313886708be2bbc1da875e871f044c086810f0dba0b4600186b900de18b4168415d8b4612d40ae84ae85a3000c35c80d3000e0d4c1a3806f027604b420580ff02c624ac35386ad1046208433689b515fe28c44fe87f3158a2bec43d8a8506520cac5d88af915321eec2af8aef14920c0c1688191102d0766092811f143d044e0018007092e0c5c33b86fd021a043c36e86b901a62fbc1a980790b2e0ed435887f703b20e3c13c863706ee198408d80bf0baa13bc5c581131292208c41280290f5a27bc3e2868d0e1e1d221c7c3b50252102c4af85e110850dde0b787eb06ed07660868bef076a01e435887f70cee043c069860d071e09e433083770baa0b2c277811b017e15545c581131046209401489ef0f8a1a3438781d8871f0ed42cb80790252102c31586251716224441187c515fe1b3c3d7437782de1984276856505950c5e086810f08c207b4547801f0226133458982cb0c5e1352154c355000d0a8e2bc82a28007001c1aa800700060d1a10fc6fb0e0907ae37e808883b31e3c3ab872f158103f612981ad0f3102964d580898d721c12010c5790c9d000e00183f9004202942c980d3000e0d4c1a78089025a2e2c5058921104a236443b8847104229044fe882315fe01dc001824301fa056c0e5c1d90d72072c00341d980ee26da0e5c41f169610e418b415b8b26090c35883b5094a128c0f885f105b62d0c239818708ba0acc0ec88c10c9a183c50240fd825a1bac30d887b150a141c3268a4908e62cea052c00307f200840038353069e022435c8a5f0b46029406ac70511fa1bcc23084af096a159424a40a5800e0d4c010834f14be168c0698089025a2e2c5058921104229044fe882315fe1bac30d887b150a141c28281eb08e22c7a044c6b90162000c1fc8021000e0d4c1a780d301122ebc50589210b26000c35c80a501fa1ae42ff84ef0e0a125c38e868d13aa00a41bb82a8814b035432940898042000c0038353069e022452f83f881131ae42d18705092e118410f84ae8043) (ReplayFast.packedGroup 6 0x58c4a48823104a26d457f8847045208b456286cf0412061c3fa8ad10d5a19c20adc05902a61cfc0584153800e0d3c02c85fd01c60d1c1a9873f02b61bac0a986b100f603fc003834f00b217f42fd80e3068e056c09683530e7e054c03d816710462bfc36788250f8a236435885d50562117c2bc83b51292129455d832e82a704b437585fb059615542fe80e30baa01bc09d862d0816054c07f816312561ab43538821136228c44fe883f04a62a1411e81be82b701642fd82cb0aaa001c1a785fd01c617541a383530e7e2fbc3178077076a054c13c806f0562219c35885690aca1fdc161811b12922e2c4118825136a2bfc43b87c504521b3c3d482110f6d054e03b80e3081604a44a48b8b104620844da8aff13de27f41168305030e2be43738172827f14fc1b88a4481ab00645104059800e01641aa40cf83e207bc0c3886e80c7183c2ed864c80b3018c067805901aa1f2c058800706a60c742c981ca80c7035402c87cb0e0a016437686fb000e03543e580b1019e000c1a7835307f21ac403d812d0b22038c0b58823104220945058aff1462211c43b88d91242056c2528063089209cc27c84f50bfe134c38081c70c7e131a07cc4230f8d035606a80590fa61c1206ac00706aa016437d89ab025a033c47e86ed000e1c0c001834f06a601ec06a859302d620844128a41108e21dc46c813f045e13dc27c8153096e1a2437c860d0c3a057407c89ff13aa16f20aec5eb02b908be2ea815d80f604b42c98a10827f164c03d8bfd06e50356003805913561bb447e870301aa0f2c12682cf0c020f2c2a6860681ab033c003835300f60d3c02c86fb135604b436e80030b221ac45fe8bcb01aa13dc27c84b70892129446e88d5100e20ac520896302ce140c37c80df01ae11cc23a84770c1e287c4ac8ad10e260e2206ac41f04fa180431f822e819f001c1a3800706aa0c1c09680cf000e0d54183835300b21f4c1a780030e0a1b7447e86ed08c213e427a8603096e134c07187010016003406a80a100ba04fc30e8a92819f0c1c003835506a601643e98003019e1c1447e86ed0de6118427c84f509a616b4274800b001a2db425a857101420572067c00706aa0c1c0968307000e0d541a980590fa6000c38286dd11fa1bb4379846109f213d426987010016003406780d5014201742d784ad16da15cc2b5852b05a6181c30e835a860f0164172c7d3016101660038059068d08f609982b50655028e1bc872a80b3001c1aa80a300b204b4375861b0006001c1a7823d09ee12dc28288fb105605a407183f8847b1754301865101c62eea051c0a300b21ae4003834f06a608f403d881d079604b4375861b02d6293c35e88231042178c2bc857b17da29043f98a070e1e141c396847509321ecc3c38491158108f60038059025a0d3c19280a30dd6186c35c80030e0a0b9427b84b70d86141418d88fb14821a84415891b02d608f432942e5800e0d4c2ea8601149e168402e807709660f2c2b88a068147016400380a306a6164403d86bc8147016409686eb0c36000c003834f06a6028c27b84b70a0a23ec520882b1236014e02984568147001c02c812d069e0c941a986eb0c3617541ad865100ba01dc49085af14aa12cc238850680b3001c35c8059039a028c1aa41cd800613e43a087830d12190a051c0a300b21ae4001800709f213dc38284cd092e25a4344846d08d6003c29689d506a62fb4221843100f62b8c0e640a38d721c1402c800309f2125c051846080b3001c02c835485b30a4416e415f843a097a082c6dd0e0902f6042896a80b31ae400380bd0bfe016438284970e3a10e44ea4059817a17fc2aa86030baa001c02c8353178a247c3e28921100e249c41585910d6201ec2518a5114222f44252811f01ba11ba02cc6b90e0a1224001849700b2041423084f5095a143c288856908ba1ae42418007069e038c0af861f0252193c5068b8a82bf10f416140bd8d721c1424b80070d7202f42658003069e0d4c26a84b70a1e01ec33b86dd0baa118c0af85930caa284448e8927023e27bc172887d15ae20ac0b680e301be149c30080f9112e1aa44ea82d90e1e0c1a0afc3cb04e61534303852d02be27543928b4689ab1ae405e84cb000e0d4c03d84970baa000c27a84490a961a245f68ae302e21352276c3f1168d135632a8a111242046c4038a61147d132e0018705092e118427a850b09d102f605e80a3800e0d4c00180a3069d120e00188cb0e0902f635c80bd0e09063647289b0817b001c1a9834f0baa000c24b81050cee118427a850b08ba12bc256805d012a150c1da86070a5a15542b484cb0c9e249c48d8ad703e202f4094818c817b000c0828007092e118427a850b095e025402e845d0a22143c33b86dd06a60d3c13680bd04ca049408f83fd1096120a265c003020a001c24b846109ea142c257809500ba0d4c1a7861f0e5202f2263c0cf04bd12463578686891f06ac0ff44858ee608342e944638c3e04a4527445d8b2a025455444338c3e0544553438f8b2a026c55441cd82e205440e6826486ef208c41282e50f8a1912199c4010ce50c5e16e82db056a12aa17cc4730b06128a154c20b07fe09420b9c6cf021b2b143f040a597a6097431882ca81130d3c1a98347050609e4143807b0dd604b4582862d0816165c1da8a931476209405d82ed108e))))) (q (q (q (ReplayFast.packedGroup 6 0x25d45528085028605f227fc9f707ea13ee1c184f98db211e224dc28102f603d4359438f8b2a0e3a23cca9f0f2211e43ca43c5923a246c4f787f3026a1e5440187ba871f164404d817f071e05f2122c355181d07561aa81498c3e0f1432c414189de0d540a0872f181d05061aa8c0f03aa0a1434784ef06aa09142bc8591013605f40bf84850fe6126c0a487850282009c015884c890b0d544e9891b15ca000a1c7c591154a01541c742458006091448d8345090a0fe21a2c5e90c9d09160ea87f3048a1f741a2849b8dce1ed2122c0030bce192c3f984ef03aa0a141aa8921123e201c3e2824504921eec34886e70d3205240be805d0946026a124c28506aa0ff420581490dfa126c19b80c30d6509163f98a410dca1eec3d9840908061dcc122875515de11f445582490a0d091633586670d4e1a945dc80990a0e046c0be41d58cd6199c27783550006165427b87dd0fa6179c30f872f0c9e2474490891b123e26d452a87f30f8a13e437281d50f761a9c3528bb9013a141c08d824502f205f40698229050113e63f9872f0e0e1b743da86fc83ab1fcc397861f0b2a1b9437887b30812100c3b98af308fa075227bc3550e1913d636986cd0cd9043636986cd021911be2f385e907f107560d888aa80970f2c5458205009611bc1ce81d506fe1da2278c2850796111a277c3551851047608e80d902c913a6094816a888703942f9844289ab100c45044d38fbe13361a7870c89970d3c3e98a28825f1bac1998a6d143e04bc25e8504898f187c30d84c5828e05f224cc40d06ba22e2248c4b701a10d161428344890b179c3254345868a2d22241c5ed138111be223839d146511b62c084730e6222aa235c1c70a59118e4dd822888c303dc482445f828e098a153c2a71671117617684c488b31e44443897888872b4c11444318c3215ec32643c58c3e18744d543c3937a1b1c31d43938b8614dc29443898d7e132460582f686f3047450f437795fe0c321b9c3530e110d6e060817a867309e431b8262865f0e340208a9c863b07bc34a838d00822a4218dc56d0aea0992169c3b505a50c1e02f806b13850b1e19882c7180d0b4e03b859502da07bc423882484e301dc2ca86c4819b033413842cf876a01dc16d868b02d90b2e30a864c85870e9c1e386b10eb90ac6358807b09490abe308861711b508ee0a58c0282bf05340af423993ee08ec4f4422f869e1c1a108c64b16162e620b7c223062d044e38988da821f1b640738b6109ce017422484b481ff1b6436e882310422bfc4e289fd150e2dbc2738a8514921124256851504c60ff41958329056e0bc433640cf87560acc3998818814705c428985af08ca12b2037c42f04c5016630b8125023e046c073843704c606ac1fe805907560acc3998b6115ee0e4a02cc6d915e225f4445831116de12aa003ca410a09000e003835500b201bc3f28705019e03fc02c806f0146043c089812b042201e40b588211482000c27b84b70fca05bc37c421180b2000c05184f900de043c3f285b70cb618c4296846b03d723f438240ff821e028c07f411380de01643f280a3021e18e4089416f8c1a044a087c0cf0146016403787e50006001c1a78353068e04b437584f7096e1f9c1418279050e038c31680771525033e051805900de1f94089805900de1f9400184f70a1e1c12051c007068e016403787e5000e028c15784430471028e067812d00b217f42fd85d5000e043c051862d069e0d4c03b80e30816058c4138af705da24f2051c0a300b209e2051c0590bfa043c06786eb025a01bc165859d0baa1f9400383390cc6102c31680a300f228d451d8823104226d45188a4115f6094428281ad041a082435f834f02122fca051c059059615b42b5806f0b3a17d42fd87e514061d9450384610145043e02c82cb00de1f941e582870b3a198c2b689e0819f01bc02c87e503d602c40378059059616743f2816f019e17f42fd8007069e1c1407186dd092e19dc08740dd81ba2c32037c00700de0d5206dc0db0db5073636f86c0839709bc5ba818b8cc2169c5bd405180a2003a067c059019e0b2a0b9c63304ea304a0aeca3f027705445fb40cf80b21f8c244851b0e0902260e0883f10d501be02c8003000e0d4c1a3806f0112303403b80cf025a13e422480ff0d62165c29c84a481ff0164001873f17c213e2067c0590e7e000c00389ab0c6a198432d843509f21f1c2a28914811301bc02c873f0006033c0ae84f901120a0c33286610cba279a044c059000601bc0ae84f9089213dc25b8007068e033c09686eb06a61cfc1a780e301fe1ac403d8089078903fe071840b0c5a04b4375813b0316058c49b8821125603fc4fe8a410fe61a9c11e85090f76156c3f7415d80de016439f800304f20ac4330892516f5033e0378007068e0d4c02c873f069e000c5f781cd019e1ac42cb815309ee13e425b815d05062de4330854516ed057609483b501c62e2c41183770bc2056e312848482a709e422c40cf80b21cfc001879e80df001c1a3835300b21cfc1a785d50bf617f416580e30aaa054c318815b025a01bc358807b02ce208c41289b515fe211c43b86cf0446033c11483c3041608242d583b5062d033e358807b025a038c0b3882510ee088c46c8847104626d413c869310ce0ed44a480cf045208443d4406f81c60294037813b050e) (q (ReplayFast.packedGroup 6 0x24844e2882b14aa059402e807907ea1b642738449095e1c1c23886dd0a0e1bf20a4c11d000200cc001814905ca1f7415f8bbe85cb00cc08e834700022e8c03b814900060afc0b28a0b12422b941fc4149868e052216fc003057f039c1fa424580ee13a208ec033000604740738244853b0d4c607424f87522e820a0c7d306a6106208ec03302822d4c50589210fa6000c08e846f0ca1092e16d82d70cf60a3452e4141800611bc0a0424580020fd20a0c61f177a00ca000c033000617a407281410c3e000412281691046282c4da89210c9a14d41164245806606e6094812b021b0d1c58d40018282187c019800301ca17a4000898d0ca1022e2f48bbc800309140a0861f000200cc0458197106602fc1258197106a043441980bf04a60944104820b144206ec0dc424b8066000c0728ab710c9043620484d4817f048c1bc408b8282187c019800301ca17a41b6808b069e04343288927105602fc0b4410d8c3e2d9a045c2450116050430f80010066000c07285e9053a0834125810d104620845058aff14622484543864d0fba15e42ab857d079627fc38e82470252102c1294247868e109a086c0330282000c072810d120605a45a986fd048e093a14ec08b0066050400180e50bd208a442c885f1462282c4438b41021a240c54386fd049f1f74384424b8c3e15dc0918061149d06e60cb8a45105a20cc10688990812093c12881b906f10926291844b144d0916045803300da050430f800301ca17a43288927105604340b284e9017d079e22784a4811700cc00180e50282187c0f18bbf06a600041e3808b05d20a2c17381e3028200cc001811b025204ac12386fd145a0a740f382be8117000c01985e90282187c0f18651124e20ac48e89ef138a2bfc4da8001078e0d4c072805d147a059408d812902561bf412282e3145a2a0436c824709ca04d41168791002e022a123c12b025217a430f8651123a27bc4e28aff136a039402886d909ca04d40ea830e848b0a2c16f833505d60bec36c830e844f1b643df84e7045a1e54227813e83530e040d441e7881e0d920f1c7dd03b70d4c38641d581760e220a0c7d30e1a00cc00180e50bd2043450589210281056e36d87fc82831f4c058861d0ca1047630e80b0821b2d4c1a340018002187c30e82e480a3082c1144001800200cc00180e50bd201441a98347160e0ea41d781291046208450589b514622484154864d1142162c0f2857f044a083446d4051800200cc00180e50bd20144094810d02ca208c50589b5124227c41164051800200cc00180e50bd20144086c1e703c22634326405180a200041d380330512000c07285e9021a111c3ee87df0ca20eb41d9891d124e26d441580dd0886048c0b2410d851203942f4842f082a2e145a586d90ca2247449389b5138a27bc41580dd158a13943c8816501171aec5b5405180020e9c0198289000603942f483b500ee1f7c22383fd00a22d945c8405180ee04a41e6400180a200cc00180e50bd200044228849136a282c11480dd021a017c0ad400180a200cc00180e50bd2022c00081ad0246017c0f781e902ca162c2bf8185104626d44e289ef0452082c10688db140a2284460838316962a0436c84e70d02116a045c0510066000c07285e9023a01dc035814103aa022c11489b513f1022e2f48209041a287c0ad891d0c9a162c04541d586a605220adc2090fd223044e1887f041603942f489b515fe271411681d1030a2b4c1c18b4b15021b645a984e708b619a434282f7061d05064118a0b136a2484114822d041208340f189d90c32193208ec033000603942f4810d104626d4114822d0412082c106893f0afe2762086c165160e04a405fc12b16350146019800301ca17a403c859300a207c40f785f1030a06bc0d68ad30452217c4da8a0b123a0594125864c80a3164c03c80e50bd221144248847136a282c48f811d02ca19342188123048e184c4ec8224806700cc3ee84f6806713bc0ea8245071e092400185e90282056c1d38485068a247449389b514ca00cc1d683b300a213d4524820b0806089c0ed824e80a3000c4f783ad08f100ce0ea84ef048a0e3c124815b074e12140a08355050a0e9c0018345123a27bc4938a651242014440389b50bd200cc02e809907561ac425184a5089613e45d284db08e6137c086403393de27141d3817f02fa034c05f811b08a224cc3c2800f08160aa4375803304a6142c5cb8387091f292427a4051813605fc0be85af00a111460048027020613ec228448586aa15e42ca8591050a026c0bf817d00a3081410180bf004e0142124c7f30909056e27781d5028209141c780030bd20d540ad85790b2a15f42c88589050a026c242817f02fa28c406982490ca224744da89c513de043427284bf14b5092608d8285049224cc1298027091d12fe54f800282b7000c2f48345123a247c4f787c5153e27bc4da800302b6143c25f87590e661c1c36e87b915321dd4524819308f208b426f8540897f1c4c6118a9882b727bc00184f50cda1dc43c5871302b614a43988c230f65056e25f815a8a1f10242018a490e2a1e3c3d387588a1b1ee43dd8a990eea1ccc2258a4903261502285c9ef06d62a7c2858a98871f000c27781d50282091427b87dd0bce0d54140838f0c9624744f784fe8a17112c2a0408582fa05ec0428aa48a13) (ReplayFast.packedGroup 6 0x4a430f808a82ef00040bb81798e7e076a0bbc10f0dd618b4001840b02ee017403b899d04fe1cfc33186470ad612ca0bbc12909d228ec41080ab146227f4520825104a608f41958b270a0e0f4c15b84b90aba2692087c73f021d054644a8af702d1045e0c381851145043e1418be8815f08343128250815702bc05b80ab02d1043623b847507ad01fe3f4881300fd03fe39788b481f7039400140f38e3a2802051c53d00322912048c47501e5016623284b080731dd422c8b6e8053002c15581150061003600f800102760434048800d005212dc037800301ce02b43ee85e70db2139447889c511da20ac48e8979037205b45d786510caa018401c86110c2e05e44e0400d80b2007c000813b021a0244037800d0002000c1aa87dd0fbe1f4c13b81a7020e1b640bd81d3018a03044d9863d02ee10da02cc01f000204ec0868091001a01bc001860d0c8201641aa87dd0fbe069c08386d903a50166306806f02a2000a014c029087e1c1a014c0010c7a02440068703022e032c2d780030bce01bc0148a0b11da043a014c0030bce007c000800d092e028c33b89ab00de039c490897915ca2ecc30886170af205e445289130b3209cc014805d02da03ec02c80fe82f3000c36c85e70a661e5208bc497000601bc073801f01422ebc4118a0b138a248408b8179096a11243ee81ed8bce1b642734179800615e42df8bb30fb1045e23284b50a8e0dec34640a38146144c0b880a103d90246000806f003e000c007848d0122125c381811701ce07cc51f860d014605c413884651285045e05e817902fa045c13541f38006024437784d08123000400f800f012212340378003086614840b881ed017a05460a887dc83db12cc2a284ae834f026c0d34107954a041a0e9c0ef0bce16541da864f123a249c48f89b515fe27bc56b87c502120b520a8c5e716ca2b9403b891d124e16bc0a6c9c51056043a078c1f30aa501be1a7870d003e000c269873f07ee00042f3806f01e2053413b8baa829b243407bc0e507e901be1a7870d0e7e0004117849707ee007c001890904e6028c2d780f70052053402e806f01f7179c103821d01ca05b45c68228805300a425940f7801e025458e40f180ba01dc499817901ee003c19a8933001e02f407840259356009201cc9ab003e05a40b6811b02521fec01c805d0c82003c2678b150b5e122424584b50a5a119433a409182a228ba017c63704ea198a014c9ad096900963e88704803f02441a7802509160244153827b005e000c0f680fb0bd21c3438381d3092e034c081801f005600a43468077096a24343b0427b801600244c9834b053e0b22017c02509160244153800b00120254017827b06960b2213dc00b012a09ec01584b50b7200942458091054e07b42448009058a000411789ab06020e9454042a78dfa0e2213dc025091209ec07d80030122074c1a680e503da00bc00580950bd20e02017c00b012a00bc28e40fb8122002407d834f03a7002c38386fd092e1bbc153409180460b7c04882a507f105de1ce81d282170d4c3ee810a81230024048826b154a051c0bb42a5854a07b400186d90bce00440738427068a01dc5d7858b0afe2d944118aff138a139c27285c915a22234471845b0cd20a4426480bb06150d162138579068910c6568888d08b50d160128489001602541a24427854a000c07381ed0bce0094244800b083202541a281ed0006179c15280e70b5e10665b48bae854b0094245800b0012264c20c86fd092e0a941a982c888330d4c383402383da000401142d5826a0b52011c0230122051c207c35504ee05f2204c50116de086a16fc00103d90a8e0198355034f0a14262402383da069c00186d90016008c04a811501de17a4012848904f60a8a0d3c4090046002c04a849708d21472011c2df0016000c08a81ed01de17a420484970dde11a40118993054a12d43a981a6804711a403b8baf121a282c38e89210d1a19540118579167910263ee870485bf0094244800303da17a407786d904f6002c08a82a300ba264c0b68b65121a208c3ef89b515fe27bc05881d10f2a0abc4a982de85470a8c1c0c4b5006215e40c0899085470a2c0178311054612d20f6c3ab0dfa10241c081290016125c234840f1356102c33b86dd0022000c0f68993142e039c57c8a3917151056387868c83db0eac24b846903d9103e04a85b5096910260128489081214b20d3c68d00621c9c0d344098756009428985a714ed0f364ee865a87571cfc382438f907213221c4c33d0e0d0e1e461885087031f8c012848901220d1613d84b485ab2e6436c8a870d9e0c345b783110c8a0bbc35382d50cda11040f74025804a0d143f143798faa1c121a2c0250af2000c1a2849708d212bc02e809100460de41c0811b08de28421c0c0030016075a1bcc5630ea614b21a2c707087e1c1213dc4670a5900962598025095908fe0048aa5033609ec11f434380d229d219ac48d095e12cc2a285bf0ac6075a172c20b11b625bc3be42df950e19f438c42bf914212ac4e180ed062109f61a68ba4837301b4070816c82931c543af4001806606e4000411d868e1c22000c00107f200cc000811d02920b7c1a38003057e09f41e381410c3e2b944fb8927145a20ac59642bf823a052415f87d306850afe08e80030bce00cc00082df068e187c572891d124e))) (q (ReplayFast.packedGroup 6 0x12f4406418980ee19dc0c4832b064e0a9c1d7820083130ad415b82b3176e26c433683af107e22ec0e0840d03d2062457c42a98da212ec27242a786560c9c10083a90931080603b80e705ae0b6c15383030e3a0b4c353838b15b906f64fe812d01ce1b642f38b6f150e0b1427384e5097612f45db832b037a01dc100821d055225c4294877d0a761e4a154c83714922dc41d4838b03d1087630a857f0c99080611481d113f6086c1d4838b10a207bc2bf88a6837b179c07386d909ca12f427382c5040208b4114853d0032028c51089fb00c211fc0de8800840309cc22485e7083e080422582a90a5227dc1c18a488403147404a821d15ce08021ecc00301ce2af21ebc00301ce208c55e406988ee01a4400404b86aa012c5a384f087570d345d54227800a2df208cc5f3044d045608a800b023106fe0df83f4831b04ac0c640d981b20fd21cec4ff07f10d2e31387c28093012448c427f8696128209ec13d0c6909a6134839c832b09fc0ca43738c4e11b2067c407019d0d161a78344847300041d54237846e08e20b0c34702c106a63ef8372805b00b40d443a5888219b21d0c44d0d5e12921cfca81085e071456c439d838a087456c433593de0cd43ca4389833e2dea138c271147d00ce1a68033174d0e060478ad886f719042118bfb06d3108c1b283dd04c50d163ef8b9a834306844ed43358e1e27fa185c22d045202e44ec413180ca04c40d682b510010c060c2822c85cb16340c381f085c30d444b042df857a1ffc33642d58092013c51f426785d60cc211ec3a104cd03a614780e9047a0422142c20d05c9012e1aa803385aa0d7c1b083cb050a00cc39f804b09e210ac58c42d581c216c42788b3107960f64209842b073e281a168c3111712139a166c2b3056e1ce2165c2bb16890b262f482c9045a217c4da88ed123a139c298864c859314d429e89ca858b175c25c84e4855712ec3718504855315ec1654193897208b4114821b13f621440c988a6854f0a2c1818ae10d190a5603c8b6114ce128a149c27708bd0a3614683af0486282416e40f98c7203e201dc369007509d613a873f078e2d1c13dc353088d09c6350849284d7276c0af825f03362ffa126c275038e167c10141a5834a0812124c5c50b9e089205fc16902da01ac05f4241945a0ee4173423d939a0c420c6cb6b099211540c6422f85ee2204336421982360cc20f9c5b113fe0934503873d0482154429641e58b56197a0eec5eb09e61d343ca419180020642025c7e50b6e111c025837d1661074e02e8abf0d8906fe19f89f7145a0c4414582e0836317343c541958b8225fc5a641918e7e01b20a8c5f90a59044627184e50a6e116a070c0010e7d02be14886d7062102ae002806d868e1c3200ec2b910010016094806d042a01ec0b58001104227f439f84cd003a00140708a84803b0384541400580da085403d80010252102c39f84cd000a0bbc0708a3a800b01b410a807b000202ac001812908161cfc26680e702d6209446c8847104227f45188823138a26d4057860d0c56189400e822f02a2138c27086d90baa2f7432d86610af20a0c12180051141007605786250c561834036821500f6000405580030252102c39f84cd01ce05ac41288d910ee20844fe8823096e04440a8801d0d520eac36e8a3b05e2063e0c684c8803b007418b4151889e112c57c88db04e1007624f84a508e215e428c86630dba0a1c1958af903ca0b3400e4111800619dc357844d092e044424f40af800202bc070c6dd075502be205812900da085403d800302d62084518825304a202ac000873f099a039c41288d913fa208c4e289b514760cac17882b5056e12ac0a8822f15f226c40708005015d05464e289b50b9e0644264800511c222844d887f1089a063c00e40ab800604a4205806d042a01ec000873f099a039c0b58821148227f4518882315fe209431686eb047a2c9c283887b032a09440558a85095612ec23984751566054436b8bb0815f04a4205806d042a01ec000873f099a000c0b58821148227f451881d30c5a1bac57d823d164e141c43d825101562a1425c8473043206fc41d8850800b02bc4688005036209ac46d82090bde092429a8224836318ac12882530412155c2ae849c800b02bc002826b0c562f7a070c1b1035a236403d80e1089e07cc4d886af052607743f641958dd601ec07381671052208c410847515fe27f454280d882a32be454b866d0fda065452440d987f21b6456e40ab825202ac06c8151065109c6370878084d7239446d85ef0896139c27086b7099108be22686d709c500ee14a836f00750856000817883e723440f988db0b1a09220f9c2150b8e173c4e1844f09c1074e13f8bc6834f0854402419187a6173c35f838f043105de4e1887e811717cc36c879080df17cc27c406d82ee022c036862d032201bc0bc419180da04a4205817701f605a44108a31015e27f441189c501161cfc316862b0006102c0bc83ab020a125c194832b0cee0bbc17882b7112e26c447288db099217bc22984e080db04a4205817701f605a44108a31015e1fcc4fe882315fe2094045800304a2094c15482090e7e069c0bc8105150a0ca419587bb05e20adc2af806d17621cdc36b82d080db2a1419587bb00820adc2558bb10dae225c479806d0322114c3f641a782ee285c045c0fb0006) (q (ReplayFast.packedGroup 6 0x29543f984e7089208aa008c3dd00221044139804b15b2009c0a2404b802209cc20883dd06aa03c422382410546012c1ef836316962a041aa8273088e07ec0fa81c3048217ac037891d12ba09ec2c882c30c961cb430684c713d909ee0be89f5011e00ac576884c80df07ec0fa81c70006182407785eb047a27144f784e709ca135c296402784e6104400883dd06aa03c4223824106c62a040018b4b00960f3c1c08acf15b2046c0a3806f03fe009c4fa406f8c1a0f1c1d380ef0bd608f42bc864b04222474490891b123e2bfc4e289ef14aa1fcc3e286cf058a0a5c3ca879100de1df42d7896d058623d434b8906848302340fb838081e30d8c5a580030c122a04077801106aa012c2f5823d07b60f7420883cf04e610ec3e984851366192c48e892112362bfc4e289ef14aa1fcc273879508921c3c120814705262b640b8817d03f203c2120c305047a1e54115c70f0fa6000c0778355047a0c44145806f028a301c346899680df03bc11e830d052e1efc37583e5080e0c7c577806f03bb11f4283404b80220d843ef804a8023000c1b1801113ed014e3538644807707645364035938a27bc273878b0e22116a008c5e907d2039c1ee8411079e09cc01d801107da08f402983c706a6111c1ed87df0fa600d403f861b0ca20b2448e89b5138a27bc116822909ca0b143ca80b904361c544288831032d01fe0aa86fd180d00d611e85e901ce13ac00b8b6102d2046c01a81d904c61ff403f88530c1a115c2c8891d045627bc156821a80770fb41f481150bd2039c1ee841104e608f402983c706a6111c1ed87d30076046c192813a8077098c56c860d03861944007891d01a227145ec4017847a208c4128a0b136a2bfc4f787c5124208b4186831103ba15bc14b87bf09e600ec00b8a4680a70fa411e85e901ce0f7420883cf04e6014c1e587df088e0d1c2758241104626d457f89c5045a08a4543831109ce1394147853d0b9e065c126c9e3043509060b68169157a046c55082630a261c12029c5e901ce090409f81690166046c444826313e618340298640827f08f44118a0b136a2bfc4f78921045a08a4188879509e619442e5828f0afa04fa120c23d0bd2039c02c8a8706220a3c0598823141626d44f78921045a1efc52384f28167039c11e831105220a3c18685e902da05a4030807b023602cc13187fd0c1a232422b82c908b6272202cc5e91112221c57b886113e625e40dc822d09e61efc3ca8371148d00a625c84bd1381002629580030012068c23380290cde016424a8022847b1b64001422b81c6118a10ec095041f16bc102417380ba0a1c001873f02e607140fb81f9039e111c53b8a17068e2d2c3068639025a1bac36c816710522a4c4118821097a2bfc4fe8b6f150e2a145d88481057d05ce39f8173000601741438acf15b22dec31c85ab023614bc50b866516ea17544ee854f0db22a2c1d383c70796059c4118821104a2bfc4e289ef13fa21dc3e2830d09ca1efc05d820f012a052c37581e91761083e27386b11016275c16582da82ef05dc17b41cf8e7e09ea0e4c9b515fe271411586cf0a0213941c78408831b1244272415b82b61cfc5a6415b850e0f1c102824d0a9e14b208bc3870435032e0e280c680c7018c0c683f916960fb405f8117082e0fdc071879d0f3617540ad8347019607240e78823141626d449082290c9a081c30d816102aa08f20e7c34701c605b45d7805d0481056e0c683f9169602fc20b83f701c61e6c0ad885f141605a408d81cf04e62fea0e7c0e3041d056e031818d02b617fc1fc8b4b07da02fc08b83f701c61e743cd85d5045208b4103818113d203740e881cf041f2ebc0ed41cf969607241fc81850706208c5058aff1242073c100c7170c9907262bc85950391073e10383f91696105c1fb80e305da10041078b6f06121b5c368828b039e2cdc1a9843d175e225c1318821023627f419141cf8b2a243420c805d06a60ee41744063831a0fe45a583ed017e045c1c183f701c6175425386dd13561bec0c4812d019605a41ca88231042282c4da89fd124208a411681d100c608740c288db11420bb41e88328831b056c2ff83f916960fb405f811707ee1e6c0c641c9877a27fa0c6c6050a9e183407185d516ca194448e89b50452081c4f4807703b5056e1fc8b4b07da02fc08b852b0c0a000a08bc41704f217dc4ee8b7b039e031e5678265018e088205fc3f307da2d2c1fc80bf000217dc0e489dc81b7038c028822d01b6208c57f8311167e0a3c3a840db81b6038c116805116c205a40dc807b00c21d440ad84ab167e2324168888908b623bc3338669031a139205fcb4b07060fe41fb80e30baa045c2aa89dd040215fc30c8051045a19340c2892714da20ac05f411796960e0c1fc83f701c6175408b885f14162d4c0c84201936a247442f8a0b07f20fdc071828914322c1c5d78ba883930a1c2d58a5903922d4208bc051045208b41068116837b1c744ff4189800626ac47e86770de61bec36e8355069e000420f835301ce0f5c4da8aff138a27bc1ec8821104a282c4fe884710ee24840de818904e611bc1fc8b4b08720714114822d040e06045678a8b0c1a00820f4c2b70d4e0b6a0c4c9ab0df6000c00088fd0dba11bc03b89c515fe04b40738677043a0aa40c482ed14760c9c1e882b5056e0c24336828f0ffa) (ReplayFast.packedGroup 6 0x179c0048a5904e6021c02e8a3d01262afc5b1813b085e01ba017c0cb0405004e017808100ea009c0018011005a002452c8273002618345728b65123a249c02e8aff1056080c043825b04aa02ca009c011004e000c0168081005e01d40048a5904e602342be85890076039c11e803900261944308861b055e2b4404c8823104a04fc57f8087150e0254450815f0356033a04cc16903720762009c0e7047a247449389b515fe27144158a8709ca05a40b681b9024a047c0ec805d00262b441248086811b00440138003005a0204017803b00ea2ecc48e814d124d021e1028203033a07141b2403b8b2200ea017c07504e61cfc331873f005e000c01380e7001229641398b7b0cca153c545820504b609540b9408180ea000c00885e70be61cfc5ba40758006004403a85e70b5501d60138011005a16ac00185790b5e00ee073823d00721ac403d88d7089e01d4411887502ce088c1d8803a80eb039c11e807b0d62235c227844d00722bfc4e28a8709ca01d404389270c9618440404087905621f40b3822300750206225807b0d62185c15789d711420494111868b02cd01d6073811f05de13040b38bb71042282c4fe892106460c9c3d8864a805b16c40164037938a27bc2728ab90f161aec0c7402d805a2d1c3ef800914b200da016c003004e0d1407387df0022002452c8273088e0d4c01683f106fe17cc4ff85790b6e16e403d88c4805b002452c87df04e6111c1a98003004e0d140738011047a0d941fd81c5046e00b423785b1164a2a2c1188ad90236059c19a8822805b16dc32f83891515009e0048a5904e600b401383550fbe111a01bc37f13fd00ce05184e6804f0204008802d006608f420f841b004e09cc0048a59168e00dc03a408189da0302037c26913ed00de09c89e500dd00b60048a5904e60d5401b841f168e106c01689f500ea2a3c0374075968e002452c873f06fa09cc20780750b562a2a03ac25b03f2198a01bc3550012296413984470e7e1f4c016814506aa03040048011081e27d45d386b3010202641fd80c306be0b1a016c0110006179c0048a59090a0d541398037047a0eac13e861b0c96248448d891f14aa201c3f987c5011a0ff420380c11502071401686b10686021c097844f00ea1292016c09905d2276c1018549005902361398011006e08f413e861b0dd6002452c84850006179c325891b0fe60ccc48e83ab0da61bc4397873309ea143452480c106ce2d1a01bc00914b212141aa8003002200dc04680c107fa026c0a3849a8137179c30d864b123a246c4f787f3013503060048a5904e627dc11b81fd038a08fc1c0409b8dd6179c06040378022000c2f3800914b2121413983ab04fa186c375864b123a248448d89c513de295440387f3013600dc060c6f10e621ccc57840378fe6101c1fa879515e211e4075871506e62aec01b812e81372954375861b0bce139427382c5157212ec225844f01222a6447988f502660c8426c86a51271023600880278006179c1aa8c2301de002452c8273004e111c1fe84ef0022002452c8273090a038c30684c70c36030404d89e50102051c0e3819e804f1f7c004808d038a0d941b381c3038e09cc013860d098e186c04d89e5028e067e4fa80c504e22aba013c00914b2004424280ef0072192c48e891b15fe27144f787f30622139c14b87bf060a1e5454c801b004e101c3a881c8811b00440048a5904e610bc1fd837d13b602344f2808f06b60e020adc84f0811038e325891d046a0f12060c60d098e186c4f2814704be03044fa40118fba0042065c1c7038a032c1b240078c3604b455e80071041032e2d781a480c32a2c1018b4f033e0674007852d06ca0c6c594401180c20d540048a5901960fe413983f701c62d2c0e28011018e056c0c6c46f0005056e30680d10af2158c326852d124e152441589db01e301740b640d19516080c0c0805d045a2e340b640cb885a0182064c61b025a293a037c2570342023a030c273019100463ea827300222dec2d585f70cc9012e2da809f02b50046139800916960fe420b80ca80130fb4004843f00960044208827300c20f2c2db83dd04c62dec2a68b4c80c300441b082750822012c13983dd15b2070c0d5801104c616ac5bd806f06720d8c540823d07d6038c004843907b603441e7800302e60d1c2f98115040a04b40d18061031a003a068c04b00220d8c1b0827301e10026025801108220d8c1b0827301a20024078c63906d103461e587e5088d0026037804b07d6004420883cf06c60d8413980f11736111c1ee83db01c608f41d383c70672098c56c8b7b0b5606ac0e181f703ea0b1c0968061000617cc08a84e509ce12dc22480d1001e0024018807b0d620a2c5ad406181c623c4475882b1116033c0b383110a02018425540f180221cfa037c0110e7e012c208827300de0f7456c406f809610441398355088e07dc0be404b87ba00442d5801104e601bc0788b7b04b2012a078c06f02722794047841104e62b3c0e380f1040a068c29640f1802209cc21d866280df0044208827300de2dec2358ace80df004439f8011005e0044139806f0a9e1992037c01104e6198c1b18a8107d6038c008841104e609640b981fe809704e404789e5034607fa008c363002227da013c23d000603bc18682eb0fa617a430d864b123a248448d89c513de)))) (q (q (ReplayFast.packedGroup 6 0x16543ef84f7079201dc123812d02d6282c49081eb0097186c572403b8b2a0ef45a540078b2a1f7c27b8003069e039c1a98baf104227f441189b5068e00042bf85790076041402481bd07f217a4321812d10f6001c54284bd0325012600180e7175e282c4908823138a01dc2c98579047a179c57284e709ca03243068449096e0a9425a82d5014100ee2ca87df0af2281c27b8003069e039c1a98baf1046271457f8001083e062439e80b1134227dc019c5e90b26162c2bf823d01d20c441488021858a10c4273401780420b7400b82da805f00241228190805b2dd40e5859b02a1008e14083550a1100661a880190502142200cc351013a008c499801902f9008e011834d005a006600c8276805b25d447b8103017a24cc0be402787fe1a0a010c3af17c9007625c86230a090066070870c802f0a445db400f8f9e0544318842480130024007801581c213da007c00f00020022009c2eb0431003e004821500260a1c00785c1014a002400a80fb002e17cc2658191047a2d4c6068823136a2bfc4e2860b045a0c44273852f146e0a3c1488a6908b5005e0048013017e303200ac00f002616d40ca401380220022007c009001e004607080aa801f01ec1438009002602b400780fb002e000c26585f302da08f44118821136a2bfc4e28051158a08b454384e70022006429e8a2103761d44091847b0039003e00780270b820a1c00a83f88027004c1fc8013004e003c2e08287002b01ec00184cb01ce05b44118aff015e0054073807b02da208c57f823d16de2a1c41288d910ee2bdc188830d051e1b3c2758bb70041009e2e0828700121ac41e581f280431ea44fb83831136117406c88b308ee0d0c37483b70e961a7200ac3471745004e004800f0256170403d80fb02ca208c57f80130d46107400b823d061a0bac37d8347066e00540ac40178b560a1c2e086630c6227746064013981a16ac2e0828700262774318866280271754004812b00f603ec0b28823138a26d41438013080a000c265823d09ce2b1422580da80270024095807b01f605944108a311046271457f89b5050e004c12882250c52188c0084013801204ac03d80fb02ca209443b8287041608241068013074e0f2c358816f0995004e004812b00f603ec0b288211462208c4e28aff136a0a1c068822d0356094c31480118006132c11e8a870065003e2d585c10c6a0a1c331400b919e121a004c00b07ea000c008800914b209cc005834f14e61cfc2f3802d004e03942178a81038a004c48e800f136a017434d822c8027179c5728bb3178a18342bc8260801f002c1a7827300122964013800314e61cfc07280110bce247449389b5105608a40b2820702360e7a005c00914b209cc005800f00ba004c4fb802f038a052c0a785ba8027009c009800f00ba000c008800914b2002c1a38b8f0e7e179c3e982730836039c11e802d002e0fec02c816906be0df4186811b13b60bac0e182c68027000c008800914b2002c1a38b8f0e7e179c3e982730836009c073823d005a004c1fd836706fa00842bc8bb3123a26d44e289ef045a08a427384e5052e1efc0458019032e02e43ba824c804318242f3823d040a2a2c51e809f0356052c5e2891d123626d44e289ef0452139c2728119040e135c1b9817104c5004e005841b001229641398013010e28f40a5806e8027002c1a382730012296420d89f7145a05840e28b8f0fa61cfc3b1814b147a0122007c0030022002452c800b068e2e3c39f85e70fa609cc01380e7005a004c4fb81c5005e046c0aa814b029e059c30d800f14162d3c4908020805f002c1a382730012296420d89f7038a000c0088b8f0e7e179c3e9802701ce08f40168ad904ca09a4118860d043a01842c887630c9601fc48e82eb06ed004e00b816c8017000c01380e7002200b40048a5904e6002c20f87d3088e0d4c00985e7005e00ec1f8813f02d900ee073823d06ca0e0c01d816710462bfc4e289ef16de2a1c36784e50f2229242e689710ef900ee08d812d06f500be0048a590016107c13987d3088e0d4c013801100ba01ec01783fb0b5e021a017c00914b2002c20f82730fa6111c1a9802700f601741be820e8027002452c800b083e09cc3e9844706a6009c017837d002601744ce8204805f18e4139800900220fec11b81e4802709cc013800b0fa6002452c841f0006039c016801107e20df4009882302d9004e001863913de022c2d5876f07462a2a005c0270006039c008802d00122964139801306a6002c39f81cf009609d41dd83fd06ce00bc41180f1154500be07385f310c608f457f89c513de140418886cf09ce139414b87bf00360a6443488df115e1fa450284c90dce04941a5400b804e000c0738011047a00b40048a5904e6179c005801709d605a40b6812500ba00ec48e8bb3178a15e4017403b936a27144f7822d09ce0a5c3ca837101a9002e00180110bce004c11e803b0af201d4325891d124227bc52a8081001628f2040c0030022179c01d8579002601d4325892114aa24744f7823d0092002e1f8800b000600442f3802d00122d1c1b2806f07060e7408d813b15e21b9c0ee404986a6002452c827305422a6c4ed8b470336003c118804915b101d60048a5904e6183430d80750542276c118826a80eb07e40af8a3c8077004c1a983bb004e000c008802d01ce) (q (ReplayFast.packedGroup 6 0x20844128af713fa29044238877159607a404682390dba23f4013801d0cee071c46d815b12de26c43bd80ff05e223fa0e3c1870b1e07c2046c7cd135618d404684350fb6166c51540dd83c603ec06e80e3820a062c00440dd838e00140f180090faa038c13c83f70392175406e41c981f62af441089fd10f601dc1da882510ee07a409686eb150a208c4e289b50376092c00b822d0d5a06145db41c783c6018c08280fb0012001c20c418b80ee2432031c7d5032209e403180dd8316199202fc105136a037407d822d03a2186c0e381650a0e141402f81e1177205342c2830a838f03ec08289b50452049c09089c30fe21fa44d8885111821cbc22d86f107a2021a0e2c10501ba03ec1148137024e13f418587f10e6221441df86f0813f0174486809e811b18d404640e384f21f5431b825c811b1bfc3f180e309120f32001c08d0005008601080028037006c00140f781ee000a043c087000501260248002838707b4001404b8096000a00ec01d000501ce039800281330264001403b8076000a0dec3a1000500d601a8002805300a400141bb8552000a08ac115000506e616280028223044400140af815e000a045c08b000506c614a8002834b2ecc00141a39572000a0d0c39d0005067e23c8002825f04bc001419d89ea000a0cdc8e90005065e5ae8002832b2a1c001419396c2000a0c7c92f0005062626c800282ef23d40014175972e000a0b9c8d7000505c6431800282df05d4001416b8d02000a0b1c7a1000505760eb800282b7296c0014159901e000a073c0e70005055e26e8002829f112c001414d8972000a0a5c5df000504fe2eb8002826f12f400141318982000a091c4bb000503b607680028233113c00140ef81de000a089c5e7000504162f4800282071b3400140ff8da2000a078c4e1000503ae273800281cb17cc00140e3934e000a06fc4e50005036e36980028197000c41288d9108e17cc2cb82ff1576123c06540d98d4a1b9423a80fe8193000c2f98af10d9a13d44d88a490eea084c089878e807f000c2f685dd0dbe1b94014803f11b6138c4d888eb11da1aac38887c512f2032206ac4730c4e20a2068c00315e22b0c497403d8006002401e800700f2034407285e9088a1952068c0030012001c0858bb3124e20ac5b083f4807b020400180e504f2002403c803d06a61cfc5118a790be608f45b08823136a2bfc4e280dd045a08a41888ab909ca061414c85cf02b621a2040c3530e7e020205ac00300f204b417c84750a5212e428140b3800620845208823138a19b425d82ab09c6139428185590725015e001823d15fe2714186892f05de1774241403f8006113422587e0807b02c401bc03d006e1f74604403d8fbe302201bc003047a002403c80e70b2e015c2f38bb3156224744938921138a27bc4158ad7100e07b42728165089e02d40598127007e00f425181ef0d4a1d3c0d880368167000c27280b50fe2207c09b8abb09b1015e00180090b2e01e420d833f0e7e09e40598a6f14e217cc1d383c107ba0f6c06a8057023603440b28a671575015e02b833081af26c4457883f129a07041ab83910eb5035631b815504c502c620d80d506762a0451683b90161035619d823b053e0fa418c83c1065a0b8a068c0cb02c9033e0018597089a0f8454a87f88197000c4118825138a211c3d0876b172d03263ab87a30f19030e105820902ed030617d8220817f01ac06f816c816f25ec32a40b385062caa033c06714e902c61898330814b128c3af875d08e60dbc16640a385662d62049c23d136a2bfc4f78229061a1e442e8809281430ea415c82da813708a41168ac50d690266072877e812b2dc429e8a1a80cb0ad403282da80b701dc07d816280ab147c28c847100aa04c402d815681270f4c05b89fa8037024c073823d0bce02340048007012a1f7c3e98655075a00e44938a6d1056006a04ac009000e024c07385e70e1a10641a940938012000407b834f000e179c1d38655123a248448d89b514aa1fcc04a807700d6017c0f08093013208b40404099811a1f7c3e983ad0c3604ba04ac5e70012001c32a8927105603dc0b6409380ba01dc13f408d86d60d9c1d3800907660ebc0468b470126179c00383530fbe0204223827701ca08b44da891d1765024e5a38279039d023600483af0429021e4da89c5045213842e7821a810309b4261407380e6079a03ac46106820b0418a833080df01840b6816900d604844e1406180be294a02cc60d0c3e0572024c9b515fe271411481090622139c272868508b6173c38d403b81da3082019c9b111420bc41598326804317a40728ada8037006c06b80df03b2287c02f816a803705b40b4806b03b1001e2ca87df0036001c386401b8b2a1f7c27b83c90076006c2668025009201b200dc03b0b2a0f243ef84f70006006c0258927105600841fa80e7175d008600185950fbe13dc01d801b0096249c41583c900ee2aaa00dc003007616543ef84f70792006c07280210e121bec55e882315fe27140198a7e8043000c2c985950fbe13dc07280590cee00ec2f383c90b1615fc1a78b05047a208c07489c50041006e02c8677000600ec2f3859510120f3c00085930fbe13dc1e48077074e162c2bf826d07ea277c0738baf047a0d1c411882515fe271443b8a870552139c0108bb700360b5a02cc0030076) (ReplayFast.packedGroup 6 0x344090803f152501ae00e805300c71bf431b81550a3e0d1c20d807f06721b2c066405b80a608f401a80e7001a01ec07281710326208c412882b15fe27144f788d900760c3406f82970f7e022c2b780bb0eea08bc0ea80d900b6006a030c2dd014a0b6a02fc26f0b8218e44d58b750cc205442b3856507860f8a02dc00d0d6201ec2c084730945014e01a800900a60fd41da800d0b2e1ac403d801d01f61dfc167882505660ad4423887711b20bfc0f785f105ba06f4251829b0aba0222029c34f003a09e439f8a730012003401a807b0836284c1fa80fb07ee2a041f483ef07060e641cd839700b6046c0b280530df603e202dcad901820cc2029c00d01f603940b883b50b2e1ac403d8823104a032c4da89ef11b20d641148abb05f2032201ac01d001a00f439f82790102045453c401d80a6002400680350d6201ec00e84e9104a21dc1d880e704462364423882315fe26d441081290b2e0ed4039806503622b2c0f884a503d211740a7805b15a608a40ab8adc80b7066404a882d117e1fa42438137034d014e00e8035001a01ec35884e9104a21dc11188d9108e208409480090b2e0ed40398065003e12940de84a303d22b2c0f882dd029e0db414d8869117e1fa45028899090e04dc17a8217100900d6000801d000a17040ed401d8012007c01a83b5001a1ac42cb8079003a05b41678825108e21dc46c824f03e207bc16e82b10d2a06b41b682bd16e220bc436404b868e107437d844713ee0fc41fa839b072e10843e086c907cd007601a83b5001a01e41a380e1142604ac0b28821104a20ac5188a41108e1c2c00685970be201e417f812b0c5a007420180fc803b00342cb812b00f218b41c282ff11420b942f88acb127e236c07e8209026e052c00e87ab115900d60708c08805f29b45248a4b033a048c06f4029938a021c09b80f0804f1f442664025867a2dfa006c01f001200d4013800d005e0094096804b000e00a403b8a11020a0fe2025c7c90b660de447e874701e500d6013800d005e1f2410f402f806a012c5058921031a00ba025c029175e002201ac027001a0044019c2790fad00a60f180278052009c01a8001001a00cc01482390506109447e86f312e6119409e4033804e00a40198005006b00343ef83f500a62df2019c029001a1f7c008834716e500b60048113000e2312014c029004e003407280090fbe01dc0b6882310422bfc4e289ef13fa01b40168705006623f411e831101d61e541458449082900be00480070ca900b60968aff004e00343ef80e500221bac542870d069e06540494029804e00343ef8025099a004402986370b6629da013c353001a30a2010c16b08b5007e07380f6803700a415d815a801b00bc008801b00c6006c00683531636006c0178011001a007c09d802101ce00240038027022608f407184b70c7a069448e89c503861124493882b017e05a404f811f024a12d43fe85bf1192239c29780350ee21dcc264402187ea03ec006801b0042009c089809e8043274421d827e803700341a98811004e008411e80e7001a00bc0088009000e044c02580e3123a249c490891b123e048c4f7882b14aa1fcc3e2801b060a016c02f401b804e00bc025891d15fe004400d841b004208f4073800d06a600b41d389f7145a0b9c1718097051608ec133830e805b00bc010802701ce012c48e89c50386247c3e2823d0012001c08980e30246053432286790059016e09b81230dca13f44d8830702c900b601780270096249c415891d138a2bfc010823d01ce0024003811301c604dc091801b0c3600340e98061017e01bc0df87fd10fe0f0446483cf02210086006802f0022008439f827914f100860178011001a006c1fa80b101a6009c017804b123e1f1448d87f312422954493882b123a186c004800d00220084030816900d604843fe802d01b6040c0ce86e500bd00b60048027005e012c493882b02d2246c3f9891d138a26d40898007002206e40e280e28037009c017804b123e1f144908a55123a27bc30d81130012001c006801b0dd604b425f805a801b00bc0088027001a00b402980638c6e018a016c00d001200bc01380530e7e02341a38191083609e41ba802c811b009c002802d01ca0722029c0e70012001c0898418801b0d3c029870d001a1cfa029c34f1022002403b83b5005e009c00381130096186c108891d124e247c4e2882b15ae1f140e783f501f6071c0c181650242049c3fe88c908b603ac0788103033a0534029405b8a0a141c0a6812317721912017c027005e00240598033011a08540c88077076a08f407280fb0252016c4118825136a2bfc4f7884704521b3c045829715960a12059c02f0012009c07280fb000e00040d2891d136a27144f78033047a04240e1808b060a08a40e880e308b60f542e880b9022d00ce3e984cc805f009c00487d30316043c141802d025605040c8802f00ee1c34411834f15fe039c11e8b6f032a00cc36e823880670ed4412887703d2211c56580dd104229044fe801d016600cc52488db0b1e093a0c5c0090002044c136814107ea039c0c541cf800e01dc0f841cb800e07ba088c30d022202ec17b40e38caa271c06f4027804e0fe206ec6ad05b1009e07d81e301c60374013808d8c72018e3f18a76804f078c03183f7001201dc1da80dd0f9a03ec094870d1716))) (q (q (ReplayFast.packedGroup 6 0x860018005002a18dc13c803f0012007c53b802d001e065c06280a7095228fa008c00d001e01040194005802200140048003047a03bc0728179000e02dc32a80e30ee21dcc3ba891d123e26d44e289ef0f8a0744114822d03461e5405c818509922384480835d120e1c64352800a802300941a98053002200cc0178041001d00664f789b5022607441168183030a292445088c910aa00840144005800a0062011c00500450056002801480ab001427b4053800a0b82028c005020d012e0028084808f001405e4045800a13ba021c005170501060028142807f00140a3403d800a023a01bc005020100d6002809c806700145524031800a1d12017c005010500b6002817a804f001413b4025800a0a0200fc00506a9007600281448037001409c4011800a03d2007c00502f90036002817e80070fd4002834d001a09dc00187df1729000e002800d04ee285c004800702260eac5e289211236247c52a88070fe61f14007801100e6002c001801b0c36019c097401b800a002450b8007001a044c13b83ab178a247c3e280110006002c48e89ef097e26d41a6814702f62e7406983b5045216143ae872f0191000e001814880270dcc17c81df0b090046002800d04ee0eac3588348801f001450b80090226003413b83ab178a247c3e28921100e249c56b891d13de001c0078011076a01f42c2875d0946072c399872f0086070401a819e8023001413b8348801f001420d8145069a1ac403a80b0801b000450b400b875a248a002c00507f2006c073800d001201e4005816d1416248400381050ca9002e00580050066002c00280110b522faa002c01b01ce00340048079005a002c00980050506003a009c01b01ce00340048079005a002c3ef8005044e0d1c5bf4005803608f4073800d001201e40728005053a05b40748823104a26d457f89c5108e08b4114830d032a037c0c380b907a6173c009800113f6086c1d488510396229c0da87f08027006c08a823d001a0394073800900f2001414e816d104627140758449015226d4116818115fe0c441458031061a037c35f82290b9e0f4c05c8207030e02bc41288d91042290400982790436107c31c885110ae098c483813b003e08ea009c01b01ce08f40048005053a003403c816d10462bfc18680e5138a037c35f89b50452173c1e980b9045a061c0ca80af104a23644108a4101d22ad45b58013004e00741d48024804f12dc31a89ab0992015447340138d7e173c1e980b903aa08bc06180910576011a002c00b0fbe039400d8009047a039c0068079000a05b40748823104a26d457f89c510ee02bc1148195061a037c05c83d30b9e1afc05589fb0436214448387f10d520282002c01b022a002c006803d0352001400986fc80370fdc1fa800d0012006c00381a5124e20ac04c401b80161f9400d8279069e2e5200dc01b000a002c013401d801a0914412884700f20b9407d88d91042290441189c5136a04a40728051003a0c04012c00d03462924017801f8d521ba405a401d81ca06bc159824f00d2160c04d401b80161f9419e80251426006c1fb8013801a002403c80fb0256059441189b501ca2bf4009401b8fca087a009c00d01f6002403c812b02ca208c4e280e50346056436e811c8017004c0068591006e007c00d80e702da282c49081a5104a1f1446c88771046271400e8009007e1ac41da81e9037a0ac416980a3036201940a7855d1262070406b813f107a06ec005403f802600342c880370036039c0b68a0b1242069400e803d022a042a01bc00d00f2002200fc00d0026164400e800900f2006c0738037175e1ac441281b105a60b3c46c855d00821a541c682fc8037007c00d83f6806b21040ce401b8012003400980790059004e004801b07f2002401a83b5001a165c009801d083e09e431c805301ce1ac403d8193104a0a340d882cf108e07bc0d5855d065e0f3c063401b806a0ed400685970036004c02980e70d6201ec00e823d007e017c09681671046209457f887711b21f145b78060807f00740068597003600d402980e70d6201ec0c980e510460a3416782b30125006e009801d006a014c31c86fb0b8210a43e3800904f20d1c0258a6f06ea0e6c5a540138012006c1fc803500120ed4009805301ce0034358807b047a01c401f812d0dd6059c06a8823104a015c43b8064807f0074029823d0012006c13c873f0026039c31b803f0cc2175401c403f806a00241da801d04f21cfc02980e7001a1ac403d863702a629dc2ea81510aca15a40af815d0236059c4118825138a21dc06f801784460c5c0988016803700d41da800d0b2e004c02980e70d6201ec00e8193104a282c14681b1059e211c02282b3038e17c40f7845d0aba24c419787790802084c44e4013802600d402980e7001a1ac403d801d0012018c2cb83b507f22d2c0c983831046209414681b1059e211c43b88d908ea11dc23981c70be2037418e82df02b604343bb82f301fe0732009c01d00b609bc029823d006a039c00686b100f6002439f83470836165c1da80a914de27dc5ad839707320a2c00988d900360ac41328acf089208ec11882330061004e0738885104a0c340098166803700745bd852f0c1a016c4fb8383006a00241da800d0d62014c073823d00e201ec067859700d621dc46c82db09460be4033810d0036) (ReplayFast.packedGroup 4 0xc11e835302f2044c30d80070c962474490891b138a27bc52a87f30002009c00780150f2a1c3c00b83c903521f7c538876713aa192200bc003047a044c3c887710f2a04d400286eb0c360c1438a80210e2603b40488a99002e141a010c0050dd6186c0898003047a070c0d18119029e2a640bb8017880e04cc0974015800a0d4c0bc861b02260024003864b124229540008027001e201c48e89ef138a26d448f891b000608f400e841b026a1e443ca87710eea004459587df060a1c4c4018091002a05bc02e8abb034100563e28005000608f400a86a500ce004c0c74015833e058c0ba81b30ac100460778109045a08a406f8371040e04dc4fd821b070621445128a8c801f00d4018800f0236007401e86eb00562ed42834005802a044c0108005000608f40048001000e009c011801f008a00fc03e86b1005a004402880d3006e0134027817302c2053c01c801701be23c44e2888b032a009200bc3b5096e0164325892710fa005a012c875123a088c10040158042001400a8637007e0a0c0048023003e004402880a7009e0572010c025007e0084072800301de001411e8009000e009c00f80450caa02dc016800f076a2474493891f0ee21dcc3ba805d032e26d44e289ef15ae1f1432281ef015a04240e1816b04861a9c1d240258002)) (q (ReplayFast.packedGroup 3 0x1f7c53d803b13ee03bc0e8819b02ee1aa40998188801b004400280150c36044c00480070c96246c3f986eb0666003c001801f0002009c48e89b5123e08f400680ef03a2006402483a90566101c0db87351031004600a8001004e001430d81130012001c325891d13de27144da8003047a005c00e841b00161f7c00880428017001400a861b02260024003864b123e1f144908807123a27bc48d800f000608f4358801300162bc200bc347000a005430d81130012001c325891d13de27144da8003047a0004013801d08360034008c7bf01161e543ba8010802b1cfc02a400d8096006c01e8047006e0032007c009000a) (ReplayFast.packedGroup 1 0x43e980548003007c4e98005000608f4004800f002a044c30d80070c96247449089b515fe271452a88070002009c008801f0dd6003403e800b037a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688111 : (runProg 6 (evenMask 217) (s688111,get4 s688111 0) p688111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  intro h16 h24 h32 h40 h56 h64 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u120 := (R Z3911 u56 56)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3330,(R u1 Z3 1),(R u1 Z3 1)⟩,Z614,Z1568,Z2373⟩,⟨⟨Z172,Z3525,Z172,Z172⟩,(R u96 Z817 96),Z1784,(R u49 Z2530 49)⟩,⟨⟨Z284,Z3701,Z284,Z284⟩,Z1095,(R Z1999 u40 40),Z2839⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,(R u89 Z1322 89),Z2231,(R (R Z3156 u109 109) u121 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z669 u73 73) u109 109),Z1594,Z2396⟩,⟨⟨Z188,Z3560,Z188,Z188⟩,Z922,Z1842,(R u113 Z2613 113)⟩,⟨⟨Z304,Z3761,Z304,Z304⟩,Z1165,(R Z2028 u104 104),Z2985⟩,⟨⟨Z499,Z3914,Z499,Z499⟩,(R u89 Z1381 89),Z2257,Z3211⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3430,(R u1 Z102 1),(R u1 Z102 1)⟩,Z724,(R u96 (R u94 Z1648 94) 96),Z2428⟩,⟨⟨(R u65 Z225 65),Z3632,(R u65 Z225 65),(R u65 Z225 65)⟩,Z968,Z1881,Z2705⟩,⟨⟨Z332,Z3803,Z332,Z332⟩,Z1233,Z2143,(R Z3049 u121 121)⟩,⟨(R Z538 u9 9),(R u96 Z1431 96),Z2273,Z3259⟩⟩,⟨⟨⟨Z147,Z3456,Z147,Z147⟩,Z773,Z1750,(R Z2485 u104 104)⟩,⟨⟨Z260,Z3665,Z260,Z260⟩,Z1036,(R Z1946 u40 40),Z2802⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,(R u89 Z1273 89),Z2195,Z3090⟩,⟨Z579,(R u89 Z1485 89),Z2339,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R u65 Z19 65),(R u65 Z19 65)⟩,Z620,Z1572,(R Z2379 u109 109)⟩,⟨⟨Z176,Z3533,Z176,Z176⟩,Z825,Z1796,(R u113 Z2556 113)⟩,⟨⟨Z289,Z3708,Z289,Z289⟩,(R (R Z1116 u24 24) u30 30),Z2003,(R u120 (R (R Z2890 u104 104) u118 118) 120)⟩,⟨⟨Z473,Z3886,Z473,Z473⟩,(R u25 Z1345 25),Z2235,Z3175⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3397,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z695 u16 16) u30 30),Z1599,Z2400⟩,⟨⟨Z192,Z3568,Z192,Z192⟩,(R Z930 u81 81),Z1853,Z2638⟩,⟨⟨Z308,Z3765,Z308,Z308⟩,(R Z1172 u24 24),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2992⟩,⟨(R Z510 u73 73),Z1402,Z2261,Z3225⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3436,(R u65 Z115 65),(R u65 Z115 65)⟩,Z741,Z1712,Z2435⟩,⟨⟨(R u65 Z232 65),Z3641,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z988 u81 81),(R Z1897 u33 33),(R u113 Z2725 113)⟩,⟨⟨Z336,Z3823,Z336,Z336⟩,Z1239,(R u105 Z2147 105),Z3055⟩,⟨Z548,(R u96 Z1438 96),(R u41 Z2287 41),Z3291⟩⟩,⟨⟨⟨Z151,Z3488,Z151,Z151⟩,Z804,Z1754,(R u49 Z2491 49)⟩,⟨⟨Z264,Z3672,Z264,Z264⟩,(R Z1041 u116 116),Z1955,Z2806⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3866,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u25 Z1290 25),(R u105 Z2200 105),Z3101⟩,⟨(R Z586 u16 16),(R u96 (R u94 Z1528 94) 96),Z2344,Z3317⟩⟩⟩,⟨⟨⟨⟨Z35,Z3343,Z35,Z35⟩,Z627,(R u96 Z1582 96),Z2385⟩,⟨⟨Z180,Z3539,Z180,Z180⟩,Z896,Z1801,(R u49 Z2576 49)⟩,⟨⟨Z293,Z3719,Z293,Z293⟩,(R (R Z1121 u24 24) u30 30),Z2019,Z2957⟩,⟨⟨Z477,Z3898,Z477,Z477⟩,(R u25 Z1357 25),Z2240,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨Z87,Z3415,Z87,Z87⟩,(R u94 Z703 94),(R u96 Z1637 96),Z2414⟩,⟨⟨(R u1 Z205 1),Z3579,(R u1 Z205 1),(R u1 Z205 1)⟩,Z936,(R Z1868 u116 116),Z2648⟩,⟨⟨Z317,Z3773,Z317,Z317⟩,Z1195,(R u41 Z2119 41),Z3005⟩,⟨Z519,Z1409,Z2265,Z3231⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3445,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z748 u16 16),Z1727,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z244,Z3649,Z244,Z244⟩,Z998,(R (R Z1922 u97 97) u109 109),Z2744⟩,⟨⟨Z344,Z3845,Z344,Z344⟩,(R u96 Z1244 96),(R u105 Z2153 105),Z3068⟩,⟨(R Z561 u73 73),(R u25 Z1459 25),(R u41 Z2295 41),(R u96 Z3297 96)⟩⟩,⟨⟨⟨Z155,Z3506,Z155,Z155⟩,Z808,Z1765,(R u113 Z2507 113)⟩,⟨⟨Z270,Z3679,Z270,Z270⟩,Z1046,(R (R Z1971 u104 104) u118 118),(R u120 Z2817 120)⟩,⟨⟨Z384,Z3872,Z384,Z384⟩,(R u25 Z1298 25),(R u105 Z2210 105),Z3107⟩,⟨(R Z591 u16 16),(R u96 (R u94 Z1538 94) 96),Z2348,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3368,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z643 u9 9),(R u96 Z1586 96),Z2389⟩,⟨⟨Z184,Z3553,Z184,Z184⟩,(R Z907 u17 17),Z1820,(R u49 Z2587 49)⟩,⟨⟨Z299,Z3756,Z299,Z299⟩,(R Z1144 u118 118),(R Z2024 u104 104),(R Z2970 u57 57)⟩,⟨⟨(R Z484 u9 9),Z3907,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u89 Z1370 89),Z2247,(R u94 Z3194 94)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3424,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u94 Z714 94),(R u96 (R u94 Z1643 94) 96),Z2418⟩,⟨⟨(R u1 Z212 1),Z3609,(R u1 Z212 1),(R u1 Z212 1)⟩,Z944,Z1873,(R u49 Z2688 49)⟩,⟨⟨Z328,Z3789,Z328,Z328⟩,Z1199,(R u41 Z2123 41),(R Z3025 u57 57)⟩,⟨Z529,(R u96 Z1425 96),Z2269,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,(R u65 Z129 65),(R u65 Z129 65)⟩,Z768,(R Z1735 u33 33),Z2480⟩,⟨⟨Z251,Z3654,Z251,Z251⟩,(R Z1012 u24 24),Z1930,Z2754⟩,⟨⟨Z348,Z3855,Z348,Z348⟩,(R u25 Z1257 25),(R u41 Z2181 41),(R Z3075 u64 64)⟩,⟨Z567,(R u94 (R u89 Z1474 89) 94),Z2332,(R u96 Z3303 96)⟩⟩,⟨⟨⟨Z159,Z3512,Z159,Z159⟩,(R u96 Z813 96),Z1773,(R u49 Z2525 49)⟩,⟨⟨Z277,Z3686,Z277,Z277⟩,Z1070,(R (R Z1976 u104 104) u118 118),(R u120 Z2821 120)⟩,⟨⟨(R Z402 u104 104),Z3877,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u89 Z1318 89),Z2223,Z3121⟩,⟨Z600,(R u96 (R u94 Z1542 94) 96),Z2368,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,(R u1 Z4 1),(R u1 Z4 1)⟩,Z616,Z1569,Z2375⟩,⟨⟨Z173,Z3528,Z173,Z173⟩,(R u96 Z819 96),(R Z1787 u33 33),(R u49 Z2531 49)⟩,⟨⟨Z285,Z3703,Z285,Z285⟩,Z1102,(R Z2000 u40 40),(R u120 Z2875 120)⟩,⟨⟨Z470,Z3882,Z470,Z470⟩,Z1341,Z2232,(R (R Z3157 u109 109) u121 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,(R u65 Z64 65),(R u65 Z64 65)⟩,Z671,Z1595,Z2397⟩,⟨⟨Z189,Z3561,Z189,Z189⟩,Z924,(R Z1843 u40 40),(R u113 Z2614 113)⟩,⟨⟨Z305,Z3762,Z305,Z305⟩,(R Z1169 u24 24),(R u41 Z2085 41),Z2986⟩,⟨⟨Z500,Z3915,Z500,Z500⟩,(R u89 Z1383 89),Z2258,Z3222⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R u1 Z103 1),(R u1 Z103 1)⟩,Z736,(R u96 Z1649 96),(R Z2429 u109 109)⟩,⟨⟨(R u65 Z226 65),Z3635,(R u65 Z226 65),(R u65 Z226 65)⟩,Z970,Z1886,(R u113 Z2719 113)⟩,⟨⟨Z333,Z3806,Z333,Z333⟩,(R u120 Z1234 120),(R u105 Z2144 105),(R Z3051 u121 121)⟩,⟨Z543,(R u96 Z1432 96),(R u41 Z2277 41),Z3260⟩⟩,⟨⟨⟨Z148,Z3460,Z148,Z148⟩,Z774,Z1751,(R Z2486 u104 104)⟩,⟨⟨Z261,Z3666,Z261,Z261⟩,(R Z1037 u116 116),(R Z1947 u40 40),Z2803⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3862,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u89 Z1277 89),(R u105 Z2197 105),Z3097⟩,⟨Z580,(R u89 Z1486 89),Z2341,(R u120 (R u96 Z3308 96) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R u65 Z20 65),(R u65 Z20 65)⟩,Z621,Z1573,(R Z2380 u109 109)⟩,⟨⟨Z177,Z3534,Z177,Z177⟩,Z883,Z1797,(R u113 Z2558 113)⟩,⟨⟨Z290,Z3710,Z290,Z290⟩,(R Z1118 u24 24),Z2015,(R u120 (R (R Z2891 u104 104) u116 116) 120)⟩,⟨⟨Z474,Z3893,Z474,Z474⟩,(R u25 Z1353 25),Z2236,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3399,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z696 u30 30),Z1605,Z2401⟩,⟨⟨Z193,Z3570,Z193,Z193⟩,(R Z931 u81 81),Z1859,Z2642⟩,⟨⟨Z309,Z3767,Z309,Z309⟩,(R Z1173 u24 24),(R u105 Z2101 105),(R Z2997 u121 121)⟩,⟨Z512,Z1403,Z2262,Z3226⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R u65 Z116 65),(R u65 Z116 65)⟩,Z742,Z1723,(R (R Z2456 u40 40) u64 64)⟩,⟨⟨(R u65 Z233 65),Z3642,(R u65 Z233 65),(R u65 Z233 65)⟩,Z989,Z1900,(R u113 Z2726 113)⟩,⟨⟨Z340,Z3830,Z340,Z340⟩,(R u120 Z1240 120),(R u105 Z2148 105),Z3062⟩,⟨Z555,(R u96 Z1439 96),(R u41 Z2289 41),(R u120 Z3292 120)⟩⟩,⟨⟨⟨Z152,Z3495,Z152,Z152⟩,Z805,Z1755,(R u49 Z2495 49)⟩,⟨⟨Z265,Z3674,Z265,Z265⟩,Z1042,Z1957,Z2807⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3868,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u25 Z1291 25),(R u105 Z2207 105),(R Z3103 u116 116)⟩,⟨(R Z587 u16 16),(R u96 (R u94 Z1529 94) 96),Z2345,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3351,(R u1 Z37 1),(R u1 Z37 1)⟩,Z628,(R u96 Z1583 96),Z2386⟩,⟨⟨Z181,Z3540,Z181,Z181⟩,Z899,(R Z1815 u97 97),(R u49 Z2578 49)⟩,⟨⟨Z294,Z3726,Z294,Z294⟩,(R u94 Z1126 94),Z2020,Z2958⟩,⟨⟨Z478,Z3901,Z478,Z478⟩,Z1366,Z2241,(R Z3183 u30 30)⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,(R u94 Z705 94),(R u96 Z1639 96),Z2415⟩,⟨⟨(R u1 Z206 1),Z3582,(R u1 Z206 1),(R u1 Z206 1)⟩,Z941,(R (R Z1869 u104 104) u116 116),(R Z2651 u56 56)⟩,⟨⟨Z319,Z3774,Z319,Z319⟩,Z1196,(R u41 Z2120 41),Z3006⟩,⟨Z520,Z1410,Z2266,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3446,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z749 u16 16),Z1730,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z247,Z3651,Z247,Z247⟩,Z999,(R (R Z1923 u97 97) u109 109),Z2751⟩,⟨⟨Z345,Z3848,Z345,Z345⟩,(R u120 (R u96 Z1245 96) 120),Z2169,Z3072⟩,⟨(R Z562 u73 73),(R u25 Z1464 25),Z2300,(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨⟨Z156,Z3508,Z156,Z156⟩,(R u96 Z809 96),Z1770,(R u113 Z2511 113)⟩,⟨⟨Z272,Z3680,Z272,Z272⟩,Z1050,(R Z1972 u104 104),(R u120 Z2818 120)⟩,⟨⟨Z393,Z3874,Z393,Z393⟩,(R Z1314 u30 30),(R u105 Z2211 105),Z3108⟩,⟨Z593,(R u96 (R u94 Z1539 94) 96),Z2349,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3375,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z644 u9 9),(R u96 Z1587 96),Z2390⟩,⟨⟨Z185,Z3555,Z185,Z185⟩,(R Z908 u17 17),Z1828,(R u49 Z2591 49)⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,Z1148,(R Z2025 u104 104),(R Z2971 u57 57)⟩,⟨⟨Z496,Z3908,Z496,Z496⟩,(R u89 Z1371 89),Z2254,(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3425,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u94 Z716 94),(R u96 (R u94 Z1645 94) 96),Z2425⟩,⟨⟨(R u1 Z213 1),Z3612,(R u1 Z213 1),(R u1 Z213 1)⟩,Z946,Z1874,(R u49 Z2698 49)⟩,⟨⟨Z329,Z3791,Z329,Z329⟩,Z1228,(R u41 Z2125 41),Z3031⟩,⟨Z530,(R u96 Z1426 96),Z2270,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z139,Z3452,Z139,Z139⟩,Z769,(R Z1736 u33 33),(R Z2482 u104 104)⟩,⟨⟨Z255,Z3656,Z255,Z255⟩,(R Z1014 u24 24),Z1931,(R Z2757 u56 56)⟩,⟨⟨Z349,Z3857,Z349,Z349⟩,(R u25 Z1261 25),(R u41 Z2184 41),Z3076⟩,⟨Z568,(R u94 (R u89 Z1478 89) 94),Z2333,(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z160,Z3514,Z160,Z160⟩,Z814,Z1774,(R u49 Z2526 49)⟩,⟨⟨Z281,Z3688,Z281,Z281⟩,Z1071,Z1977,(R u120 Z2822 120)⟩,⟨⟨(R Z403 u104 104),Z3878,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u94 (R u89 Z1319 89) 94),Z2228,(R Z3128 u57 57)⟩,⟨Z601,(R u94 Z1551 94),Z2369,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3332,(R u1 Z8 1),(R u1 Z8 1)⟩,Z617,Z1570,(R Z2377 u109 109)⟩,⟨⟨Z174,Z3530,Z174,Z174⟩,(R u96 Z820 96),(R Z1789 u33 33),(R u49 Z2532 49)⟩,⟨⟨Z286,Z3704,Z286,Z286⟩,Z1105,(R Z2001 u40 40),(R u120 (R (R (R Z2887 u104 104) u116 116) u118 118) 120)⟩,⟨⟨Z471,Z3883,Z471,Z471⟩,(R u25 Z1342 25),Z2233,Z3158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3394,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z693 u16 16),Z1597,Z2398⟩,⟨⟨Z190,Z3564,Z190,Z190⟩,Z925,(R Z1844 u40 40),Z2636⟩,⟨⟨Z306,Z3763,Z306,Z306⟩,(R Z1170 u24 24),(R u41 Z2086 41),Z2987⟩,⟨⟨Z501,Z3916,Z501,Z501⟩,Z1392,Z2259,Z3223⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,(R u1 Z104 1),(R u1 Z104 1)⟩,Z738,(R u96 Z1651 96),(R Z2431 u109 109)⟩,⟨⟨(R u65 Z227 65),Z3637,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z985 u81 81),(R Z1893 u33 33),(R u113 Z2720 113)⟩,⟨⟨Z334,Z3808,Z334,Z334⟩,(R u96 Z1235 96),(R u105 Z2145 105),Z3052⟩,⟨Z544,(R u96 Z1433 96),(R u41 Z2281 41),Z3261⟩⟩,⟨⟨⟨Z149,Z3464,Z149,Z149⟩,Z775,Z1752,(R Z2487 u104 104)⟩,⟨⟨Z262,Z3668,Z262,Z262⟩,(R Z1038 u116 116),(R Z1948 u40 40),Z2804⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3863,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u105 Z2198 105),(R Z3099 u116 116)⟩,⟨Z581,(R u89 Z1490 89),Z2342,(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3340,(R u65 Z24 65),(R u65 Z24 65)⟩,Z622,(R Z1576 u32 32),Z2382⟩,⟨⟨Z178,Z3536,Z178,Z178⟩,Z894,Z1798,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z291,Z3715,Z291,Z291⟩,(R (R Z1119 u24 24) u30 30),Z2016,(R u120 (R (R (R Z2892 u104 104) u116 116) u118 118) 120)⟩,⟨⟨Z475,Z3896,Z475,Z475⟩,(R u25 Z1355 25),Z2238,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z697 u16 16) u30 30),(R u96 (R u94 Z1634 94) 96),Z2402⟩,⟨⟨Z194,Z3575,Z194,Z194⟩,(R Z933 u81 81),(R (R Z1865 u104 104) u116 116),Z2643⟩,⟨⟨Z310,Z3769,Z310,Z310⟩,Z1186,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2999⟩,⟨Z517,Z1404,Z2263,Z3227⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z746 u16 16),Z1724,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨(R u65 Z237 65),Z3644,(R u65 Z237 65),(R u65 Z237 65)⟩,Z991,Z1901,Z2742⟩,⟨⟨Z341,Z3842,Z341,Z341⟩,(R u96 Z1241 96),(R u105 Z2149 105),Z3066⟩,⟨Z556,Z1444,(R u41 Z2293 41),Z3293⟩⟩,⟨⟨⟨Z153,Z3500,Z153,Z153⟩,(R u96 Z806 96),Z1757,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z266,Z3675,Z266,Z266⟩,Z1044,Z1959,(R u120 Z2815 120)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3869,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R u25 Z1296 25),(R u105 Z2208 105),(R Z3104 u116 116)⟩,⟨(R Z588 u16 16),(R u96 (R u94 Z1530 94) 96),Z2346,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3361,(R u1 Z42 1),(R u1 Z42 1)⟩,Z633,(R u96 Z1584 96),Z2387⟩,⟨⟨Z182,Z3542,Z182,Z182⟩,Z901,(R Z1817 u97 97),(R u49 Z2579 49)⟩,⟨⟨Z297,Z3735,Z297,Z297⟩,Z1127,Z2022,Z2959⟩,⟨⟨Z479,Z3902,Z479,Z479⟩,(R u89 Z1368 89),Z2242,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3418,(R u1 Z89 1),(R u1 Z89 1)⟩,Z706,(R u96 Z1640 96),Z2416⟩,⟨⟨(R u1 Z207 1),Z3594,(R u1 Z207 1),(R u1 Z207 1)⟩,Z942,(R (R Z1870 u104 104) u116 116),(R u49 Z2686 49)⟩,⟨⟨Z320,Z3776,Z320,Z320⟩,Z1197,(R u41 Z2121 41),Z3018⟩,⟨Z521,Z1414,Z2267,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3447,(R u65 Z127 65),(R u65 Z127 65)⟩,Z763,Z1731,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z249,Z3652,Z249,Z249⟩,Z1005,Z1924,Z2752⟩,⟨⟨Z346,Z3852,Z346,Z346⟩,(R u120 (R u96 Z1247 96) 120),Z2170,(R Z3073 u64 64)⟩,⟨(R Z564 u73 73),(R u25 Z1466 25),Z2329,(R u96 Z3300 96)⟩⟩,⟨⟨⟨Z157,Z3509,Z157,Z157⟩,Z810,Z1771,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z275,Z3682,Z275,Z275⟩,Z1056,(R (R Z1973 u104 104) u118 118),(R u120 Z2819 120)⟩,⟨⟨Z400,Z3875,Z400,Z400⟩,(R u94 (R u89 Z1315 89) 94),(R u105 Z2212 105),Z3109⟩,⟨Z594,(R u96 (R u94 Z1540 94) 96),Z2366,Z3323⟩⟩⟩,⟨⟨⟨⟨Z61,Z3384,Z61,Z61⟩,Z646,(R u96 Z1588 96),Z2391⟩,⟨⟨Z186,Z3557,Z186,Z186⟩,Z920,(R Z1840 u40 40),Z2600⟩,⟨⟨Z302,Z3759,Z302,Z302⟩,Z1160,(R Z2026 u104 104),Z2983⟩,⟨⟨Z497,Z3909,Z497,Z497⟩,(R u89 Z1379 89),Z2255,(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3427,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u94 Z717 94),(R u96 (R u94 Z1646 94) 96),Z2426⟩,⟨⟨Z218,Z3613,Z218,Z218⟩,(R Z962 u17 17),Z1875,(R u49 Z2699 49)⟩,⟨⟨Z330,Z3792,Z330,Z330⟩,(R u96 Z1229 96),(R u41 Z2126 41),Z3032⟩,⟨Z532,(R u96 Z1427 96),Z2271,Z3254⟩⟩,⟨⟨⟨Z141,Z3454,Z141,Z141⟩,Z771,(R Z1737 u33 33),(R Z2483 u104 104)⟩,⟨⟨Z258,Z3660,Z258,Z258⟩,(R Z1015 u24 24),Z1941,Z2787⟩,⟨⟨Z352,Z3859,Z352,Z352⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u41 Z2185 41),(R Z3077 u64 64)⟩,⟨Z569,(R u94 (R u89 Z1479 89) 94),Z2337,(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨Z161,Z3515,Z161,Z161⟩,(R u96 Z815 96),Z1782,(R u49 Z2527 49)⟩,⟨⟨Z282,Z3697,Z282,Z282⟩,(R Z1093 u81 81),Z1993,(R u120 Z2823 120)⟩,⟨⟨(R Z404 u104 104),Z3879,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u94 (R u89 Z1320 89) 94),Z2229,(R Z3131 u57 57)⟩,⟨Z612,Z1553,Z2370,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3335,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,Z618,Z1571,(R Z2378 u109 109)⟩,⟨⟨Z175,Z3531,Z175,Z175⟩,(R u96 Z822 96),(R Z1791 u33 33),Z2548⟩,⟨⟨Z288,Z3706,Z288,Z288⟩,Z1114,(R Z2002 u40 40),(R u120 (R (R (R Z2889 u104 104) u116 116) u118 118) 120)⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,(R u25 Z1344 25),Z2234,Z3166⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z694 u16 16) u30 30),Z1598,Z2399⟩,⟨⟨Z191,Z3566,Z191,Z191⟩,Z928,Z1848,Z2637⟩,⟨⟨Z307,Z3764,Z307,Z307⟩,(R Z1171 u24 24),(R u41 Z2090 41),Z2990⟩,⟨(R Z508 u73 73),Z1394,Z2260,Z3224⟩⟩,⟨⟨⟨Z113,Z3434,Z113,Z113⟩,Z739,(R u96 Z1657 96),(R Z2434 u109 109)⟩,⟨⟨(R u65 Z231 65),Z3639,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z986 u81 81),(R Z1896 u33 33),(R u113 Z2724 113)⟩,⟨⟨Z335,Z3813,Z335,Z335⟩,(R u120 (R u96 Z1236 96) 120),(R u105 Z2146 105),Z3054⟩,⟨Z545,(R u96 Z1437 96),(R u41 Z2283 41),Z3262⟩⟩,⟨⟨⟨Z150,Z3467,Z150,Z150⟩,Z776,Z1753,(R u49 Z2490 49)⟩,⟨⟨Z263,Z3670,Z263,Z263⟩,(R Z1040 u116 116),(R Z1950 u40 40),Z2805⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3864,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1288,(R u105 Z2199 105),(R Z3100 u116 116)⟩,⟨Z585,(R u89 Z1491 89),Z2343,(R u120 (R u96 Z3310 96) 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3341,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z626,(R u96 Z1581 96),Z2384⟩,⟨⟨Z179,Z3538,Z179,Z179⟩,Z895,Z1800,Z2575⟩,⟨⟨Z292,Z3716,Z292,Z292⟩,(R Z1120 u30 30),Z2017,Z2946⟩,⟨⟨Z476,Z3897,Z476,Z476⟩,(R u25 Z1356 25),Z2239,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R u65 Z71 65),(R u65 Z71 65)⟩,Z702,(R u96 (R u94 Z1636 94) 96),Z2413⟩,⟨⟨(R u1 Z200 1),Z3578,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z934 u81 81),(R (R Z1867 u104 104) u116 116),Z2644⟩,⟨⟨Z316,Z3771,Z316,Z316⟩,Z1187,Z2117,Z3004⟩,⟨Z518,Z1408,Z2264,Z3229⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3441,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z747 u16 16),Z1725,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R u65 Z238 65),Z3647,(R u65 Z238 65),(R u65 Z238 65)⟩,Z993,Z1913,Z2743⟩,⟨⟨Z343,Z3843,Z343,Z343⟩,(R u120 (R u96 Z1242 96) 120),(R u105 Z2150 105),Z3067⟩,⟨Z557,Z1447,(R u41 Z2294 41),Z3296⟩⟩,⟨⟨⟨Z154,Z3503,Z154,Z154⟩,Z807,(R Z1762 u97 97),(R u113 Z2506 113)⟩,⟨⟨Z267,Z3677,Z267,Z267⟩,Z1045,Z1968,(R u120 Z2816 120)⟩,⟨⟨Z381,Z3871,Z381,Z381⟩,(R u25 Z1297 25),(R u105 Z2209 105),Z3105⟩,⟨(R Z590 u16 16),(R u96 (R u94 Z1537 94) 96),Z2347,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3363,(R u1 Z43 1),(R u1 Z43 1)⟩,Z634,(R u96 Z1585 96),Z2388⟩,⟨⟨Z183,Z3543,Z183,Z183⟩,Z902,Z1818,(R u49 Z2586 49)⟩,⟨⟨Z298,Z3741,Z298,Z298⟩,(R u94 Z1129 94),Z2023,Z2960⟩,⟨⟨(R Z483 u9 9),Z3903,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u89 Z1369 89),Z2243,(R u94 Z3191 94)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3420,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u94 Z707 94),(R u96 Z1642 96),Z2417⟩,⟨⟨(R u1 Z211 1),Z3595,(R u1 Z211 1),(R u1 Z211 1)⟩,Z943,Z1871,(R u49 Z2687 49)⟩,⟨⟨Z326,Z3778,Z326,Z326⟩,Z1198,(R u41 Z2122 41),(R Z3023 u57 57)⟩,⟨Z522,(R Z1417 u32 32),Z2268,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3449,(R u65 Z128 65),(R u65 Z128 65)⟩,Z767,(R Z1733 u33 33),Z2474⟩,⟨⟨Z250,Z3653,Z250,Z250⟩,(R Z1010 u24 24),Z1929,Z2753⟩,⟨⟨Z347,Z3854,Z347,Z347⟩,(R u25 Z1256 25),(R u41 Z2174 41),(R Z3074 u64 64)⟩,⟨Z565,(R Z1471 u30 30),Z2331,Z3302⟩⟩,⟨⟨⟨Z158,Z3510,Z158,Z158⟩,(R u96 Z811 96),Z1772,Z2522⟩,⟨⟨Z276,Z3684,Z276,Z276⟩,(R Z1068 u17 17),(R (R Z1974 u104 104) u118 118),(R u120 Z2820 120)⟩,⟨⟨(R Z401 u104 104),Z3876,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u89 Z1316 89),Z2221,Z3120⟩,⟨Z599,(R u96 (R u94 Z1541 94) 96),Z2367,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3385,(R u65 Z62 65),(R u65 Z62 65)⟩,Z647,(R u96 Z1589 96),Z2392⟩,⟨⟨Z187,Z3559,Z187,Z187⟩,Z921,(R Z1841 u40 40),(R u113 Z2612 113)⟩,⟨⟨Z303,Z3760,Z303,Z303⟩,Z1162,(R Z2027 u104 104),Z2984⟩,⟨⟨Z498,Z3910,Z498,Z498⟩,(R u89 Z1380 89),Z2256,(R Z3205 u118 118)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3428,(R u1 Z101 1),(R u1 Z101 1)⟩,Z719,(R u96 (R u94 Z1647 94) 96),Z2427⟩,⟨⟨(R u65 Z221 65),Z3620,(R u65 Z221 65),(R u65 Z221 65)⟩,Z967,Z1879,(R u49 Z2700 49)⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,(R u96 Z1232 96),(R u41 Z2127 41),(R Z3046 u121 121)⟩,⟨(R Z536 u9 9),Z1428,Z2272,Z3258⟩⟩,⟨⟨⟨Z146,Z3455,Z146,Z146⟩,Z772,Z1749,Z2484⟩,⟨⟨Z259,Z3661,Z259,Z259⟩,Z1018,Z1943,Z2801⟩,⟨⟨Z353,Z3860,Z353,Z353⟩,(R u89 Z1272 89),(R u41 Z2186 41),(R Z3078 u64 64)⟩,⟨Z573,(R u94 (R u89 Z1480 89) 94),Z2338,(R u96 Z3306 96)⟩⟩,⟨⟨⟨Z165,Z3524,Z165,Z165⟩,Z816,Z1783,(R u49 Z2528 49)⟩,⟨⟨Z283,Z3699,Z283,Z283⟩,(R Z1094 u81 81),(R Z1998 u40 40),Z2827⟩,⟨⟨(R Z405 u104 104),Z3880,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u94 (R u89 Z1321 89) 94),Z2230,Z3133⟩,⟨Z613,Z1567,Z2372,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688111 ok688111)
