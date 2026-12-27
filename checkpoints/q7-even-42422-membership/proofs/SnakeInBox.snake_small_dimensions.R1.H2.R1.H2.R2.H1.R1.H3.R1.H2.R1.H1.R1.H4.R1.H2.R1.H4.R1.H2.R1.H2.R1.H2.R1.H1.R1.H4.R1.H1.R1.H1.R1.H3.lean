import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s700403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8255266859) (lf 57349) (lf 57349)) (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (node (lf 7852171285) (lf 1409068) (lf 7852171285) (lf 7852171285)) (lf 114912724082885)) (node (node (lf 40134926016521) (lf 13577380161132323242088) (lf 40134926016521) (lf 40134926016521)) (node (lf 1946361873) (lf 3260711) (lf 1946361873) (lf 1946361873)) (lf 136902151184537) (lf 8855378520966094717072)) (node (node (lf 80999653353768227677749252) (lf 113643749955258445950943320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31338833158153) (lf 3375433) (lf 31338833158153) (lf 31338833158153)) (lf 140200686117051) (lf 68725987057741)) (node (node (lf 1140973577) (lf 9445881521099734106334) (lf 1140973577) (lf 1140973577)) (node (lf 61027123585067) (lf 3457383) (lf 61027123585067) (lf 61027123585067)) (lf 127007083520135) (lf 876647))) (node (node (node (lf 78582687194285503361908741) (lf 62129722662989) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10671595675) (lf 3260681) (lf 10671595675) (lf 10671595675)) (lf 4228309031) (lf 52232104501263)) (node (node (lf 110512261111941) (lf 68727597867109) (lf 110512261111941) (lf 110512261111941)) (node (lf 29139809902597) (lf 3457325) (lf 29139809902597) (lf 29139809902597)) (lf 12819325099) (lf 6376054855)) (node (node (lf 112710479093893) (lf 1153058410180837560) (lf 112710479093893) (lf 112710479093893)) (node (lf 828755251310133384) (lf 3490125) (lf 828755251310133384) (lf 828755251310133384)) (lf 9371810785588483047582) (lf 139103053652125)) (node (node (lf 936845489248256136) (lf 70927023611969) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131403384971407) (lf 3178869) (lf 131403384971407) (lf 131403384971407)) (lf 12101532535098123534344) (lf 16443547845))) (node (node (node (lf 4764803079) (lf 69826572574799) (lf 4764803079) (lf 4764803079)) (node (lf 121506572181645) (lf 3178773) (lf 121506572181645) (lf 121506572181645)) (lf 35737953558569) (lf 131406606491847)) (node (node (lf 2885902347) (lf 136355885383860) (lf 2885902347) (lf 2885902347)) (node (lf 1026919682362613892) (lf 3522869) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16980123805) (lf 48933972287513)) (node (node (lf 43432789811215) (lf 68727732084829) (lf 43432789811215) (lf 43432789811215)) (node (lf 129204361732267) (lf 3473749) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 15101321423)) (node (node (lf 99516339658901) (lf 141304358969585) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783057) (lf 3449251) (lf 106114751783057) (lf 106114751783057)) (lf 58829040082955) (lf 16040911047))) (node (node (node (lf 7305658333200028598407) (lf 140203907735759) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855771350710796430) (lf 3522845) (lf 855771350710796430) (lf 855771350710796430)) (lf 94300641436780481776877592) (lf 114912858284177)) (node (node (lf 15944059559947) (lf 136905775440055) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617059377319) (lf 3440961) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211743) (lf 136354006106264)) (node (node (lf 96216999387271) (lf 69827243663455) (lf 96216999387271) (lf 96216999387271)) (node (lf 1351139264859291660) (lf 3473761) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 125358017388676) (lf 141302345490653)) (node (node (lf 100066162565254) (lf 9482770506747171700960) (lf 100066162565254) (lf 100066162565254)) (node (lf 8855301943827497320592) (lf 3506557) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 51132458688581) (lf 57731139051561)))) (node (node (node (node (lf 1106053) (lf 16040943819) (lf 1106053) (lf 1106053)) (node (lf 972878684850667656) (lf 3424517) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416622741) (lf 1671244) (lf 12416622741) (lf 12416622741)) (lf 8117504253868195217548)) (node (node (lf 79791760605869319544422404) (lf 1657395039200706664) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6509797393) (lf 3408169) (lf 6509797393) (lf 6509797393)) (lf 9150418326558640242840) (lf 6241853525)) (node (node (lf 95117487743115) (lf 113643749955258445145505848) (lf 95117487743115) (lf 95117487743115)) (node (lf 10920724715757726105608) (lf 3490121) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691307167) (lf 51132995575837)) (node (node (lf 114908697059469) (lf 9445881518900173848766) (lf 114908697059469) (lf 114908697059469)) (node (lf 11142328850567594852390) (lf 3359083) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 48933166964805) (lf 1925351))) (node (node (node (lf 13221568645) (lf 62129722466349) (lf 13221568645) (lf 13221568645)) (node (lf 102815008776331) (lf 3391755) (lf 102815008776331) (lf 102815008776331)) (lf 12819308727) (lf 12322920480632667160590)) (node (node (lf 110512261243017) (lf 66528306044981) (lf 110512261243017) (lf 110512261243017)) (node (lf 55528894341157) (lf 3408175) (lf 55528894341157) (lf 55528894341157)) (lf 16845856939) (lf 103367511432038939215052822)) (node (node (lf 7527046280383705464964) (lf 68727732002875) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 32438747504683) (lf 3440975) (lf 32438747504683) (lf 32438747504683)) (lf 1441222253865320504) (lf 69825498701911)) (node (node (lf 29139004497941) (lf 70926889525345) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 3309941) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705) (lf 1892455))) (node (node (node (lf 4765048839) (lf 69826438324271) (lf 4765048839) (lf 4765048839)) (node (lf 4228112399) (lf 3211543) (lf 4228112399) (lf 4228112399)) (lf 66524279136297) (lf 8781650092566125297862)) (node (node (lf 9597722763) (lf 69827109511255) (lf 9597722763) (lf 9597722763)) (node (lf 25841275035655) (lf 3178809) (lf 25841275035655) (lf 25841275035655)) (lf 16979959965) (lf 66526963769369)) (node (node (lf 43433863536651) (lf 14020102025499227619436) (lf 43433863536651) (lf 43433863536651)) (node (lf 129205167055019) (lf 3178841) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715013) (lf 123710025097375)) (node (node (lf 1237015) (lf 141304358904001) (lf 1237015) (lf 1237015)) (node (lf 97318390276241) (lf 3187075) (lf 97318390276241) (lf 97318390276241)) (lf 1486246156249423882) (lf 15503777959))) (node (node (node (lf 40133315338247) (lf 140203773485231) (lf 40133315338247) (lf 40133315338247)) (node (lf 999903581552427150) (lf 3277089) (lf 999903581552427150) (lf 999903581552427150)) (lf 136902151184567) (lf 123709085556937)) (node (node (lf 42333143932939) (lf 139654554501302) (lf 42333143932939) (lf 42333143932939)) (node (lf 127005875314855) (lf 3547567) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956063) (lf 1810587)) (node (node (lf 113811198713999) (lf 69826975227967) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318390292621) (lf 3162467) (lf 97318390292621) (lf 97318390292621)) (lf 43435608825863) (lf 123709890961617)) (node (node (lf 48929945329673) (lf 9482761497348356702400) (lf 48929945329673) (lf 48929945329673)) (node (lf 483383) (lf 3408255) (lf 483383) (lf 483383)) (lf 51132458688525) (lf 66527500509225)))) (node (node (node (node (lf 1089541) (lf 1126030764498567338) (lf 1089541) (lf 1089541)) (node (lf 32437539397643) (lf 3522821) (lf 32437539397643) (lf 32437539397643)) (node (lf 2007221) (lf 2031736) (lf 2007221) (lf 2007221)) (lf 990906280989720716)) (node (node (lf 92919001325703) (lf 141303419117745) (lf 92919001325703) (lf 92919001325703)) (node (lf 6510092313) (lf 3522857) (lf 6510092313) (lf 6510092313)) (lf 3959775259) (lf 6241820741)) (node (node (lf 112711552835723) (lf 136905775325369) (lf 112711552835723) (lf 112711552835723)) (node (lf 10920940896786378424328) (lf 3244363) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 140200551866543) (lf 16980386013)) (node (node (lf 97316510998665) (lf 70927023841393) (lf 97316510998665) (lf 97316510998665)) (node (lf 91277957943849737030778894) (lf 3285391) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 48933166964745) (lf 7852597349))) (node (node (node (lf 11074183301) (lf 68726792233005) (lf 11074183301) (lf 11074183301)) (node (lf 6241361933) (lf 3211535) (lf 6241361933) (lf 6241361933)) (lf 12819292327) (lf 114912858300559)) (node (node (lf 7379454317793767399556) (lf 68727329169461) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 99517413531813) (lf 3522863) (lf 99517413531813) (lf 99517413531813)) (lf 12550774941) (lf 53332287348761)) (node (node (lf 1171471) (lf 1702429936633856058) (lf 1171471) (lf 1171471)) (node (lf 58827831877675) (lf 3162451) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744825) (lf 69825498701855)) (node (node (lf 46732801187861) (lf 70926621089857) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959233624260750) (lf 3228023) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7969930299079227113608) (lf 7986864231))) (node (node (node (lf 11208302727) (lf 61029808201775) (lf 11208302727) (lf 11208302727)) (node (lf 34636696838159) (lf 3522841) (lf 34636696838159) (lf 34636696838159)) (lf 66524816023605) (lf 8781650092566125265038)) (node (node (lf 10403045515) (lf 66528440148023) (lf 10403045515) (lf 10403045515)) (node (lf 56627600613383) (lf 3391803) (lf 56627600613383) (lf 56627600613383)) (lf 1135012671697289372) (lf 103972048106303450790821912)) (node (node (lf 43433863667727) (lf 14020102025498824900700) (lf 43433863667727) (lf 43433863667727)) (node (lf 1417261) (lf 3211615) (lf 1417261) (lf 1417261)) (lf 11953940565910847266820) (lf 17114587295)) (node (node (lf 10256632915856673923078) (lf 141304224751809) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 132503030833297) (lf 3277179) (lf 132503030833297) (lf 132503030833297)) (lf 113813212455051) (lf 66527500755017))) (node (node (node (lf 13745036271621) (lf 131407143362735) (lf 13745036271621) (lf 13745036271621)) (node (lf 4362330141) (lf 3195173) (lf 4362330141) (lf 4362330141)) (lf 106115288703145) (lf 123709085556881)) (node (node (lf 42332338626565) (lf 66528440393785) (lf 42332338626565) (lf 42332338626565)) (node (lf 1035927981128999046) (lf 3293509) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 34638307647519) (lf 2056395)) (node (node (lf 113810124955783) (lf 115457138711704186634747966) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686285) (lf 3309923) (lf 11879686285) (lf 11879686285)) (lf 56630687948871) (lf 9445746397716005191888)) (node (node (lf 84628054252196339615170568) (lf 3219847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1532087) (lf 3539327) (lf 1532087) (lf 1532087)) (lf 59928551661581) (lf 7449976939)))) (node (node (node (node (lf 4630618117) (lf 68726792478797) (lf 4630618117) (lf 4630618117)) (node (lf 1270046982634954762) (lf 3424519) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 1499191) (lf 43435743043599)) (node (node (lf 92918464454789) (lf 1153054011731607728) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351717) (lf 3326251) (lf 1351717) (lf 1351717)) (lf 1564859) (lf 102762974726248130400518164)) (node (node (lf 95118293082253) (lf 1153058410315284664) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716168319113) (lf 3375437) (lf 101716168319113) (lf 101716168319113)) (lf 140200551833759) (lf 16980353181)) (node (node (lf 792713258540826760) (lf 70927023808609) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403519221903) (lf 3457393) (lf 131403519221903) (lf 131403519221903)) (lf 57729259970569) (lf 7852564549))) (node (node (node (lf 1105927) (lf 62129856929839) (lf 1105927) (lf 1105927)) (node (lf 121506572230805) (lf 3440913) (lf 121506572230805) (lf 121506572230805)) (lf 16577388711) (lf 131405532717255)) (node (node (lf 5033271307) (lf 139104933028069) (lf 5033271307) (lf 5033271307)) (node (lf 125906229469349) (lf 3277107) (lf 125906229469349) (lf 125906229469349)) (lf 12953493661) (lf 53332287332425)) (node (node (lf 17043571204103) (lf 17114816699) (lf 17043571204103) (lf 17043571204103)) (node (lf 10994736881380184383498) (lf 3293523) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 17248559281) (lf 69825364353055)) (node (node (lf 10182981059645553180693) (lf 141304359002361) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 132503030849709) (lf 3342711) (lf 132503030849709) (lf 132503030849709)) (lf 972891882211803272) (lf 7986798631))) (node (node (node (lf 13355835527) (lf 132507192090799) (lf 13355835527) (lf 13355835527)) (node (lf 122606218076311) (lf 3293467) (lf 122606218076311) (lf 122606218076311)) (lf 35737953443865) (lf 132505178595533)) (node (node (lf 13624369291) (lf 13798705064517816729654) (lf 13624369291) (lf 13624369291)) (node (lf 56628540137479) (lf 3309887) (lf 56628540137479) (lf 56628540137479)) (lf 35738356244527) (lf 136903761928345)) (node (node (lf 87420906365067) (lf 70927023595583) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403915789) (lf 3342687) (lf 59926403915789) (lf 59926403915789)) (lf 125907571875973) (lf 6510338141)) (node (node (lf 100615985504407) (lf 141303956250849) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607889) (lf 3391869) (lf 132504104607889) (lf 132504104607889)) (lf 15772278987) (lf 62129454227529))) (node (node (node (lf 40133852209157) (lf 8855513644349823500462) (lf 40133852209157) (lf 40133852209157)) (node (lf 6509813785) (lf 3326245) (lf 6509813785) (lf 6509813785)) (lf 136901614280873) (lf 132505178546321)) (node (node (lf 24740957888517) (lf 66528306077753) (lf 24740957888517) (lf 24740957888517)) (node (lf 22542605918217) (lf 3227975) (lf 22542605918217) (lf 22542605918217)) (lf 96114251527134608856891422) (lf 1810525)) (node (node (lf 7600842263877932630150) (lf 141304358985919) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770743847) (lf 3506533) (lf 34637770743847) (lf 34637770743847)) (lf 12027736550504451858438) (lf 1153045214564909264)) (node (node (lf 101715094462601) (lf 3285391) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639445) (lf 1245208) (lf 3825639445) (lf 3825639445)) (lf 12249124496039062568972) (lf 8255299691))))) (node (node (node (node (node (lf 90117) (lf 7181262891) (lf 90117) (lf 90117)) (node (lf 828746454143238280) (lf 3375365) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11363716797751741415444) (lf 1425454) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 114912724082829)) (node (node (lf 40134926082057) (lf 1657386792662171752) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362313753) (lf 3309863) (lf 4362313753) (lf 4362313753)) (lf 136901614182553) (lf 8855446076609906933904)) (node (node (lf 81000833945388945089052676) (lf 113643749955258445950943288) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57728185999397) (lf 3408201) (lf 57728185999397) (lf 57728185999397)) (lf 106115691372719) (lf 53332555702301)) (node (node (lf 1140957193) (lf 9445881521099734106302) (lf 1140957193) (lf 1140957193)) (node (lf 34637770711055) (lf 3506535) (lf 34637770711055) (lf 34637770711055)) (lf 126457260597382) (lf 194620672491620))) (node (node (node (lf 9463472261) (lf 62129722662957) (lf 9463472261) (lf 9463472261)) (node (lf 102814874558603) (lf 3293449) (lf 102814874558603) (lf 102814874558603)) (lf 7986470967) (lf 61029271330831)) (node (node (lf 92919001391241) (lf 68727597867093) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528894308389) (lf 3506477) (lf 55528894308389) (lf 55528894308389)) (lf 12819325083) (lf 7986733143)) (node (node (lf 112711552835717) (lf 2056315) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099802173576) (lf 3539277) (lf 828759099802173576) (lf 828759099802173576)) (lf 9371806279240076607646) (lf 1135030266232406172)) (node (node (lf 936845489248239752) (lf 70926889590897) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131404458746023) (lf 3195253) (lf 131404458746023) (lf 131404458746023)) (lf 12101532535098123517960) (lf 16443547813))) (node (node (node (lf 2617368583) (lf 69826572574767) (lf 2617368583) (lf 2617368583)) (node (lf 14832345237) (lf 3277077) (lf 14832345237) (lf 14832345237)) (lf 35737953558553) (lf 122609439662223)) (node (node (lf 5033385995) (lf 138554908639412) (lf 5033385995) (lf 5033385995)) (node (lf 1026919682631049348) (lf 3359031) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12148121757) (lf 66526426865689)) (node (node (lf 43433863553039) (lf 68727732019293) (lf 43433863553039) (lf 43433863553039)) (node (lf 102815948431499) (lf 3359063) (lf 102815948431499) (lf 102815948431499)) (lf 42336097181701) (lf 17114603743)) (node (node (lf 99516071190661) (lf 141304358969569) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607919) (lf 3473785) (lf 132504104607919) (lf 132504104607919)) (lf 58829174300683) (lf 16040911015))) (node (node (node (lf 1122313) (lf 140203907735727) (lf 1122313) (lf 1122313)) (node (lf 999886538786652302) (lf 3490079) (lf 999886538786652302) (lf 999886538786652302)) (lf 94300641405253634983526424) (lf 132506252353743)) (node (node (lf 24740152582155) (lf 140204310323383) (lf 24740152582155) (lf 24740152582155)) (node (lf 96218610196615) (lf 3473729) (lf 96218610196615) (lf 96218610196615)) (lf 69823350956087) (lf 1827037)) (node (node (lf 113809185431687) (lf 69827243663423) (lf 113809185431687) (lf 113809185431687)) (node (lf 11068532857727317475340) (lf 3490145) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1630279) (lf 123710025179345)) (node (node (lf 1253401) (lf 9482770506747171700928) (lf 1253401) (lf 1253401)) (node (lf 8855301943827363070096) (lf 3539325) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 59928551710789) (lf 66528037642313)))) (node (node (node (node (lf 1138821) (lf 16040943787) (lf 1138821) (lf 1138821)) (node (lf 972878684850651272) (lf 3449251) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16443187381) (lf 1687630) (lf 16443187381) (lf 16443187381)) (lf 936861435992506508)) (node (node (lf 84122371432583) (lf 141303419363537) (lf 84122371432583) (lf 84122371432583)) (node (lf 6510092317) (lf 3424553) (lf 6510092317) (lf 6510092317)) (lf 1531963) (lf 5973385285)) (node (node (lf 112709673787531) (lf 113643749955257345633878072) (lf 112709673787531) (lf 112709673787531)) (node (lf 10920940896786378440740) (lf 3539273) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 140200686117039) (lf 68725718556701)) (node (node (lf 97316511015049) (lf 9408965512754617893054) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328842320922066958) (lf 3391851) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 57729259987013) (lf 15705358564))) (node (node (node (lf 10000375941) (lf 68726792429645) (lf 10000375941) (lf 10000375941)) (node (lf 10671579275) (lf 3490059) (lf 10671579275) (lf 10671579275)) (lf 12416639143) (lf 12322920488879339945998)) (node (node (lf 7379454313395251101828) (lf 66528305913909) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 55528357404677) (lf 3440943) (lf 55528357404677) (lf 55528357404677)) (lf 12953542829) (lf 1777753)) (node (node (lf 7527046286980976582794) (lf 69827243630651) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 25841543503883) (lf 3457359) (lf 25841543503883) (lf 25841543503883)) (lf 12953575601) (lf 53332690001951)) (node (node (lf 46731190542357) (lf 70926889525313) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781442908838841073806) (lf 3342709) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 114912455598217) (lf 7449944167))) (node (node (node (lf 79187223900077411688054791) (lf 61030076637231) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 6375596047) (lf 3277079) (lf 6375596047) (lf 6375596047)) (lf 66524279136281) (lf 8191291231262545068174)) (node (node (lf 10403029131) (lf 69827109511223) (lf 10403029131) (lf 10403029131)) (node (lf 56628003282983) (lf 3211577) (lf 56628003282983) (lf 56628003282983)) (lf 864793395117523100) (lf 66526426767385)) (node (node (lf 25840603750407) (lf 14020102025499227619420) (lf 25840603750407) (lf 25840603750407)) (node (lf 129204361715851) (lf 3211609) (lf 129204361715851) (lf 129204361715851)) (lf 46734412128261) (lf 140202833862815)) (node (node (lf 47830836387863) (lf 141304358772929) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 3195259) (lf 132503030833321) (lf 132503030833321)) (lf 1486246156383641610) (lf 66528037642343))) (node (node (node (lf 22541666164743) (lf 131407411798191) (lf 22541666164743) (lf 22541666164743)) (node (lf 8191210140077751713934) (lf 3293473) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 101717107875993) (lf 132505178579145)) (node (node (lf 42334217674763) (lf 2039929) (lf 42334217674763) (lf 42334217674763)) (node (lf 100617059360903) (lf 3178821) (lf 100617059360903) (lf 100617059360903)) (lf 34638576082975) (lf 1827019)) (node (node (lf 96217938911371) (lf 69826975096895) (lf 96217938911371) (lf 96217938911371)) (node (lf 11611234469) (lf 3195235) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 141302345474265)) (node (node (lf 3825410057) (lf 3162371) (lf 3825410057) (lf 3825410057)) (node (lf 168229171806260) (lf 3441023) (lf 168229171806260) (lf 168229171806260)) (lf 59928551710733) (lf 108807456308923179341512744)))) (node (node (node (node (lf 2483101701) (lf 68727060930667) (lf 2483101701) (lf 2483101701)) (node (lf 32437673615371) (lf 3547567) (lf 32437673615371) (lf 32437673615371)) (node (lf 12148056213) (lf 2064508) (lf 12148056213) (lf 12148056213)) (lf 1695823)) (node (node (lf 110511187370119) (lf 140753663541456) (lf 110511187370119) (lf 110511187370119)) (node (lf 6510092305) (lf 3244331) (lf 6510092305) (lf 6510092305)) (lf 8254873643) (lf 7852499029)) (node (node (lf 86321394720901) (lf 141303956283577) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716168335525) (lf 3260747) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866527) (lf 15101304989)) (node (node (lf 114908697043081) (lf 70927023841377) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015240155303) (lf 3375473) (lf 105015240155303) (lf 105015240155303)) (lf 57729259986953) (lf 7047258181))) (node (node (node (lf 13221666949) (lf 1957999) (lf 13221666949) (lf 13221666949)) (node (lf 10478164980977407000588) (lf 3244303) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12819292311) (lf 131405666967751)) (node (node (lf 1138699) (lf 13724936103172250566708) (lf 1138699) (lf 1138699)) (node (lf 95119098552453) (lf 3162419) (lf 95119098552453) (lf 95119098552453)) (lf 16980074669) (lf 66526426882121)) (node (node (lf 17043571204107) (lf 140204713140459) (lf 17043571204107) (lf 17043571204107)) (node (lf 58826892337163) (lf 3195219) (lf 58826892337163) (lf 58826892337163)) (lf 141300197744817) (lf 69825364418639)) (node (node (lf 46732801122309) (lf 70926620958785) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318524526761) (lf 3252619) (lf 97318524526761) (lf 97318524526761)) (lf 936859236700815496) (lf 7449927751))) (node (node (node (lf 13355786375) (lf 69826438094895) (lf 13355786375) (lf 13355786375)) (node (lf 86441664369572064459407374) (lf 3162395) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 31339638497305) (lf 8781650092016033906830)) (node (node (lf 11476787339) (lf 69826975162455) (lf 11476787339) (lf 11476787339)) (node (lf 30239724199943) (lf 3473723) (lf 30239724199943) (lf 30239724199943)) (lf 1135009372759752860) (lf 136904298930377)) (node (node (lf 81604190059559036492267526) (lf 17249050845) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 3244383) (lf 24741897609229) (lf 24741897609229)) (lf 11953940565911115702276) (lf 140202699514015)) (node (node (lf 10256777044239291973655) (lf 141304224686305) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 106114751733905) (lf 3309947) (lf 106114751733905) (lf 106114751733905)) (lf 15772262603) (lf 66527500754985))) (node (node (node (lf 22541129293829) (lf 140203773255855) (lf 22541129293829) (lf 22541129293829)) (node (lf 6509813789) (lf 3227941) (lf 6509813789) (lf 6509813789)) (lf 106115288703129) (lf 132505178579089)) (node (node (lf 24740957921293) (lf 66528440295481) (lf 24740957921293) (lf 24740957921293)) (node (lf 1035927981531652230) (lf 3342661) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823216672815) (lf 1663131)) (node (node (lf 113811198697607) (lf 115457138711704186634616894) (lf 113811198697607) (lf 113811198697607)) (node (lf 11611185293) (lf 3342691) (lf 11611185293) (lf 11611185293)) (lf 47834057990151) (lf 1013431976714764496)) (node (node (lf 84122774184073) (lf 3227907) (lf 84122774184073) (lf 84122774184073)) (node (lf 12483739828) (lf 3178881) (lf 12483739828) (lf 12483739828)) (lf 59929625468941) (lf 8255283307)))) (node (node (node (node (lf 2483200005) (lf 68726792478765) (lf 2483200005) (lf 2483200005)) (node (lf 1270046982769172490) (lf 3522823) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 4228325431) (lf 52232104534031)) (node (node (lf 110510650499205) (lf 1153054011731607728) (lf 110510650499205) (lf 110510650499205)) (node (lf 29140078370853) (lf 3375405) (lf 29140078370853) (lf 29140078370853)) (lf 1532075) (lf 6376071255)) (node (node (lf 112710479126669) (lf 9445854497302812229816) (lf 112710479126669) (lf 112710479126669)) (node (lf 6789194545579406164104) (lf 3391821) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551768223) (lf 139103322218701)) (node (node (lf 936828446616682632) (lf 70927023808577) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015105904807) (lf 3482023) (lf 105015105904807) (lf 105015105904807)) (lf 12101532535098123534404) (lf 7852564517))) (node (node (node (lf 1006706695) (lf 69826572574823) (lf 1006706695) (lf 1006706695)) (node (lf 10537361549) (lf 3457297) (lf 10537361549) (lf 10537361549)) (lf 16577388695) (lf 113813078204559)) (node (node (lf 1812062219) (lf 139104933028021) (lf 1812062219) (lf 1812062219)) (node (lf 125905424130181) (lf 3309875) (lf 125905424130181) (lf 125905424130181)) (lf 16980123829) (lf 66526963769429)) (node (node (lf 25839664226311) (lf 1144052860663447738) (lf 25839664226311) (lf 25839664226311)) (node (lf 10994736881380318601226) (lf 3342675) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1153027620231119024) (lf 12913153249393488019486)) (node (node (lf 10182981059645284720644) (lf 141304359002353) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 106114751783081) (lf 3375481) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 6912794663))) (node (node (node (lf 11208417415) (lf 140203907735783) (lf 11208417415) (lf 11208417415)) (node (lf 105014031999119) (lf 3326235) (lf 105014031999119) (lf 105014031999119)) (lf 66524816023593) (lf 114912858316945)) (node (node (lf 13624500363) (lf 13798732086115580952630) (lf 13624500363) (lf 13624500363)) (node (lf 10846928735012546469894) (lf 3350935) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 35738356244511) (lf 136354476007624)) (node (node (lf 96216999387275) (lf 69827243729007) (lf 96216999387275) (lf 96216999387275)) (node (lf 1351104630041640972) (lf 3375457) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 125907840311429) (lf 6510338137)) (node (node (lf 100615582834823) (lf 141303956250817) (lf 100615582834823) (lf 100615582834823)) (node (lf 7084346957107568115856) (lf 3416479) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13893197963) (lf 62129454227497))) (node (node (node (lf 40134925950981) (lf 9372022478413690945710) (lf 40134925950981) (lf 40134925950981)) (node (lf 4362330129) (lf 3162407) (lf 4362330129) (lf 4362330129)) (lf 136901614280857) (lf 132506252353681)) (node (node (lf 42333143932933) (lf 66528305946681) (lf 42333143932933) (lf 42333143932933)) (node (lf 31338833174537) (lf 3260743) (lf 31338833174537) (lf 31338833174537)) (lf 96114251522628260181950494) (lf 53332555767885)) (node (node (lf 7600842271574514024582) (lf 141304358887647) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 25841409253391) (lf 3539301) (lf 25841409253391) (lf 25841409253391)) (lf 12027736550504854511622) (lf 1153045214430691536)) (node (node (lf 119307280507017) (lf 3293443) (lf 119307280507017) (lf 119307280507017)) (node (lf 7852204085) (lf 1277980) (lf 7852204085) (lf 7852204085)) (lf 12249124504285601153036) (lf 7449960523))))) (node (node (node (node (node (lf 90119) (lf 109412288176133265261412394) (lf 90119) (lf 90119)) (node (lf 972861642219094152) (lf 3391749) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1515701) (lf 1572928) (lf 1515701) (lf 1515701)) (lf 121509793849485)) (node (node (lf 79790579942186610048679940) (lf 1657395039200723052) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6509797401) (lf 3326247) (lf 6509797401) (lf 6509797401)) (lf 9150449853405433594024) (lf 712789)) (node (node (lf 81000834017453136196747268) (lf 113643749955258445950812216) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 57727112224777) (lf 3424585) (lf 57727112224777) (lf 57727112224777)) (lf 106115691372703) (lf 68725987057693)) (node (node (lf 1224988445433233416) (lf 9445881521099733975230) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 61027123585039) (lf 3178857) (lf 61027123585039) (lf 61027123585039)) (lf 126457663250566) (lf 1892581))) (node (node (node (lf 10000343173) (lf 68727060930637) (lf 10000343173) (lf 10000343173)) (node (lf 10537361547) (lf 3326217) (lf 10537361547) (lf 10537361547)) (lf 7986405415) (lf 12322920488879339946054)) (node (node (lf 110511187435657) (lf 68727597867061) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528088969221) (lf 3522861) (lf 55528088969221) (lf 55528088969221)) (lf 16845889723) (lf 6376054807)) (node (node (lf 112711552966797) (lf 69827377979499) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099802157192) (lf 3359055) (lf 828759099802157192) (lf 828759099802157192)) (lf 1581121) (lf 1826911)) (node (node (lf 1220629) (lf 70926889590881) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 3228021) (lf 131403384938639) (lf 131403384938639)) (lf 119310502125765) (lf 15369543845))) (node (node (node (lf 4764852231) (lf 62129856700463) (lf 4764852231) (lf 4764852231)) (node (lf 990878240020267148) (lf 3293461) (lf 990878240020267148) (lf 990878240020267148)) (lf 66524816023607) (lf 131405532684431)) (node (node (lf 5033517067) (lf 2023543) (lf 5033517067) (lf 5033517067)) (node (lf 1368103) (lf 3424567) (lf 1368103) (lf 1368103)) (lf 16980025517) (lf 66526963769417)) (node (node (lf 25840603750411) (lf 68727329366109) (lf 25840603750411) (lf 25840603750411)) (node (lf 129205167038635) (lf 3424599) (lf 129205167038635) (lf 129205167038635)) (lf 55531042054213) (lf 15101321375)) (node (node (lf 98966248267908) (lf 141304358969537) (lf 98966248267908) (lf 98966248267908)) (node (lf 132503030849681) (lf 3539321) (lf 132503030849681) (lf 132503030849681)) (lf 1486246156383649867) (lf 16577781959))) (node (node (node (lf 13745036271623) (lf 132507191861423) (lf 13745036271623) (lf 13745036271623)) (node (lf 999903581552459926) (lf 3522847) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115288719529) (lf 123709085573265)) (node (node (lf 42332338626571) (lf 139654621749478) (lf 42332338626571) (lf 42332338626571)) (node (lf 127005338443943) (lf 3506497) (lf 127005338443943) (lf 127005338443943)) (lf 35738356146207) (lf 1810635)) (node (node (lf 96217938927759) (lf 69827243532351) (lf 96217938927759) (lf 96217938927759)) (node (lf 1351139264859242508) (lf 3514795) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 47834058006599) (lf 141302345490649)) (node (node (lf 31337759301641) (lf 9482770506747171569856) (lf 31337759301641) (lf 31337759301641)) (node (lf 450613) (lf 3359103) (lf 450613) (lf 450613)) (lf 42336231399437) (lf 66528037642281)))) (node (node (node (node (lf 1138823) (lf 16846250155) (lf 1138823) (lf 1138823)) (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 1482917) (lf 1835104) (lf 1482917) (lf 1482917)) (lf 990906280989769868)) (node (node (lf 92918464454791) (lf 141303419363505) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362280977) (lf 3457321) (lf 4362280977) (lf 4362280977)) (lf 4228341803) (lf 7852466261)) (node (node (lf 95118293049483) (lf 136905775554777) (lf 95118293049483) (lf 95118293049483)) (node (lf 10920940888539839889416) (lf 3162443) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 140200686117023) (lf 68725718491165)) (node (node (lf 114908697059465) (lf 2105473) (lf 114908697059465) (lf 114908697059465)) (node (lf 11142328850567594852366) (lf 3457387) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 40136939708425) (lf 1876069))) (node (node (node (lf 11074117765) (lf 68726792429613) (lf 11074117765) (lf 11074117765)) (node (lf 12550660251) (lf 3522827) (lf 12550660251) (lf 12550660251)) (lf 12416639127) (lf 12322920488879339913230)) (node (node (lf 7379454317793297612932) (lf 68727329300565) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10773348927599102173188) (lf 3457327) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12953542813) (lf 53332287348809)) (node (node (lf 7527046286980775231620) (lf 1702429936701104234) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827026571307) (lf 3490127) (lf 58827026571307) (lf 58827026571307)) (lf 17248559295) (lf 69825498701903)) (node (node (lf 29139004465157) (lf 70926889394241) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715651726) (lf 3162487) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 119310502109321) (lf 7047274567))) (node (node (node (lf 9597689991) (lf 69826438291535) (lf 9597689991) (lf 9597689991)) (node (lf 6375858207) (lf 3293463) (lf 6375858207) (lf 6375858207)) (lf 35737953542185) (lf 8781587041621250719886)) (node (node (lf 11476770955) (lf 66528440279127) (lf 11476770955) (lf 11476770955)) (node (lf 30239321546759) (lf 3309881) (lf 30239321546759) (lf 30239321546759)) (lf 1135012671697354924) (lf 103971162662587912732344344)) (node (node (lf 43432789794823) (lf 14020102025499227553884) (lf 43432789794823) (lf 43432789794823)) (node (lf 1053944578930204810) (lf 3293529) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 55530505150469) (lf 17114587343)) (node (node (lf 30238247673863) (lf 141304224751857) (lf 30238247673863) (lf 30238247673863)) (node (lf 106114751766673) (lf 3219847) (lf 106114751766673) (lf 106114751766673)) (lf 13893214411) (lf 62129454243913))) (node (node (node (lf 40133852209159) (lf 140203773452495) (lf 40133852209159) (lf 40133852209159)) (node (lf 2080612377) (lf 3326241) (lf 2080612377) (lf 2080612377)) (lf 136901614297257) (lf 114912724066449)) (node (node (lf 15944059559941) (lf 66528440393833) (lf 15944059559941) (lf 15944059559941)) (node (lf 1035927981531660455) (lf 3227973) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823216705583) (lf 2056415)) (node (node (lf 113810124955787) (lf 69826438225983) (lf 113810124955787) (lf 113810124955787)) (node (lf 95119232770189) (lf 3228003) (lf 95119232770189) (lf 95119232770189)) (lf 47833655336967) (lf 141302345474257)) (node (node (lf 5972893705) (lf 3187075) (lf 5972893705) (lf 5972893705)) (node (lf 1499317) (lf 3473791) (lf 1499317) (lf 1499317)) (lf 59929625468997) (lf 108807751456828358694338600)))) (node (node (node (node (lf 4630585349) (lf 62129722712141) (lf 4630585349) (lf 4630585349)) (node (lf 1270031589472165898) (lf 3383707) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 16443154597) (lf 2080894) (lf 16443154597) (lf 16443154597)) (lf 52232104534087)) (node (node (lf 110512261111943) (lf 140753663541424) (lf 110512261111943) (lf 110512261111943)) (node (lf 10625756948515482959888) (lf 3260715) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 8254873627) (lf 7852433477)) (node (node (lf 95117487743109) (lf 141303956054201) (lf 95117487743109) (lf 95117487743109)) (node (lf 92919941079177) (lf 3293515) (lf 92919941079177) (lf 92919941079177)) (lf 105015642808479) (lf 16980353229)) (node (node (lf 114910844559501) (lf 70927023841345) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524477583) (lf 3408241) (lf 97318524477583) (lf 97318524477583)) (lf 57730333745221) (lf 7047258149))) (node (node (node (lf 13221798021) (lf 69826572574827) (lf 13221798021) (lf 13221798021)) (node (lf 86322065875085) (lf 3375377) (lf 86322065875085) (lf 86322065875085)) (lf 16577454263) (lf 131406606508239)) (node (node (lf 1006739467) (lf 13724918087123332661300) (lf 1006739467) (lf 1006739467)) (node (lf 125905692598437) (lf 3195187) (lf 125905692598437) (lf 125905692598437)) (lf 16980074653) (lf 48934106505241)) (node (node (lf 25839664226315) (lf 17114833147) (lf 25839664226315) (lf 25839664226315)) (node (lf 32438747488267) (lf 3227987) (lf 32438747488267) (lf 32438747488267)) (lf 12953526449) (lf 52232641437727)) (node (node (lf 10182836931263069331460) (lf 70926084087873) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 106114751783085) (lf 3277175) (lf 106114751783085) (lf 106114751783085)) (lf 972888033719779464) (lf 7449927719))) (node (node (node (lf 10134610055) (lf 140203907735787) (lf 10134610055) (lf 10134610055)) (node (lf 87421577519247) (lf 3244315) (lf 87421577519247) (lf 87421577519247)) (lf 66524279119913) (lf 114912858317001)) (node (node (lf 13624270987) (lf 69826975162423) (lf 13624270987) (lf 13624270987)) (node (lf 56628540203047) (lf 3522875) (lf 56628540203047) (lf 56628540203047)) (lf 1135012671294636188) (lf 123709622395033)) (node (node (lf 81605370651179753903570950) (lf 1153060609606975708) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 59926403964965) (lf 3277151) (lf 59926403964965) (lf 59926403964965)) (lf 125907840344261) (lf 1144037465621381278)) (node (node (lf 10256777044238889312262) (lf 141304224686273) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 132504104607913) (lf 3342715) (lf 132504104607913) (lf 132504104607913)) (lf 13758980235) (lf 57731273269289))) (node (node (node (lf 40133315338245) (lf 9372026984762366017742) (lf 40133315338245) (lf 40133315338245)) (node (lf 2080579601) (lf 3260709) (lf 2080579601) (lf 2080579601)) (lf 136902151184565) (lf 132506252353737)) (node (node (lf 42333143965709) (lf 66528440164409) (lf 42333143965709) (lf 42333143965709)) (node (lf 1384489) (lf 3162439) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 2056347)) (node (node (lf 113811198828687) (lf 115457138711704186097745982) (lf 113811198828687) (lf 113811198828687)) (node (lf 792728653582860428) (lf 3391845) (lf 792728653582860428) (lf 792728653582860428)) (lf 56630151012359) (lf 1153045214564942040)) (node (node (lf 101715094462613) (lf 3252619) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 3277185) (lf 1482805) (lf 1482805)) (lf 12249124504285601153092) (lf 7315742795)))) (node (node (node (node (lf 4630683653) (lf 59930564993069) (lf 4630683653) (lf 4630683653)) (node (lf 87421711769739) (lf 3178761) (lf 87421711769739) (lf 87421711769739)) (lf 3825655847) (lf 61028197556239)) (node (node (lf 92919001325701) (lf 140753663295664) (lf 92919001325701) (lf 92919001325701)) (node (lf 24741763391493) (lf 3391789) (lf 24741763391493) (lf 24741763391493)) (lf 1532059) (lf 5973401671)) (node (node (lf 112711552868493) (lf 1121531563521802424) (lf 112711552868493) (lf 112711552868493)) (node (lf 828759099802173604) (lf 3440973) (lf 828759099802173604) (lf 828759099802173604)) (lf 9371810785588751548590) (lf 123709890863261)) (node (node (lf 7674638247921714299016) (lf 70927023743073) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 96218744414351) (lf 3506545) (lf 96218744414351) (lf 96218744414351)) (lf 12101460469257547055112) (lf 6778560549))) (node (node (node (lf 1543577607) (lf 62129856897103) (lf 1543577607) (lf 1543577607)) (node (lf 14832345243) (lf 3490065) (lf 14832345243) (lf 14832345243)) (lf 9076653869361651826838) (lf 131406606491851)) (node (node (lf 2885804043) (lf 136905641205941) (lf 2885804043) (lf 2885804043)) (node (lf 125905692565637) (lf 3326259) (lf 125905692565637) (lf 125905692565637)) (lf 12953428125) (lf 53332287332377)) (node (node (lf 43431850270727) (lf 2072701) (lf 43431850270727) (lf 43431850270727)) (node (lf 102816082665643) (lf 3391829) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 12913288357932668993566)) (node (node (lf 10182981059645553156100) (lf 141304359002337) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97318524493969) (lf 3408249) (lf 97318524493969) (lf 97318524493969)) (lf 58829174317131) (lf 108203214782563847118569510))) (node (node (node (lf 13355901063) (lf 132507192058063) (lf 13355901063) (lf 13355901063)) (node (lf 122606218043535) (lf 3391773) (lf 122606218043535) (lf 122606218043535)) (lf 66524816023577) (lf 123709085573321)) (node (node (lf 7453250302387237781643) (lf 140204444672231) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10847144912192706764806) (lf 3375425) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823350956091) (lf 123159866572952)) (node (node (lf 113809185431691) (lf 69827243728991) (lf 113809185431691) (lf 113809185431691)) (node (lf 1351139264859291684) (lf 3408225) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 112163609419908) (lf 6510321753)) (node (node (lf 100615985488007) (lf 141303956119745) (lf 100615985488007) (lf 100615985488007)) (node (lf 8855301943827497320616) (lf 3441021) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 129206509461643) (lf 66527500738633))) (node (node (node (lf 22541666230281) (lf 1974385) (lf 22541666230281) (lf 22541666230281)) (node (lf 6509813777) (lf 3211559) (lf 6509813777) (lf 6509813777)) (lf 106115288604825) (lf 8855446076609906966728)) (node (node (lf 42334217674757) (lf 70926621024313) (lf 42334217674757) (lf 42334217674757)) (node (lf 57728185999399) (lf 3293511) (lf 57728185999399) (lf 57728185999399)) (lf 106115691405487) (lf 68725987057749)) (node (node (lf 1187857) (lf 141304358887615) (lf 1187857) (lf 1187857)) (node (lf 61026049810471) (lf 3359079) (lf 61026049810471) (lf 61026049810471)) (lf 127007486189767) (lf 843877)) (node (node (lf 119309428007063) (lf 3318163) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557072917) (lf 1294366) (lf 3557072917) (lf 3557072917)) (lf 100344827939107644646129676) (lf 7449960491))))) (node (node (node (node (node (lf 141837671120900) (lf 16846282987) (lf 141837671120900) (lf 141837671120900)) (node (lf 972878684850667668) (lf 3416479) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416622757) (lf 1638472) (lf 12416622757) (lf 12416622757)) (lf 990906280989769924)) (node (node (lf 79791760533807327459983364) (lf 1657395039200723048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362313745) (lf 3375401) (lf 4362313745) (lf 4362313745)) (lf 9150449853405433594008) (lf 22683500628)) (node (node (lf 86321394720907) (lf 113643491687329514818043960) (lf 86321394720907) (lf 86321394720907)) (node (lf 57728185999369) (lf 3457353) (lf 57728185999369) (lf 57728185999369)) (lf 140200686117047) (lf 68725718556749)) (node (node (lf 97316511015053) (lf 9445881521099197104318) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142112669538808283150) (lf 3211625) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1646665) (lf 1925349))) (node (node (node (lf 11074084997) (lf 68727060930605) (lf 11074084997) (lf 11074084997)) (node (lf 12550643867) (lf 3358987) (lf 12550643867) (lf 12550643867)) (lf 93696104730989123407757334) (lf 12322848423038629232654)) (node (node (lf 110512261177481) (lf 66528306045013) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140078338053) (lf 3359023) (lf 29140078338053) (lf 29140078338053)) (lf 12550758555) (lf 7986667591)) (node (node (lf 6346382602072256233604) (lf 69827377979451) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 3408207) (lf 1400875) (lf 1400875)) (lf 4362592313) (lf 53332690001999)) (node (node (lf 15944596496389) (lf 70926889590849) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010555477762724118670) (lf 3277173) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 110514274869385) (lf 134155788124324))) (node (node (node (lf 2617434119) (lf 69826438324303) (lf 2617434119) (lf 2617434119)) (node (lf 1302559) (lf 3326229) (lf 1302559) (lf 1302559)) (lf 31339772715033) (lf 131406606491791)) (node (node (lf 80396297311661228071944203) (lf 69827109511271) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 30239724216359) (lf 3473719) (lf 30239724216359) (lf 30239724216359)) (lf 16980025501) (lf 53332287234073)) (node (node (lf 43432789794827) (lf 114852675792889672658419804) (lf 43432789794827) (lf 43432789794827)) (node (lf 102816082649227) (lf 3490135) (lf 102816082649227) (lf 102816082649227)) (lf 46734143692805) (lf 140202833862863)) (node (node (lf 98966516703364) (lf 141304358904033) (lf 98966516703364) (lf 98966516703364)) (node (lf 106114751766697) (lf 3162491) (lf 106114751766697) (lf 106114751766697)) (lf 1486230763086635018) (lf 16577781927))) (node (node (node (lf 22541129293831) (lf 140203773485263) (lf 22541129293831) (lf 22541129293831)) (node (lf 999903581552459918) (lf 3211553) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115288719513) (lf 132505178595473)) (node (node (lf 24740957888523) (lf 136356019617974) (lf 24740957888523) (lf 24740957888523)) (node (lf 100616656707719) (lf 3522881) (lf 100616656707719) (lf 100616656707719)) (lf 69823350956079) (lf 2056413)) (node (node (lf 113810124972175) (lf 69826975227999) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686315) (lf 3539297) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 141302345490641)) (node (node (lf 48929945346057) (lf 9482770506746634698944) (lf 48929945346057) (lf 48929945346057)) (node (lf 483381) (lf 3383707) (lf 483381) (lf 483381)) (lf 59929625469003) (lf 62129453998121)))) (node (node (node (node (lf 9262121092) (lf 15772246187) (lf 9262121092) (lf 9262121092)) (node (lf 32437673631771) (lf 3514795) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482901) (lf 1966192) (lf 1482901) (lf 1482901)) (lf 990904631520952460)) (node (node (lf 110510650499207) (lf 132507191877809) (lf 110510650499207) (lf 110510650499207)) (node (lf 6509764625) (lf 3506473) (lf 6509764625) (lf 6509764625)) (lf 8254906427) (lf 5973385237)) (node (node (lf 112710479093899) (lf 141303956299993) (lf 112710479093899) (lf 112710479093899)) (node (lf 10920940896786378440712) (lf 3195211) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 105015911243935) (lf 15101305037)) (node (node (lf 114910844559503) (lf 70927023841401) (lf 114910844559503) (lf 114910844559503)) (node (lf 11142328850567594819598) (lf 3539307) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 57730333745223) (lf 7315726437))) (node (node (node (lf 13221601413) (lf 59930162339885) (lf 13221601413) (lf 13221601413)) (node (lf 1286173) (lf 3178765) (lf 1286173) (lf 1286173)) (lf 16577405111) (lf 100949364644899552838074382)) (node (node (lf 7379454317793767399558) (lf 68727329300533) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10773348927599370608644) (lf 3506479) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16980123835) (lf 66526963769431)) (node (node (lf 7527046286980976582788) (lf 1702428837122228282) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 32438613270539) (lf 3539279) (lf 32438613270539) (lf 32438613270539)) (lf 106115691389105) (lf 53332689936415)) (node (node (lf 46731190509573) (lf 70926621089889) (lf 46731190509573) (lf 46731190509573)) (node (lf 8781505959783715618958) (lf 3211639) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 972891882211819716) (lf 7047274535))) (node (node (node (lf 10134560903) (lf 69826438291503) (lf 10134560903) (lf 10134560903)) (node (lf 52228882915343) (lf 3326231) (lf 52228882915343) (lf 52228882915343)) (lf 35737953542169) (lf 8781650092566125297806)) (node (node (lf 13624254603) (lf 66528440279095) (lf 13624254603) (lf 13624254603)) (node (lf 56628540153895) (lf 3359035) (lf 56628540153895) (lf 56628540153895)) (lf 1135012671697354908) (lf 103972048137830297584173080)) (node (node (lf 43433863536647) (lf 14020088513050675347548) (lf 43433863536647) (lf 43433863536647)) (node (lf 1053944579064422538) (lf 3342681) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 55531042021381) (lf 14966972575)) (node (node (lf 47832446984199) (lf 141304224751841) (lf 47832446984199) (lf 47832446984199)) (node (lf 132504104607917) (lf 3244411) (lf 132504104607917) (lf 132504104607917)) (lf 129206509478091) (lf 62129454243881))) (node (node (node (lf 40134925950983) (lf 140203773452463) (lf 40134925950983) (lf 40134925950983)) (node (lf 2080612369) (lf 3178789) (lf 2080612369) (lf 2080612369)) (lf 136901614297241) (lf 132506252353741)) (node (node (lf 24740152582149) (lf 66528440393817) (lf 24740152582149) (lf 24740152582149)) (node (lf 1035923583082487942) (lf 3260741) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823216705567) (lf 1826971)) (node (node (lf 96217938911367) (lf 115457138711704186634747998) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879686309) (lf 3260771) (lf 11879686309) (lf 11879686309)) (lf 56629748359175) (lf 141302345441489)) (node (node (lf 5973155865) (lf 3195139) (lf 5973155865) (lf 5973155865)) (node (lf 1532085) (lf 3506559) (lf 1532085) (lf 1532085)) (lf 51132458639373) (lf 1925227)))) (node (node (node (node (lf 2483134469) (lf 62129722712109) (lf 2483134469) (lf 2483134469)) (node (lf 1270046982769180699) (lf 3408135) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 16443154581) (lf 61028197556295)) (node (node (lf 84122371432581) (lf 132507124760752) (lf 84122371432581) (lf 84122371432581)) (node (lf 10625756967207314882584) (lf 3309867) (lf 10625756967207314882584) (lf 10625756967207314882584)) (lf 11585104751532957843482) (lf 5704818709)) (node (node (lf 112709673787525) (lf 1153058410315284696) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716705222823) (lf 3342667) (lf 101716705222823) (lf 101716705222823)) (lf 140200551833775) (lf 14832738461)) (node (node (lf 114910844559497) (lf 70927023808625) (lf 114910844559497) (lf 114910844559497)) (node (lf 131404458762415) (lf 3441009) (lf 131404458762415) (lf 131404458762415)) (lf 48933166948361) (lf 7852630117))) (node (node (node (lf 7231862348606289805445) (lf 62129856929871) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10537361557) (lf 3408145) (lf 10537361557) (lf 10537361557)) (lf 12282290327) (lf 131405666967695)) (node (node (lf 2885787659) (lf 13724936101521842143284) (lf 2885787659) (lf 2885787659)) (node (lf 99517145063557) (lf 3227955) (lf 99517145063557) (lf 99517145063557)) (lf 12953493677) (lf 66526426882073)) (node (node (lf 43431850270731) (lf 140204713140411) (lf 43431850270731) (lf 43431850270731)) (node (lf 58827026554891) (lf 3277139) (lf 58827026554891) (lf 58827026554891)) (lf 17248559289) (lf 69825364418591)) (node (node (lf 10182981046451145187332) (lf 116061638501487749844697152) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 97318524526737) (lf 3309943) (lf 97318524526737) (lf 97318524526737)) (lf 972891882211819656) (lf 7986798663))) (node (node (node (lf 11208351879) (lf 132507192090831) (lf 11208351879) (lf 11208351879)) (node (lf 105014032031895) (lf 3277083) (lf 105014032031895) (lf 105014032031895)) (lf 66524279119897) (lf 123709085573325)) (node (node (lf 11476885643) (lf 13798732086666477617206) (lf 11476885643) (lf 11476885643)) (node (lf 56628003266567) (lf 3211583) (lf 56628003266567) (lf 56628003266567)) (lf 1564735) (lf 136904298930329)) (node (node (lf 81605370723245044522893318) (lf 2089087) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59926403964941) (lf 3318163) (lf 59926403964941) (lf 59926403964941)) (lf 112713432342661) (lf 1843297)) (node (node (lf 87421443301511) (lf 141304224555201) (lf 87421443301511) (lf 87421443301511)) (node (lf 132503030800529) (lf 3375485) (lf 132503030800529) (lf 132503030800529)) (lf 129206375243915) (lf 66528037642341))) (node (node (node (lf 22541666164741) (lf 9372026984762366017710) (lf 22541666164741) (lf 22541666164741)) (node (lf 4362330137) (lf 3309861) (lf 4362330137) (lf 4362330137)) (lf 101716973658265) (lf 123709085524113)) (node (node (lf 42334217707533) (lf 66528306077785) (lf 42334217707533) (lf 42334217707533)) (node (lf 31338833174565) (lf 3211591) (lf 31338833174565) (lf 31338833174565)) (lf 69823216607263) (lf 1126021967398912154)) (node (node (lf 6420178585566483398790) (lf 115457138711701987074490430) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 3424613) (lf 1433647) (lf 1433647)) (lf 56630687883271) (lf 1153045214564942032)) (node (node (lf 119307280507029) (lf 3260675) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639461) (lf 1179664) (lf 3825639461) (lf 3825639461)) (lf 12249052438445024641036) (lf 7315742763)))) (node (node (node (node (lf 4630814725) (lf 68727060930661) (lf 4630814725) (lf 4630814725)) (node (lf 102815008792731) (lf 3211529) (lf 102815008792731) (lf 102815008792731)) (lf 7986421815) (lf 61029271330887)) (node (node (lf 110511187370117) (lf 2007157) (lf 110511187370117) (lf 110511187370117)) (node (lf 55528357437477) (lf 3440941) (lf 55528357437477) (lf 55528357437477)) (lf 2056379) (lf 7986683991)) (node (node (lf 95118293049477) (lf 1153058410315055288) (lf 95118293049477) (lf 95118293049477)) (node (lf 792726454291169416) (lf 3457357) (lf 792726454291169416) (lf 792726454291169416)) (lf 9371810785588751483038) (lf 139103322218653)) (node (node (lf 936845489248256140) (lf 70927023743041) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403384971431) (lf 3539313) (lf 131403384971431) (lf 131403384971431)) (lf 12101532526851584983048) (lf 107598678076773038304034852))) (node (node (node (lf 2617319431) (lf 62129856897071) (lf 2617319431) (lf 2617319431)) (node (lf 10537312397) (lf 3522833) (lf 10537312397) (lf 10537312397)) (lf 1515577) (lf 131405532717199)) (node (node (lf 5033287691) (lf 138555110105268) (lf 5033287691) (lf 5033287691)) (node (lf 125906229436549) (lf 3424565) (lf 125906229436549) (lf 125906229436549)) (lf 16980123821) (lf 66526426865737)) (node (node (lf 25840603766799) (lf 68727732084845) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218878664843) (lf 3424597) (lf 96218878664843) (lf 96218878664843)) (lf 46734412161093) (lf 12913288357382309134366)) (node (node (lf 86321931657349) (lf 141304359002305) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030849705) (lf 3424633) (lf 132503030849705) (lf 132503030849705)) (lf 43435877294091) (lf 16577847527))) (node (node (node (lf 13356032135) (lf 132507192058031) (lf 13356032135) (lf 13356032135)) (node (lf 122608365592727) (lf 3473693) (lf 122608365592727) (lf 122608365592727)) (lf 66524279021593) (lf 132505178595529)) (node (node (lf 1155085) (lf 140204444672183) (lf 1155085) (lf 1155085)) (node (lf 10847144912193109417990) (lf 3408193) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738356211759) (lf 136354476007576)) (node (node (lf 87420906365063) (lf 69827243728959) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068532857727317475340) (lf 3440993) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 125357748953220) (lf 12987084341976450695256)) (node (node (lf 100065759912070) (lf 141303419248833) (lf 100065759912070) (lf 100065759912070)) (node (lf 8855234388183685070992) (lf 3473789) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 66527500738601))) (node (node (node (lf 40133852274697) (lf 13577380161132323242088) (lf 40133852274697) (lf 40133852274697)) (node (lf 6510092319) (lf 3227943) (lf 6510092319) (lf 6510092319)) (lf 136902151184553) (lf 8265082710607389065360)) (node (node (lf 42334217805837) (lf 66527500640313) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241161) (lf 3342663) (lf 57727112241161) (lf 57727112241161)) (lf 106115691405471) (lf 53332555767837)) (node (node (lf 1140973581) (lf 140204310388927) (lf 1140973581) (lf 1140973581)) (node (lf 34637770743823) (lf 3424615) (lf 34637770743823) (lf 34637770743823)) (lf 113812943986823) (lf 876645)) (node (node (lf 119307280490633) (lf 3326211) (lf 119307280490633) (lf 119307280490633)) (node (lf 7852171301) (lf 1376296) (lf 7852171301) (lf 7852171301)) (lf 12249124504285601103884) (lf 8255266891))))))
set_option maxRecDepth 524288 in
private def p700403 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xfcc48f84ff0a76223c490898711861e144744d739822263c60a850d184935c61018c131ad6103c23981d70ef2082c33a86630156002c6b882670a760f0c0bc4d718a1a30544c78d6f982210444904d6d8aca18b26b5c2650a0a13fc28683f3182a11cc4c78c110dae081c20b89209ad311cc1f94d678b7e31a26b2c5050a75080e38882030e8a1dda101c20308e6119c25783f28407198c2578d650ec6080c0ec84bb07e5080e2578d670406103c1f985050a76099413483c3044208ac0e3800902f1359e25784bb07e6141429d826504d20f0c115804d02f1359638887450ee9358e0cf81a302b232e26b0c1991122066a522c093013e003a4fec9fd1489357e2bd800715ee2f344f74cdb8caa336a55ecabd0d0e280459d4d5d95720faa42cc3cb10b133ce1df8cf29ab7262460a4c4398860faa264c4c91825346e0ac8d1a94cb284c53249ff800e28044ff4d598b3a16843c985529aaf077c130486d90da30526aac9f115ed354e3e1878a9aa314541f94d4f87d61e0c55c8d4d97222dba6a5c1670e9e193a6a4cd29020534966928aa6941b283458349f587d627d455b4d478a361d4c1344c43800e310c55c43ad875a300a691cd230b41351645a89509a8708741224d41908a221a69fc0a31a7b0ef469c4983930630525b8c65b1a7527ee4fd8b5716e1317e62f8bfe96572e6c5954d3b82ce066a69cc165033127d64fa8bcf126133be4a58cef12a134de5af8d3197822c12693c3b3075e0eb4170833d07e5331e0038d2715d5196632c8c0a8e331c645fd4ac98e5a25da42cc85f10b21e2c15a8d310639118e23183eb198e2b2269acbe515b9333e66781ba9a670fac5008abc9a630e7c1ba4d2f8d1e1abc598cb31037534b65ad8d2b97ce2c92694c007145e349e5e489ea9a4b2f9c56e4d238ad215946344d21993e22125ccca0d17322222689c841110d1356689808b0345134626a83ef09a10d061a08c029a3f192c6054c958116325268ec8431109346e0af800e9973023465c4c25930a261c3df8c249a330e3c4428d17954e2f9c5c94d158ada1682689c19f0346056464a4d11853e22d2687c3c107b20f4c6018c0f17fe210c686c7e5110117362e68c0a996732cc60048939126303a685cb370d0d34265e98a5996ae2962683c675180d341624c83f29a071aac36587790cee301a647c4050932323a680ca0717b2253267fc13102a2067c1e28c0299fb285451a4cfb975e236266cc21919b21a1a67ccbff05c2300a67bc2c9070d33d621d81de93e727cc0034cf390c62252280c5010a0e0fca44ec9d5113933c62d1859d0f5a15ea677c7f31261335e66b89f299db215c42e878a99d722746074ce9895a12e41f94a5b9402296a673cbb31669339643185110751338e1b5831c99c3167466fcb2517ce2c0266ecc091816336e2e6860c90ab216c42a4cd9966a335e5d98a54978f2f245e34cd5945e040a33cc679180d334e55983ea99a3301c33c889c999f290c666cc43000d298e5078a6299970b8461a891d063a10d447082b506d61e2c42c83a896631a1c5208bc916613326102842d0415331e5e48ab2998b217c42c878a94a72f2452940a981522ffa661cbcd16a133065b08a3b973628ea573ca1315cd2a365cd8a8c997f247c6084cbd93da2cc4343485590aa1e2a65dcbe7154d32e604c800e996f29545d98ab6996b2e6c5cc4861981621846074cb3898612c41f94cb184ca099c0af81de995f081c105804f03c127064e08c1096c72d945b14cad97322e6c5714cab973e0c3c548ca13152132a64a6897517af2f5c5f2cbe717c9329e5ca8ca597b62f6204dc09b180d328e4448ca18ebe327e5cc8b9b16c132764918c9b930a305261fcc3f17b13266392872d04ce059c6054c978a0a07643718264992b025c0074c9392e625d43d888d899232b7c2944c8f88520fca646c0a317fd1e5e4a5894d0f2e22d2645c4e30a5132263f38888990f135c2748bfd02ca09a2642c5570b71320e2178429130924464c289110ee932064d58711182531fe3a28c7d8e221dda633c74710e605a433286508a2f20cc4208c6707591446288851698e724d46394c7b8cee1c7c6144c798cee1b4c2db4c778e8e21cc4c34c75979229ba639c743130d31c626384b507e531be1018bf898db1d8c49a89848a2f145c1f941a7834e06ac6224c6b844a0912634c5430a7e31160038c450d0d319e0b48c0a98cb1d0c3bb4c6382c2056c0074c618796227262fc3d711393176434886f0f15226e431889a98b722844854aa197362a8262cc5b90b6e15542ab878b0b02003a62bc95112162f645ed8bbc8a17142c6014c5597b62c6a629c38b05f20d7a628c9271299226644c8c0e989f0c9c1b04c4d96e21e0a625c329071931263cb879b06c9311e00389fd13f530b66168007188b2cdc621cb9113ed31064c08c1488e3119423883f2987f2f6c5ae4c3d90b6226a61dc859180530e65ae8a5d97b6297261bc921123e22ec47083f2986b11e423683f2985f1f8c6174c3393621f944854c318ba61832617c9b1121530b637f868698571a4c45b4c298da6273c3bd4c2782120cfc1ba4c258876239a611c7e30d8a2402172cbff05ca300a610c43f08b60c861908bfe983f1f8c362859a983b19b42aa8610983720a44444c199216240420f88da982f168c2cd80410af5) (ReplayFast.packedGroup 6 0x247c5fe474597fa1d14606477b8ef630323b9c77318191dc63b88c0c8ef31de46064c2798062fdc6138c00912f225c6074895912a303a266c525127a0d4426649e7927a1d5c292887d12ae279a4f1c93d11d614944ab887d13c5279649e89570a4a1d5c47589e498ff2ff46098c7f18190f0e6018c050786303a1ddc3bb18090f066028bf70782300a4e2cc11182a271460249dd980a30444ee8c0c87ab301460783d517fd0f666078bf707b23012435c86b10e21e2a130c2690dde098208ccbf702323002490c9b9117624826fecb5f130f2f045df4981930e10d44c04dfb904e20a4390cc130e423022488c71312722442132c265041209a40688a4487772ffc1dd8c029bf3020403e8c070dab1b545fc4df78cba1b4c3bc4df587fa06ea6f9c6d30dae301c03f8bf89be3050c6c14b05960a18b26f7c47508d20fca6bdc8c9118e15e43438d7b15ed344e4cb8d1285c30764170846b087937b623b81c1041537ae45188a11a9931f64e98c7c9bd30b2c16489fa8c9717443254ab19102281c5cf8b6f1427284c5584de78b9e192a102c20517f137965ce8bd996ca28f2361cddf1206240422b86c31579281e4408b95140e2f646f1c94d12a237864938ddf9146229455e4ab981922ae26eec6690e1e1dda6edc281050609b45fb8c0517fa0f4c0538dd98346045c68d81a0957b2af41f54dd79a2e0e326eac04d01a6003a6e9c323063a009c1614dd186c20d94194832d05360a7c6a74d6988ce35a26e7c4d709ca37361308bfc97e72fcc6014d9f9b3e12ac2384cc3998614ea528ca1314a1372e2348d7e9b9327644904bad97922eb26e3cb091299098e1318bfc9b8b09945fe4dc393be1de26bac98f1ae902a60548bf89b8305640cf4d6b905635aa26ac4d517f927c64f889ef156a001c15083ea99af335c10d40a385060a1c5fc80a317ed36fe4a68dbd963e2e6c5ef4b09924a27da507ca0f161136ee47c88fb0b4532de1f58cb7043536e6141826d180a2ff46dbcd651afd080e4d382029b6b139c4ba4db38d0e35ec53e4d6588ca3592661c5051afd1cf6343873d19862cca6d8c5670fa216826d7c82b1b5b15042ff4dab9a622b826d4c62d19be16826d3c5670aca2fd45058b2718aa17ea6d2cc551605368e6528b0297eb18ac5fa862c9b43281c5ec895098eb31d45d64d9b9b36367e29d84b70a0136762b28c449b37119c6bf46118c2230226ccc7c10b5d0ebe1d78c0293d727ac0034d259a4a0e32056c00b001a02b26cbc00b001a02aa6a8cc030a1e35426cac46f08f60fca6c9c185147f284c51f45158a2a300a6c8cb010b39363e0508095001d0eae1d58c029b1b24846084d8b93be2764602845d18210ec61d88c029b1316ec3154d35823234d26c3c2c51afb231421e4cd799ae001a6b5c8a112a134d633d83d1033d27e64fc8d6a816334d429440af816200240574d7b979a2cca4fdc78313f6001a69acd351ae935e639287729aef1b2c3ee85a2950b10541604a0194022a126bac97512ee24946a6c8c9118e27da67ec56717eb15945054bf3867a0e9a5b6c5650d66242c2d08b37941a2f0a592c62b160b061467e8b2487730ee46074207840e082c0278ab98046003a559c43f08b611745ff8bf904162a9e048809d001d28561038bf88e931d243b94a0b8b7a27de34387831a9a2cda4f6c89f12a126de3a58986931321144414959930e305233ac7bb0f5e1682101cbfd18121d5c6078bf7180a080c5fc8d751af235f460186750da61d1460387770cc6302c4ac8d2319d235da4accbf9180a303c4478959182a14344c389890dea237c6bd495980fe050c6078c05079e300407b81851472282c5828a37140e2a7451a8a15154e0f545ff88eb0d56214c6c18b6f13ee114c1f58ab313da2fcc4db8d8506060bdc2d1838f0a7e25645b649f78286301460783d517fe0f3c60080f7030a28d450a8aa710a62dbc6c18a3914162a2c51b8a07153a23ac55c83eb05360c246c289b717ea27e44fb837906b53616418836496df0b1c279838e9573214c0a18c0f180a0f3c60080f7030a28e45058a8b146e281c58d8a35142a2a9c1ea8bff15662ae44f689f917e626dc41889f712b22db429f87070bfd27de5b789f7071a0e3c195832d05920b2c003878305561f841884d83865213b41c64675981e19d45fe4d8186560e326bec509078635f433ac7450dc219d43bb4d7d8a76101469187451afa0fca6bfc4ab096e0fca6bec49d1af70994133805503bd35d66ba87751af32fe43898d7785022fea6bac74517f935ce25d84af07e611c46b24d7196de22dc4fc8ba69ad72dbc3c14d238a0a11a429d4b6d87860f3c6018c010286214c07b8831030a28d451b8a15140e2c9454e862d0c5615a42b285bf0d0e2cdc4fc836513ee0a74003498596da1e0a48fc7491815080e101847d07aa14ec28284ff0a1a0fcc60a84bb0822304c4c78c110dae2482101cc0917ee2ffc1018c130e8a247c3ba87770dae1b543318c11180e263c3f48081182a143469186f5130e261442d888f11ce119c29d4d238dae30444c78c150a1a302c36a8c070d561d145fb8d6b04ce075c0ec8d7303fa04c449c853b07e633a425b83c317f630040bc80f50e1a20c40598185146e28e45038a0b16362c1469185fe923f1d141018c130dce1ba46b581d91ae61b5c24087791ae2)) (q (ReplayFast.packedGroup 6 0x30524e0cc0f138230524e1cc11181a270c60a49cf9822304c4e78c0c937b305460689bd1825275e6088c0f13b630124eacc0f1822276460649cd981e30444e68c129373305460889b9182527466088c1313a230124dfcc05182a26fc60949bb981e30544dd8c129227244c60849d3981e304c4ea8c049393303c60a89c91809271e6078c15138e30324e5cc0f181a274c6094957980a304c4eb8c0c927b301460689df181d23a66028c0d13963052472c8eb12ae2392370c8eb0b0e078c370487d91d624f443e85250eae27a2161c351058504be1a8822f02fa177c09748759806318c5fb43e386a20bd40be887d0a4a0f8a095c22f06a2177c0be812a8c27184c43e895710e921e64ab88e88b07161c2c145858c2616121bbc37710fa184c43c487786ee21f44ab887698bb305462e8c02918724f446148c191d62302326c64d181531ce6098c1518e630321d4c3a9180531666038c59181121ee1bb861312ae21ea49dc93d12ae24ea4c5c98b182931de60a8c03181631dc60644cf927a08bc29284ce98db304c60a8c6d181909161228bfa86930d24601434d86a20d321a2c34518010d061a08c0087430e84601433f98020cfc6014347868e300a1a5c34b18050d0e1a18c00869f0ddc1a7495592aa304a1d2c3a518050e8e1d18c02873b0e74601439f873e300a1cdc39b18050c4e1898bfe862b0c545ff42e398060b8c5ff42f185ea0bc21cac39518050e4e1c98c0285e70ddc17942e985d22ffa173c2e717fd0bae1758c0285df0ddc17a82ee862f0c5c5ff452386ee091c4ab852285db0bd41bb82ec91cf23ac47341e1848e07820efc1e303bd134e117893d06a2134a288cc150a22300a268c93d0a4a08bc1a884d0917f24f447588be890f23ac0f18525090d122647582f503c61222242c8eb05ea149424244b3982612cc60044ab980212ac602433d98060cf460044af982612bc602493992723052113c22717f508b61168bfc8a0f30142838c148a5f14bc602452b8a56301227ecc0309fa3012281cc050a06300a28fc377048e255c292851e84bf097c5fe497d92fa305212dc25b17f914ce2998c048a6314c4602452186ee091c4ab85250a4114761bb852512ae147228dcc1517fa146c60145158a2a2ff2289cc150a262ff2287cbfd0a1e300a286cc0517fa143460a450b980a142c60a4509980a2ff42848c028a0b30142828bfc89ff301427f8bfc8c93192460546518ca2302a329c6531815319e6068c1517ee300c6338c0a8ab7156c60445559812155460345579812155c60345598ab2301a2aec5df0b0e15722d5c5ab180d278649e88eb0eae255c43e89e08a2f2fdc28b8c02864b0c945ff491b92363042105c20b17f108261048bf88a7714ec602491d923a304248cc9191821245e48b8c108b6b16d46034c37982230dc60945b38b66301a2dcc5b9180d16de2db8c0698f330446038bf718f230322d7c5af180d1a06309887d0b0e177c0be86808cfb1d5c30985df10fa161c33e46838eae05f4309887d0b0e1a0a33fc75702fa177c2c386130cfd0dd61ba8c008b4f169c6034095980e02545ff40a7980e2fdc0538bfe8327064c5fb418d831a2fda18cc31917fd027e603809f17f107ee0fd8bf8814b301c5fb80a517f1026e04d8bf6812f2fdc04b8bf88143301c0508bfe813b2ffc04e8bf8832306445fb40a98152301a04ccbff01322fda046cbf7011a2ffa0cbc19717ed02be17a81e302fa161c05743df86ee21f40be82f506a20f7a1eec2f50a4a0ddc1a8887d07b90b0617a82c08c07180c60446318c62302a2eec5dd1815175e2eb8c088bab175460445d38ba630222edc5db1815174660485d1181518063008c08815705f42c382f5015504b61a8822f0bbe04b2093c22f06a205f4093412986a2177c0be812882ef0ddc123817d02ed05e61bb861302fa05e20ccc19917ed099e1338bfc84d709ac5fe426984d22ff20cdc19b17ed06860d08bf68c9f193c60545618bbe15820e3c22f038d07160f181c48abf161c2af436986d230021b8c371180112f66028c01097a2fea261cbfb09863002264cbfb0992300225fcc13180a12fc600436786ce300208fcc01023e2fea08cc11917f504766048bf7023a30021e4cc0117fe0f245fb43b3980630041d98bfe879f300460283cf181d0f366028bf7079a30021dacc01180a0ed460141239802048c604411597ee045460043b798022fdc1db8c0282f70ddc309824702f50f861bb887d0a4a05f41a883e087b70ddc29282f502fa0d441ed419f833e2fda0cec19d17ed068e0d18bf6824330240908bfa8cb730245fb865b1815195e6048c0d0cae302a088cc0902223002085cc0902162fda08bcc09022e2fda336cc0717ee19b46044671981230343388bf68cd7303c603866b181119be6048c0f0cde3032339cc0f17ee19cc60447218e422fea302c60518111c7e5fd8c130e3e3032388cc130e2230323b4c76918191c56604871518251c3e604870f18191d863b08c0c8edb1db4606471b9812303438d8c128e331c64609471798121c5c5fd471d98122fec38e8c0c8e4724f411787570bbe1c8a4a9c95318251d0e60a874318191d8e3b18c0c8eab184c3ab8957048e1d523a7cbfd0e9e302a3a9cc0b182a1d4c5fe4751982a1d445fe425d84ba2ff23a5cc0d182a1d2c5fe491f981a) (ReplayFast.packedGroup 6 0x21666008c03181e21645ff4d1b9802300c6938bfe9a1f302c60a8c031a8e2ff265ccbf719722ffa64acbf7192a2fe266dcc09180e336c6054d0797fa350c5fd4c2597ee2ffc6b18bfc91d730544758c249a072fdc5fe8d4b181513565fc84d517ed33d60f18cf499ff2fe46018bff17ee34fc5fe4cf3981e300c60a8cf317fd33466078cd117ed33a65fb8bfd1a76302a672cbff18062fdc69e8bfc99c72fdc6018d3917f92dc66048c0b17ee2dc45fe4ccb980a343c5fb4cc9981e35845fb4caf97ee346c5fe424797f2091c6574cb3981e33fc5fb4c9797fa2fe464b8c04996330046718bfe9933303c6088bff1802332c6014c85981232146034501980a140460a4c8d97f633a46024c8797ee340c606489b982a300c44d8c0e990733245fc4c8199662fea44ecc0f182622746024c7b97ee078c6588bfc98e3320c60a4c6b9806321c5fb4c6597ee32645fe4c63981e300c6728c1498bf3204606486d90da302a438cc0b10e2300a437cc1510de300a42dcc0f10b6305242fcc0f10be300a433cc0b10ce3052434cc0310d2305261dcc3b181d215e6058857181d24ce6098933182908de11b8bfa8487090c5fd423984722fea4bfc97f1829238e4718c1491c3238460848dd982a2374608421f97f6087c5fe422197f608845fe490d921a304245ec8bd182122e660888b91825095612a8bfc84b309645fe425784ae2ff21d3c3a71805237e60888df182907760ee8bfc898f2fec2638c129177304445d8c128973301425c8bfa837f2fe40df8bfa83832fec0e08bf88387070c5fc41d797f2075c5fe41f383e62fe20eccbf903b22ff2235cbff08d62fe2322c645181519063208c0a8c6718cc605457d980e15f46054935982a24d460948739816300c4398c14926f305449b8c128a33305428c8bfc88cf30142338bf888fb2fe4602847d17fd11b6608846d17fd11be608846f17f111e6608847917fd11ce5fc8473180911de5fc847717fd11ee608847b17f1120e6088bff09062fe20fcc1f917f111d66088475180911a66088469180907d60fa8bf883fb07f45fc448198222fe42408c04898b304c2628c00896f300425b8c048977304c25d8c04987b2fec6388c128983304c5fd84c1180908f611e8bfa8a6b14d460244b197f612c460044b5982612d45fd44ad97f612b46024c359822301c6098bfb17ee31ec60646d9980e304436c8bf8857b0af460042b598020ad45ff42bb85762ffa15cc2b917fd0dae1b58c0086df0dbc60045b18b62301a18ec31d17fd0c7e18f8bfe86370c6c5ff42b197fe0ac460042b398020acc5ff432386462ffa15bc2b717fd1196602846517fd11c65ff8471180930c66088c3517fd30a65fc8c8d17ed11fe6088bff08fe3012323cc0f187a3052321cc0f18be2fda305c60b1811183e3078c0883b7076c5fc45818b02301a047cc07011e2fda049cc0701262fe2048cbf901222ffa045cbf901162fda111c22317f508a61148bfc845708ac5fe421d97f608745fe43998732300a31dc63b181518de3218c0a8a4b191c605415b9806056c5fb4161980605845fb41639816058c5fb415d981605745fb44cb8c6e302a0b9cc0b02e6300a0accbf702b22ff20b5cc0302d62ff20b7cc0302de2ff20afcbf702be2ff20b8cc0b02e22ff20b6cbfd02da302a0b2cbfd180605945fb422f845e14941a884ca8e8f303460a8747181517662ec8c0a8b9f302c2e78c088c7318e4605463d8c7a302a31fc63f181515fe603857f181505a66058c0302d22fda42ecc0b10ba303a430c861182921966058c0f10ca300a0bacc0b180605d45fe416798162fdc0b38bfc90c730546018863181d063e0c78bf6872f0e5c601418b83162fda1decc0317fe0ef45fb43d198022fdc1e88c0e878f300460283c717fd0ee660083b918050efe6018c0f077e2ffa1ebcc0f17fe0f5c5fb488d911a303a1e2cc03181e0f145fb43d3980a2fdc1e98bfe8797300460783cb17fd14e629c8c048e2730343898bfa983b30c460445cd8b9a30223a6cc150e9a302a3a0cc0b0e823032112c22517f527a66358bfa8c1b183460446078c0e3022304c6091811277e6038bf7183a30224edcc0d1822301c6148c128eef30546328c0c8eeb1dd460647578eee3032100c20117f107fe0ff8bf88dab301c36a8c0c83ef07dc5fc45ad8b5a301a2d4c5a9180d1b5e6088c0d0dae2fe22d2c5a5180d1b4e6038c0d0da6304236ec75703c6161c36e46df83c61d5c47586de8db71d5c2c388eb0db5243e4878c10922b2454608412597f630240928c0082372fec604811b17ed06260c48bf686db0db4600423f847e2fea1b9c373180108ee11d8bfa821b30040868bfa821330040848bf6848309045fd4195832a2fda11ac23517f5044e5fd811317ed061e0c38bf6820f2fec0838bf6821f30240878bfa911f223c6074661980e2fdc3308c0a8cbb3034605865d180d18d631a8c0a8cab30246038655181519a66048c0d0cd2301a33bcc0d180e19dc5fb49d9981a341c607465f981e301c32f8c0a8cb3303c32c8c088cc7303c6068663181519ee6078c0d0cf62fda332cc0d181619945fb4679981e19e45fb4667981e2fdc3338c0a9123224460747658eca30324bcc979182914b62968c048ecf1d9c606476f8ede3032445c88b181d1dae3b58c0c8a6f14dc602497b92f6))) (q (q (ReplayFast.packedGroup 6 0x3c167538f0385960b1c6a74e499c9214ea780c5630b653bfe28583a895df2e445774efd96de374277dc5cd0c913be60a081391d433a842e54ef791462c2277ac92312993bbe0d08eef03453bce047809b195e003c084819e9de330947718eef822a32ba773ceeb192a068477381a29ddb04540074eeb821205740cf4b3996721a1a774c7470ca13b9e08a8163001d3b962fd85bf0b7a27ea771c1a1033e042465c4ee19bbe254276ecedd19853b7e7678edd895634fa76dc8a30aa13b6623e83229daf24c44a34ed58fbe316a769c5fb0bfe16f42df85410a8627ea600cc01198539e63ce8e789da33004767c53b0a0635a2766c5090a753b2e1f883ed09a53b26331886511313b1e5918aa595d22a92762ce491d593b0e14f87e11d2d3b06165830e9d7f068c0d080c9025a00240bd4ebd809a05ea74bce9706c93a3e747838c9d771c4c75cc7450ead3ade3898eb58e821d5a759c7130ef53ac67568eaf8a0e3232756c53b1d5711a46464ea98da616e26c2c3f71b093a9e19483609d4b0a6c6c24abb95760faa751c5af0b72014c2c24ea193fe2c5a74fcd23191938fe0318e3e9d3b08846e24e9b91be3232660c1430e5a0614660875e9d33070450a4da79b4e18b258dc02302592c1e5ae8b6117b62e6c58d8b070b42159c2b28c069d2f0c4454eca9d17b62a2274ac447061d334e5e48cd293d72f244f54e938b761bda748c5cb19cf1a1c6738b109d1f0e3c1968e189d1b28540e38e8b8412009450a4e778db239dc3e28cbe9d1305b43274e878dae1dea73ec4ff1cf93a1610686f69d07348c740c4af1cff12ec1f94e7d8a0a0fca73bc5af1cee16da73dc5fb0bfe282c14f8e798f260c4273bc0290ac139d614d83649ce719ac6754e71887e0c8a545cbc1151539be49a89549cdb1e942af4e6b8c1a203c06d834f89360d3a556cb9b155939a611b8dc49b731b6c1044811938236e22e7c5cf1021399e031807f08d60c8a732c6251cc717842ce4e61882a1e8c1614e5d89fa397272fc6510dd6193272ec50307e5396e28583ae89430eac1d784a106990436086811f001d39663778dcc9caf0ea41d38cc5056a0dd418f8ab9809a2ae272ac3510f460c72729c1c718dd0bd63d182f49ca3157c3074e4f92de25044824e4d88ca3232725ccf9191939262818c8c9bab0ea46ea83ae9c8f1efc191804f08793916461891c9c8712e4256847106a139060a0862a9c7f020403e8e3d8db2082271dc6571c7320944424e378db216da71ac51b076138ce3e182f088eb11d445d89d11b1938c634382af16722d5c53b45179086145a717c74f1a3d38b6415879912a138ae43288969c5327046754e27931a33aa712c5610b65388e43086509c43331444b4e1f8ea6193a70ec0830fce0c444438a8b17822e5a70dcbdb153938661958de89c2f1aac36285b89bb70a4c145827f1bb6068a70ac2710e893836149828b052209fc0458e0c9c271aac3bd4e118dae3632707c53d0bfd38366e984d49c170b141c74e098242003a703c53d0c0d38165098bf0947b28f41b28b651545380e36286c90151380639287749b3f367c1f68dff850e30f22aec0290ab937ee1728dee9bf30c946fbc05105e537ce23b8dca9bdf1014206831c8817102c20a831c9bdb1c9439c8caf04d1379e26b84e709d205941d74ddb8342044c6574dc98e4a1cb439881670c9d367e6e486431396367c6ed4ddd8d561b142db4ddb881a376620283249ba7041c089800e9b6b214c6da4dcb881a0c926e4c67b0516131a6e1c4771b8307046374db990aa22526dbc21d04cd367e1488c28880f0c7c20383229b371024209831c9b33045443a4d978ac6166a6cacd570649363e2bf86509ae3266c463897697032e6c5c087bc980f17fc29f8c0699e735c43c14c15900a2e545ed8b8a963f2e6c58f4bbf977e2f045f54c13822a32e400782e3063d30463e88908981b037c0cc4ab5979a2ad41f54c0b85c6003a603c5ff0bf615045054c03937633ca5fec7bf10f12fee20b81c490d7302c4358c0284c309845fe49219822304c4908c149303260460a4bf99bf62fea488cbfb182230544888c0c84cb301c5fc826517f931f66fc8c0c981f30346088c0b1bee301a602cc111be630325ffcc111bde3012170cbf917fe300c1708bfc98132fec5fc8ded17fd2a166078c0d18fa304a325cc090c96302a17ac2f5150930066028c011b9630426c5cc0f1b163032662cc0f198a300a6bfcbf91b2a30426bccc0f182237246064d2398222ff46918c049ae7303c6028dc31819355e6038d8f17fd34d65ff8c071bb63022051c0a317fd33b66028bff182635cc5fe4bf79af230322efcc0d17f630045fb8d35181d080e6058ced181d05f60be85df0406303242acc1510aa303a103c20717f1078e0f18d5717f935466a88bfc97e72fcc6004d69980a35fc6004d65980a30545ff8d9f1801358e6008c0517fa36dc5ff4d61980236e45ff4c61981e2ffc6308c00936f2ff460689b71829352e5fe8dc117ed330e6008c0519862ff26a3cc0517fa35945ff4a45980e29145fc435186a2374c5ff4d4397fa30246ec8bf69a7f2fe46b48c04954f2fe45538bfe9a7b30046028c151b362fe23a4cc0d17fa1d246054d3b9812379c60545879b32301a056c2f50b0e078c0564d3985ea161c0be8d969a4f30246068ddd180d) (ReplayFast.packedGroup 6 0x20e44424f9788fe274465f84751b1a3e4c45c84390f8e0bcc6fb800905860c927cac1db1919390e18e87a51c853e4e72a8d8c9df71d042e68d1e9cdb1c3c3bd4d538052003a64cc6e31a3d304e0cf81a302c605745f3c09b001d201e0cf81a302ba32e231cc6390c0e00bc2aa880697b7268c40f88a1179b22045998b96900f1f042bf878b001e201c06586f697970c9419187a51aa52f263f187e7178311fc1924bb3853200c41888bb1887e082a5d2c741174a1734387860d0c0e0324017800e974b016477d4ba3931a27743f18888973717343a0864e97231adc5c7c8c912112e3659c8d0b189a0a946664b8b8e1e18325c4c7410ca2193c2bf85d1001e1c3c5c1c5570c2104460888123001d00d601a8e6c96ff015c19145cf8b9a182c30685570aaa1b8c373864900b215f4007878b01a6173a5bec5550b652dee2bf85cd0c992de62a988db175a2baa5bbc8df1ad12dd625b8d1a96e717445b5c7170c1924464e1891096af0efc64c4adb8212304a0bec9a302f929b656d8a6c944b2b6c5124a4795b6291a53ccadb14f12a6656d8a98949f2b6c5274b3996ae2ce25a6cb5716992c565ab8b1495fb2d5c57e4af196ae2bc2535cb5714d5288e5ab8a22949b2d5c5264b1397222c4a57dcb9115f529d65c88a7494432e445104a9597222a52540cb91150126165d9898495872ecc56143eb97660faa4f9cbb313e52da65d98bb096cb2ecc5d24af997662be2576cbb315d929ce5d98a7294ff2ecc53f4ad5979a2b52560cbcd1581001e5e68006968f2f345e54b0f979a2e8a57acbcd161d29c65e68a7095a72f245694ae997922bd253dcbc914f5125e574849688072ba420140c795d2031a025cae900950086574802094c32ba453046a996ca1aa250dcb6514352c865b28b20965b2d945964b4597362d1259fcbc1167d2cce5e08b3295a32f045684ac597822b12515cbc11455289e5e08a2694232f0450849ef978227ba402cbdb10091e7e5ed879e8d332f6c34c4abf97b62afa50ccbdb143128165ed8a0496832f9c5a04b3d97ce2cf2567cbe7159d28b65f38a2c94532f9c5144a1797ce285a402cb8b10092d165c6880496872e3c4024b41971220123decb830f792cfe5bf87bc967b2df43de479f96ea1e7a59dcb790f3d2cd65bd879e96672ddc3cf478396e61e0a56acb6b0f052b4e5b487828d532d1c3544ad1968a1aa2567cb430d511a6659e8698958f2d0434c4ac5967e1a62343cb3b0d0d2b0e59a868695832ccc343449795aa125a55fcad1092d2ade5698496945b2b3c24b4427958e109a515cac5084d28a6561842688072b042014a27957e100a1f5cab707d5031e51680c6943728ac0634a199452031a50bca27018d012e50d804a942328640254a09942e012a010ca110041281650280209407280c01049ef94120082003c9ef000d3e4626a8109192a3bba728c7871ca102c64ca80b09c9f263c7274f2790563c9a73bc7851ced24463a1891099330fc464c4f0b905a3c2a7c7c9b912a9395e1df8e569c8f0ba47234df190a637c271dce3b0cc53e361b38cb09f17390c25e4c6d937231b2609c3bd182505f64c6817c9f1313f479f4ef9817e3be2779cef31ddd3e1e4e88e829ccf02047334c0d81ee3032632c73118c9384e3628e12996705046594e5588163952635c4e718d52fde3968bf69a5f1b246974c878d92321a611c9af184530ce22d8c329f0b255c7aa4f838cae3d427c0c65d1d6d3d1e4df8f469e8726fc7a14e4d87763932778c3c91de13b8e1e48ee29dbf0ed476f4ed1876a3b42767c3b51d9d3b161e08ec49eff27747624eb1938a3ac26b2c3c71ac93df64e78c7e85c314541704d63878e358a7bdc11b16e1343e0ba8d0e9ef3270c3bb4c73937a31ca60ec71518393dde1dc8cea9eeb0efc6fd4e0d877e33aa321c9bb0c8537d60838d06913b0f3c44e4c27876e309a6edce0d1bb5006e00d8df498bf26d462f4f738a120eb27b8c4d5021632527b7c22104893db664684670a0a14ea61fcc3f1bc53dae14d835c9ed31bac74e4f618a6e14b47b08c8c9ecf05bc0074f6582e2003a704c10f1c113d8e29a8c8d0a563d860ec843c9ebf06fc1224f5d83b209a27adc50902ea0eba7acc16d001d3d5e4a089729eab1c4475a4f53858e0c3a7a8c70f1d693d3e58885c89e9b0a741af4f4b875e034c1a64f4985360c427a3cf3f1e8b12ec2804f43897612bc28084710a753d0637c875e9e7f14ec79ec4af1a7d3cee161831e9e7310c46464e4d9c9a392279bc5bb0bf52f1e2a88931178e2baa790c4671e413cd66a689089e6722643e085b29e632c0c2d14f2f8d561b143bc4f2d8b0a16c2795c6ab0d921dea794c077053a3a5a793c5411ad636f42ff44898a76101426983f109113c962b485a09b4b17fc6d285a29e4732342328f218a0e14ea6b3c5fb1ace17fa78fc53f0b45378e4c78de29e3b232c4844f1b98de103c0e34f199e2a045c08588751e2f32540d04f158346067c0ad8c949e270a6401b4f118dc21dea254c50b1dfe260c1d780d309520d3273fce49095a34fa27ec50309fa39fa586cbc916193c3e24d834c9e1b024417183229e17228414f87df06ca1e7c54f8bc116ed3c261968925109225d4702838c9e0f155c2d94d558f0615e46aa8b6a970b15e416e8afd16ae2a0a3f5c7ad0f061fac5b48bc91709)) (q (ReplayFast.packedGroup 6 0xb8669682e120ca4202170d0651a5a401c147828920860b84284822116d605bc0b5800f037e09145b9cc9719192dae8478dcc85c3410c83290071a5a0a3c1448f6d1392421c4d282e101021fa43628b6b02861cb44298b731b52038c07785650ad227fc83a875f16c22cac506862b0b4616ec83c508f83b232325b5d0431a5a0a245b5506b9a6241aa5b5c5cd16d541a6101906902e218fc0b6860b0ab6003a834d0690ab61d3c1338269043a42360eb800ea08734b4144828f20ca401c70481d720861424845c16f2115410e06f9065200e34b414782891eda272484389a505c202043f486c5211a050c3968853030a2c9451c8a3b0b7634c45b085a30ebe14f4821508d9a5a0a3c80382891c12075c8328f6d02e214b4845c23b1b9942260eb8dcca10f274c842cf3f2107141474042e1a0ca34b41709081851212f283fcd6920fb07646dc507b838e00240bc50798a7a182a83bc8a51e83249c4928d4e85cf386c1b242e1a0ca401c696828f05120b9c8238c8d05c2225c42f88e48baf21947ad42e7a00e419482389991a5a0a3c144907308fa1b14173872d10a6050c44b8f41154e02742eb86f90ebe2d84595862b0b76182c2af8e438f0e1e1443d45d788fa183430885d71c861f0c43d50758dfa1a1a7a0c32506461f0c43d8809006a182a5b9cb25030a16ec51d860d16c23d02173c2e716e62a9a173c47d112e0b9c42b8bcb0c7e182a839c47d1c12075c0488db885cf11f444b83250646080c3d282bb0572182c31e85d1001e075c173826909fe0fca838c9d319d941be4f98b110e5a214c2e4862aa0db0cb41c5506b8b4614f4834c7170c21419e3cc8f9ea0cb0a4c69650638aa641865778d0aa0bf0b8c0b783aea0bb1ca455e505b843e0fca82cc2690946098a82bcd310c22415629e85a2a0a7357453a82ac9fe33fc43085051800e29f2827ce0d112e14dc42c504d8aca27da825c7ff129941266f5890aa08f272467550438df2181a803c27d1a593fee35388da9a5b19cc8038d2d1a951fce4ba87f312ed352e6a1808f01363ecc657819e96fb15fc5be4d2da00e19cc6968d4b13aa3fce3878eb89a9719cc6968d4b20553f7e38787569a9719cc8038f711a963f7c0b2819f0506046a6a5c673200e350c08e8d4b033e32bc7e08ffb0c213f7e7ef84e70ce6401c7f9899b1ee21b2c6968283023614a4570898715ba32ec7ef84e70ce6401c7f9899b033e40946128131195e059c76a8011207f214c7475005864a0acc6574d2d9a5a19cc802900e9a5b401c33990051a8634b40b28509033e042c08e8fb300a2013c1d783a71b9a30ec253c4a7069934b633990071ee23f7c4cc8d2d20670a1408d4d2d9a863dc43638c25033e02b409881671f821cb4429860b0c2216ec37c862b1a5a1d7a7b8cf711a851b465a586d096d308645b48a54a00f19cc81990072055404638d88c0a00f4044339903f200e410a822c84d1ae1410e3399011207e40da820cc8510e940fe7f38673202240cc138903e8ba703542e9503f8e3a304c0d1819f011e029404d817b01a2091481ec40f038940ce80d8673202240cc81b503b89de40e64938974a00f045c7d98875200d1fce6a688010fe540de0d1819f206b026c43a447388e60822460c95508222302819d01b20652df65be8202a06709cc80890330ce6068c0cf808f02f603545b550338ce6304a818c219205f15e457d8a56a05b17345c550298de60912808d0110ce640a4815c93d19d540a6808867304e209dc08d871d0346067c64a80d50c1939ae735803506e9409e04581a098232ce46a68c11189940964e58ceaa047242c6f58908a0430cac0738360a03f228c3858950a03b22dc2a98af117514046808901b84e6046a3f9c7f306c140463399011033d406613984bca02f0acc19250119fbe19cc808827903463c54806809701aa182c2af90158f0e1e1443d8896a0270024005817aa02319cc0ae82792019403e4eb8ceaa01b32540d1500b999a402637e8d0aa00f023c0d04d8f90c21d4c6c750058ce6376a801c29d06c93cee2038f3aa0030cb44fd4fff948e2ee27fec74b0ead3fee0148ff09ff3136c2708ff79a662ee446d4feb858e3faa1a7c34f06e93fd60b38e1e9fbf19cc7ef8ceb1bb6271a7f9c45d08b630a46a14ff18dca182a7f7c32d06b93fb643088968ff31fe44a64feb8596236a7f4c863112d056e0d1819f02b632e27f3c27102353f9614e831088e7081423981c69fc70ca41968d4e9fc32bbc6ae4fdf939219cc6754fdd904e268c4424fdb91d23c8a7ecc7430ee13f5e47487769fab2c5454b4fd393fe2c5c2e44fd1930a15d44f94fcf9d9e11946b44fcd91be32fa7e5c07f0d963f0a7e4c7e51a253f1e375875698b3015c02a843c8ba7174c62c4fc585ca0c7a7e1c7e30b453f060268d529f7f0e9c1d687c30c253ef641f883918993eee67c8e809f731bfc3434fb78caa15543034b7b8caa2dea093c009001a049a7dac009001a049c32d8163011a06827d9c1170216003a7d8c8831ba23ebe5528b9e9f5b27447d08867117239ba7d0c4bb0a023e82433c86d10ce1e2a7d5cb39176e23627d4c53b095e10d41f94fa780c6068a7d2c38f061e2a2c5554bcd90460a7c5e64fa382c605740074fa1895e12ec1f988df13a21d346ad4f9f8d2a154a7cec7d90f9a27e27cdc8171f33) (ReplayFast.packedGroup 6 0xa1c146871d207e42e472191330b76050c41984e7131a44d421f847708d614a41f98add043e34ac122862b04022fda89acd2d05c224f413d8287207e42e433791150e3a390c899880910f61f0c6f78350a2671834894c607005e157a85cc2e10e3a19bc101891f0b9a18343038e090f4a05c4894503f85c234b449e82870e3a272c273827b13aa263488a866f01021fa422d852915ba2b8465d8a8b130e0c44187829d053e0b1c85c9133028640fa899c7490d56242448585cd119237ac6ef912d1092360a85cd11505c227543f48d2d010224f422d898d09ce272c2948ae115160c4414f829d15ba32ec56f88331d1e050c85c513193fe07346994c5b8fba316a897c00f154e0aec192512d826204fc48f864ea2570cb440d8925100944a63068d1f1c12014c02f831e91e7114422288f31e8225c2893c31f064a10ac17951258e82192285ccd2d222a0204188829f053a0c3c170866f2172225c27382c910663a3c09a837b13fe43dc58b881b124a171c4025123924a253288ac2e10cde34b488a827b050e0a3438e91218daa446a88fce091a0d44768228782a2371d143b95119924a25d2828d05105b92e965d28b9aa22f1734304511585c219bc815511384de09d438e91118daa1dea887cc7d1cd944363a28d26a217081464181e0a21305d470f45ad8e7e2b0c5a942e19a5a16b4170866b19d60a4c4e4510780c63c02882cd4d1205440e371860ca19f15cc46490cf1fa544064938abea1ff02a476c493f88aa0c046ae835b06563332477c9990ebe1abc35d8b6f21d623bc6f1893f1d1d43c627984ed21e243ac45290fd1aba15c44fc50fd90a632ec695862d0c5635547e982cb06560e2a87dc4f712ed43e669990749c0b3a3c7028d74a1ef0c4418790f5853e37a26a7c8a51a9d43ce6698a41037543c64a5895f120124fe4af893f0d0e240c22a8d3291df25bc477894aa1df0a7414d8c42a1db0a7462350eb914220b44a850e9826204fc739c74f0ca116b62d68d2d05c239cc14989d6a1cf1c5c66d41af958606bc4f950e590a6050c396899900ce374454d8a9f154634ac5f2898716c61d7c31686fd21c735ec727896f060e250448045ad9a5a0b843358ceb0b5a3da614989d28b5b0b843358ceb1a5a279429b852d051209f41478c8d03b216b4704823f012631ba2d6cc8d03b23da42d650e1844237322d6d0df0c1628542d68c6ea1bf08fc121860ca1bb1bac30650db882210343d350d98602241286bc7d316112df6335809316f9433614990cca1ab04c40a08d510759346e6a88d1aa1a7076413050d191b2433e492896ea19b09f41478edca197231421f8918a19327046a950c78ace15a4626829f06220c3420e82dea18b0a7c18650c385121302860ca5b162d0b86696829305c142fe6a8816b075942f63c68cc4a1772a9c00781bf041542e632c8e2aa16f237c61e50b583b230f26fcc785197e37e46c650b38d72342a79ccf390a750b86696827d05c142c627b838e9bf31e8c46f8df8a15f10c421a8e5512310b8669682e113ae0a2474f50ad91be3a02170cd2d05260b82855c36d063d42a65f983f2a10335441d350618a2614641f94f9f85620c6a1b9c37306490b8617090811a5934a68308f9e820b34a408250a789ae140442989769ff724247fd85a0a14b414416f50a3862242865458a38a13f29e4579509d801e2a9c80b509b89e613b46ae42e19a5a0a4c1705099801e06fc63750978ace166a6acc6fd20163562848c22104cd422e23581d918dd421e61e851903b23712170cd2d05120b8283eca0105bd41be0f08c6e9aa7218c44a4c9795e22a0a5b5ccf9075d0b8664b82e10cb21b14696827d051e421c7b689a511162724396906f21221fa4040907d0ebe2d745b38b61194a2a4451f8a0d1b6216842b2856916d604c40c280e301de001c53e8c8d08320b7c6f1835906192dae2848b6b047a354a83ec6f91aa605bc0b5800f20e706fc7b74d538a120eb41d78b6b043a087c69f834d20fa203c0288d530c1d41be17086591a5a09f41478f6d13921cb484389a5192e1b140a1885320de1fa40408da90aca15a48398b6716be284c51f89871be22dbc0c280e301de311c55d9043914a410a839c081028609f41479087134a1b143af907520e6061407180ef13fd41ce147827d146a28e465d898720e541be23e906f00c641f683e8c8ca0df214c0a1872d134a1b1484b875f16ce2d845098a3f165628340c2862d1b62038c0778569000e29f483784f305ba422a837c72d134a3c24837509790a6050c39686c50df21bf46468419212e061407180ef201618b45938b291a62214c6d885a10b3a35643ee853d15e23134307832d103624942dd8804a01715942b4900aa12f28d451c8cbb1a5634c4316862b1b6215942b485bb1672183c541853d05ba168c1c587dd065a313284ace4b0645424e4ff829f0f054246284847d191a33e41d7832302d62a9a845c38b065a41ba64bcd2d052634b41478d2d192e0a24704827d0a12075c8455079805a0c9264bc2e101be19643628d2d0286325c3f48081030a28d451c8a3b197634c44c38b610b42159413e90738fd2050c3629087134a0a247b689c920cb1cb44298df10ebe2dbc83a8ddf1a66410e22a890a985b18b41c58565065630b264bcd2d04fa325a803c32d13f1325e696828920e5)))) (q (q (q (ReplayFast.packedGroup 6 0x139c22d852915be2b8470d8987103638546938f2f0fd2459277ecefd2336467c89982e110660bfc33781ad01be0f3c1ea83c3024e02043f481430e3a381e0c287570ef628e439286ab1a622c942d185bb1c0d467e17f81ad0cde444c8864efd906604448cd919f1dfa44ce17f866f035a44da77ec0df05c20f541e180810fd2050c0c28a37146a28e470d8cbb1516206c6f88b6f22662c142b38efd105a27e46ae91a185361154188513385fe06b439c9132a33f382417f81ad04de44328cec13b026a33328cdc2ff035a3e0a737c7151cdd46661658faaa1c70a2c1ec42ff85c20bfc8715197989e0ec28cac66b11250bfe17082ff1409464e48589050fa2236a8c8c23518dd463e0eb8c6ea31b218432c918c85ff0a4c17f518d835a224a7a9c4491ea5462e8c08268a31309a48c3c2670dea23aa8c1ce7d21a60fca894c1ad1126390c894518183b23a028bfc55315d645f665e856d13d50bfe861828f05c20f5417f83cf22fa09f404080df0286061451a8be51a5632ec8c084812306049c0eb917f09ae143473e88530e5a264c6f883f516de18b44bb8ab5230b159c2b28cfaa3070a2470451818102037c0a1818514762d8451c89871a622a2c51a8cbb134a1b143f482891b621684704856503ae4194286917f087e34fc18783111212122c163829b1fed45fe11f823b18de2ae46e65065934a050c8324177819205da8bec27d051238240eb817122c31d3c71ec22104c52dee6fe875e85ff09f414782891c122dec33582e107aa0f3c0d680df112645f438b8e3d134a024c8bf853d097239f48b08ddd0a6a0bfa8bfc5b30c0e1f04404887a96f705c45bd517d8a1a45ee3a8822122f33a7402a82669c7b12040eb80931c7945de3a88e9c96fb1d441344b7b96fa2dea8bac0c902f1456e4c38908a287386c40d41ad85c222440d683c3078a456c8a151738e3a446a8b8ca8105bd45be492884712e945b61028261038235425c7c6b3171d439645186bf121541261e28a0585260f0a1b8cd511b9906b60d6837105c106b61708891131a037c8ad893d13aa271c4e584e721ca214c50283d70322046c08b8fb308b600e42948adf15ba2b8470d8cbb103641245b7838f071a360c165832b21de3bf44168e8f13f2357445281ad144d412606f898d09ce116c2948adf1c36206c5708a8b15ba00e4429814920921fa4702829d053e311c6f48c4d2293159c8a451678e4a1dcc35591659216228c79a504982a20a0c8245149918e2cf2824c1d722924482502c85309ce263406f814307b60a1c38e8e0922ca3c24146809122ce45ac502852915ba2b845718d2b17ca261c51d862d12ee06142c885932091281613d81d7007210fc104913d00ae28128b5c565119218b44bb9169965a2fba8b3c27b2241459601c82870e3a050c42984e7131a1ce43998bf70d560a3404886d503ae44f402b8a050a522b7c56e8ae115c6386c65d89871476206c1c68c5b030a0cac60880751146311c4829163918e3132502c4e7087e11442228c2118de0a640d291631c360d6c19583291a662aec3438c470a8e01d450251638286214c51b8aa9030a37c41c68075229f453c55d4f3598b63cd287ecd7521e3213c62650e5a2b60b84448888d1749438e8ac83d89c0b0d6c1bd830a85ff024c01c81d718de069417f4a038fbe251614f879e85ff214c39681431e1625143af8b5d16ce2d845ad8b5f1c36329434c8a13147e2cac4c3881b14060614315862d00e63f4c878832b05fe0e2a4a2cf0b10a61cb40a186fd140613b42798e0500e6438c70d881b1a9a24fc87e8905121225143e990e4a1fb1bf40a1872d10a638148718e1b103635340398bc317762cac5f290fd0c5a25bc2b8894321c9438e5938bbd17d2438c3164e05830a2c1451b8a35147235ec70d8be5130e393c4b7894312820d941818900940738146ba8073053a2f94501516180ba016413e8260a2bf11ac61e515d8b9a1d3c327515ba2a20a4c8acc28b0235206e196881b06c144ae424912a9eaf3d5c4805157920245565df89728d33228c34c5153853e0d928a8c53905c1453e1958c469a5b42e41c349679a5a3a3c427884912ce2584626894b188e2f741958987070e240417e89049a5b2aa45558ca5130e252c4ae8901060e2412170c2e10cde34b46754e6b8e963f7a696c2e11a5a24f413d8e6aa29b1b5405485b694e329c453e42cd99a60b344f5514b8abe181a8a4c76b040a082420481c693e327c453e440b881622fa735c2e1127a39ac1468d2ca28f07147b75145800e0cd455a4f3b924a1fdc4a64e6b85c219bc735870f228a4502735c2e11e7619bc8a2871d024a18447359120a28b0b8449e82871a593cee170866f1a5a451479d89c7226e451c137871d1fad451e17091451e76271c899514585c219bc6969145226e451c13782751cfd451e1709133228b0b843378d2d127a450e13d8287051a1c748a0d11b227f1c7489e822102d605bc0078e091ebd44f638e87650442098c0fb81d72277382412251398b9a193a89bc27b050e1c7475c4f3b85c219bc79d8ceaa26b351c64651338cde3fca88ac91f0ead42e670d8aa89e770b843378f3b112d40fe57385289e7740fc1708d2d127a0a1c38e828d04f6445433790b91c8644cc404887b0f8644d40678121154e3cea89ac2e10cde4454696893d04f6) (ReplayFast.packedGroup 6 0x271c4c691c323b20a3413d9140a3b302043f4845b0286139c429852923af2b745708d2b1a6218ac2d191d58d562fda8a3c55722421d148a383ef07da147411085d51b8a099c8e9c055001d473e2ad866f16e2470c13d91cea3a31bac3b951cf851a4482818c6a72061473614391c2a3971f2419051c98f6e24228e3c8331125471668f8f5982e23d628e1cb710ab624f48dfc66f1cdf06b47e3860c8cb319645b8c55b0e1d19ce0cd81bf1f451606187831105960a7c626455b8b0206b4170855b13762dc41ec8673112621541458e6ea37724d44c15195813a0c82871c4df058e0e3a843c7510442421a5b8c29316e139be39086110f4239ba5b8d0c30ab706b4170855b07b219cc145827f05222dc4477455b8526156a814d0611ab5156e2ad8581139209f414484b90ea214346ad84ad07e610ec8bb4ef78dce25622adc2e10ab60f6414882e10ab60f6444781ad1dee1c5c306861104fe40a277bc2e121c6156e149855a8cd71ae459c455b851e0b842c08855111e22340d6866b09023bdc30686110f42156c48c85d50dd61bcc4bf800f04fa3fc60eb8dc48cd719ac17083d501020f3c2c0886310c2050c4478833035a1b143f489a505121c5c30686110b7614f42d18b0b1602283451f8d2b1786061431480ef01c615942b38569199a2ed468589df91463062335c5811fe226ec8ca866b035a224c42a871513bd46e605286d90b713fc67f891950cd606b48dc91bb112646fc308855704fe32bc8da8cc9011e003c8e0d03d1be946fe8dc8716a37b21444fc51bba37246542c081ad10aa1c5c4ef51b99fe20b848ca84d107a146d665780a503354696685806500e233328cac2931fe1436e2619060a0d330248308dc4a0931e9c86d88be9fe316044e4866b035a224c42a85551fe1356609e8c448b030b8482481ad05c216041ec86731ab138de0528e369ec7053c164838e9ab309fc148828b1ab223ba798d073195d35661708581236933760c58dab195d23be30690290c2121ee0cd86110aae32ba2c0c29321860a4c4778cdd035a0b841e783d505121604147848104fa1c5c25c84ad191a10640ec887b0d563a2c10480ab009a460a43dc0811326050c429872d10f61d7c798853d0c1e16ec3158b25164e2ca407180ef225634c48058d590b422bac3ea87e115a53cc637e808113261cb47988b01146a16740c280e301de402a798cd2b17ca18b42b285671f5625bc4a0894316121f844a28f3090f702045b38b6116b628fc5958a0d17ca0614315862d01c603bc2dd85650ace15a44ff860f188e2ee429e88d90b4625bc3f08925189916061708cdd051216040d6866b232a1c5c306880910f61efc3e1827d051e3d8a832c8c31b1923be66e82e120d20a4c362814310a61cb41e783d501021fa46d4856511de061451a8a39147632ec4c38b6120c923be3f486c50286214c39680811b5215944c980e301de402c8d288eea0d319ac66e8581035a0b8414982891dee183413e828f1126202443d87bf0f863d8a477c9930e5a060c07188ee99bb41a432cc1ad0cb233728dbc29f062141a683482e1236b2dc41ec51b3843a098a5f3c08f17cd41a62c0865920d2224a251c4a30a3941a61498659035a09f4147828920d2454625c8e7c9def0a2438b4c1d920a3bdc4b8489181de27ea2c0c58113ae0b8444881ad05263074308860d04fe0a441459028a20306fc65749458fc225126d5c1bf040930762c089d716e30a2c38b458185c245442c08293078916068a889e505c222444c681ad09ce16043628c1d0e5a214c88083d708b61fa413f829105161c8430685bb16e232540cd81310c5640fc5974b7185c206b444886110a7a26340ac8b710b4636ac29450298baa32540cd8caf006640a2880c29322a130768a889e505c222440d6871519b92dc60318cc88dbf018c5b84581a2a227941708891035a4404308860d0aae15541498c1d0dd61754379878b001e160404785b70dbe09fc8d8ccaf235f075c13151a7990a32ba880d15113ca1c526eec6c9014a3772874c14321d12a1e27683292201280e4938abc905b22844168a0291df03bc0a18853234e2d9c5e28be317e246b447784f3058e3e92477d1a9150e32ec47751ad89da40e28d3c14310a62a445098311061e37c45b791a6a34b050c42984550892469450991ad1be21f4c3ef82fd1aba41b44fc51a588922d9c5f8875f0d7623d48d284ed12ed46b6077814310a62a445098df11aba3334164830d23570d4c1c551a986220c3c8d3c2c921dd469622a8abca337159435a85a0a31b231c46582de9fcf24944a44e6b85320c82703c7d50b410bfe1948f02835b381c17f866f035a0b847f991291cd63f9c1ec513393f22ed2894c70f1ef139ae0d682ff0cde44dc8cd8e6b05c20bfc33781ad078644cc7e391289cd7381c735513385fe1c3a735c2ff0da619bc0d68e6c9c2b01d46234e079c2a0bfc33781ad05c2381c1ec811b04e239aa703d1331c2a0bfc33781ad231a224c17f866f035a44dc431814305c220cc17f866f035a037c1ea87e901021c3c70351a3988e2f4c626919f926245964508948a267385417f81ad1a4f1d0c6934e15835a0bfc3378e1511831c6c3ab86ed0dd6255446087a10c0d3bf638d8eb49c2b0bfc33781ad1126263c17f866f035a037c1708efd07b20f441e283d70236)) (q (ReplayFast.packedGroup 6 0x32540ed820518de10fc6bf842b085e11ac214821323760df443a8dcd1c0a20a43f28887172a2e7c70d8ae706c214a4193827f09d20e9c4de81950eed381643a91f5078a30ec78783a6957f0924294437da3761aac01c80df157e373c0308dcd0a522b7c56e8ae11c3632ec545898706fa05440a2857f0fd2242c7028c49053a43bc194838906c220746f451bb931a26c44d9899b0cf61dda55fc0df026232bc0c4837d131a26cc4cd877686fb13942948adf15ba2b8470d8cbb15160e341c7832906560b2c6e8882f1d1e0df413f86d486fb1fa403d91a884271aac06f883323e2084c4dd91ba842720cc8f891f50072266c427884909ce214c2948fa315be2b840308dcd1c362a2c4c3857f1ba21fa4417890913f21e0c4ad821306fa0d5418542139c360d6c14e829b13fe35741098abea3eb21d41e283aea3e320cc41489b10fca47c48fa88451ba23e8c70d8dcf192147d641488750762306c8f9c327172a386c1b051f193621ec44848bc3196a306a8f7c3d51129434e421884102e924362848e81098224341448165050a434a8f6c43704c118d60b28cf9075e0e9c405834d094e0334133819f0c6a184c3c28350a3d70a1426051e99016129a8f3c509078214ea486c7451d02255c2608509121a10b40ec853b05020f028f2d19b16723ea654190c6921b3a044ab91e5097614241348dc50e221bd43ba890d1f5147961dd8d46921b05d426084bf02ca03cc09889571d0212bc2848c7d030a2f645ce8fc917fe348c1ca843d121a25527d4c9570a1226dc64d8c7107323ea28f1c18506220c3c021813721de10844658976a3c31c443ba51df837e07d47b38dcca3bb05ac00751db826206128ecc8230fb622228ebc835102e22128e7c4390f8e21e28e6c91f04cd470e340891f0ee946fe3a28774a3672f645ce8882a34727cc519516780ca01c46235147874e38cc7b944a781ae129a89bc0bf13fd36563f18d94a20f10fc23e87e912113a8e3f480810b4528a63948b3892a728a40c24239847227944a94e2b873e0c7a42fc6bb188908e60d689d30e4612f44e98239131a38ac0d688310e460f0c44b883310be331413e872d01ee14248838509047a3a8c89b85591ecf05ac7b351078df21aac3af86e30dd2441c09882669c570f0c7154239852608e2337c16d236508e60d689d30cde0a3c11c466f8e4612f211cc1ad13a61c8c337885302861cb44c686f9106209f407b91070ebe1aac29b8238a28303248ba8009025108e611c8b72a26f1b8c133510796ba2d9c5b08c55147e2cac2ff81850c5a14f488350d9879e225a851c1d700c12a365468bc2a13701cc14e90a3030937f63af8dfd1da9314e6298abaa07b3d4c8d4495d92ba251a629caf10aa108e611c821d148a082a337c66f179714e444b49679796213c42489f921362f2c427884913f2259c3af8b5d16be386c5158ea71ab92f2e5b884ed09e62aec623832b17961d7c5ae8b671c36284c6294e6f85f20e2a5e5c96b12ca251c5f18bdd154a261c86c835e96e33a3c5548aab155e386c652898714562d8c75389471aba1d7c4928b708cdf06b44e9888d10ae080c13e828f0cdd2e2629e85b88cdf1c8c25e8bcb0cde2e225e5c74f08fa02a41928bcb057216cc73e864511212e2607b874f0e461e3437c8b89047a32cc0c280630b6e191425c8e7d04cd32ce4188833146e28d470d8c5519763a9475385ff16de34cc29e85af0c8a099c26b838f071a0b2c60ec32d0f052e2607b87231066263437c86ab0dd228a40c2806300ce01cc5c484d71777423c74e4b89906220cc4c68e8f15522aac5578e1b18aa32944c38b631d4a3a9c2ff85fb0ebe14f439485b30c8a098c0e48a2b157635746ef8c47128e17045b8c95d13f21f4c4804a2b88920b1c4658a2a945320c451b8a351476386c62a8ca519762d847528ea70bfe2dbc3af8abb0e522ce46ef854b128e2594747466f8e9e19ba448c6e904cd19be0988723047a14b413345d3884e174c35d8449058e232c6ba8a2b17d5196635788c90e521aa45f78976884f174c22482c71196109c5148a2b151a2eec5f58f530fa630722e9c8311bc62f8c55283651d4e43ba2adc6d31fb10b8622c8310835b2dc42ad81ad13aa46fa0d6c1ad0ab619bc5b88e6e835b0b8444883d70ba61fa41ec845b078a0f442ad866f035a26344e389cb09ce14a456f8ae1130e43945b8860d0c2216ec29e912b105a196442991670161174e2ad866f035a174c5b8911117121d5c37586ef0c1209142ab903c97130b8444883d90ab619bc2e98b71050644422e9c2e111220f641eb845b078a0f442ad866f035a263444689c71396139c2948adf15ba32ec6958be50ba61c7430686110b76451c29e8557225620b45c4885319661ce47b18977208a18bc4648d548ba70b8444883d916e20a0c2e94b899f462e222e9c55b0cde06b430680a50daa174c66448918ab619bc8e18891226d44f640d8ea706c20cac8d148918cb22dc48e1855b0cde06b417089c71396183430891cf239a45041df83cb04f626342dd853d051a214c2738143227a14a456f8add15c244ac65d8d2b130e0e343158629065622442c9916691232b7469586290ad22b8c51d91d70fba1f444488184a27b446c89e803501aa05e47e08057184145068e68659239e156c33781ad16e2184429e860d0b76) (ReplayFast.packedGroup 6 0x18c8088fc724ae1994338882924b22e7c509925da4b60f04285853aa4b7453c0a8884507154966444898913463e261e08f88a4af1ddc388882713463224929cfaf24a9404633d83d90a760684219805520dd3f1e040806f00f648b49268b951726386c92788410e720dc4929870f0eae3f1c3769255104e255430387a120214956040806f00f60d941ae80df229e0f047d352539052494c85c84c0a4a720a44cb8365140e03ac928c7071889493e75a8f851f061c4c41390b8a49b265c4448d131052209c77e522d8cca48b47d78d12a4970f3425b9242a45b19c491688290782392485cc0ff06c90906041808102020c1c1808063087e082c12081bf038642e492183c107b20f3492386650ce249264229245905203fc9198882a45b210c27b86650ce20544414922ca487491429d50b9810602040808063087e082c120802b038606fc0e4830705f60c04037807b127a255c47489dd0892115492190b91f4e199433887391a2620943868b95172632941b88de2a487076473e874507e608b42458267157604c40b2816721a6311c6898b9f14260e2c1958d688483020c040810100c610fc1058241195e103c0eb800f03b239f41f9822924831d1413342418102040421f83070602490412083f508aa27749219247a4721dea921c9dd0cf619943389243248b10cc68252438a760f041e688451052220c5ca8e1b06ca03fc646843b197d4906041810100c610fc1058419081e0fcc0e384aca45b220c68b838e8483020c031843f0416103c12050b987820f348a7884309ee209c85c835c8483020c0808063245a1c4c9178241098148be3a188e90ee90906041806300f601bc0408307020248b421f820b0482264464681db1ba6003c91780b3104a311c4ff8c89159a2aec5ca8b93172e118449384ef194a2f944c38949129a23ec47888a31eae1cdc3434241810219ec1ec893d1f4e09043bd522d887e071c10550b9a1720e221b8c6b30aca23245674101860e0bec21f844108b611341b881010106018c36b820b010248fc207922ca47f1b5c33d89d5246248e63718778a45b020c03186d70416071c0158081041201bc03d922d2472199413886d70e8a07641f9848b1576311c07485bf247a47864e791e0a47b26ac3868825111217ec91dcb21173948e691686d7033604c491b89ab104a22245cf8a1304e21d1467481650ef221144e1920b071d48de4e792358e223a1a916c6d70ce209c4908c70f2235482e27484e702c947fe4e7871b1d0d04060418081087e0dc4031845b0dae082410581c1037e01ec0378441089a1c4c918922d23fe0c1c18092110201089e11282272415484606f811b02324844414923385ce2e52918c67b13aa1dea080c6d7245e1c4c9168100a45f1c4c33890dd0ee5040608092299052209426441018dae22245ca8b931c3631546528be524521324640843b03b6003c0598c47199a27fc4f58ba915762c5c51784db020232fc4e18927129a252438388b51a161dfc2a087370bf225d442085caa45b26344cf922b8e861dd2914c82906ca03ac6238abb09160fcc266843b241f273c65f4371889a11041838301010201bc03d808300c610fc13f8371136a0a2c1109229245631bc0ec81d71ba6091461e8c810df2483c60d8b951c363294913c36506ba25340759226a457018c041807b00de088404081c1037e47fc6578dcd22c2354433e819b03420f7408c522980c6020c03d806f08821134145827f04420dc44da830705f6020438b811b1ef609140e081bf195e149c91288410e5a221c5cf8b9314262f944ba91ff1b9a35441c783890292489e2498c42a3ff07640eb91fea44b1d448308266a44707648bb5221876e338a776c1091dd9487e0eb8255001e04540cc437184fe113422082fb06020204037807b0106018c1458370a41b05946718dcd02120454846510182ce099a2f9c2bd069d0dc621f85f3044248341b891010e321b8c90c8527243e0f440cc8caf037e31bc90ec1d91901440621f822106e248748808527243d44061e88119048a44040cc521f935a06b4418914f06ba2a6c5518cbb16c60e241c3875f0e4a188c90c866719d1487611090870992486c4d087250e9e1d7c5b38a1309ce48721b8c3c502ca338c6e981d71b820dc290ec853229e0e222f9c1ad0df21c0c3808221210e486c3a781950df213240d68245037e30f465781d9033237341e284d710a6453c2f98388a437486412281bf187a32bc0ec8262a433374c08991b0a29f0ca48a75217870e17ce5548e1b06b617cc1ae521591722552909c11b0b9a196c306520d8d5a4832908c11b18360462907c717104a1c62906c6ab0d7208241058687038206fc4ff8d330166122c905c00f03b60fca904c43311be076c6e99207a40e1b9c3718c9aa40f091437a86ef193548164a6920395422f7a900c7310e5e21828ffc1c1037e0fcc007848b0166310a651c6f917f2328a8fecc9502b2046c8ff9061038247f28ffc21d1b9a07cc8fec7171a0d47ee34886869fab19c4702c9bd0eed084e40185cb1faa0cea0cacc3d047608fc2608719032a084c702827b03b147e63318a84a3ef1f8c60d51f1905222128ddc935193538166378ab9052609ec1bec74504c5084e216842904f637141498744832b30f420c84c9098208fc11d84b501be041c0898dd30236))) (q (q (ReplayFast.packedGroup 6 0x9cc0b350898336037c7d98233041a09cc73e9088a45b2e7c5098b951c360e2c098819b01be0d6a8c4c4f91f8e0204080843f1c9242c41e683c1159a0904041830705f60c04037807b08921b1422a89af229e40448c48887172a2e7c5ce8e1b14262d8c1ae838907161d7c41384d702620924392918aa023208c80891d8a313210c8a789af1f7a311c073835b15462d8c3af82730e4a059c286918895b33f1c0408101087e392485883cd07822b341208307060201bc03d88290e0603fc9228ad9172a32244d78acd04820204080843f1c9242c41e6882900f601bc18083c11f8e1c0c07f8307248a2b645ca8c891352210c41984f91f412b664148e1b18aa0d7c2ff832b0a82311c7de48d787da10cc72944f980f601bc180830704822b340408101087e392485883cd1f8e499c1e0808300c63a0492484f903363b3c0ed8fb289f304c403d806f06020c1c1208acd0102040421f8e4921620f347e392671d0210641e0884505f648b44438883133a26bc40b882315b20cac27c8c47071e2edc6268aab155e159c59688d695b30e2c5548aab155e386c596835b01ce311c5db8c4d0ace235e59f862d0d46235a27cc07b00de0c041838241159a0204080843f1c9242c41e68fc724ce3a044ce841907820cac1948c4715b209cc27c522d8202020421f8e4921620f0456688451f8e0f3412082fb00de01ec5cf8b93142634ac1c7838b06560ca41968273188e2b6420c84f90e5a3f4c3154fc78102040421f8e4921620f341e08acd0482020c18382fb060201bc03d8063249a046c0cd926302623f1c4228887172a2e7c70d8ca514260e3c1c5841b0656453c4f583fb145e48b27e3c13102363dec7d18163037e31bc83784c1087610cc4138889240e2e7c4218fc6a49b0204080843f1c9242c41e683c124b62b3278dcdd303ae3702724c081020210fc9268f1b0782392278dd24d087e02040808f1b24962b341208307060201bc03d926b24b6196a938c5bb01b949be05e8731000e28c40aa526d87f6254292dc82904820404180806f00f6130464689a9083232245ca8e1b194a496a935d24b0cfa498c92f8b951c361304413836506ba49a61958d48a4c726a4260524d887e020408080831e36492c5668241060e0c04037807b24c6196c92692678e0a209c4d48889172a2e4c70d8ca517ca0d941ae8951129a039c1fd88010926311c5e98a9715760cec20d841f108a2b244985263887e02040808f1b24962b341208301105203fc93189a924663222931c10101063c6c8c082730481496629f8ccea49b3a0413981d89e37020421f806301060bec183810104822b3478d818f18de14ac207924d191a0fcc24e82731b994936031843f010602040808c6f081e0bec1838241159a3c6c295818f079a0f04180806f00f6106492c924d135e26a446f84c1126a10f40e3898300121f0c177524d860e02049268e1b172a497e44488871052211432d524d8832020c0408101087e018c10486ab18de0904183830100de01ec926865b1052496c6538c88a49b21144438b93173a34ac5b1924d098208dc4138dcd06ba1cbc0a8832b0c5a4976805875ea4b720a41b2835d01fe453c26083fb0e02254292cc99d1086221c5ca8b9f1c363294509925909ee098292cc843133a0e3c1c480bd229e27ac1fd8a2f245a49361398260a45b1304413836512a21c040814f1b98de14ec767840f09ae12640cc850107e604c44ce85031086345e1c78d17110d2b3612080830102040417d830100de01ec031843f035a0f6429d84d7093242c43338acd18de0824767840f0d5606642808e7d07e604c4398850310a6404c1c78f1b155e13045b1870113261d7a566c43f00c60724925924307ea103c25d84b904161c1441880ff0d560d9454f8aa3164217ec2ff8d671da616fc2c68727188e2b44566841f119a1182858c083010214ec0318fa703423b3c921843304b60154207906e9d9f31bc207802b038e08fa120c0830102040418382fb0602018c21f824118de082436b844908aa3b3c33d83d91f4e00ac78d823e9d9f018c041808118de082493186d7245a0f347678d3d198612f48588f1b0cca00ac8098198a45b020c031808118de082493186d700de01ec92686650ce220a492c8b95173e386c509922d24ba496a916c671105248b492dd1e724af453c1ae524f89ae3a72926c08324c61b5c040806f00f6495c926925f172a2e7c1e08e1b1426453c421924f07160e2492d813109ae49963a28268a4c7020c36b808100de01ec4c6893d0ede255c47490b1104e497c1e08ccb24c3453c808525fa1620204037807b00c63e9c0d0802b10ea3e8c657925b1a2e344a858c0830102018c1e68ee71f4e06847c88d13108204540988b9f10ea3f1e50990b08483020c0408101060e0bec1808063087e090436b844908aa3f1c4c6893d0ede255c474925f079a3e9c0d081150212474a92fc08100de01ec413925f24c20f04665914f108613dc5cf8a130711498604080631f4e068402a81e11d96374a92fc08100c6497c0b283c10341497e421925311013f1e04181f70dae0204031924b1f8e479c92f867b07b214ec12d81a0a4bf01ec037914f01061d1436b808124be1d5c92b8711249a209c808525fa29e199433888451052220c808cb951c360d727e3c0810106492c0e4806f00f6) (ReplayFast.packedGroup 6 0x1fa436289c907b206b47a381011e421c044d28831191a1d7c07f8b5d160e31540378ed2a4030f64398872f240227248c4478184f240441ec8781118e49123c0c27907b21e04922c9c91e4248b61398c8c8f0309e480883d90f021b1405286790342068c13987eb8d8a19e46e980591bb91e068088999035a1e045ad827309821ece380875e8f0340444cc827917ca1e044e98f89109e43ea3c0d011133206b4380875f17ca40444cc827907b22d845af8a0d130e1e0433387eb12ee1eac42787b302d2068403185a101491fae33383d909ae13dc0b488651e2a0eb40668f168f032f946958999109a25dc27a84ef0f0224046ef8571159e094431647818f021df43e987d10fd630a433c862d02620682913c667112d46263338898a173199c675501184e64042858c47f215e3a02844c82b10321e0a808c1ad07b2403c18389d71d5a3ac42608279090212f46468831086a32fc35590109d27248c749501193261cbc3af8b5d194a254444f8918a01f1c0438184c09f8f120450a820b009e10cc0f04fad890214ea183c3d9060d3e9e0a88e8e9f4313bc55d492da032330a183c667201d090636b8cbe842319ec8154101879e272469e40bb887e018c041807b00de02041808101048208444c68307035a274c1ec89c913ae1c0422486c508aa13e43af8b5d16c22d6c52e8e1b18aa32945958be51f4224b43338fa7097a02ec493894b11e225cc2778acd244102ee6698d5d148233342df80e90bee14fc2c681bb0c4e02ec1194fa79062489a496c08100c624b27d0c1ad0b8a24fc56cc6671dcd24fe42991ad1aba33340a485bf0c551716418925689f31cc439686670837059c0d04307842226341208101060e0bec180808100de01ec27c893f08360f3492f8b95173e2e4c70d8ca514262f942e289bf138a209c224845524ad17164c688430b8a2b6422a914f07120e2c2768d5d199a052405a8fa70cb52b664c688430b8a27447d0882706ba453c195926d13d61c143808cd4883724fc108898d04820204080830705f601ec0318ad9033204c47e388871a2e2e7c5c98b9d142634ac5b1838b083627444e284f702ce1cb4315862d018a164492e441b927e0bec7e38063010602040808ad9033204c41208211131a0c1c4438b9f14260e2c68b841b087e13e4037807b0d8a11548a78fac9f8f10fc031808301020c1c08082410422263449f8ad9033213e4180806f00f6210c42289bf138a196c22486c508aa20947d6926111113eb64c684bf097a35a43828fad16c232d44438889108a209432d4fad931a09cc3af816703b21cb410486db13892b6649f84f904222634041808102020c1c1808063087e2b627d3c82906bd3e864e88e49904e0d9256cc0df1d9e2b3492f8b951c360d9441488271f66076c7404acd959a35a249fc4f904220904041808102020c1c180806f00f6018c21f83c1127e2b6491085090212483490f8ece95b3020c040810100f601bc18083070482084427c893f20312b3608a81091d9e076c007493f87822634031843f127e285c33e882902d222240cc8b9501be0b9a50bc3c10236196c0cc8ce3026221d439781bf04161aac26088270db622247588b9517262e744208e1b1a562d8c316862b06ca1d7c05c900a927f263449f8887172a386c50b865b24ce09cc4864a17905242e249fc3c1131a018c4198a170cb605a449f8198942f499c42089be927f062406f83c1105222245ca8e1b06be0c9c1398f7289f30904040810100c613e41e0892d9f4e06840b2887504e6044a27cc2410106020408084f9079a3e447d38273023113e6108898d02020c1c18084f9137e2714413844908aa494c44444f984222634120808102020c1c17d806f00f6018c4218887172a2e7c5c98e1b14262f942e284f913a211548a78389071613b4098819b01be24fa27cc07b00de020417d8241042226344218307110e2e7c5098b9317ca171427c8b95194a386c1808827125a49b41ae83650e0249a2496c101060249522e2c41b083e2dbc1c48ac924de25da27cc241042226341838843110e2e4c5f28b9f14262e5470d810105f60c04040806f00f6020c03185c513a2112422a914f0712135c27c45c5910e2e546528e1b00c61c144139267129a4914810835d0926422227cc843131a27442248455229e40441c4835d071613dc2768817105204c4699819b17aa1e0c7d9892f118e075c4b7872504d10846120808102020c1c17d830100de01ec031843f159a392485883c1079a3f1c7d087050dfe08444ce8843110e46245c9832b06520cb45f28c47199a2f4c685892f0e5225bc20f88d304623ec44118c4c842309047e38fa10e0a2b6427c8081020210fc72490b1079a0f04566830705f60c04037807b00c63a0420c8fad08aa26bc8a79011231220fc41c8fbd13f22c546238bd11aba1714073892d04220d6c54d8a17070a28b28c4d22d110d3e8627c8fc70102040421f8e4921620f341e08acd04820c1c18080632312496c41988431f42209c4d48889172a386c1b280df04e633a292dd18915b213e4566824102020c1c92d8887133a26a47d6c7151f59496e0408ad90482018c041807b00de0bec0808e49087e42c41e08fc709f20f34180922d06560ca4844c0071462311c5cf8a1321122aec20d838f04e60552844cb9514ba0fd41fc9089249b)) (q (ReplayFast.packedGroup 6 0x129625286f6a1b3197c943874f111a376c14490738a5a397a717c701106217fa31ed287057e197c007857f20e622349588e2f20e61bcc31e9287057e003c14791aea0e7197c15f9295001d3fb6052841a913b374c0cf45a58342497414280a48473197c2d28fed0cbe169467592c3127a4a1c11c828f1de5215e07a84bc8473197c2d28ceb258624f494390d910ae227483982bf1dce1d3c11c92c9001e15fc0eb81711a3e4b2e3798262a59305b42ed822b0dee099c27f893aa5871694961865f1bb63b9c36a82870c814b1e0078a450afe16da961c5a50cbe0a0c146925ca56b3e8c958cbe7034141ce32f85a519d6275c6ed89d49b1f05c46c74e5f82da36da2d2c3cf07a20a4c1e785a507a20a1c36a865f0c831d0482445d9923e1de22d2c3cf051a0f421b7c8c90d4a25da15fc2bf0bb20dbc2d28289022917ce43292b08b4b0afc1b785d90cbe17cc14483d086df397c15f800b0012197c08685f30c8229140df85a506de00da2d2c1bf001629142d28f6999063202320c2bf0cbe002408685f307a20a3c2ec45f38016225c432820310ae17ca2acc6410c8a474a15fc5d9256a197c96183db057e397c2ac86451ed1156695a865f25860f6c15f80090ab241cc0ca51d384c610cc13350738e9e08845b8c26304ce281621981de8ab3197c95a92c307b60afc38c90730cbe176495a92c3051e0f6e004809b1ba633a215fc2bf0bb24b0c95a828f0e9e0f6c74e81d9052632321edc28f052614b47b642bf8bb228148e985d907b60afc355828f0ab1224e6858aef0aa1156695a800b148a06fc6418c8c857f474c1ed82bf0cbe14e444942bfa58617640d6920123a61d3c95a8e5f0ac620cc43082030c8a15641ed801116e21e9c15f8e7d21212dc63c683db01ee20c4380889f0442098c13381c909ae39f41fa88bd0cb22dc409d81350302109a8e9c5d91cbe15f400580091aae474c43282030576449c96383d6a3a7197c2ec92b50012474c6e992c7112d474e32f85d925864b148e992c785260f52962c3d718494b0e94385d8a5832ce45e952bf87b2068295dd0211d4e086a95ad2b50136176432f828b25710b9e14c82e6a57304041ec841a9ed33da444952b585121762900c98d13264802959cba92519176632f800b0bb2080c2ac8cc91cbe191400492b30136066c0d08dd305060f62959c65f00161764101855925723322824c7130ee5332652286d50b71176632f92b30bb2332432f800b0012412452285b9006600bc88582871edd430686085caa5630ee444b5049851a17627b7c7131edd340e10d855115da29522ecccc90cbe397c2be8009013616e42ac80330f1617643a08d030ef2442c49e85d904ee340a664c6d51cbe16a432f8009112624f4824828304ee374c0b38cc8a093197c44986d5051a24f272fc65f0b5e4ad472f86d30e824aec32485d90f1615642d9802720924ac295dce5f0cbe16bc36a82030ab216cc04d92b9851a24f41408f809cbf197c72f82030ab216cc04f828f013548564e692149cbf197c95d92b91cbd4af601980250b654aee32f92bb0b660a3c04f52bb8cbe4af432492b50ab217643c552b781ee132295ad2bb0cbe4adc2d9885d256a00bc01992bf0e9e192437286f30512091295fd28725694aee95a92bb257b4a1c3a752bb8cbe217495a865125734a1c0b352b58cbe21742d786d50e82194495992b504ee059a95ac6d50cbe217495a4fc5877e3f1295bc85d0cbe027c04d828f256b0a34959c93d11254ac64e58892a55f263444945af8b6e00a42d752ad930e2b82955c2c906154aa60048dd31ebd4a9e3568686a54b374c0cd4cfb956a33ea951c6b90d5a280c649879725432c3c5d7529f8a7e15044fb529d9b623fea94dc06f1e494a66312862b008a15e294bc8b7231a29ec5d052958afe397a339c0a50afe442c6e98672a5273e8c0cd529196724a3e5e98930a51b3a9462488b4a517037c0cd5289957643bc62380fd06c92b661e88ad8a50f09fc93a528581ca311a941c8a512153be66d785ff0bf614fc2a18d750ff63be2940c47d212949fe67c8322a4fb03dc25e527b93920f5479152799f9a323266cc0c10922336293bc29f105e0d7a93ac27d02013e8627a8fa08da32b0436852738a86168a937c413038d1e963d28560a4d710e443c52698bf60d84109c0c504252dde5bb8cbea4cf218444a43f987f22cc2900c8610cbe224a8e9c65f112d33461ec8cd0820309cc0804e93841a3a4a808c3d90d561b2436280a50cf21fae0d187818342119e1058209019200ac8e941b192ea25dc6ba8927119614fc69981b10d3104060d6901124021e04080899908ce274c38083d90fd61d7c5ae8ca524a92d1649288191689498e8448783124a2d162de8847168949860d0819f011e374a92ecc131ba6023c0b181a0a4b721246ba5255991a12f420c9253906230fa922c19f020e3c5a83bc15d1f46044c80647eb8d921faa61fcd6b129a41dc4a8446787b230fc29d8c8d04f2119a61fc1ad07b2404480781012402135c2608c8d097a10642818831208e30fc675518993322d745ad8ca517ca25446f58976987f266433c86670d8a05443af916b187d411e419885323111fae36280a50cf2068c3f581a08203411c33383d9139233449008781202209e40808c2908fa14ec192840d0a01411e1ec90468203) (ReplayFast.packedGroup 6 0x414299ec7250e6e1dcc6af86ab0b414ce613e826f0e3a13dc09f884325f2265c3f18887173e284c1c68b97130e2e4c6958d1704f61e3c03493392676195c7c284bd06560ca41968c47189a231c98d82d50e4a1cdc6ef87730d56240299dca1d018a200c7e95339810201a427b813f10864be44cb87e3110e2e7c509838d172e261c5c98d2b1a2e09ec137878f04fa1dfc99c8a1d018a3f4a99cc77d0cae3e1445084bd06564144465841d12054cde4ab8f80a66b1f5c4118880a667195c38e92daa6630b241638de9188e33346ae8a9708aa0ce487b882315162e5c440532f8e724c6a996c92f12e14cae3dc8908a5f309d497c53298e4a1ce4993c6570ead4c9656a92eea64719d42d08ad515ee15ea97cc26f04fa1c4c97c531f8a8217d298ec48104154be613e84f7263a210c13d89910dae277424084bd0eea32fc4138725118a4be298ec27b09811e3e137827b0f1e3e2e4c884c08f1f4c7c3928f8b04f609bc13a827d09ee04fc991878f10864c84001931d2222255c4ee9311172a2e7c5c98a3f14262f940c2838d071e25d44bb91ad01de006400b931b100237ac19c8a93130a207c3eb879ea62344444ee8957110e22147ee87e5104a049423e80a9229a4c4402e8208a64704fc421827d04ea3e2c990931f0e4a09ec13784f72646221c3f189dd090232fc462897717e228fc0c280ef09794c8e98f87251f16000c42184f7027e2e545cf8b93147e284c5f28185071a0e3c4ba897701de006400b931b1002124c212931306722a4c1f589850fb2207c457879ea6431aac36b93250da94c7e7c5826f04ea09f4421813f263e4c8499186ab0dae4c963f18887173e2e5c51f8d31030a00647e15323827e210c13e826f1f164c7c13a9321263a09ec27b87730eea255c4ee87e3110e2e7c5c98b97147e2f94698818501e2006400b86571f862f6c39c86bf1ae94c7698e871ea64326344cb89910dae4c8298fc26f04ea09f436a931f131a2644990c71f0ee94c7e13e82750daa3e2c13d826f108604fc3c787790ee6255c98ec71d104a03c4817c8851bcb37940c2478f9f16000413e884309ee04fc334865d01e21ce45928185160a16f451a8bd919762f945ce838f12ee221c442931b0d4e1e3c6aa4f8b84f609bc13a800104fa210c27b813f00c6060c0398075002a11f436a82091f164c7432e902f263e1dd437c871f104a264491dc885247617fa98fc739131a255c4ee8825110a2e545c98c551a562f942ff915312ee1c1c6bd502f827e09f413a826f04f6060c00a80750daa018c039847d04123e2c98e8c0900221d9c92183c7205e265c7088cbf1cc2473c190502f827e09f4001827504de09ec031807300ea00547c5847d0daa30241048183263a1d9c92183c71052197439c81c90002210c27b8885173e2e4c5328a131a562f94129838f1be2454c4bb821926361a9c817531d8392210c27b9247131a255c4ee8825110a2e545cf8b9318aa29945098be50bfe0e3437c87070ee61c941298977119233627c5c6d508fa082438e86690ef61dcc3a085b705d301740f0858505d21e1429c8f8aa6371ebc3dc888712ee4c665f28b92a62f2cb43165315918a262a989c26f09914c362b485672149133e7e683f2867b0dd419e84ce943b2104986455b8cd2270c387855a811327ac50e8088a623184430685570baa003a987c4db09c23572986c7391c814c2e3878610a6131f8c87f470b8e162ce2983c44b08ae2aea982c5691b514c0e40f8de317be32d43eb89a310fd4c063c189271a6534a64518d28a5ff1cd42b28da8a5fb337c2cf52fb856a230a97cd2f712ed4bd697a8bdea5ef2fb497accb51109371e80f8dc6a5e702a487f86d5086e0822978ca951ab94bbe53e82dca5db268c3f18d40a5d70b1418d4b9997322f7a974c70f222d4b9e59c92e5976e236a971c813106a2202970cb911a154b7e5458987061e463448152dd8e1e1dca96dc7410ee54b662cf85a125af1a2c2a94e6d8da619a44ee8e6ca59b2b4c6f48a6f25994b563878774a5a71f946ef8902a5a3379444452cf9206228c36647fd870e0e3c3fe8338a24706b4421884511d23e0a7a7c81322451fe67e88f4e8fe31fc43fc52cd861e0c341fb82aea5931f6c40f8888a58712cc1f952b1828204fc439520581e612fa48bc8b9122d480653a8d5c9abf1eec0248d5ea35f06b43f18d0b16722bbc6668bb70aa615bc3cc8c188b9f19542e7864ea2a7210439c862c8d2f1a5c00e8b30a1b3116c22c86d6a09b208c8a94d0995822d2c3674cb38e961dd25e5c5672099259e08b866d1705257635187b113ed196603185a117cd174e4d286af0ebd16965e18bdf12ba2402213c927240a3a9a11cc5a5057e09f4144828f05263d647b682390e9e1bcc2958266847309f432f82bf1eb2169411c8289051e0a4c2609201035a20c43808f6d01ee1d3c110826304ce193c68f81c903ae076426b852f0a1a39f4419820310ba158c007887907ea07043c680b30ba61aac36c8659084e01cc033818113fe259c4a9c8a30d0d109e38080f7084e254a2e9c8330e020a3c13e80f7197e082c32c8063084e32cc0c244278e0203dc09d85d30eb6109a502c9311a124aea31ec66f140a397a2d2c2bf250e3d6432f863d001a2f2c2d283d905220a2c05292a497970afc9438f590c7a197c14990d91795))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d440d8361227a0cac2b38fd30c51458e09f826f04f6043c88986ab04fa09d436b88e90e261ddc0a084bd0982323420c8f211b0a06b44d187e3104e22245cf8a3f172e34c44c38eaf1c9a21140c28fc31b62168497f932101c615a48d7800711462ebc60c4eaf835a1f8c040929b1d4606146d885a10032038c2b28007235e2ebc46d93109b0b1a0407b8831078649ec0408185146e28e470d8d311b62374209fc27d04f623a413a826f22261c4c3bb86d70d56043c3318f830fc6458c7578e4d1aca04fc07b9277172a2e7c5cb8e1b147e261c0c2806900ea13046468361134610648a78d85250549de8b192769d5f09bc13d827d11d209d488987130eee198c7c19163021e1b5c3f18eaf24ef22248f1c9a30981458e41284c09d5f09f413d88e904ea09bc88987130eee198c08780810dae1f8c7c187430d562e7c5cb8a3f1a6216842b18eaf22c64ac499c5163a2c62562757c26f04f63aba8b1c6f124fa476c329511384f609f413793549c83268c44442e9a5a20612087c27b021e09f413a826f0daa4d52087c27b04de09d413e85a5269e4bcc1748f811dbe0504420810f087e34fc240848b132e1f947e48b95173e2e4c70d8a3f152234ac5f28a1d22a6390433491129c831ce40a085a501ee4d7472085bf23c64d5c0338c4717a62a5c497833b12de49dc8b1410f84fa09ec2d2934f04de09d408792f305d23e04420873902823b7c36a8209041606fc923866909823234412899103b610ec442800f197e2e545cf8b930166386c51f8d2b17ca4d5c8a952f3877611f49798c8c85d30ba413e827b0b4a4d3c13a826f13ba476442087390282255c4c68fc9172a2e7c5c98e1b147e34ac5f28a1d22a616fc9ab84bca6bf001c6238af7189a15e445088c90d3a24029aec0f100e606129abc0f7030a3a940398067000e311c57b8fa1267e25dc463857885d309f433482750daa043c2db827d04ea1b54137827b021e16944ee91d902824d3c2b191531a562e4c7e4847d05d208229a7c93d269d3e6e3dd80491aa9043e13e826f0e2609d45228f9b0cd2043c2ea860c9f3709bc13d827d0e2609d493e86d5267605049178063097a1304418818517b22e749ad8f9b26ae4d629adc98d127a4d6642088849f3709f413a86d504f609bc9a78f9b26a94d5e36a899126ab1c4c91751d98daa4cea8ebc88923ae47643e78c4ca6a717e42fd86910aa1390639c88470b7a39029a8c29f105e0d929a7c3c3269b276467549ef853a150c4f7534b8d2a1542878c5430a7e3a3c59c90f09e73114c15183108b4b3ce47cd85a5035a04fc13e826f04f624f49a48739097a214c04080f7030a2c1451b8a350ace386c65d8b6f268b13044188dd09e733e6c2d2934500c601fc13e826f04f624f41ea847d1e720c8a98bd317155d4d263318eb6a68b09bc9a250f1909243c23facb1516721c2429f85ff0bee1fd42e553478a8220bc2fc510585520ffc88253458b4a06b409f827d04ea09ec49e83d508fa12f479c84c101ee20c40c28a371c360d949a1c29906391ebe3d787bb0b3d4d06018831a981f1d04607532f93b24b3a989c70d10622532929c70d24a53e6e1378f9aa6231a543458900a5f32f544974f9b84fa3e6a967c93d07aa33aa7cdc5a513b209d413d86d5127a3aca66cc7132221169666c826f25f2265c13e88430b4a4b3c32e86691f3648a444252cf8b4a09f413a8cd90daa09ec13792f9132e210c3c78f9b110a4c4438f88250e393e6e42184f7027e2e7c5c98a131a560e3c02491528f1f1b5432045a584fa09d466c86d504f609bc97c8997108613dc09f85a501661e3c4438b95173e2e4c62a8a131a560e3406280b7143a197499b92db1baf1be438e87a5904a17ea3c7ca450daa1f9423e90bb0412002402e805b229a16d419087a50cd1169697c89970f1e210c27b813f188e16941c78d1719761f2c3eb8b93189a22147cd8813262516963c78c4704f609d497c8997108613dc09f82c5265e16943f287d7261231341e3832d1bae475a2d2c78f265e27fc5a78aff19b209ec137827525f2265c13e884309ee04fc4438b95173e2e4c5cb8cb5194a29945098d2b17ca261c1c6933f0af2454c99b85a511961074967933c8b4b13dc42192f9132e4cfc3c785a520a14cfe464873712ed16963c78007149227cc52a89ff15fe3334623827d04ea336436a827b04de4be44cb884309ee04fc0ea857922a6197499b85a5235a086412945a5952e265c39287731a161be438e88a3104a251c2d2880109261a2c6268bcd06714cbe13e827519b21b5413792f9132e210c27b932f267719743204cd984f609bc97c89970f1e210c27b813f0fc6345c4438b95173e2e5c62a8a131a62261c1c68cd92676060c0348081267e4d04666934320a24c6c39b8d0b18d21afc2cd5343883a4cf45c786bf1a154d0619584bca67f1f8c4cb87bb0b1a164499e905105ba031419b8a010bf220843c1533d91961074484533b99b204fc42192f9132e1f8c4438b9f147e09ec1379339a4fa061266cc4f7027e210c97c89970fc6221c5cf8a13071a2e4c6958a3f04de1e3c13e9339030a33648a985692675336627b8843132e1f8c4438b9f14260e3405b871d172e34c45c98be514ca345c32b933d12ee4c6c46588c9267e357c02385a104a61afc66c533f816e0414194832d2662) (ReplayFast.packedGroup 6 0x335e245891f0cae198c38680f5104a4dac133863126c21b9c3b689591322210c71d8b9514ba386c1438d632042335c1195361893e1bda3b4c06300fe4d849b69365123e1da4106822d0dd21bcc1f981d918de08240d281c70dae00cc01593750e1a03d40be937909964dc413453798eae20cc143893d0fc6221c9bbcb9514ba08ca9bac6570c111da6031807f26c24db448f876926e737149b8c2871cf91da6031807f26c24db43b4820b038e020403f8063041600c40eb81d9082648cc1798320a6d70a1c27f52338f860c823b4c06300fe4d840eb936f03b202049b693650826247c36b936b0e1e1b943b4817d01ea347c7ac937105e648cc10182bb064148ce419808100c648ca9b8c0f51066020403187c310ba48ce19087e3104a0a641599233110d4dbe3e08582a6d701fc0ec83f3123e4daa252c16d0bb61294133536d923e1c4c1108f6503b24dac1f94f6598de19bc13181bf1ec94dae24f84990dee18fc133536580fe4d940ec83f31bfe12ba9b4c78510ed4d9603f806326c231bc9b293691eb20a1c0df5369a6ca247c1319367850e08829b2c91f1cfa3e142658268a6c3247c040807f08d611f41f9936109964d9411684991b894d9648f81fd050e41229b0c07f010211f448f936126c712641335361850e087a209c91f00fe05d42098d5104d2099c0ec9329845a0fca209c07f0102018c23b8413081e31ba209c07f010211dc0ba891f00c6075c9b084130dae4d9400782b72652194c419886510e61f8c4cb9363172a221a9b1c91f02ea01fc031808103ae4d84209847726ca003c15b934f21224ca468f86570ca6219413386f50ede1da443581f718aa4d8c07a812b105200dc29e87a10bfe1c344aa536580fe018c040891f03ae4d8423b81750456099c206934fa6524d3c329441388ee05d4105933908264ca4329822b269e099a9b0c07f010211dc03193610bb64ce29b0c5bb00fe075c040847707ea05d448f80630dae176c2e686f3001e099c15b84d70a12146c994899b269e1944331936126c70ecc1925361810201a403a91f7105203dc5ca8b9f1c36315457393470a520d841b28445055a29bc9abc9eb065e334a9a7c3a3072e0c6a99cc20b0412070c84653298b060b94190505b9aa209a413381d920b54c460e08d5125e71d3c84852d1921224143eb8d4ea56349d49a745c3999a170c4fc527790f22472917c8c7119623242bd8af715fa001c55a8549189a20d449589749dff260c2858eff075e034c406834ca2c71e0c4658d32a22f0cec54c87829f7700ac0e34f9393a20eec7dd8f92a22704c41d34f218e8e1de276cc711245d3abe70183249b0b0eec76c4a1da4ea24f213ecba30da909be1f6826e84eb0a64192426f9e1a0c94209906e827f02a4192410f84fa09d4137827b021e04fc2d28d851d5e393423e898d127a27744ab88270fc622245ca8e1b143a3c8450e827b04fa04fc2d2826f1d5e393449e810f13ba1f8c6c2898d12ae209c863c889173e28fc5ca8e1b030a04c47abcc8d189f0eec2818cf9189e0e9a790c0630776323467c8ef986ca0a6418d4a1d84f609f409f85a504de3abc726893d021e27743f18d85131a255c4138889172e34c45c98d2b172a329406f80e3030605fc07b80ef1df2454c50e85650ad227fc7e986870ffe228c4a44ef98e3a195c32086ab1f86173429e86089d5f3614137827d1df23c847ab80f71d5e4cca7abc27b04fa3c8449e810f0fce36144c6826f0982209c4448b9317ca2e7c51f8b951c3614e409f85a5191a140c20c808106ca0d840c2832702620924099813904960eb4877883320713c86137827b191a10642608d85021e020409f85a504ea39fc1e187e71322209c4448b95173e2e4c70d8a3f17ca3c84826836506c2061414e8249026604e41258c4721de249c198897510763132790c27b027e169413782751cfe0f0c08787e71b0a13044c8882711122e4c5f28d2b173e2a446468419010209f4071817f01ee03bc38e8f83265221048a98a1d0ad24c340038c47061e0c3453e90c707ee1ffc7d089749df309bc13d8c8d083213046c2810f010204fc13a827d0d561b5c3f4898f0e263be407180f701de06b4413888917262e5c6958be51a623a8c2d08f211f064ca44208569143a433c5038ccd0d22342a790c6ab04ea043c13e86d71b0a3be407b81ad0fd209ec13784c1027e263c4138889172e34c4751853d01be1c4c3b78eaf222d3be613e827504f609bc260813f0dae263c08787e90d56169464685031b0a020477c893d0ede14e4413814117462e545cf8b93172e386c51f8be51a620d840c28ea30b420c9c0988249026604e42b183ad1df620cc99f8c689df309f413a827b04de130409f86d7131e043c3f486ab1b0a02042d28e7f0786209c0a088891f062e545cf8b93172e315451f8be51a62261c0c28ea3049204cc09c824b18d23be44648f569d5f3614077817f01c6043c13d827d13ba24f43f1808112ae209c5d18b9f152246845c98be51a56263409f85a50e7221048a98a1d0ad2001c6238a7d1f42431c3ff8974828305046f28d129b0b09ec13784bc827f04fc0a0827d04f623a413a826f22261c4c3bb86d70d56043c25e84c1191a10647908d85035a1f8c41389a311122e545cf8b93172e386c6528a3f1a5634c44c38eaf1c9a21148b1818300d2)) (q (ReplayFast.packedGroup 6 0x103c25c82730dae091a2e1c4810db20294105410182020fb42e1922d13b91e0620f830e8b8704047d6840f09723f1c13986d68203040450e89dd13a2170c41390188b87120408089c513a2277450e898d0f02238481d85c303462b34767938300aa134c1f881e08b8704044c68a1d13ba27444e2848126f61e04470903b0262210439885c3142e19f44428b9f172629945098d2b17ca18ac13985bb191a361c93f4e85886e0c8a50bc101131a28744ee89d1138a12043c088e120761b6410490ff086e46623aac43b1239170e080898d143a27744e889c509024dec3c088e1207604c442087550e6222145ca8b9f17262e746528a65142634ac5f28b6322a618ac13985bb191a12f42e186d90cda082c38082370486253449186f68b8716ec3988273026221043f3867d0ace15942b48d8710ea00440df8a1719060a7c35585c320121d7a6c3c7550e6213dc6c389750392248c12987171d0940ee09888410e62025c61480a5192a21d43f380b309ee148c68b8b9f17260b2c1638a131a562f9498d838d0c5640a4564880311b2172458a8bb691c304044e28a1d0f0221044ee848126f61cc44e8898d271222145cf8b931522284c5f28273191a12f492284190326066403180a5192a1f9c33e938b1b0e2384162830d061e0a6c2308acb20762ad2470c43d075e0e9c470880b0c25361e27b81511592361c1c7538f858a10f29c5c1f30e2e27a20c9c19327214e2661493888f03120408089c513ba1cc44e88a1d131a1e04614938b108622145ce8b6304e64e3c0cc9391a7063b3a9c7c16302ba41dc85d865b271b1aac3d9538b985205a49c4c1991d9e09cc9c1cc8d03b6374a3c0c10113ba1e044e2873113a228744c687e727064e24380901911122e545ce8e1b194a2d8c7a7894d04e61d7c4938c8d0d5a1ae420c8b3914062a5c14d8ea506ba02dc19d531b8e021f9c3988889172a2e7c5c98b9d194a2a445f28b63129a254498d875f10761ab435c92a3115e2c229c4c65b1e314e0e08089dd0f0227144e88a1d131a13dc4218523172a2e7c5c98b9d1c3632945488be516c609cc64684bd08324e0c9c4931b8e6225dc3f387010ebe254495186ad0d720ffc1fd8fab26360c2a9c1c73101be046c752870125461d7a3c0c4810db202943c0537b8a5a04023c0c6610f02304a8ccd19921fd40c60a88843110a2e7c5c98a65142634ac5f28253071e3d8c8a9862b12ee030c1659030a333016c0f045238fce221a080cfad09ae397428084990a46106421a810110864dec35586d70db21cc44ce937f04e612f4413888517262e746958be516c625dc3af86fd0e02046c9c191992713196c83b819ea3331f9c0a890292332345a9c3c5bb0b9a4e160a8862aa707120425e90af1f594dfe13984c0a6f73eb472e8481093214042919377886a32fa080c481020209029bac3651d8e17fa9b9c1c120c242427fbc2c705963fda490c8b716722ea2267c921099d414e18183f720a50ff62e58b151f79007600e83fd0f3a414a9b8c2d11cf54dae46e82f2a4931a1c699829b24924d9e3ed87cf14152a6e54d8b931ba21f3c4c453638b7a212c3155361870a1892135c58500b2017413552c3898a4b0a90bcad30662334a882cf9d1ab942b62c1805300be0c827a5cf4b0751429633891289f1f1c5449a8f8ea11742b44dc84af17fe2462814c8450aca1c9c3164f3589d62aea5a1c30d07120a748a7476986ba0d9405b914f214918c63a590288827104c03f808100d201d403187690c6208345a1847d1cfa4de4110822d0dd21bcc1f9841903b2082463786d7034a071c019802b0fc64dd407a8f3502fa2094386937711113cd64ab8c731ac6265c4218829110e2e545cb8a5d1c36261c119836106ca1c24196914f19af0fdc8824b43a6ce18c249cc7c513151e9637487728c6301fc040863126d61e9403f806319ae082a3d2c63108262d0c3b4891f00fe020403186d70fc64dcc0ec81d703fa0fcc9b88287095e268c49c8843110e2e5470d8c55194a3cd43b787a50c92160c3e4832306420f1c14c80f31c911e962dd85cd01ea1c343d24f359346104c040806900ea3e0c6b180f50e1a20948108f2712a20d9462383ff14ee0ab249cc8e9127226da318cb430826247c03f808100c61c4c3188f351b8a3d942358d049e6b07640eb81fd03ee0fcc12284a5095a320400783e120f118c6031807f0e26247c8248f3503b20fcc9b1863126c13cd61318dab1eb12d0e9bd841300fe0204331891f00d201d48248b430402335a5a1c663123e41243899349138e27544e5898d26f2018c7b78b430932422c1f94b4381be1aac27381ad00c6099c74e813102e23d640ec81fd021a00b41f988310916127c37b85bb06420b1417987a926fe1c1c9c18b23178a4d1c2fc8599242e3cd4196892510922d0a90bc44508a235748a78a75055a485a9c1caa515ce0d842948445270311448a7537f8bf64df65918b1f15ce2f7c2948445187d4dee03f8081050e4de649e847d1cfa4db61ea853aa6d70a1c23e4cd7923e01fc0318cd70e263d940df81d903ae003c9b2c4a507e5335e48f8cd70e224d943ba828712ad4d9603f891f26c9335e03f891f19ae4d960fb9372a5d3195c9744cd780c601fc0d287690826247c040806900ea08240ec81d707e6071c0188cd70ee61b9432491cb0b05) (ReplayFast.packedGroup 6 0x422c030827f0dba075a436c4730f82196c77d870f0c973e8c08b939c8c0b173c0d6863f041e1f9c23987c10cb6192c68f8cb90c0a066a0cec11d033918fe239886d0cb606b46568991133e3bf2107c20f0e1e4e7423987c1041e196c7a8420f841e11cc3e087c30cb618fc0b38f7124263ecc0c890a2a427083c32d863f02ce11cc3e08ce9192a1d3c325463f835a20cc2398871041e173c4438b9d16c62e5c6988b9317ca2e7c548921310da196c27b87311f8e25dc362875f04e609fc37c811b2742361c31f819b00c632547e191a10b4202cc917463f8c7e18329d0c3d3100d484e107865b20d6047423987c127424e8c1389212a747196c0b3891f19d2192c64a53a188e6083c32d906b023a1f0413f816719d23254760864aa0d70f34773420f841e4e8413c820f2742046c41985cf0cb63dec03186c7035a221c8358b9697f306b45fc8610a743046c38e939d88e61e142e7865b0c22183431f819b0052157a909c71d2425083e141820e9ea33bec08b8fa2841f4e74142847310da21c441985cf0cb64e842e3820f1dfb255c77e420f835a209c4408b9517262e5c70d8be5130e408410745c793ba3d42107c20f035a209c65284f70d964cfc80f8d0b16722c4c98385c72256408a107c20f150d4e8614284730f82196c0b38efaa73f1c6c4ab8756a73b196c08e826d0506059c9cb539ba73215ec35086a712ed4e660248045071d4e5e1e6819ea4ff0b2c1855007871e0e341659006a117196c1e981a31f663ed408e4fdf85be28043c14ec184fe1d3a656c1ad135e26a44ce89b5211622e44334c998e4a347a4beccad1101191602680531a3d11ce32284730b9a196c4be804d00a63bec93f8d1e92fb19142e6865b1f66183438782850e2d191623985cd0b9e196c04b8c9501163e8c085936f19321832239c5cd0b9e196c0d68645022e3ecc08d8fa3272e11cc4be90271df61d04387805d1fbe0f0476088769fbf06b4303855f0f0e21dc1cb939892fb19149cb8473022e3e8c08d810b1f6617342e7865b051606b478b83c110ee1e1c2af86070dc61ba413991b088e7045c7d1811b1f6617342e7865b0e9a347c02e897d051611cc36d82470a1a09a24becfb3022e3e8c2e6865b0e9a347c02e811b0e1e3f7c7eb897d273309c413453978c8a046c9cb82830e1e1d042e7865b0ee61b844ee8fdea72f40cc3225395910e452c2cd524d8fc6307c443914b941e2e72760c787229519162e6865b0c1a1c3c38b924d0cb6066a2e7c65b0b9e1734760857f0afa19147d9860d0c161ba42ab8555001e1e2c40580dc99571f9422f8cab11014e4e59c8ba91a162a54493892516121f3c19d8881172a386c652835d12a20ffc45a5391900224c2760c65b27223e8c760539181363c1a93fc2790e9d3b062e6865b1a3e1d3c3a0827924fd18de3e78ec08b9f173431b85cf0cb619342bf8fb30c1918de371863697af25345eb896ea71f0b2462246378b9e196c89c45cf8cb63e8c04d81170aae16cc31b863b0b9d4e2e4e2850112b14cd68268faf266944ce89988daa7130a7c1ae538381f23ca29bdcb391f794c6e59c8bb69437286c551527fa4fe336c2e6931b0cb63ecc08d857f1df6347c139874e977f2efc4bb527fa636196c2e686e30dd2193c68f857f1f66182c2ab8555001e21ac93f80dca637029432d8fa30aae16cc7d18557022e196c31d860a93bf31344fc8b39176a277a949c7e511022e545cf8ca5142643ac747527f8c1615540d685cf1a3e219c40587c110ed48d6159906f245b11ac640506f98de41bc21b831aa4133c347d952078f9a31328ccc3bd21ff30a40cc5065882e230a0cec3c9033940c62418c09041232fc21d88790f0a4192804c2cb058e23627e3c27f048d3e5644288872592204c3e78782848f040429c82469cdb41d434386b90ebd361e0a582c91a2d238606f81310335091e08083d9079a091c413882911c219c491a48e182020f6412383cd104e4dfa123c8e1048e4dfa50bc43105d92386123810109021b5c91a819704122384240824091c310ec74042478902091c36c8cbf11c2120436c80a5041232fc21d81e100aa00340048101079a361c33b8e6d025a066a470c2470b86120436c80a50412238421d81e10012071c24082470db20294104843b03c2003400488e107e6122c08083d9135207241e083d31d361cc427b90310cc24b1a123c10107820f641e987e7142e26a44448b9317ca091c7ca873104e63a6a123c2470d5604041e983d90fce285c4d48889173a2d8c5c98be51a562e7c5098a65172a329447090ff0e0a323438086ab1f8e07fc0fb9008a1ff1d7c39287310a02429e77a8c9aa013106408083d913520f041e684810dfa1c140df811b20121cbc0a88845205218ac3168d0b0ace2c4c7d5903b214e4e3c1c5503b90060cac2e450098cb64a4a7e3c10107b226a42408fc70e0a1c0437c811b078227a4122852b192a08349038c6f0e6213dc0e481db04a604c40a8865b25493f1e08084810ebe1cc41398501240e48240c88ece848f04041e983d90fce285c4d4888917262f9447083c1090232fc7ca873111be091c74d4f95918a26a41398e9b09ee210c4bb4a17942e361e36b810109021c4c3bd8197041232fc7ca843b03c1285e36b88e1090232fc746843b048f3a3412381c700120782470c48107da))) (q (q (ReplayFast.packedGroup 6 0x327c36b81e11afe122c237847b087e270c9d48b95173e31546528a9115ce14a413884d70e961de433b86710fce20944a689511246256464d88dd2756137c1bb87ef068a365c0c78189195e0dd4008829917660c2c03782cb1da603a46f48ccd115e35729d5c3b7045a48329d4c1db09024dec4d58c9f03c24ea46cc86770ce220946444d99876e3c546cc81a0a75321149d18e3922514e8e2918676a6f74dec0ed4ea98fce19dc754539d8cc233a29bdc4b31afd3e6640a8f98a207076c85cc4b11afd327e0ed8d7f0962076c145848086e732148da434f93f22f420edc1db06e60d3a3c4c3d12171105e46191e0869f327c36b82090416075c0ec8eed22062b1c1a787870f1221e448e8cbf082e230c4e74ac787a219ec0d1434f993e1b5c105820903ae3bb49ce81db2442440c9bd87a903b2078442187e7274619c4332834f195e06641e684e7133e221c5c98be5274a2b1c8f088c5274f1c944bb53a589ce210c3f3899f110e2e7c5098f63172a329462a870d104a3b4c4a680fb124e4e921a7d39d0dae07840058011038600c43a283f3091647841a783cd274b264427387e71086221c5ca8b9f18aa32945098ae71ec6139c3f3870d104a457429489511da622bc22080e918854e8e0f087e703ae3bb4910884303b21b5c7c88ce91efa066c1e68991026232bc12e920b110e345c00881c30ee62e545cf82c70592492c1f986f918aa3294509882522ba122c1c689511da622bc6ae80b719994e7633b91b5006646e29bdc1d90dae07843c58879197e26344ea89cf123a227c45e87a1038e002c925870d104a25445ef8cb5191219dc664524b8ce248428aec84309ce1c344128c89172a2e7c6528a1315ce3d3c4a68529124e11042268d5d1e062a5468b8389017a0ce2881cc9f0dae08240f089c30e96492c3ba87790df21c44387867b0cee20944d58c891ca72e546528951113e384264fc1db193e32bc8ae91031ca54bde42087e72527209443f522f881e082a8aecc9f195e076c2078c6f2207075c00781092206066264fc1db193e440e14583cc9ebb1d4c8308f5d1b2f41841f98d89893a099a64fc1151b1248840ed81e10332059c4228d9717f23b746b48705135227140ec872d04121aac36c875f193e148a6cbc28b03b536260ed83d105161d564eb8edc86cf070c6374227908a148a0edc755079a076c0df820b18de1b5c13f921c83b71d541db83cd07a204640f091030336132464083671356365c13f86d70cee19c43328209044e209442281510876076c6448cbf001e2e4c4e180dd1a561ce46c44d97833608840ec82091b9a31bc8b082630d561b5c36c84310486211437587e70cfa148c06e860f172e003c29e8d311b2e0182113c20b0382089a881c75507a20edc7d18845079a32bc272818f026207842648c811356106488186d70412082c02a824302f63de45fb80b301aa437c4128885173e2e4c5098ae71a562f941c6852926c646b419c844d25e1440e13f8cae8eab04640cc9103195e091c3aa8055041209fc36b47558eaa440e0df820b18de1b5c64081d904fe12f23aac1190332003c0698119033232bc12381e106ea0bd4640827f0dae1d54104501b93aa405e33d8cea86e709c412341e198520f240f0848306e536b644f8d8c83c336b42418c29079206646578fc70dae082402a8323086e07826d6c48318520f2480b4c4183b235a25fcc1011f0d2b1e4e786d71236082c45d81c68f6f1edc35389f6904320846d641ab8a7e1b040d58ac68e9b2fe43a68e7c97f31d340b38269095e0fcc260828503b11d3613c82468dbf210c97b90fa8cb7150429f937a8b9f39e42a8420f8c76083c80d85ce841f173c08b8fa3041e196c8ae45d18e0a1f9c8d085a11a662eac7dc8c2b0d4e308a2e7c5cf035a18ec2e887e7041e196c88180091882059c36f922f0d8e0a440cf819b079a00a43a6828517f222245cb8d310b42158c739474d835a26a43a6522f812e33a2620c63b04fe440c2e78c410c753e3e45d8f8e8e9b06b44c6899d0e990bc617887c71ab5310613c827324251d363a685cd126a192462087c50b05484e0df8097048e323436d8c82a40f1b143638246a273209c87589512526228c9bd5125904e2222881cfa3041e196c89c865b0b9a440a308c53d0c21428e14e908b80320d92816c3dd099118ee32d863b20593ed641c881311013dee53c8baa900f1d1c5c545d18cb617441e98f7b100e4e847da8fb29ef7174432d811b27413d46159834f1dfb1e2489345d18ba20a4413f828b18523dea403c65b023a0f244034ee382d20ef40d04ec197aa467a5cdc93112912e2e4de871b0ead17462e8863b8cb6083c08b8fa31735174631d865b197217445c5463b8cb6083c2e691250cb6066c31d8b8a93db27b448e4cad8d96408a436c2c506411b763ec92068c971f2418f463f88da3202302c91d197e230c4e8447388fe0c8a107c6050c96181436e85cf035a18fc10787e70fc611cc3df87c30cb63b8c77e939d22b221b2302c6dd0b9e06b4436863f041e1f9c3f184730f7e1f0c32d8cad1dc618147608efd87a611fc72a891c995b173c0d6886d0c7e083c3f3865b19591b762e781ad10da18fc10787e70cb61b743718605195b059c7d1811704fe4e8236ec5cf035a21b431f820f0fce11cc3e087c30c964e747d9811b011a) (ReplayFast.packedGroup 6 0x15043f085a283b73ddc33d8101050a19ec1488ec4820304040ed8c9f02020f4480b8fc703b7076c05281010f120f447548c950212025c0f08f91195e1d5433d877d05ea0a2c1a1c21d243a373217ac755035a0bd44c689c10516273410e921d04c6387c50a81c10e020874429872d09ae02cc7e6832706860fcc20c8435123a227c461878d12fe14a4226849710a62d9c5b08b5b14262d145f28389235a3c0a24bc75f0d5a1ae47368a0314b634cc4ba8215092e2fc24bfcadf15ba2b946528cbb16c6252c1c4875f05961ab435c8b0885eb1d544bf8bf909320fcc21a82f512312fe63aa834301ae0fcc0ec843504c632fc37181ff051609124bfc3ef07da14744088895117a25fc48c477d82020f440ed8097195e3254084808b03c20cfc3be8d7d1aa11df61d683a723da38ca080c2251f8e0a940ed80a5044a2fe433e81010efa06348ae89e7051647f2938c833108a0cfc1d6515d895612dc8c14bf982021df411281db054a063464a8bf922ba08ac91fcd690a5a07646e6515d93ce1d4c8ae828b04392fe67e38224820308940ed82a5032e040413f8bf8a2bb098c145921ca20722244438825108a083a5fcc1db192a0a940cb810117f2035c112818d1d5204241458c81243a3ed41318435197e387e0ff86e313d104060808edc97f3076c1528225031a32540848e1f190209fc0ec821d17f13f3637580dc9f6b076410e8dcc9c3f0a2c1124d7d881a0dd25fcc0dd0dd6098a3bec1db054a065c5fc822505161322112c1db054a065c7548c950212025c0f086d7044a440c3be89cf1afa0d0c26283f31b5b07647464d7d85ea36323bec1db044a440c15286710cca06340cb80a503c21f9c0458c9500c61c344128d7d131a27744e1876710824bdc5ca8b9f17262e5c6528ae717ca34c44a689511e9e249c6d6833f1e42135c6a8852907ea11046998bab1c3e1df42b388b50a7e167a70fcd5107ea249c26b8529088234cc5dc8d5d1c3e27e446c85410aca167a790c269075a0e9c0ec8e329c3f249c26b8d510a5225dc1fa84410e66357450188ad13f136b63f3915d0efa4e926bec2a50ce220940ed8ea90dae0894881870d032e07840528cc31356322467dcb950a8f32946d68950844b0a94338866503b606340cb80a503c23aa464a8109048e09c411242f585ea0dd2112c6d7044a4a1c0e08c810486132420c89ab104a32245cf8b9314262b9c6958be50a8e3ed42748d7d01ba16ec4d58529089a3c840a88e1f0c4a159c2b2897512ee249c67d4fb593863f32790cd7d01ba16ec790862b1c3f20cc4208e1e9afb1c946be4f21908a48fc3158d7d8eea1ce44e14547864e0cfc42284e502a20e32152c1db192a0a94112854703b6325408481e1054a3c847548fb50dae440c2728c5f014a1f9c04b928703e649c40988fa3108a148c68b8c810962090c5c982c51ef22fdc5f2851f1afa25da943c713048949c636b9049247f1c943a0884502a2148c5cf8b93142634ac1c6862b064e49c2881cc95012e32bc10e921d06f93ed615281db192a025c7da8caf043a440c90e91a78e9e098a881c2a503b632547da821d012e32bc88187250e5a436c133510383b602942a381e1054a317c64a81091e4221142918b9d16c62e5c6988fb50fce3aa403191030ebe1aac8d38c810486076450a51a797262f945cf8ae7172a32940ed8c95043a025c6578109014a078468384c9190207cc20c8dcf1b9a14a428c844d2545440e37c875d0992168c38086109f6b09fc2a34e1f8a220eb2152c54705160a9206cc75304ce036470f8b59a6de347a152c1e103b6018c0528c950a8e04247908c5f1f6a469c05986d71efa440c4dc852309ce2e7c5c98a1315ce2f942948441089a34cc6ae8abb162e2d645dc8a95054a48fc49283390b9617241c482cb274948fe4ba89710d46402439d861b071d469e62f828b0dae3df48818523172a2e4c6528be5137246b449387250ee61be44a688250e1d26e64e1874b0ef1133e4dc84ce9f6b09c42a347fd85921ff231dc6d70ef1151e1e681011f210a967da8b971a622e4c6958b9f14262e546528c550fce139c8d3863b1ec63334152923f0c4a167c39985470d0d48fe2b385650f061c2c7a742a59a621f9c2a4881f054a167c2d18b330aca1a3434351a78fce2094386931f22b9440e36b88451086469a7dac7e71f6a4b24291883f13f13c861db8f1498bf26344da8c5f1d0d3aa624081db012e35fc23781f91902323c24e8271068b32bc6e641db83b635fc2408345051612c21a2c345247d1e261e886670f123e4464fd28713a90d160ed8481193e1b5c9bd89ab068a083c33288251b32440c9d18ae3196a3aa4440884313863c82754c345041e4dec41281db090226ac0f08c9f0cca366488193a315c632d464486d71d5231e42bf8eed19d2066c88580331f454e8e24089ab0dae10fc294827109ce469e4e185d8868b076c9bd8c9f03c235fc8d38345023a19c46cc819b09622ece3388f790902139c42089ab087e14a45718cb50a462eca1a2c1db09024dec4d58d7f087e440c3868345108238e45cf8ae70a5209c426b84e72755469e64f871303b612046bf91a704e2143c9d551a78df20d1442081db09024dec4d58c9f03c210fc273852915c632d49d18e390a4604740cd8bb38dae120413891a6868b076c240937b1356)) (q (ReplayFast.packedGroup 6 0x2e4c5ce8d2b16c618ac3af85d30b7e217a418c83310862562413c831104e06b2055c0ab009a09a29b5c3df1219443e0268178969f14d476e46cd9086264424087e5110e2e5c4c38b9f142628fc5ca8c551a7e122c21f8143030a2dbc03380730102443c41285fb0bfe16fc2de89ff188e408c5a78abb0d161b3445288c912050a5e1b28361053a311c0038a9714ce0a5c9898927124a0cea9b2d02f127a4d940fd9246a6bf17fc3f48b8f18d24dc4187502fa6ca40bc4ec893d03f2075c984853b1a720f0c0bc9240a05f018c9af88e913ba1d9c1338dc5026240bc6f28fc8a6bf4d7c9b2c7451b894d7e0ec81f903f640bc29d8d6907be4d7c522816b24814d7e340870f237d4c2649e936ca05f02a40fd806303b235a4340870f1d02209c9af9309196621140a18991205d4d7e3b391f704ce2e7c0988d92a6b711f41048c6f0d561d1436b876f26124d146e28269081e08ac83d5345828621143f184d70a1a39f44cb8d1307ea345c5cf8b97147e284c4c38185071a4cf403a8069229d4c7e1108745211e37146e08e7c9c93022423e820903ae076448f8e49263e1c4c604822126ca42ea98fc47d0412310432b86631052247c10581a503b24c7c74087750e1a2e8c5ca8a5d1c36315411983610bf612448608212a63f11f41048c410cae198c414820b034a075c0ec86f90e221db417a93090dce43045ca932f1fba22144c8931f197d4cbe41988430a1a26da860ca5d1c363154119881b204217ec86092ba9c93247c044847d041606941048c411ae63e143bc87732092209c4c688e913ba1be43878ba30fc63c9c5ca8b9714ba386c62a8ca5130e08cc72485ff0bf63d3c80f8cd701863a4e00f85cb055a29cc588408988fa08240eb81d90416022448f865d20920bd48a68321064a15f417983ba81130224884847d041207640448e810416069462087450eea263449e88e913ba21047ee8b9514ba31546528c8d1a0720c4386931304663a4c2fd408988fa082462081d703b2082c38987110e1e20c43a282f50dce340c3b689d9261221140a1932f172a2e7c0448e1b147e39240098184a65f22147ee89910a1a326c98fd36b06410226681876d2612050c4ec884508fa0824620820b0dd21d14387871110621c4c37c81a503ae2e545cf8a5d1c36315451f8a130466392481085ff030a4aec3ce808914aa00fc539838f055a135c1fa8267038e4c4600581789a0711f4105874504123104387871110621c4c37c81a51ae61de44c689dd23ee2e5452e8e1b18aa32941198e4906c217fc2fd901f1ad6030c248801f1a054c2628483bb08fa14ea97bc7e51fc92d263668cbd16914b8e28281d90dd23712969c4c105121c42968c35306aa17fa951c32909b20e3293fcb3912422edc14d927f11b5433616587d3061d3eb640e85bd0bf5381e2fd85bd0bfe14fc5e58da70e4e1d6c7038c069c872fd439a8b389c530f641238e7d1f5909ee1e886791de5076e08081db079e38a472190cd04f63182866c1db079e0a1c0804e4383b60f3c14981009c530404101c2930dad076e08081db1c8638a41014e439dba169493a8d3c84070404866810104060a1c13d8df78e2632ca101c203089a225408081db07ea139c1438df70a5137e633185d89bef2b8c51d8add197604042d288331d764d244ec81431c8602041c68185064e037c1ba82c1190206fc0138c8298c31c4c8df441790a62b22101c3cb112a31841fa81db1bf20f2c08085a5090606b49518cbf1b1a1efc6fb82b5040649ac19180a90cfe1d1420b4df7863a0c9421c8df6a5470f2c0808e29a19a1b5a6fcc483079604040d68e29112a204443082b5063a04fc6fc867f0dad49be67c83f2857b0af484841dba5460ee41fa81db24de33140878ed1050e0af414692ce857b0e840b7816b021a003c15e8374a59f1d1482d52a3877243340ed413f890604fa867c9912725174636285d08a431b14951412f931e433a095c12b001604ba28fc51f07e21482558c7e5156143c62a090f0a35f16248d746358c6a0fca964c98f26bd3cc638b8f30940f264450352b793464b426e3c9a325a523f64c78dc691e723f447940d982da0362945d3450979495692a84c0987f263c61f48ef823623ba6fec9a51bf945ae399916aa4df0ee444a525d93224bda13ec27d1279408e4c790228c7301345bf46338c6618e24f7c07b13dd49364d7924c9baf375c38f51f7a6b623a2694c7991a5142be4d891f6a15710a4857436986d242aa887c669221d230633488c097b71f5c5ed4ba3974624f280dc3d7203506ae38481aaa3df03dc94551ed81ea4ada7a7c9911e9d46c63f29308a2bb264497150479086411a1b8c73306e128ae2798a2a9fab1c6c7ea4ddd8d8a377246bc42911ad36563f28d94a25b195c75a5121828644b286ac14321a9442633491209ff313a47fc4ba58cae2e92829c70f0eed317e4d88c5e8eab0f3c3aa48078cae201a3cac79520a53ff60ba93109fdb49d496744679572119a7e6c66124b90f6e33083da9df719847f64ea98ce23fca70fc6772221363e4748ffc9a9700248d84b738cca3ad211ec23d16e534f64748d3c993f21cc88445d78786175a609c65f1b1d2fe632b8efa8b8f195c2e3415b877a056a4bfc66118251e263368d4a82fb26940be477da4ea4cba24bc9d723dd0bd6018926e83c3) (ReplayFast.packedGroup 6 0x3d641ef809c94bf200c06281a5038e08cc005821b14ae2a54589833b02f2172a182c4ff02620fc47408d690d9a14ec59887790eea1be425680f3104e127c24583ef030a018c968865d0112019c9ae830513e6311c52a821b04160f7c1cc81a512b208cc4c88a5f196a475a366cb310eea1be43668480860b018c41385bf0bf62c8c62a8a61154a2e541b0836501820c141198889034a268c98e52d18d02104a663c4ff16621d146e281c907e235a425680f31d02209c09883ef131a24f429c853711d227748698fdd172a2e7c5c98a5d1c3631546528a3f06c20d9480f81850532004c031820b034a4dec3868b4f25a208cc2fd8d6b011215440618067198d4dee03192110cd2020419252b98b761822924cd39221d2d3e38680f5104a17ec2ff81850a8614fc034841306e24db2366cb310ef205f423e84ad01ea122c41287e511122e545cf8e1b18aa329451f85fb26ba061403380810cba16fc2de89f313d62f3c57586cd1262251c45193a48d9b2094598847d095a03d45a786cd052d441e4128845110a2e545c98e1b194a34ac5f28ab1266a2544399938a96630fc45988c8ca0db209c0d680ff06c20c9c4e489a50e061cb43af8b5d16c22d6c62a8ca516562f942ff853d276d3eee657800f0452099a7dcc2c705961f944438b9d16c62e4c5f28b951c361d7c37f8231209a3ec43f9881706f23c0c14d835a9e671cb43af4f13919225ac7894f2d9212242c187830b1196004c79683ff0f363a3c1c4803b229d3cb6485890907fe23244b58d331e273ee43af4d2f908a1c141e983cd1fba209c5ca8b9f17262e7452e8e1b194a284c6958be516c640844a6901f1a5e1d7c3968727271e2ce41c58bd31d5f0cb44984cfb86c20d7406f8f1296f7075c1344b31a75e13fc24583f1093a35a4740849b19f62dec59881d71d5e05941e08f73074e099c719937a9d5f2dec1f88e8119f635a424e93af09fe122c6fe82670e9e13fc24e848b275e0fc46b48e8119f62dec6fe82670e4a26943828827108a3f745ca8b93173a297470d8ca51a562f945b185d30ebe3cb407c836505320a7423e83d31d5d3cb64d28827203e4084697814f188937f64d28705104e04c46578167002221147ee8b95173e2e4c5ce8a5d1c3632945098d2b17ca2d8c810901f12a22534697875f18ca1c9c6ef8b390d0e2f4c4ff893105a641b2697c75b134a209c3828951114a43ac4a6901f204218ac31687ff0ff234bc6fe4b31934a1c1441383451b8a37340088725026205940b388451fba2e545c98b9d14ba386c6528d2b17ca2d8c810901f12a22534875862b0c5a174c3af88a50ffe2cc43fc8dfda71649225bdc49d275e13fc5bd8dcd1bfa05925bdd3af09fe12741ec8fbb0a764ee4796847d19f6126c24f83f11d0235a40eb8b7b02ca451a796c66725712dee1ec853b03fa075c9dc89a50e0a2dec5ae8bbd1e5a1b14883875f118a1c9427c8c9a9e5b19e40d084d5195e00bc7998f2c96f706b439180ff07b2269438288271c363154652881b0bf6407c87585bb0dee1d44392825d1a9a068433c86c516f6441a6fec4ff275e12741ec8fbb0a764ee423e83f11ad206b407f8e8119f62694382882709160d146e28dcd0e4a059c6fe82050056135433c86c50fd21d7c5838b5d16be01bc62a89871ace3b4c46691069bfb1c9423e843f134a1c1441386ab0ebe37f45ae8b6116b6386c6528b2b17ca25449c58750a773025c0fc83449f770fc474081ad1ad203fc9d78cfb134a1c14413849b093a13fc245853713924044632875f16ba2d845ad8e1b18aa32945958be50bfe14f47dd90eb104e25449dbc89f139206b407f83d9104e0d9414c938b02ca3dcc3d38cc4a71703fc4138361203e214c3f984f306fe377c9298e298ae218b267dd3af07de33ec4eb8e2899f712749d784ff19f63eee3a7910099f70fc474089a90e0a35a4413849f093a4ebc27f848b07de4ee467d86ab0db21f9c4448b95172e2e7470d8ca51a622d8c4a6929b0ebe1c946328267271627140b28caf1936408400888dd13e60ddc5e793b699f74ebc24083f11d0226a43828d69104e3eec4e291e7108a33ec44252b386ca39d4119829d199d49264988bcf17a22f4c5618b1314b21a7410d8625046603fc2e44fbb89020fbc9dc83f11d0226a43828d69104e126c24e93af09fe122c6328841110a2e545cf8b93173a386c6528a131a562d8c4a8894d1e9e1d7c44f924904ce37340eb86eb25663eec29c8d8ca5671a340528c950d5a037459c80df25663eca7ddcfbb041549263468841104e04c40b28caf0c5618b45b7902100221a745019249115e1fe29dcc3f11d0226a424087051ad2209c24e93af09fe0fbc1e98c290a7627146328841110a2e745b1875f0d5608241058fbb04ce32bc01883249f7709747dd8198a76f1fbc49853b5837e3d9a9d9c6ab04154ec6847874f1b894ebe1f8828919194eb639689a50e02209c3af8dfd16ba2d7c62a89871f5a3b943e99022a6df17ec9b786269cf7050c380882701ee061451b8a391476386c62a8a8b16c23a942e986871a6611248668e7aa75746746ae53a9904e3a94901d20312a14e9662a8ca50bfe251c4508550a7473c0c187539392464c4a9bdc47d07763b344f0849b12f63dca9b8c17510ca3dca79bcc551e6d4dbe6958b18a6db16fc622485f8e02)))) (q (q (q (ReplayFast.packedGroup 6 0x2e545ce820b18aa2d8c35585ff0ebe1cb439486972181238e085822d1a7e40440e1872509f21cb40528c950116238a0ddc10b01fe109c1168d3f0b861804442830713a6386c62a8365204217fc6d7801f0a7e06ea4e9cb5d17d2180a0ddc0ff14ba32944a888b517422ea452989fd043606ec119460181fe2e545c98b9d1c3631546528be516c6206c81085fb0bfe36bc4a886030a7e172c45a8b6516210dce07f810b045a0dcc0ec83f307ea18044eb8885172a2e4c70d8c55194a34ac1b2881b204217ec2ff89510f3a007c34a88b517422ea458689eb197a2bc42e5814f20521542300c22d06e607641f983f503ae042c4f086010e4a13e439680a5192a238e0b3866709aa033c5ac8dc88c0308b469f810b13c2404407f84270ebe2d745ad8e1b18aa32945f283650bfe407c87589511aea007c83684f321e643021b9c10b045a34fc29684d3081e31bc04b8c9504560d120e1c75f16ba450c8c4410b845a34fc30088e3131a274c4e889bf121a210c61c810b097e20a44428b9d16c605548c08c6f04120dcc3558e7d0a660d9c6e081c303321c0c09680cb0ebe1c941314a33817e360237fc7ff125d0dce30088e3131a274c4e889bf121a30e408584bf02aa210c4148885173a2d8c1168d3f04121bfc3558373201e3ccc0b346ff98de082435585d10e0629843af82690e5a059a2e8c1bf04420d122b6c21d06890dce30088e3131a274c4e889bf121a30e408584bf02aa08b469f81991d0207647674155908620a44428b971a622e7c5098a9100c6029464a8c291a4246847a986c50166168c2d081e10a8614fc0aa84ed157634cc623856d0d0d05569cc8e8f13e628cc6ce81548217130425f88e313a624344df86011872083c39689d1131a08b469f810b014a1e2433683d306e6210c3f28887173a2d8c5cb898717262f945cf8a1315222e5470d875f0dfe08c482687f309da13cc7dc8f2d08aa34cc5d58f13116e2402085c8e313a624344df86011872083c396884313a2263436287e3110e2e545cf8b93172e2e7470d8a9114262f94698898716c61d7c37f8231021641343f984ed09e63ee479680bb0ba1042e61c820f11c6274c48689bf13a22634300810b0e5a1b1442187e3110e2e745b1875f0dfe2e5c4c38b931a562e7c5098131195e18b481480110ace15a46858c2d15024cf416e410b987230a41e988e313a218041168d3f2306066408586db26710dce355820903ae3ecc1b94d218fca1f8c0544c3998721302663c2c3064130e6144860091c7180484290c311c51bb637a86ed1b892d3e463857a8047008c0944b3182860612471cb31045a34fc2958e8103b212ec2608601126a1d447468c9b2316238c46f8caf02be059c0c7818b0b0a1b6c95e8c6e966308b469f852b1d02076425d84c107b20f348f38601133a210c74686ab14c2462c9718dc5195e059c0c7818703160834379872d18de069401986090e0603fc3af8c390465298639286ef0dd61b8c6e68345031e061c0c58c6f006618243818829131f34843af436784b60d9c65746038e5a2b243af88c50d561b1448d46018c02255c842460192ae18043a28603031e14ac8c546018e8a1802366caa703f608ac13140898daa02a404446038e221d5a300c9570c0233b41dd8d6307aa08b469f8e81098212ec969852b03b2481474687572316371436b86d50262034437a87e3154e4cbc9ad8f83082620a48d981848c03255c1168d3f0c023a0426084bb097e14140ec8f3f1b8a08ac9b591f9078641ec30141c78012071a301ca1518de47e492486d48c03420c8c545778e1e4422240c48109ff277429d4305893a490213ec82720420824105819b0392075c0d280df1f6628ac73a870d196e08ca116cb310e8a08b427f8d88845b08b413e42e78df21c34366427d826212b459884ff07e20fbc6b48e81093e209c18287450dae1b547f88dc5039207f40fd81f714c203cc13e853b11d6263c173857721a622145ca8b9f1726315451f8b4e8aef12b43868b310dae263c07986d50d56209c1f79379078631f43f481851b4a28dc51c85431c3632946988a2b06c239d42d0914f24a615dc6f142e7835a1c3c86986f70eae221406a86030c022e5400782e7006d09f61828a6107e235a425680f309fe2cc43a28dc503f607f47408827026214e413e8b95173e386c51f8365030a0a6463e832494c32cc41828745093e0fc47408d69026205940b38a610e1e19c47b885390ead298627f8b310e8a37140fe86d7104e12b4245870d01fe14dc29d88eb07a60f644c791068a6f1dac8fb86f71e6e2e52182cb31060a1d1429b8a5f8e1e1b3633887728a6f0c140ac8c9502ce05941f88e811ad204c42568b3109fe371429b8467041606943668539201a1db44c680ff104e47dc5ca8a5d18aa329468146cd8ef2063c29d453787e235a425680ff1d021c3424f8b3109fe122c23e84810a6e23ac3bc898f220e19ea182c3f11d0235a4413849f026212b459884ff09160fbc07987451fe2371466387750ef21be438783051bf24d949bc89d90102061451b8a3914ba386c62a8a8b130e0d842ff85fb0a7e031452f820b087e12040be935f11d50c165988745198e1de427f87750e1e1be47f883f11ad212b40798e81104e04c424583ef0d9a14ec1828a3714ba386c62a83610bf6297c105902f02ea) (ReplayFast.packedGroup 6 0x1034637820b0e8a075c3b781a1083604c40b28255084e14dc8838efd12750d9e29c83668bb332dc879823286cf0f041e683d305aa062c0e1803d06ce08843898a5319190d9e1168d3f0fca042c41289a30e1a134c2078c6f04161d140e486d519122e545cb8ca5129a248c9978d8911d50b5601e810b031620944d18063014a30a469082d503f630e469783cd078232245ca8b9f172e32945488f530a721de42ec8eb30e9621141b34d2f98720b540ec81c9007a029404b8caf1852022c64a810b031620940e1822d1a7e1354922853b019a032c38688e91746451c8e68b9517262e5c5158ca506e2378a61cc2d503b2072401e80a5012e32bc6908c2901163254085818b104a070c4d1822d1a7e065c332853b14c234bc47487670e1a2e4c5cb884106e2099c50380d714563c8216ac097195e070c932418b83860b543388f711872062c932803d05aa19c47b883d30fca042c4d1820f078221141e6882711022e7c5488c3900c63d4c8d080a517262f945ca8ca50392423c0fd870f203e297c7eb872506e246b455e4c39807a0b543388f7107a61f9408589a3041e0f0442283cd104e22045cf8a13172a32945c981c3045a34fc3878fd7263e30b480f819b0262360c5b7856d0392076412e83f30ee60fd436a8abb06e22ce22b6c671033632bc3878c6f0e8a00cc6e286f30c110b560e1822d1a7e0b54847856d0ba231ba2b6c0970ada325216ac20f0386042c01e89a3045a34fc3828c2d05aa025c0528c95011630a46908caf0d8a30e40ec8d2f173a2d8c3af87250456099a697c2270782451c892833e98731b144d18dcd04d2035c392875f16c232d411383c123ce3dcc4f0897a985b3ecc0eb815f04c10b5616a8199195e00440988789007a1f8c1168d3f19c6042c10789a322062e545c98b971c3632946958d31205241fc36287051346209c8108951203e34a46858fc3183e010466642d582161c1410781c3007a268c1e983cd07821f94413884510fe2e545cf8b97173a297470d8ca5142634c45b19021129a43ac80f82d5033604c465780111a5e123c74742d5841e063c33686c50ebe4a6c392872704ce342c1068ccd01f24aca0e1c52b038509f61b78a2a838709f41168d3f1cfa06c41fa8509007a143442184d70216268c616819901be3c6c0e188250e1a30e433b86650fc621fc5ca8b93172e31545f285fb0bfe20842de853f1a9a35d45e589710e662c2450182d5167d30e6085822d1a7e39f461681b103323c6c01e84d70a1a142413e81c30e1a209442189a313c20dcc76e41c381be210c4d1820f0ce204743c4872d0d8a1c1441381c2985b09f473e83f50a1200f4286884309ae042c4d18063014a30a46908523173e2e4c5ce8a9117ca2d8c7a98c2d041e19c43968ac9235a23246998e6c985b00f46908c2900c6142428688430216268c0528523173e2a447a98b95194a2e5c73e83f906ce12e21fcc4b71cf909f61168d3f1cfa06c413e8c2d034109f661c822d1a7e39f40d883f50a1200f4286884309ae042c4d183d3079a3f745c98b9d17ca2d8c13e820f0e5a2b244ba91ad1192232c6998a0320ea1aec3af427d90863f745cb898717262f945ca8ca51c36297441387e513461c040aa819b23de109c78d901f04fa4cd440d83651aea1aac811829d0e5a1ca41fc90c0987308b469f8e7d0362142401e850d1086042c4d18c3903421d1429983d3079a1d5c3bc87e5104e1c4c38786e90daa22041318b95172e07246528d8994560d9a61cc509007a1434421810b1346018c0528c291a42148c5ca8b9f172e32945488f53185a14cc1e68eb90e261c3c1b3c82706cd30b601e8d211852018c284850d1086042c4d180a50a462e7c5488f53172a32945cb822d1a7e39f40d88f711f2249144128367a4a61c346f188c7059615ac59f41b182b232541b3403d845a34fc1ec81b10a1a39f4284803d0cf613544e98ab906cd274e49e83d90cf6135495f8f1701960df412f81fb0ef106c61ec822d1a7e14ec49e89c9007a274c0d8867893a705941ec8a61045a042c95f84d51f223c5c0458c2909a603341f69146836308b469f83d90a76272449e803d02ca40440d6900f131a2984085866711161cb41d7875f058a2d745ad8ca51ad609840e481d906e235a441388fd109a231c2b387d1167900f608581ad0e0208b469f901107b2264c01e882704f62b64396875f16c22d6c5af8b2b141a2f944c381b109ae13cc5308d6903b2238c3f4929b208624fc2a1807b0b45238e61482f5864a0bd463741b1821600f44138ad90e5a264c429822d1a7e40440d687010ebe2d6c5f291ad16ba09ec4158ac9118e232c84481b11a6629841fa8e7c807b08b469f901107b206b4085803d11c6298426b89d302ce199c92249d38e02264c396875f16ba2d6c6528be513a52986646823d0442294e0ec92a90689274e42987011326294a01ec10b035a1c041168d3f2022264c13d8ad90e5a214c3af8b5d16c22d6c62a8ca5165628345f289d3007a294e56488c91196378a01ecbe509e612f44a88de3187e03ec45283711b6200f449f49d39656214c39687010bf617fc6d785bd0a7e150c5e58d751a9a369c0a783831dca1f445c048e3821606b438083d913260dcc4198853244d0dce07f810b045a34fc1b9853b09ae39f4207841107ea06ec471888502aa)) (q (ReplayFast.packedGroup 6 0x214c9d68b6f06021712200ca3f030a050c11c4367835a1aac0e18b670ebe1cb411c41c381ee209c21387e9010236942a181c3146e2a240c28f5323424eaa0e1c0f7104e02043f48da50a8615042138e1b18aa3a942fd81c306e62d9c1b3875e86e728fc54881851ea64eaa1b3c53f01021fa43948a2918d22aec09d8f53214206120e1c0f7026a0cac2e081851e0628d451d8cbb16c20e1c1c5896d0ebd06c601e81b10a0a0d9c0e18c8c86cf06c473e89d7045a34fc6b7425f830a0a240a18df8836300f44eb822d1a7e06c425c84111b1a070e14486d6836306c41168d3f13ae14ec1e183d5035a00f43aa80f70216209c1f984d303b208f471f81bb201e070c3558bbb0e4a1d3c3af81431b262d9a0e1ce3f142a08dc6e68131030a151c51b41b193ae08b43aa810b03620fcc26981d9047a06ec4c9917683771b5c8df41b193ae08b469f84111c2200f40c5c289097100f61168d3f007a06c40c583d9035f275c29d418b835e06c40c5803d0202042c1168d3f037626344d489910a7626e42698197245d06ee01e810104be062c0858827045a06ec269840f1912170a0ddc03d04be06bc1168d3f037602940e185c284bf06bc0c5803d0202042c1168d3f1852082c20784d2837706bc1168d3f0376082c0e1c20903b2103c1f941bb807a04040d7810b031608b469f8063037635bc26941bb8fce2e7c5488b95194a00f408081c30216062c41389dd138a1c147a7895103761ae43568ac1197a2ce45658ba10b0249b4230841d0437431445a41c3835e06c401e81010216062c413822d1a7e05941e091e7090226344e2870509a6103c20683ed0b862854105821b03ae325461480b3228e222419380d7172a2e746328e1b194a2d8c1b0835d129a1d7c07f829f0d721ab41078841219d06be0c5810b007a0404413822d0d561b5c36c8705035e26344eb89c503760f04269840d03861d7c5b08cb51112086e3f38c291791070e085822d031600f408081b11a7e1aac36b81af131a275c4e281bb0782134c1f6840d02ca1b6441387250e5a09a410781d703f603fc192914723e632220ddc705104e210c4428b95173a31546528b6312a21d7c3968729041e0b5407f84010d2e17fa0d7c03d0316042c36b87050db21aac0d88101104e08b469f853b23ce0f4c1ec84d308221f9c4d483f522062e545cf8b97173a297470d8c55194a284c6988b63204225343af89230e4a20c40dd8c9b12b223740e1820f25361c9c1bb87ef035e3a9c194848f01f20d7487a8388835f24c45e78bd313e606bc52c80f9043608ca0e1c9a90fce1c1441380ff0e46294c2ff8d0300f601bc92c41bb92ca06ea0d8c18b021600f40808827045a34fc26b850d1cfa14241fa825f13261c141b381b11b1a1b640dd81ad07b2411c1b941bb8e0a264c4138843110a18045c98b9d041e2f945b186028363062c085825f0e0a14344c9803d0376075c1168d3f1cfa06c42848101104e275c299884306e6083c7d9872d038606621b3c4111cf9097e01e81bb04be08b469f8e7d0362142428681010216062c41389d313ba1b5c4c88843110a0b9c72941bb9cfa103c0dd42d581fe43020e1c5090a1a214c0c5810b0e0a264c73e83f509ae00f4080882700c6029461481c30fce26245ca8b9f17262e746528a9117ca2d8c564875f0a420b1c3c041c38316042c382850d1326142401e8101104e06b41ec8372837708b469f8e7d03620fd4284850d09ae00f4080810b0316209c2e18c6f142a325461486ab0dae264c382822b04c61c943a7875f10a62d745b08ca5196a2544113889f035a275c0dd418ba2a2298201ec1c306ce025c64a8caf007a11240aacfb5191900f61b382d50316070c085803d134608b469f89e10a76479c0aa83cc88930b541b380a50d8a025c657803d1a4230a4031818b0216268c2248a531f2212dc33e8f5c94a71c0441280ff191236945ca8b97173a14fc62a8d3116c617ec2d0875f0c2a1a842d6444985aa0d9c05286c5007a3484614808b192a018c0c5810b0e0220940e189a3079a0f040cb8c8901fe03645ca8b93172e3c9c4228b0718aa34ac6988e070ebe18842d043678316042c16a8701007a20940e189a3045a34fc1b3844907a60f0429c87e522062e545cb8b9d14ba386c6528b63129a254445188a514c2248c38080ff09a640847538365081e0a74637820b0bb207243558a2b0ebe1c94475444986ce0b5401e810b031620940e189a3045a34fc53080ff09a6103c2068c6f0892068420d816502b209544228d951bfa21fc7d78ea6889308b469f810b06ce070c53084d3081e082c3558c6f03ae10341f6818b01fe00f416a853b13c21c0441289a30892059419287e5228e14de8f98888889310341fa832501fe20944d187e524be2e545cb8a5d1c3632944c390211d4e206c1b2901f26260a742ec893108922f3c48488d115850d9e0c5810b05aa1c0401e88250386268c1168d3f079a330c6b48acd097a278420c81d90332338c6378209026205646578167034a00c43558d950022211443f83250ea22e545cf8b9d1b8a29746528a1316c6083480f894d12a21d7c119872701d2377c9c7848f09260e4216ac1c3045a34fc16a83670a7614dc7c88d690ede076410445378216062c0e1836714c21c341168d3f0a7623a416a803d104a268c07f84d3081e) (ReplayFast.packedGroup 6 0xcfc1d340d187f208b469f801b0776042c01e812f09a60a243a28dcb03f62a9c36680d11b89006e01e812f0036071e14486d48037070c36d81c3013a1f8c1fc810b134600f4355812f045a34fc3a2801b25da2e545cf8b971c36329451f8d31130e071c1f98d6907ea209c0798ea720420d941b0881b06021c144f989eb0d062f3c53782f5a33e0ab20e3c3ed03b23714134822b221e05e40e38c6e803704bc1168d3f0c02006c1e38c4105e9006e0e1809d0fc6042c4d1803d0d5604bc41380f311122e545cf8b9714ba386c6528a3f1a62261c1b283612042206c80f83010e0a27cc6668a5514864aec00d82330e1a3e0c4748cd70d051c1603a801f0b451a0e623914f14ee232c156879b12010fe604e810b0386268c01e86ab025e135c2868e7d0a120fd442183f9104e03cc4428b951c360d9414c82890daa4d140aa8f830a6608b469f8603864a18063a28aa702da1b320e1c6d7036306c4097c09d021612f441381c30d56454409786011322180c380908f0442373474e90d30e4a263a301d151211e1002300d151211e45da097d151211e04bc8bb4481803e12022e1c6910a8f228c4a84521a35e45f43538aeb20ce308a097d151211e04bc130425f9192280a11ec17f209a0d941b0801f017a45fa097c23d045a12e41f981c322a2423c20084bd013a00f40858d3f04be14ec09793b102ea05b411b83df154e31ba097c221104e26448698885172634ac09884010e5a18ac2dd812f05df2ae4767412f9322209c8698885173a2d8c355875f0dfa2e4c69581310c5618b45ca8be5173e284c70d8245037e07fc09782ef0db104be20c812f001e316402b816f11ca0f7c3c28cc6825f434c0988827016605ac1ef8d83025e2c4481d835d07160a64436412f904e0fac561812f054e1206077836488031d1474e425f847a08b425c83f3211e45440e1809d007a042c69f89e10db2243c1108e9d18b24ec43758e090d06437c12241c3a2a2423c1168d3f08c2018c01e809d097a042c4138a151d1607041f9825f0e8a1d3c4d4804d001e3ed4098816b01aa21144428b9f147e061407b81c301520bbe34190de838712f401e809d045a34fc50a81c107e63a2c026800f1f6a04c4230825f0e8a018c085882713521d3c0b58845110a2e7c51f818501de03dc3928b931a5618b43158be5152202cc1ef8f6d0ea227840e188c512de24947e987f905921f6c86241c3897a00f404e83df1eda042c1168d3f03863d82026c04d08c1097e7348a14815702ac132404d809a43820e1c2ef0f0a391204ec09d097a08b469f809d079e330c49e81b1851200f204ec22d1a7e02740d8806304be32340e181d902d605bc84c425f807a08b469f809d07863b34144893c836306b4085822d1a7e02741e18ecd127a1c044e4803d01ee06c40be8289191a07640e1813102ea05ac0b781850e5a003c51d8e8b16c21aac3af41c3813a1424646818b83b2438204ec22d013a1434085825f007a062c1168d3f013a14344e4853b07aa00f41b9840f0386018c63e820a86e708b4286810b04bf0fcc2699222838700f404e89c90e9608b469f850d0a760f540d680f70362042c1fa84b9081e097c51b81c3030a31bc098918685ab1bd4133425f835a1c343a580f7104e05f470d8ca51d4e4c4c16a892311d628520e1c25f030a07ec0988268813b00f40d680f7021606c40be822d1a7e070c1ea809d127a4c2404493791eda135c1fa8155146e372c031825f030a1d1409886cc860304ec034818482ab03dc3868f27104e386c62a8ca520420d9440d85ff0bf6407c00f82ad14de2c3456989eb197a172c427813b22d5027601e8289035a042c38081c3104e00f40d8817d013a1aac180875f16ba2d846528b2b06e605545534373807a06b408581b102fa1c0404e86ab03860c043af8b6116562d74652882706e6055625c800b035a042c380803d036205f41168e7d07e6055420c925502623d646f1884f1c510dce1ea822d1a7e423c6e08c6f1cfa06fc00782370c723732180c22d1a7e1c943968301211e0d9e63782371ec90c060fd866f154d02760e183d51eda00f40d6810b036205f407b8701045a34fc2308063154e02747018cc11eb214b40aa4239a4b643f20e1c10b007a06b40d8817d06ce0dcc0e180f7104e109c180822d1a7e100435d82890eb608e423080631cf51006085803d035a06c40be836706e6070c2008239847200f2230c20b04120704224c1d907e5100607b814310a61cb43af8b5d16ce2d845ad8e1b147e284c5958be51d4a06149ae8b6f00ce24fa0e1c6c503850dce01e81ad021606c40be80f7104e0d9c2138301127a37e40a188530e8a1de44ec8081030a28dc51a8e1b18aa32ec6958ea50bfe36bc5b7853f1b4e2aec3998b3886cf0c0401e81ad01ee042c37c87010e1a1c1c49e8eb31bf21dd44ec814310a61c940408185164a2c1451b85bd1c364d445e54301835a042c18087010e1a1d1449e8bbb0a563db2180c03d035a03dc0858827036205f42138301127a0b5445293a885ab1b540d686ab01ee209c63e87e91b4a14fc2a1874506e62c2c59185a10bf6158c2dd82d5030a04c40a186631a3d0b563f48827035a28dc51c8a8b1ea62aec8798b390aca0b549a44301835a05f407b86ab03860d9c5528a130802019c03981ad01ee3a9435581810472))) (q (q (ReplayFast.packedGroup 6 0x1d2c3ba87790a764b8c6b483df0e1e02ac340817505aa31da055c0930a1a08b469f81b111d21d2c097801b0eea4b8c6b4809d07e6103c50a81d70416022401e853b07be03cc20684110ef2291432e85ab02d640bc3d380d718ba0bc471a40938362027401e8089003604bc085822d1a7e264404988430156018c040807300ce082406881d9001602cc1f989ff188e0fd458b8f950e8a08ac5ca8b9f18aa329450981fb104a03d438685fb0bfe03b40988f5916de03840abc4ed157503b629e85bb1086264413384d701c219742e5864f0fde161c43b40e18e1a050c2de838f1c5a37a2055c09d0126210c0858991036200f4044801b025e08b40e180ab03b20fcc07080ed104a03d44428b9f147e06140a181570cba14b43bc415781ea210c4c88825110a2e7c51f8185028604ec3868b9518aa17ec05f85ff194a150c4ff8f4f162e172a076c4d710861c3c3ba87730a66277432b8fc902862e7c51f8a13030a0e3406f80f3064e35f2070c22d015607641f983f5039206c400d809d007a070c049884302162644044812f02ae099c106823d0fce148c5ca8b9f17262e5c52e8c55194a28fc54882650e1e1dd43b989dd0cae28ac0a18371030a03cc07080ed04624c0c7a78de922924b32144c567167909963f3882501ea1c3417485ff060204d42a1853f199e08ca11ec1b1003600f40e1815704ce024c11e81430cba1e9211ec1b1013a00f404988430216264411e812e82af06c404e803d0126210c0858991025e04c40ab823d8aee03d46f28e3883f719a49084157826202ac0ec80930112027401e8843021626440978523173e28fc0c280f31ad102ae00d803d038602241168d3f1d160824055801b045a34fc50a840f1cf9024e0d88089003608b469f850902ae08f40318a45012607ec19f816b076a1d14790423d81a205ac115924083f700f409780f30216209c0ab823d173e28fc0c2803d025e03cc085882702ae08f45ca8e1b06c202f40fd423d813a042c4c881b10112222444287e51082277460741fb8a12070c098822d02ae34fc00d8265007a075c09780f30216209c0448b951c3632941b083271e4214e401e812f01e6042c4138157013a26440d88089003644343bc8297027a19720abc509013a042c4c881b1007a022400d812f01021f9c0ab8d69104e03cc4448b95173e386c51f8361030a0c9c098926503ae070c13391470a721ba43ba41c786e235620e1c1b10e89055e1168d3f003604bc1f68dac82ab27145bb40d184124ce422440898112006c097822d1a7e35a425b8dac811300f404e80d1003604bc085822d1a7e209c0798155041207240ec83f307ea4ce405981b1011239240ab92ed0286268c5ca8b9f1726386c6528a3f06ca206c753901f030a0c0400989ff13d62f543438a6f06e20bd20abc01b02aa00f409780f3013a0224724874513ba1dd43bc86810e1d055601e812f01e6042c413809d01a208b469f8063051205544ee81571322210c4428b95173e38446528a3f113e06144a881430e1a171a0abc12f007a0a240aa89dd003608b469f8d6f06e5055601e80a9025e02740858063051203cc41380d10036268c6908889172a2e7c5cb8e1b194a28fc4c3836506c2206c0c2837f0262050c48f81550a1a23a41348f83272623aa0aac91f104e329480f8cd702aa195c96e40d1803604bc04e803d021608b469f8509077614ec4c680d1104e03cc269840f041628540318aa70152072414480b302d62e8c4ee88e9172a2e7c5c98b971a42386c6528a3f1a620d941b0901f030a0c9c0ab813d045647320abc1231462055c7df83710fde342c666801f05562f2c2cf4123800e2b04359870481a30eec28486cc803700f4097801b038d00ce00389ff188e28c43c18fbd107a055a00dc09d0386006c3f2810b134600f4355812f01020a24019882701e622245ca8b9f172e297470d8c55194a28fc6988361203e06142d085a3026202f411e804505de31a438693130bf615949598495042500ce00d803d010202740e187e50216268c355812f0eaa04c4174870f006607ec8918f590cae173429181230c122e5c29e8d311f8500ce085803d013a04bc0e189a300361f94040875502620ba4068822d1a7e142476f817502d605bc00781111ad20764637803307f11d563a282ef0a12310413442ef803600f4040809d03861f9408589a30d5604bc0fd82ef104a03d43868da505d2150c444813b026a2e544ff8c55194a2c5c2fd8723a096172a177cbf92246158c291914b0b4107ee04087e513461aac976884502862e545cf8b9705d24c846528a3f152234c44c381851ea616842d1929b1b62410c07082310aca001c6238d29175e2aec4a589271831034600d803d010202740e187e50216268c355812f03f634e406882ef0db61d141be82690dd21bcc26b850d1086148c5ca8b9f17262e5c62a8a3f17ca34c42d085a30ac614f43918bf90286061406f860e8e47210c4d180f50e1a0ba46d785430a7e46746ba86a11a150bbe098910f15723f04174828925d10ba641280f505d1034600d803d1a7207ec1168d3f0a123b7c068813105de05d47e083f9803600f404081c3025e027436d874511d21dbc3b58dc51f921bcc5cf8609147e03d40c240d18a123b7c13486ef247d006e1fc801b07760344366cd6919f23614553816b0d07) (ReplayFast.packedGroup 6 0x68c1c882c5008e46c4129887f0432209413ac2730ce1030e00d80f3048e021c42087390216268c87d88cb118e13dc99f8925124e052c0bd81510c5a18ac13a8a4f08922abc65d8a6317260dcc1da8d5503aa31343f18253162a21fc0618455904a172213ac10b003603cc1238925010e210439c89a321f637ac46384f7267e052c0bd8c2908fa0f3457f87830d0e207c3eb83b5172a0dcc2bc854504ea1e7a224ca0115320fe41c8804905b90fe60628338876b268c40f87d710fd0dce079801b048e042c043814b02f630a423e83cd007215a477681a30cee0a5e4f0892c82f7054427b88410e72268c3f28d871a2e440c16582c7173e2e4c5098d2b17ca0e34316862b235a4cfc4ba87ff018a0ce45498af907d627cc4c28579054215245ed414b810e210400d8739021603cc12389a3104e052c27b8151110a1b7c7848b95173e2e4c46488c71196386c5098d2b17ca0e341c78d830c5a18ac4ba93991bc20a5c0bd82ef1d4a17a45584297858a0cac085801b01e6091c23e83d318520c6c16e9051053229f457a8ad5207615345ed414b810e042c00d80f3048e0f040a581b31e2a037c178829708fa30a40d0816110ea0d7e016802b20dd0bc607983c11e2a49140b08dd2852f210441389a30fca21fc5ca8e1b1d4a2e4c5f28ca518aa1ce4386901f266a0d942ff87f3052e0a742a88af11f41052e07983c10216021c00d824702960bc44f082731cfd0bc6420882713461f9443f8b950cee19c417a82979082268c3f2887f17262f945ca8ca50e720a5c4bb933f1aea232c17842979082268c3f2887f172a329439c84ef09ea0a5c34282f18e0e378a14bc84113461f9443f8b97130e2e4c5f28b95194a0a5c178896f129223246ef42f19282257c481890108aa1acc50142979082268c3f2887f172e261c6988b95194a3d3c6f18bcb0d662e3c05d85a0829703cc1e0810b003611f4614814b1c9a3b2c29d826f1a09052e0798c2908fa042c41380871082006c12389a313c21dbc33b8671015608243f180ff0e1a072443f8b95172631546528371180e359c6f18567118e0b6459e40878216006c0798247010e30a40a58ee30cca27841398e4c829703cc0438c2907a611f4085820f104a006c12389a309ee210c4428b9f173a284c5b18297274206840988fa3071e00b497540878216006c079824713461f94043906b0cca0a5c4f08b611dbe32d48814087803603cc12387e50216083c41289a311122e545cf8b93172e2e7470d8c55194a284c5f28d3116c60a5c0a584f710864cfc6c3808705e21be438087071a162ce457d82f50472401c39281450ee631a466686ab00f633c217ac54110590bc627b87e51346210c6c3882511122e4c5f2933f173e284c5ca8ca518aa254445088a31a16401c0a28c69199a03f42ff429781e6083c085801b0cc2199490387310f65052e07981690782083c0858f15248a037c989870d124e49a2043c20f104a1f9405289a309ee210c4408b95173e386c5488a13052e47bc7528ea705de052c0a2808707120d7c16390ee810f083c70d8ea505e2001c8a78a1f010e3d4a178ce1b20050bbe4d188250fca210c4408b9f14262e541c6838f16de03b41648f03229e1534416429790861f940988fa3071a0e3c0768d8300220cac1649331000e287c043428981e611f41e987ea84cb03cc1e6811d034506c63f288411346209c4408b95173e2e4c5cb8d2b17ca261c0d841b381e60f0478c41b194261ce427b81511ec643ec8d6933f12ea3c241c68b6f118e3784195817b0c5e35ec6aa92c90a9e20b20bdc32b21de40ec7e98b1107d62b0c22a81b30805042e00d80f3048e042c132828902f60f341ec81b1045b054439c87e51086265c27b8d87110e345c5cf8b930596284c5f2838d01da360c99f8975065608b20d8c289003603cc123817b07b21f94132810b1086265c1e684f7041e06c44148731110a1b7c6c38b95173e2e4c5ce88c9118e386c5098be516c625d416a8d0b052e05146c0429790520a5c666880101fa3d3216ac6bb0df61d7a14bc829045a0ca41b0838906ba03f487a422d8fca24bc5e789f3130a2b0c453854f179905ee26082970512042c00d826509ee3cf407982470a5a12ec25f8e812486106416a87e902f6018c09781b10e7205441168853132e344c5cf8b931522284c6958be52342360c31589751a662f5437f417b803603cc79e8265052e3a0429684bb2486235c76780090016068c0cc817b05d309cc33242d5814a235c7678009001606640bd897e852f006c79f827312ad0a2614480f318520f4c1328f3d0036255c0d8853b098212ec74088d72486404c767819885134dfc00d4265803603cc7c4937f12ad08f654c8bd4846319b478c422d803603cc115ca1d24ea070e1ec9016836303cc3328f8482730514877830b06f60d7a085c10b098104ce4628c9a8217042c76c812f84e6006a085c01b021613041398742821724d47a3852b01e63d1c1ec801b048e0f4c1e083cd137e20c464d8959118a1efc47384190982042c13986d482171f9436d8fd50e2203fc4148b731f622a6c165828881e7043c00d40ed865a20e41c640e1827204cc62340d1864e444a055c3bb2501027614e909281271d043ba40899e060c3201ec8251346322200dc22d1a7e00f404e801b011206c4049850d11d2)) (q (ReplayFast.packedGroup 6 0xf0473f88e90e5e042c0618827048e268c11887e3240e02ac4448b97173a34c44c38b631846242c3af841f01761bf46d885a10aca4b9a055c0f3015509961328390815730a4055439181e6021c12883c11cfe23a400d8231240e091c3f1811b0216228c0618827134622245ca8b972426386c698898710ea06640318c950b4616840598521003e422a132c01b01e6091c08588a31142021c12883c11cfe23a439782f10186209c4d187010cfa0a243f28889172a2e7462a8b630ba632f41328aeb0bf617d407e8550851303cc05280aa84cb03cc0438251078239fc47482f10cfa029408587010036091c45188a10e5e030c41389a314161f2c41e887f173e2e4c5ce8a911a562d8c316875f0aea1eec47d936d01560a7418542518216030c413801b01e6091c4d1825104ca21140a88885172a2e4c5ce8ca51a562d8c144866d0cee1c0439782d50ebe18b431585d305fe2284505839111ee0ed21c8c4f109d6377a17fc82712a10a2606182510216209c00d80f3048e268c1328845110a2e5c4c38d31172634ac5ca8ca502a2021c3f18373051213c42758ddf07221c9439788e90ce20bfc22486ab0eea1be44a844499bbe242c82180bb1a66168c29f86868723006c08580f3048e268c132884502a2030c4138885172634ac5ce8b6306e60a2427584f11bbe1f8c5cb8987010e18b42b38391240e1d7c60c86fd26350e4613282510036054442280c30216209c0798247134622145c98d2b0c5a159c31583730fc62e5c4c38b95010e23a433882ff26c60bd450586bf13bd0dce39a8d6c8513030c128810b104e006c0798247134609944228885173e284c5ca8151010e0a2490386bf11d219c468582ff05ea401a144c0c3003609940a882510216209c0798247134621144428b9f14260e34194832b0fc6345c0768b9d16c62e5c4c38b931a562e54043828911d219c417f904305ea3c0a17fc0f307a63c8a144c72f0cfa1d7c31585c90dfa339a132c2510186042c4138087003603cc12389a3041e198419c86650e02481c4448b95173e2e5c5ce8ca5142634c44c38b630ebe1cac125824d01da0dcc1da8d6b13bd0946061810b104e021c00d80f3048e268c1328251041e1c04144833911122e545cf8b97173a284c698898716c61d7c395824b049a03b417f837307220f4c17a89df076b20fc3dd8d16872303cc83b924486e7168460f853f002a196c2a086871a2e3a3c512803f01090bfe00d810b01e6091c4d180c304a20a240438265041e1c04413833911122e745b1875f049a092c3958b95194a02947e683d305fe15fc9528fa3002244e217fc10b003603cc12389a3010e030c13282510672209c4448b9f14260a241078701173a2d8c3af824b049a3f341e98b97130e410c17f872506e6192217fc0ed1066219c68b838d0f1a0bfa1b9c0f304a23f341e9801b0216091c4d180c30512021c132820f0e02209c19c8889173a2d8c3af824d04961cac5ca8ca518aa16ec2fd80fd22710ce600d80f3048e1f943f183d31f990a26043826501e6006c12386ab240e19cc6ee4251810e0994061810b104e006c0798247134621140a8872f110a2e4c695862d0c56158c12883d31bba0a2214bc7ff13ed0a263f285bb108a209c4d18885173a2d8c3af8ca30e02046c30642518036021c132872f108a0544061810b104e03cc12389a3110a2e4c695862b0b762e745b18b971a62094408d938d051109460438265003603cc12381a300c602946908250851303cc922801b010e0994397884502a2030c0858827048e268c4428b931a5618ac5cf8a91172a315470d80df1ba62ae408d84671d4e00e402b82890e0216fc42f843f236217fc00a903c84cb1c4c7eb42518186042c00d80f3048e268c39792071946168c3af853d0e0218220a5c8d11211030e0798087079a34f480c801a810f042c00d80f3048e052c1e680c31dbe27840ea8671003603cc123810b0296030c76f89e1079a075433b87e3010e210439c89a3104a21fc5ca8b93172e31546958be51a62099414b80df1dda046401c870d1da6359c2b3933f06e209448a94297994a03cc1e6810b0036091c25e8199026221d4316862b002215a42b2901f26d9099662a801b0e72042c079824700c6325405984bd0e1a09940a682970b42167c3598c68852f05343868c550c32159463485f484cb18b431585690aca31a46b385a301f61afc9b641d59e2a36640848c948187052c043884100361ce408580f3048e268c27b815102f630a4061897517da2cac65a862d0ac60754132882510fe1f8c33b914c84cb03cc338826483ab006c0a59018818703cc00d82470216021c0a5817b185211f40a883cd10821ce40618bed165618ac0ea85bf04ca0a5c33841d5803603cc123810b010e21040618bed196a0ed439c8151165618ac3168bf11426249449384f702960f344d181d507f20e4416287bb2362313443f8b1508a907565498a97130a2c543d692930b91030e0858925124e006c0798247010e052c0bd815109ee210439c89a321f64cfc46388cb01862cbc6958a6514262e4c1da89f90f06292c5008a9906e6075416e82530722030419c43738216249400d80f3048e021c4208739134643ec46380c31a562e4c1da8783153227e452b8b2f14262994493814b02f630a40a884f7079a00e40028eed0672) (q (ReplayFast.packedGroup 6 0x374c65c801b010f02ac0cf80d5010e06c638e860c821706440798677097a06c40c8805701e62f9c33b84bd0166211403181510036042c5ca8b9f1c362a44509827306be0e4475840f384ea19c425e87e7003620a411e898901e63ac213ac057003602b475e819f023204bc08d4191908a015c1e983cd032e064413a8b2f173e0ce4115812f0e3a1ddc3068739270d0ce602b8197079a0f4c08581b18e3a0ba417881b112ae2302085c8451052262444287e50216264461a427580ae065c1e683d3108a018c0a8801b154a2a44509827304ea2f9c059833906be042c1c8c45f0fca40f21afc82902a22114139801b09ee2dbc7b180ed071e0b2c3c187db1e724a2219cc27300361c7417484f716de03b41c782cb0f061f6c8d4845f05e32774369877a85d323a46934275908a018c0a8801b0fce08ac097871d0eae1dec39286ab1b52159c3bb84f701e603b44c488230f0504be3f3801b105208f44c480f30215015e0a8801b00ae19ec3388677108a04bc1e983cd01061f9c4148989173e2e4c5cb8a91142634ac698837304a21a1c3608f1e84a309cc1238251088e34ca139c4eb18950946188830f053e0a741638e8f09d634ca123c4531e9108f641487e713122e5c6988b931a562e7c5098a91010621140a8845f0d9646847a990cd25ee07841238fc2825f015c33d88450cee19c40a8801b097a20a405580830fce26245cf8b9701e62a445098d311d62117c36592f703c208f474780eb09d640f2055c67b0cee19c400d8fdb010f021c4ee8ead21563232043c739108a054436587e3015601b4982405780ae0f3408c81a280af015c043812f01be046c128815100361f944148989172a386c139895711d23a9c75284f705dd09ce3f2882913122e5c4c38b931a56117c0a887130eae3cac39293630e86408c1164265853e3c0a128ca1d07b233aa123c53f1d1e390c79a423d8036117c5ca8b9f1c362a448668f53251504be02b801b010e117c0a881a307b221143f2812f0d96020c97f8231047a2e7c5cb8a91142634c44c391a11ea64bdc188830f2536168c8a7829f071a13ac7fb8d331212241c5d589a30d2a22da11ec8451fba1302118c7e501e6344a115c01b131a23a40798226825f015c097808703460f643f2884502a2006c115898d12ae23a441381b10e7213dc6658f09173e2e4c5cb86df1b0e2a445098d2b130e231c6c1838d0c5a0bbc19592c900ee4682115c01b0e261d5c3778245032712e40e2412f8226404c0cd408793ba015c04383d901861b4c75940c3821614d4061410b8e263de2079c4f70fce020c4228151173e2e5c5488a131a62360c5b78f63071e0e34076832b2352114c781914f0a9207bc2d140c389ee1ce43f3884502a213042958c8d104e264420c89890dbe345c5cf8b93118a1ee41628a65142634ac7d8843d1b060dcc31580b9039240245b48252810f277402b81511d6206840d1885309ee037c6e9811b00b231e467588290fce26242608b951322386c40d904d1a2e3a94782405787a606840d18dd300ae11cc1e981a31ba600e408d81191fb613dc429873902a2021c3be89971052221436f8b9f1726232446388cb142634ac1c78b8522a5021e1e981a31ba600e408d81191fb6006c0558a1d010d02ae36584f710a61ce40a8899710521f8c44286df1a2e2e7c5c98b97118e232c16e8a131a562f944c38a7d1b0603b43158975168e2b5455a86ff08ae316a043c3d319d5006e00d80f30456042c00d80f3048e268c04380c3104e02ac0978193108a09cc47482310e1a03fc71c8b95172e386c62a8ca520420d94753881b0bfe407c9898d6b12a2007c4528931179e29cc57689f3130a3f441f582ad0aa20b243e688cf167d08c63389052832703cc09780ab0216030c41380870036091c4d18193046222243f182730ced08c64d18b9504ea06ce6528c551c36209c38680ff0461064e097810b018602ac4138087003603cc12389a303661c3407f81930fc622245ca8e1b18aa3294118c3610bf63eb498980c5092624c411e833a832703cc1e08f15036604bc05580c3010e042c00d8247014a06840b08875002200b4015819308fa41ba0c9c0ff0e1a209c4d187e511122e5470d8c55194a41341b085ff1f5a4c4c80f8493178d04be08580c30156209c043801b01e6091c4d1820f01fe064c3f2812f0782142c43981690a6e0eb2097c193018602ac079820f01fe042c3868827010e006c12389a305d204bc4748231007a2e5470d8c55194a3a9c810881b0bf64c4c49885cb162a2f4a118c7470daa1de20c9c0ab003603cc23e83d318520ba49d081a11f46058c1af40ab8672021c0798251078239fc47482f1015619f41c883b48157042c00d80f3048e268c05587e50186209c12882f111122e745b18b9f15222e5462a8265028e053404383c11cfe23a43978131014a08c40cc870105aa037c0c985d30d0e17fc21f89ff002a4bda055c25101550996132833981e6006c08583390186209c12389a31112021c0798251078239fc474810b041e1c0400d82f10cc2481c12389a3173a2d8c3af8725172a32940b488731cb6142c0618827191a10e44a6892313150a26491931484cb0944178808701e60f0473f88e90216030c413801b048e268c13283b50e0219f414487e511122e5465282fe876b006c04380f304a2) (ReplayFast.packedGroup 6 0x159434d85a08eab15a42cf474d8dae48c239ac0fd13dd1cc64ba87b112e5197e32f82bf258d1cae1ec8e828d9b01e493946c989ce2b22363c879122d192e00482b30c96449a35ec11b03351ac610e8be68ce721048f8465b8cf20f14930462f898a12cc937461981e24a12302c3b91aa5173e5ab8c808b67113c2218d328b630f9c3bf8837102624a445a8885194e25222d7c845071913ee55a8ad709f516ae15982b5001e1e2c40480dc86db3bb456d82e306da0e9a2c3cd01172915f615991dc8aef20f441b89f88a9f0a440aa45218e4a1cc48e2450381fa400a257c0bf188905561428154801b00340ac81e282ab1b24755815488eb189431680bf0b91064605c85c882ab1b1c36486ab04f205544e88475197e39f426082811f0e12bc61b83f3087606443a7874c83230984657815f031e14820aac2850aee140c4d483c7104e09e40aa86c70d7a1ac436486ab0af21cb44208885173a2e545cf8b211c363294548828f02161c040f681ef032214240b283c1191a153c20c83a7129a25441938a0307fe0d722bcc9c524f115de363828f050a04e22bac83d106e31322a2c78510f114862c285ae878f0a1425e41558d561b24363852102aa0f1c2a2828f014e473c19145458a42151415a82b10d561b2430245458d921b1c29083c717820a3c05345218d8e14842a24415882a1e8c461454587760a3c14280a72129148628185211352209c36386c90d5615144228885172a329414782850eba0f4c05383230a9f323421c89ec8a9b14344e2853a8a8b1b1c147822a8a6f22146d08b948a431b243558f931f2e0a3c1e945038d8e1b244eb828f19a111a62348e8089eb224c2ff4265848e0c44132830e89df04dc63442a1909a35343e8856716722b0c5e98b110b9217a42f084eb0b3e2c2c5808a0d147e2a445f28b3d178613bc59882a109e304f40c242a196722a0c4cd936d05b6116c9ae83111206186c15089211bc225ba277c99b07d2138c22289711206250437f44eb80d201d49b644b7835a17842df8bcb0d6612dc2ce859b09761f4462644b7803635340d685e90b7e0efc5808371039212dc6cf84d39aa2100225bca0d17862c041b88be5161628fc39984b70c3a21346268185097701a470a44b78d66266c1b785271c9d125635983711b2111f63128b27165231542fc8c690d662b42239c9a70b7a249423986b30aca23245688beb12dd11ce4928827134e31a42fc8b19163e2f945a08bdf1aea0cc44a484e31bbd11565828cfd16490ce64ea81ba840706b40a1820301ee209c149828d050e275424186d71c220f6c65f889f132a214c2739031118a018c0c28a37146a32945f2895112ee1be47004203850e0a342418339021a075c04882030411111e3898774804b00947b7433987960a4c14689d509061b5c7088cbf07b640c45538091043a0ce4943831d1b364bea1edc6d71bed0ed600d826d02710bbe5788a9684631f947204139803604e40f48279046109d607e80eb188d093e1f3829b129a3abc1ae423189820f6c0b382751f9a0f6409c81e9041e08c4414866113521c04177808f0afe066c06f8447172a0ed462a86ab049d111e44288331ce50ed65ca8b9d18aa2d8c2fd875f0b763262177c20f0e020f644d488290782003c10e844710860bbc4428b9d16c60ed43af44478a1a100e3a98e5e85df08740b382ee876b14ac63242ef8d5614ac00d8dcd03c610ec2348cbe84eb14e47e6424f8cc2083c047857f033616c406f8e0e83d327747c04139841e08c47e683d910520f04115801b08be1f9413a8f81266e2634474884319962e545cf8b93172e386c5488a1317ca261c1da84f7049e04e40988d83071e0e345b782ef05920cac87791a1208622940f48402827313dc7c0898d0fca083c41486610336037c6e986411d4a3a9c01c86ab05de24244658138849f13dc42187e500c62f9c188830f1ea64bdc059829f059243bc74791ad049e2a1a1dacfcd1f0214cc0b383918442473213ac08704ea14343a9835f8442440213ac23104563f341e083d9041e1f944d7801b0d92117c4148889172e261c484890b173e2a445ca8ca51c362e444639255118e232c37d8701197a2ce45d08275116e353414d8fee84eb117c3bf829f11521604185806b00ee1da2115c3d3014e198413a822a867310e43e382f284eb198413a802d274109d600480a707a619844bf8ee3005e449c2be85b284630f341184251913e246a11ec503074e10ac29d423192fe19847758115256908ae7d181a0838715fc0ef419780363e1c4d487010ebe1cb41428eb083270e3c246838a832320a46858b3915de06442de93670b0106462fd85f501fa173a097d27f07ca2482085c7170cda046c5c98d2b0136066c0988caf0c56155c95c409b80362f9c04d81931be903ce3fb8803110a18ac061cb2d173902ae08d866d0345015e02b808784f2006a02bc057143a070a02bc0570036021c07983cd032e02ac115812f0e3a1ddc11880c28157015c0798197079a021c055884500c6054400d8339173e2a4450982510fca1c4c17840f3810e02ac422805700c603cc5f380b3097a006c26088270216117c3f289a3195622041648b9f13fe2a4497b410b991a277475686d308d24dda043c05700360f4c0468fdb1972029c6e98087097902ae25e80570216029c0c88fdb011a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f04985425184a2202c00d89dd0ffe09b476247ff821e0946405850904a219c41e081650ffe350c7d9811d022e013c0288dd5068a47a41d342518036094422f86cb035a268c04187e70732209c1188b9f172e2a446988987061e4bdc2d185a11daa242487286750aa60124348c4250b632bac53d82de8733006c14084bc84a3202c00d81ad13ba3aa4128899105021d2c4ee850900363dfc848839902de45dc67a8d5a84a309440d6880b1012209c4ee8ea90b8e006c04187e719122e545cf8b971c36329451f8a911a62091c2d185a125360a0464684810832038c6238ba91f522aec2d889290d222532071c0e3026e061242fc567176e43447d445358e8a4242128c1ad10162774355825113221d2c96a425180361b0435a86ab035a202c404882713ba3aa42e380830fce32245ca8b9f172632945488be5048e0a0438e8f7f0eea1c943a58841191a14d420c8a0312de252446282509017006c13c81ad1352006c0aa80830fce0a4c107880b220621145cb8d31130e168c8cd885f08be3874460c90b003e34a242fc1ad0fce006c041880b052626a48818b9f152220c41078155172e34c42d0856723364a6c2d1828510be143475883cd048e3234149801b050a3ac41e68827138a2e5470d81ad1352055446f8dd10032453c1ae829f10ee1bf48314877973a2d8c5ca8ca50ebe25343928c9c90bf06b43f3801b0106202c14989a922062e7c5488831041e2e5c698919b173a2d8c5c98be5108a055439683c7235a1d7c12390f890630b1c74a43c7878e006a405c29300360a1408d820f035a26a40aa80830fce0f040b28199015a20c422f823d13c212f44138c89173e2e5c5488d31130e0c3c97b85a31b62466c76a90e5121210945bc423d82ca14241e084bd23ce3234215823d075e202c78748318a1226a400d815501061f9c758872d097a209c6448b9f172e2e745488d3116c616843af86fd23ca1fbc7878fbe902320cc42090d30c9d20264ee8ed08fff19c40b283c1033d1fee70d8ca5104e0d844a6833b1e764e423fccd7f099d1fde4588ac28fdb0b24035830e8fd71b4c4ee871d0cd21dea070c01b05020a3c08780e10a46221c44287e5104a04ee4ee910c81c32114421874711d23e043f38889104a1c7499340339f7a20e40708135027600ca3e3c4df0f67110429445079d02237c2838c9a8f630f4c29d47ad939631fa28bc98d1d721c444ca89a70dae26e2280c6d709231d148f044579bd20e241c38851029e27ea20bc491018232da1fdc9a109ce105a149c28f05250d7e7ac937285270a4c00d41db87663c3484e4197832e05b413f816d032e1134228844f07ee0fec1fa843f0dae076c22b8501138609c41af450184e21b5c614820b020206fc61489ab104a14045ca8b931c363294695835d06ca254419380df0bd21be426684990a2e1e4c3d5866525b51eae39c93848f2721d48cc451790860ef428b4501910a19cc42186651dc5115e087816c888f1d1c22343db8dae0d7e389922a83b705b40cb844d08a2043c80d416d832e1134228844f087e0d7c0b6901b050e406c36b89d51bf20f6c4ca820303b505b61af874507ea065c227816d08a20d7c36b843f089a30a410481d907e6040410589ab104a1e8c1fb845706ca386c5508b9517be140222bc0ff037e12647dd416d832e26ac412843f089e1134228835f0dae1e8c1fa845701be03d407b90bb0f56087427c928702da22145ca8ca524da1be43b984b1190211840ec80a90d0219ba0b6c843108a05b49b94457832e26ac412835f089a114422783f707f60fd43c983651546386c5ec8b95110a115c3a58673123d1e4e0cb89ab104a0d7c228844f07ea1eac3c98a3717b232945ce8501a4da140444247ab86be1d123c9c1971356209421f844f089a11441af86d70f460fec1fa8457110a2e54652926d0e1a1e4c27c47a38122075c1044793a17612c4640846103b2018c598866e89f3416c0b784f888af26ac412850112a2115c5cc45018dae1be4386877513862104421878088af1eac4d5882512a22f7c58f85ff0bf61e4c3fd8ad5170e1fb42cc8543030a0a1c05f861d006604ec3c0435f832e1134228844f07ee0fec1fa8701135a115c412895117c62f7c5528cb505260d7a27cc16b21750d7e0808365110a037c07f8cff108621143a7906106bd115e0cb89ad0e021134228844f07ee0fec21f845702020f5c413895117c62f845528b630a020d941eb8101185203fc6068159225e42ec40886ab09f21d7a280cc2902be30341b244578526065a0d7c17510ca346a0cbc3f707f60fd421f801b08ae114c2808e7d0f46065c1ea81ae832f006c2a78701104a26a44a88be116c61d7c392828f050a0f4c758819718ca059c72f823b197206623d1ce7d13ba14ec6b1930907760f4c41380f706ca2a8c70d8aa117b22e545ef87a3132234723d1c0f71cfa27743a587a30df21c343ba9091180a476a3d1c8270036253c4918c9b05023a6a280c01b08a6115c1fa843f010e27742808e5d077614ea280c0870036114c08785010cf63fb2280c43f0036115c04389dd08a6043c1e9853b07ea14043d188251322210c97a926c8f4b209c1b247a38df21c04386810f13ba393402b8b728f0305d448f905a8efb470c75c41db8dae0efc4ea8d7903b632fc72a82e524d51dae2a0879e8ed3) (ReplayFast.packedGroup 6 0x11640d687e702ca0a4433890a5033e21041db88871c3a0a7414d829f173e2e5c5488ae71a620c3c29484dd09c635745408aef25b2159c2b482de86f706b44c689ab133e26d475d87211f1e1d2c85b906118da1dd21abc04d051a0942026c251009a23044c2828b035a094402688c1130a26d4080820f216a1c8408d885f07ba21141138c3d172a2e7c5c98b970832386c5488a1315ce34ac5f28d310442486c9548caf0ea206646e783fb00c632547b18529016611341ab837b06520e2417b835c86f71f9c55a90ef175e0c341ae837b20110d5e4228f630fce205c411835701120ca41ad829d08ad0226877808886af0d5c22b80190b46167c35c8bca930b273c754485f82ca217a460c04d0526273c36b871b237d217e61e81d90a2a4382060c287099101360d68251009a040406083dd1ee219c4145868f84a206b41ee8f710ce2083c42287e71356209c4448b971a622e4c6958b951c36046c347885f01660cac4bf8c95033232bc3ad81bf20aa33ea42fc1ad04a226ac413868f02360f747b886710fce22245cf8ae70f8e083c4228b971a62284c5488b951c36217c8fe8199026232bc9518011037e46a4073843f27664a6a42fc7e71356209c4448b9f15ce1f1c4228b9d16c62e4c5f28d2b14262a445ca8e1b09ce1cb47b18529235a11348778d33061a0d74736837b86f640a2347c11b04a206b43f38889173e2b9c3e383dd041e21145098b951c36018c05d806f00f60664294813109b2039c1958e6f06b9039e87789eb19aa0d92060c1ad04a21f9c4d5804d0202209c4448b971a622e4c5f28d2b173e2b9c5488b95194a386c52e820f02ca230433886d7225221044a2894b0d1e168c2d0929b0aca217c073897f06c239d439280c10d2e0b9c119485f8aca209c4878441089a217c39282e7129a254434a8a02921f0c441878529053a1084986485f8aca209c220852710be25d449380f88d1f06b412889ab0fce04044138889172a19c4894820f10821b5c5c98d2b1c36297448780e7129e02d44bf8361209a18a439280c106660b9c5e5868f046503e662390ef01f20d924a5c67122e5251610781ad108209443f38889172634ac5cf8ae7172a386c03180bb00de066c29480df1f66045c26b84e309ba0d940eb90ef1bda25fa460c251009a04043ae828b0a3605943fdc751212102de41387e711122e5470d80b5129e2e745b18b931a561d7c4bf86270dfa20dc70d858d1796251414f8c49016e0d72081ce1b104e083c0d6800713d633344f98a31145e2f44549815302060d84246833b0ff620dc3ac80f28ebb06b412887e71356209c4448b9d16c62e5c6988b931a562e5470d820f10821cb44bf88c10eba168c94d875f2146252a3aec251035a26ac3f3882711122e7c5ca8ca50e5a21045c98d2b15221ab435c875d15862ce47a78b111f5211d2460c06f00f623044a5875e92ff253c31580b5817a02d41b0494f817203141b0494b800e402c51881530c59230635685911cda18b489b8624809b0944143804d05261b5c04081ad04a226ac3f3871d11ca21140a18227173e28fc5488a131662438c48b84e711823d8c07685af01c603bc87b844d229d245e36b892c918306b412889ab044e2e5c6988b9f14262a4442287e709ce3d8c2d780b7020a005c00c83110f2e168a026c2930dae230438e804d11ca245c496c9c31965245e0d6808104a21f9c4d5882711122e7c51f80e3172e34c45488b95194a386c48785a30b424a6c24089eb188e2bac7d490671fcd243e0d682510fce26ac4138889172e34c45cf8ae715221e5c188830f0a520a7414d829f09c613746ae930d15de4b5c2cf48e58cae1d22460c28704a1013636b84b1190235fc23081d90a2a34e4745804d001d1e5e4d587e71082221c5cb8d3117262f945ca8ca50882113429387970ed21a7c4bb47978f2e1a263448d088f2f3d3c3cb868b0d1a167c4a8894b0ace207c98047978d9e280c5a58b0f0f2d1a4638b824484a3006c128869111ca230438d89570ce23c42460c0871181239608788c18d2209440d688e5118226bc4cb871b0ce2363a460c251035a2434472820f108a006c348845f0d96020c3f38e1d044e2e7c5cb8a911a62261c7e1890b1cf2007c46048e584a206b4486829312ae2394286874b097e0f7c29d8e81085a1bb463848e5835a006c348845f0d96094404187e7132e210c70e8523173e2e5c5488d31130e3f2c382890b1cf223061ff869520391a4634888c1041e239402b890784da006a472c01b118209444e891eb1d5123060d6869104a2274446083df021e3a0a461c56713f1230612884be8d2309444e88691078213f4234c4690a751a4612881ad0af7043c48642518036020c0d687e704a21a444d186cb08be15ec1079103108a2e5c70e8d31130e3f0c8cd88c08af7006c348845f0d9606b44d1825101061f9c40580e1097a2e7c5cb8a3f152234c44c390cd25ee1fb47e585a11daa242487285530d4e2bac57489eb01c615ea405c28100351a46128880b00362774348820f1d521ffe13680568d23202c0d6825107320f7c08789dd0036348c1408c8c8adf15bc2d042519016006c04181ad0fce09444d186cb08be1ffc10788c3104e08c45cf8b97152234c44c392f7061e3f0c33a929b1daa242487286910aa5230e1e08671003604740d1819f015a)) (q (ReplayFast.packedGroup 6 0x40e05b8251009a116c0d689b102060dec2d8875d0ce21c2a3aec251009a116c0d689b10206083c1bd8227173e2b9c29484d90f8e16c45cb89871a622e4c6958a1315222e5470d8845016e1f9c362829105164a6c4858909023647f426483dd033204c4657902900221d7414d88ab06160de41ae8823025d1d767fb914f07150dee081820f016e0944026845b035a26c43f3837b01061b2c148875c86f7040c0b2820f016e0944026845b035a26c43f387690ce23dc438583b71a262e7c5cb8a9115ce34c429484d709ba138c3da820f04a2013422d81ad13621f9c0318c950622468497b80b306f51ed63388c2d03351da60818165041e02dc128804d08b606b43f3828b216a1da428d91768ed342d44d88d13173e2b9c29484d71cb231aa3aec6710e16344c4208b9f172e38745488d31130e0c3c6d8929b1f86242c99e82df003e325c833470b8e962e2a081c0b704a2013422d81ad13621f9c040810305261c6c2d88807044e2e7c5cb8a9115ce34c44c38311061e14a426c86ed0d560b9a376c5a1121624242b283ff1fed16c642184e70a47039c291410384a20a3405b8251009a116c0d689b10fce0a4c38d81030e9626f428d82e70d5631cc49a88331936221c462915b172d040e0d687e704a2013422d8081020602dc4d882871f922e7c5cb8a3f15222b9c6988311061e14a421084dd0992468497b80e306f70a7c699890f15e64b62081c2510526040a173c9bd1965040e143837a81731084211830f151a242205bc251009a116c0d689b10fce02e408180b722061394073d03f173d02de08180b9016e19c412880e7023a0edc13b8f1481cf040c05c820f04a2013422d81ad13621f9c4138231172a2e7c5c98b971c362a445738d2b1a6214a455f824d09c2039c188830f053e1ed44bf890f0c59039e1288103009a116c0d689b1104e08c45cf8ae704e214a426d84e1049a2afc5cb8987172634ac5ca8e1b0172083c3f3806f00f6039c4bf894f107a189c2c885651212410c7fc41038172083c128804d08b606b44d887e70206440c5cf8b9715222b9c69889870a52136427382e701061b2c8cd830f1212410c7fb42e7816e094408181ad009a26c422d80b90fce440c5cf8ae70a52139c3a584d9172e261c87287c71a622e4c6958a91172a329410788450ce23dc41ee85b10eba433418783830dda1da431685651dc21c2c1738bb70d563fea3aec0b9023a094408181ad009a26c422d87e722062e7c573852909ce13645cb898721ca1f1c6988b931a562a441078845016e19c4031807b033604c43478909208634cc6ae8af314ea3b542a982af0b360c2c2b28ff68d1f1acc2c8873d0c5916c6338871d052a1dcc53386ab20862ad2081c25102060a0c05c80b70ce20944026845b035a26c47b883b7104e08c45cf8ae70a52135c61681ad04a2013405c80b70ce23dc41db882704622e7c54887e708b605942d88b971a622b9c10789b103361c3c64a8eb90166278c487874b0b421aac3b945b1835a094402689b108b6209c1188b9f15ce14a426b80b9016e19c4031894503361d2c082cb7b1f65040e05c8165016e19c41078251009a116c0d689b10fce046c35e819f00c60edc4138231173e2e5c5488ae71a62261c18792f70a52108408186cb25363f0c6d8890b0b62419a081c71d0ce23ae489f894a816f094413f81ad04a2013405c820f05161b1422d89b10fce02dc8818b9f17262e5c5488ae71a5634c44c387c70a520a4494d90431daa242426c84e70d1e34cc6ae8bb9020601ec8668ffa820729d43f38ccd055e052418590291fed02de0d68251009a26c405c820f05221b1422d87e7023604145cf8b9715222b9c69889870a52242c26b8289016e3f0c2d092f70aca34a205bc1ad0fce094402680b90d8a26c410782910236116c0828b9f15ce14a426b8289104e2e5c4c38909118a21f43ae88770eb22e54698929b00f602dc081428982ca48841a18c94820b046c10781ad0462344c41391fd244102e6087808104a2013422d81ad13621f9c1498287051a0a241ab92ed028621145cf8b93172e28fc5488ae71a5634c44c3818506220c3c7a9852921ca005c16484d909ce1da431580b923520412376c7e71026207c7818ad5114a2ebc5b688db12050d5e38e81ad0b9a247c89688e513c6088437b89790dda45ec0fb913a851306b4128804d05260a1c146808108b626c43f38357172a2e7c5c98b97194a28fc5488ae71a5634c44c38311061e14a487284d708420dec460874b05121da442f898f826242423b4c7690e790a26128804d08b606b44d887e710661ed440f88a112060a244a447b58f6a06b441b8fdf189a00042b48af125b12306210845b13621f9c5c784dd118225ac6e348c190821f9c5c7808110be04dc09e8dc713e2463242fc1850c5618b400b80b926190dee38e912d227e23921abc1ad0462209c2618c811aa21e040ec8fc922ed01360d68251009a0d5c1bd89ab0f2d0dee1ab804d04a20dec3cbc27f04ee115e33891fe86f70d5c107804d035a09443f3827f04ee429427488410e72221c5cf8b93172e2b9c5f28d310a5225dc4ba8441089a02ec3cb8927156a46142d04357821e0136128804d050609441bd8357041e013422c81ad08ae089c5cf8ae70522429440bc4e70a51115e128837b06ae046c107804d0106) (ReplayFast.packedGroup 6 0x15a401f85a0820b19c438d88ee802f0a4400b403591ba1f0c6ad4017801a005c145804d01de30a461e84b508d61b6c2304017801a0a2c026848301de30a408d8721216a31bc61e82210ba2486c37584310c1e00d4190400d81de083c02681ad135600343f180170ce215f477883bd104e440c5ca8b9f172e386c5738d31130e0fc408286cb08ba095421a852918b6139c26c8d5d1a6629d45dc844f00f24a72227c2ad24ad04160d689ab001a013407780170afa0ef43f19103173e2b9c1f88b97130e34c45098b95194a386c10788450ce23bc44138c291fe6278c3a5844f086a11d480f90210d22357455d8aef0dee14a462d84d70aa6004465781050335154e62385530ad2166a37bc0ef002e19c40268ef10afa0ef410781ad108a00343f189ab22062e5470d8b9f142630a434888271fe6278c3a584752042329480f8b97130e2b9c1f8844f086a34c429386828d23209c95188e11d4d1a0e4228d5d1576288459c85650b424e5400a803b188e00fc1c744758ce21c7435e8caf04424aa2227c0ef0d56297a00bc291002d09560368f24810b04741de81650332320465c8cf90a2a1a0a00bc00d0d8a06b43f189ab01de083c026915919fe440c5ca8b9f172e386c5098ae7130e095441383f1086a0a2c00b8084886b22942288c2e87e3111426f8528802f209c10781ad108a0ca49518ea706ba053c0a480171a9102163f19103173a2d8c5cb8d31172634ac5ca8ca5108a1b146ae8d3314420fc483a90290aca49342d0803b8076005404243f18ebe25443938dde84ab03bc026915919fe30a41e48199195e057c0ac8f50801b06b44d580ef041e013421a884504aa19c48948ef109ce209c4428b9f14262b9c2948475050607bc0f58443089e046c38e86910dee04c435e8cb9043a37d420784cd07e2126400646f79b0603b48824691835a2114413888520ae2e5a32bc8d90c23249c4b844758dae492a12ac291035a26ac308843501de083c4228827110a2e745b18b9317ca34ac0268c2909060a2c12a872d13ce0fec32b8db520621f643e689250d5631343af8b150dfa1edc23a42558236095483081c11b82095c34842558ea2046c8bb909104aa32bc38b8f5e8caf01340778c29035a26ac3088435041e2114413888517262f945cf8ae709ce1cb44f383fb0a520a2c8d69031083e046c23186ab07ea328c1108245255213340fb84990689184607782910201171e1e49005033110d6077804d077a10d42bec6711a8630940468fb2886b0a4402680ef077a33fc241920881df03bc21a880a8abf32c41d344ff910e2224419882716e912061dd850908fe13fa21ac28701dd0d5e2b2859a847f207c8b241218766346c2be833c81df03bc26082930e3a03bc00d804d024214344748e4d107e12e43a5835722f63822090c29301de006c03f81ad132208fc42184bd191a209c20c8885172a2e7c5cb8e1b147e284c6988987086a1f8c3658fcb0b42120409080e31be215a4623930725062aea090c4b91cfa1c742af812104763d648e6455f8cae184221ac1ad132208fc42180ef097a209c4428b9f147e12e473e8293003601fc2e38143030a037c3a28357a1223dbc74e81c500aa4c4211fc1ad13220a4c077801b00fe013428483bb1c9a3dfc3f186cb097a12b4646882719f22e8c5ca8b9f172e386c6528a3f1a623f2c2d084810b86158c11f80e3233615a4622423f82ea247c32b8e5f1a760d341d340ef851a03ba0c8c8df18d903be149823f035a10d44d887e306ae132461e84191276139c4218887173e2e4c51f8a1315ce34ac29484510abe050c6f885af01da2aec1958b1509762cc4077890f0ad20644314455f8e3a195c2e681950c190d5e11f8293086a1c7402683570dee1d2c49d855f08ee323c1bd8d97093a371402a81f52275157e0d6893b19020f843a5871d128a4ca42668d97093e18e42af817892771d2c0ec85191d391bde0d68293047e10d41ab92ed172e34c45cf8ae7142628fc42281430fc626c4273916b1a2e0e34294841d08a21bdc4138df10656281c55d8d3309760614077890f0ad247ec2cf46f785261d142588125047e0a4c21a81ad13620d5c9768b9f15ce139c2948451108a284c0a1838d0fc6345c20e89e3172634ac38e804d0eea08847b781bf0dee16ec31485670ad20b7453e914500ea4c8237bc6f71ca224ea21ac71d009a1b5c40984831c1242ec10e8d07081e1d1441189cf086a133424c849f04ce157e06a86f6886b0874005804d090632040ec8dc504c610d406a860f123a1e842af4945838225146e549d383b214648bb423f809a0a4c146871d13a608fc89f87a321763824683840f0e8a13e24efc74b26e5274e38e8477191e0dec24e91df048a38240eb8250847f1c744bc8e09047e02448c749798442091420787451aa231840fb8dc49297488c64049458122447c553490f936221141c785290b5e10749c048e5a0a20e22460c38f0a520b1421f831a90ef16cc3c1485f889634ca41fc65722291ed60b782e307661ed478648238dae1dd2409c4830dae1e8a403c22106f91ed623b837b1aa22fca1bdc46b08ee0fca128cd5102de3732081c839107e1e0a05bca0f17dd01360d687e704a2013422d80b702060dec107827f0e3619c47028769936213a40738d128ebb26f4829437b821e040a0d8c5bb0361))) (q (q (ReplayFast.packedGroup 6 0x13fa2eac0ef0ba91bde7db88668bab175414982910de30f4c1fc4655801a1954319467182d608741a580dc8c130b8c17285848bab003400d80a905260a2c336811b1e621af22d3c02d224d15b60eb816f16f9156e26e8d328aa7302427c445786f6087c8ef824480b30164149811c854b02a413ccc81096211ac230405980b2021c13f805985260894148800d052619b402c80a51e0e46d20b9c3b30275016602c80ef84f209fc00d4059852601640b985bb0ac603bc1488225879a0fe2077c00d0cda026c0d687e501de26bc05292210336211409882a5110d0676422814308ad01660b9800d052619b4053819d00b20354007800d0dca259a0b9c173044a0a4c006860b0aae169c13c8caf050a1af2112c1730526003400d860b0aae09fc8da41fb908a050c3164173801a0a4c336413b85623762055c1730b4a05c204dc13b001a156c055801b050a026c05584c0813702ac00d8285035a26a40fd8293041e2114055800d00ae1e241e68827110a042c3928717015604ec149820f03f6015c286800d023619b44e2809b191a32bc46f855719361bc430440ab815604ec33840ab85220a2c112800d014a04040d681fb01560f7413f86f6844b043c149813b001a19a411244579a820a960618628844b1b4c38785528277115c00d813b054a083c3ff81fa82770a9410784570036089437c81fb035a210c09d83f9133a055439683cd0ebe2d8465a8885104e1c5222bc2250e1e0a9437e82250e1e0034152866d03f606b422b829102020f747b84457854a0a4437b42a5844a0a4c3874225801a15b433682a505e2175413b800d054a1b4c2b6866d041e07ec0d68457044a029438583dd034606840558bb308cd1c2e00686d30cda1dcc0528483229a082402e8fb321b9175600682a50da615b4336911a854b0a9400d8279054a006c2b68285023600344b38caf0cda18340cd85d517cd026e006866d01361af2152c56d054a1bf61488fc6854b00342b6866d03f606b415282911ee20f7437bc00d014e19b436c8483190a1e8c7d991b4854b06b4006856d0cda0a4415246338c9e18cc68f457d801a336a2b6c1fb0b4a0a4c00686d322360034149866883f715b400d857d001a1fac13681fa8ce300342ad456d8ada09c40fd456d8ce207ec13b856c8ce3043c0fd463595260cea307c3c1001a19b49309035015517261dd84fd0a7515f60fd808704fe07ea2b6c11b001a19b436c80a52082066a2a4c00d21cd07ee00685490da607ea09dc00d0275154e3a589c30ee11536006866922e507ee00681fa8a93152414983c107f11526148828b052613fe006866d014a046c0b2819a87f300343c44105a43a36aa077c293041d01367db886a801b041400d800d01de083c3ff8105009a03bc1e983f90ce2056c7d9808d094705840d043f9820a006c13c800c83631b843204105801a01340d680ef041e04144d887e307f209fc338827102360f1c4228887172634ac0d8875c87f303bc006804d04fe0fe40d684a3020a1f8c4d8882711122e4c6958b9f15ce284c5ca8e1b01de083c006804d02a213944228d1701da09cc1f8852908a235745408b1309fe159c2b482dc894703bc2518671023a01341e4800d034609dc6144475879210fc22e8c290f26002415981bf20dd0416077800d0f2e03bc10781ad08ea2114082800d1356209c4428b931a5609c413f811b0ce242940d8c1b10f5513fe314894f0b91128e13f800c88eb03bc006804d04fe0fe613883c7823619c40ad41178e721eac8d683f8820b00340778277020103be087800c810b11dc7cf401788f2101c19282e505721e2a006c00d0036013407783d30afa47ac006801b009a03bc1e9857d02aa083c0d689a9020a1f8c08b80852206005c5ca8b971c3632946988987050a12f441383c70332018c65c8fc3233616846d880b30b8646bc59c85490032206c62643c78fc626a48818b95194a209c5cb8d3104aa261c5c98d2b173e284c70d8845026232bc8148011089e29e44ff83c706560f94225835d18b60ab2227d0750a8e1a1a1e3ca0113fe0cac4a7838b0c52159c16e4085835a0134077820f001a0f4c2be81050fc6045c4d4801b02aa14240b284ff172a2e5c70d8ca51a62261c142811b010a3394646882700c632e46278fc32336168405985c3003246ba08bc01b13c20a1489a410581de003402683d308fe1534077820f035a01340068105108a005c1e9857d1352006c0aa872d022e209c4428b9517262e741428e1b1a562d8c4bf875f0df20f1c0cc8099238232e21e3c131195e18b4008900a822f0134077800d07a60f1c2be410587a615f40d6801b050a00fe23f91e7138a14241e984bd095a12e431a4017809a03bc00683d30afa40cc00d400d81de01340d6800d002e19c44c2857d0e1626c43f183bd09ce210c4438b9f15ce14a422e8105185a041400b804d01de15f40d6800d130a26c41de86710e16139c42187e3110e2e7c5738529087e1174614845107e22e5c6988a131de2083c0cd856d026232bc12e838d071e004452f803f229d041602680ef001a005c4c2857d035a26c41de86710e16139c42187e3110e2e7c573852908ba10fc614810508a20fc45cb8d3114263bc4107844f03363ecc08b81d711ae128c1be444f826232bc12d8d83071a0e3c008820915760cac623803f8d56) (ReplayFast.packedGroup 6 0xe8425381db06460a4c143828d1b9a2a9c0f981dd8e26341a0edc293050e0a340e2c71308ad06be004800d01ee225444b83af026205d47b381850cfe009c03f82870eda115c191413b863a0c7c146837b068e2a9a012c3b305620acc0d78d511ece42a2006c025001a24341d984c509660fcc67c813b035f33e46a883b3056a0acc7b38d1b074e3174435833f06820714309413b863e028c264400d801a142409d83b31ad233e4232855e82770ecc7b382b309560dd4238839d0639003600681db1aa20ecc09d828d035d076e1d98d7d073e37ba0e2c00f0f820774723831900c106be0ed8f0d02d60cfc1d3837519f20b942d5849d07e504ee143828d245900361d9800d1afa04ec19f81ac801b346c006816b035b0a345534025804a12fc0048025076613146a884b307e633e472b81af035a19fc44b8859074210b413041ad804a0ecc25989cb112a2164014c28d06f500961d98025209e00940148f770766225c6628859056a11e448a8913067a173a014c029004a0ecc70689e51fd100a60128029009b27547bb4029804a0ecc0268029028222fc0908e2082e700242de89251681016600486cb0a82316c59b8d76804b002402c8029035e19fc012893d1f9d00960048059005206bc33f87451aa20ecc01289d5112a331415a833d0579009602c802902820ecc45f8121198a009444a4121856a1e9a012c059005235441d9888b004a417c09041418aba0022012c00900b200a40d7867f1116346c0128f66824f00242f585f119c218a208ec00901a616745818b01194a34ac61f85e90c51034e00485e50bde18a46f18ca5164d026e26e896912c634cc4528905130e2f744a4402987660ac46be833f06823dd420884050f161e9c7c68029181501660048173035e19fc026c1730766013444a800d127901361d98cc5056a38ac1ba400d9aa20ecc68d905f02423d9c1598c81064a10ac18f40098012071400d8059001a01344ab826d221901360e2801b009a06b409388450012016404d800d1346128c3f2845f05d2034c413888127062e545cf8b971c36329454889872042407c06ac7ed0281034e0e28059001a152409384a3009a19a4112811d079a4e5c0d1901317ce0354069800d00b219a43058d7d06ea15541604549838a006c14080088947071400680590cd2006c69a8008838b128c02c870f00b207143a58009001a19a43b983c785061b520e2c00904e207121a7c34f125d07160e2800905060f1a251c271001107160d6809b001200344f1805904e24432093c059001a049c174800904e207121d8c2c50761083e2bb930e838b00240e2812700b21d2c1418059001a1b5452f41c5821e049c02c800d094623a488641278012049c13681c5024f0164093871b035a0024486828300b2083a251c28700110f1e02c871b041f00348844127824e0f1c10743f997ce128a1e3c26d0011083e09381c5801205be138801a824f05bc004812707f20a0c1e0416f821e05ba0bbc8c722c505be0048281024d050666692e0824f003402c8669013606b400d89e31fe5042e70d8dd0815720d48ae8925182901360a0820f0012013402c87410e1e15f405581270215050600680590cd21c3c3a0857d0b9a19547ac85570c0d013602c85cd0e1e0132092c36106ca0aac88b41119206256c4a440ab8b9a0164387820f001a19a4088857f17f2192405586f6809b003402680591749042e0bb810a82372334484410b80b20034387857d0b9a19a43194009801a0164334809b035a00243f2810b01be046c0928e09007207140b7801b08be01f417489971f9205045cf8b971d7628fc548898712ae061407192f71722050c4ff8c471506254c96f416f82de0f1c085416f821605bc08d41c58216382408d8059001a15fc0e282e901562fe20e2c00d0216046c02c81c509ff0a3436a41c580b24cca085c10b00b21c74006866921b9042e02c800d0a92042c17481c509fe043c30741c5801a016438e866902161dcc3558549035a0ba4420939f13221d5c004809b0036117c3f28f6f034a12f429c852d104e0fe474e888118fa07245cf8a5103e1042e02c800d0a9a016438e800d0cd2042c7b7840f170607122a6c54d04ee1b522a6c0590e3a0034334877282df0a340854009801205bc1e3c10f023505be0b78059001a0ba4004854909fe043c1e344ff8b4a015a0b7c00904ee13fa005c00b038a27a2004c0590e8a1754378800d00b219a475d854d09fe08840b780091c1214b48bc400984423dbc25c852d038a099c004931082df003402c82210baa13fc28483bb1d3a099c0b7816b1ece38240ef8d571ede33e423293408bab0164006866909fe1c7414680a7023621ea2a6c059001a19a448f85cd0a9238242bf81711a3d13fe02c871d001a19a427f811b0c1a003402c86690daa1c748e844ff821e042e00680590daa153202cc09b001a06b44d780590baa1f9414980ef0f12083c27f854f08be0a4414283c1108a221c0858b9f172e1c9439687271522284c4c3850d0fda2424462866d026232bc00886b1137e46ea358c9091216410c76a88a31a162ce45db90070846453c46d82cb071519b627f829101de0a4c10785d5035a026c4d787e5001a1e241e08845110e0a14085872d0a1a1c9433686bd0d62099a27fc0ef001a0a4c3c485d500b206b400d828b07ba)) (q (ReplayFast.packedGroup 6 0xd1e38f875683ff0a1c00b81ff067b0a3418ec93b187907fe00480170e3e0c7407b800d0286272c273899b10a645ac1468c3d083207648df86ab08023dbc0ff833d086201a403a83470a5211448a7838d1552386c1ad829918410d1e0048add15c232ec698838d071e0cac8288c690fa2425a19ec0090286139c4cd885322d603dc5988a35147228ec65d8d3115c637c41c6838f0a520cb42288d33156a29f46d8878305ba0ac43ee8754863b005c06042038e221b843ba4017801a005c10189d50cc60a1c75d42e993aa1b5c6fc4017802e271c1744319850e4d22174c28705d10c4e00484d909be050c41380f702fa2cc451b8a391c363294698836107020de418983190d6615946d8859d0a8644f218cc009104e03dc70d836518aa050c6b3811d0e0e0aac39e8454862700240be856914222c143528ee10e0e1cf2182c74b06f6087c6e2871303fa32ca174c28d04421c4c1228cb3038207dc160d0610801046e413852915be2b8470d8ca5023a261c359913d0fa2046a15ec009104e03dc0be8b31146e28e451d8e1b194a34c45718ea710360d9429483f102da34cc6698bd514de467c15687830a861f442b3859e802f002400b828d01ee05f400684e70576198c143891f03ba009c21f837b08ee14a482c841315c628ec8ed41dd83ba412215dc00909ce03dc0be814310a645ac05b806900ea04745548adf071a14a41f8816d229d047600488271c3631541b08d670656494205bc00909ce05f4598811d14762b8c1f84017850e0a3400b82bb016e436a15dd21d002e323c01340b7851a005c05b800d09ae0f2c64084190862399c08e42b995522ab46528bed024d0ade1c6838f228a4bba158d29f0011089629492ad20450476004814302fa214c8b58b31146e28d451c8a3b194a32ec6958be51a622b8c1c7852902da047409381830ace1ebc2f186288307002416e8a012111049e0048de30e0e280c4b888f112910476004885322d615a416b8629023a3c9c6f188f30bc6167a08ec0090e0e178450587dd0b3d02de004828d01ea005c86d8009051a03d490e800d030605fc1128027002e135c004817d10a645ac07a80f101ca320420c82b10a5205b408e861913fe2aec49380b70bd617c484487d10ace0ada05bc85322d6049c1c790510fa2159c46380d312e202dc2cf412780122aa45558ca51a62378c4a485ef1b75047600488530ad2047409385eb0be223fc15bd2fd0c5104762b4885301a6047435f88ff11f6280c2cf8da312910476429856901a604742ce87d1118e0b5c59e8b008563214c56f8add194a32ec695838f045e18a42b3856920a108be00485e90bd6378a112c00901ea323c00b4027923e19bc5538366802f009c640400d801a005c14981f9801207e44868829003601fc07b84810fc6268c14090c683f30a4c00d893d050239320eec1f71edd005e149801683b7131c6a8418b831630f20b5c4c720b5005e00b828d050e131c61e8d51004f0764200401785260a34013816b1aa2005c14381ad90261b5c0e081dd2175005e0b5851b002e0efc14689e3050e1c4c4bc416b851a009c0d686d710260a1c0b541c5923e05d4133416ba17605ac10e9240835b00240068017077e0a34013882901ee42bc5ca8e1b06ca0a640d68287077e1c4c4bc89e3035f1d2c84841ad9ece0e548ca40178526005a09dc32505320d9206ec32319f230f200bc009051a0374013800d1052005c07b813b215e2e5470d8287187a0d9467c93428277002436b89cf0e221df206ec017051a003406e82931e1a367c6a889cb112a3314897816b02760c14117413b9f6a30f206ec28d002e11ac6ff4017802e0372014c94f0675005e004800d104e03dc4d5828d002e20cc4428b951c360d9414c8027063a0c941d283a3154e0a4c143821d1b9a07cc9434027827600a200bc009001a0a344d5882701ee009c0d68f0d035e0c9414c83651c362e5485781c5075a146c6a88673056e005c143800f0bba19c20e2cf6700620a4c36b820a835f2a9c85f82870382087412282930e2506b6014828d0277143c0e240278012003441380f7064e0d8470d8b95051a42bc2418f0d0276009c67c82e507360c540d783f3056e0ac400b40278646009c6ea8def1aa104ee2418f0d063a0c9467c82e5073a0e6c55381af0696035c1f98293050e1e2c45e82671c2207043b0824481bb0024006882701ee04ec0fc8cf905c606b414c8313062a0d945518b21051a076c66283a507460ae489783f3045203742dd85fb0dd61c3484841db912a225c20680091aa242fc1d6800f02ea00c433f876f041506b6006813b03f233e40d683a50746076c192822507e60a34149828703823dba112c28d154e08a406e86eb09a242420e2c293050e07120d6c13b03f233e444a8897035a0fbc0148325050e0a4c14681c10eda341c55341ad8012354485f83ad02ea19fc4ea876d044a06b419242259aa2121c143845683f307e41118cc505760ae47b3908084470ea41d58d51056e3d9a0fcc31d063e0a1c146837b03f22a9c287822302d6373209dc13b19f20b8c172839f073a0e6c44a8897051a06bc1bd83f3044a0c9415c82b70f160ac61a5800e844b2a9c06b82930ece099a0d7c349068e1e2c0ed912e827704ec0d7840d1aa106be004800d104e03dc193836115462f6409d81af1876) (ReplayFast.packedGroup 6 0x3406f8687167228045238a5b03720a842948445140634cc153818501c604f410a89ff18d20b6c010840b06622d1455b4021904e1f7445082ab00422cd2205cc4d1a9a2f2c3e8897117022fb2153ca37146a32945f28126854300243838687104e2b7c5718e1b18aa28ec1b2818501c604f427789ff0bf20aac2de82a0838f002404d8d5107ea135c0908827001a037c4268847038e3c9c3c18a79040e3b4c000813d055a28f40c24207a6fa00220e3c847109a0484146809b1aa2070423b83f509ae003406f82070d6623242b28733038e1114153813d026e07446268abb0fba2284493915683a300242b28a4d188e07442a18494854f00240c28a35147234ac6988e630c4d071e004800d02420a3404d84d71aa20fd423b81c1040e1c1c423884d104e037c29481c715be1e0c25b8e1b18aa29e41b285f90a860ab2103c0090e0e211c426882701be0ac459c8c4d1142071c2228a0312922f8c5ef8a3f163e061430e85f8838f002445087dd0e0e209c06f82250a521aac56f8add15c6081c50a876b147602cc0e482ab038e061204dc3bf001a0a9c031809b04421d1413390791ecd026e00482a700ea01a40908827051a003406f843f06f611dc24587810936026c2058181088e1acc46485650e6645ac316936f09c62ca42df8ad1000e29240e844478012359c1ce8b2309c640fa205c00902420a343c083bf0e0e102c35988c90aca1ccc223862d0c4a43542de90bd096d111e5948b2b130e2fb4727440b80121c1c03a8069104e003406f936d0d0e280452d89ff042e04dc223852909c60b6c6ef8d33081615043ee934705522c8459d440b80121c1c413845512922f8c5ef80c71656102a22ac0090e0e24944af896516122f2c31587d1165a1ef2223c00915be2b7462a8a191a564d1c205c333075f2f2c314409b8012048414684770f0210fc0348827001a037c426809b1da62c8c58f8ae717be14a42718c3e81370024090828d08ee1e04423884d087e01d40348827001a037c08886b30aca0ebc271809b0f0615043ee8c5b166e166a1d7c0090d661c1c090828d08ee1e0421f8827001a037c294822515be1f742cc8c55096e17e2088c0090e0e211c426936d05622ce42fc8c4d163a2c7c3ee88a1130e2f7c08843a382ea14d2153c3bf054e0e8a1d4c5650e662c121d1c00d0a6a3d9c55c907886d32134423837105610a9e0048121104e0a341df800d01be10fc1bd847709161e041538f2709360da41d48185146e28ec62a8ca515c617fc4a685290a7e0e8a1d4c131259d0e760048de31b7a359a153c00902420a3423b878106f6122c21f8827077e003406f870709360da41ce8a37146a28e451d8e1b194a2f944c38ae306ca14a427183af0d0e0ea4699813d026e0a9c4ff43af8d6623243998e4e8753002441386871bbe34cc4a482a90747259422a439d80120a341bd847709361c1c3c0821f104e0efc00680df030a038c098813d21aa416c6e68cc50e4a07243c684731a9a2f2c23e84b705430a8450543699066213442390d5030a28dc51d8ca515c614a42718963129222846a74121801a047c0868f67024205062618d5082430b8c1df905f074e33141b4814108160482006c293002e006c140839d002e00348f18009073a00344c680171d761a047c583a4873b005c00d828106fd0036149801700360034140837f073a277489a8d63098200244ee8ebb0d020e8c1d2c9dd1d76323425c88df0c6208842659224874700244ee8ebb0d02247c07b801b00fe210c71d8b9f074328fc0c28131073f14ac848439d8012003400b801b05020dfc03f87e30d960e7407b882911122e545cf8b971c3628fc6988987060206147e185a10d9a04d42a08c4713fe0d84194832d260e47243c1439d802e0e621bfc3d5127a44d200bc293002d0cf61ff8364835b050c0d64017850e005a0d6c009146a34ac51b8c550f0616f49b185f90bf618a435091fa802f002400b833d001a06b427389c31d761a0414686d7088d06b600b833d035a26344d5899f1d76064638f892d098e30f48308190835b002419e8017035a1c7c4e78f7d0d02247c1468822835b0cf400b800d06ea247c14684830dae204c01381ad217607646828e5e86eb00244128681108a050c1468ebb1c721b5c4e18b95173e2e4c6528a1315ce2f941c7852902da10742318927235a253437c8bf6867b0a1c006839d09ce0cf40048017104a002400b89b1001a1f8c4448b9f147e2e5470d839d09be139c1ba828d072a03dc1b0830106fe061403a841307ea453a1cec28706ea005c3f1800d073a0a3461e846b03b2009a1cec009136220944448b95173e386c573828d001214a421f8027243a1c4c07b83e106ca0a641928aa703e6341a1bac009002e0034340828706ea135c273874b051a0774200437580120dd4006801713621f8c6a08b9f15ce050c50985af147e2114264852907e203dc951832b08a22aec25d8b3086eb0a1c1ba439b843e0dea1bac009002e209400681430fc626c46a08b9f142616bc5c98be515ce2e546528845051a14a41f8816d06ea0e5415e92a3065612ec55d4395927632021bad16b024d0d9e6998d5d13f22c5c2e5934686971c4449a8c73242a215200bc287002d07fe36b91e0802f07fc00b8349051a1b5a1a4c71f139646fa0ffc017139607fc48f8663050e)))) (q (q (q (ReplayFast.packedGroup 6 0xd823b5c70b09911d7616a8b388e831c84385871f0eba043c14686d50e120b9c0a187410ed617c40c2476b8e421d74087828d0e161c7c36a82e709ce1c244d88063099212d433984610ec32e7c21f903e8e8326c45ec8b9d0e811d763858721021e0a343ae809f148a3d9c2638c3d1aa23ed23aec6d5098e30f425a8d510eab320c230823723bd1d0633984c88e6b222415d87d70aa11c8638584c08e3b1f7c8db471b93fe1c5e19583608e2b1c44173428f851e006a387c7110e131974384470d93963832317c791116d0ece3e587d7189900961d9862f004a0c7a385c28710151c2636a87488e0f255c32e871122291c0e1438021051a0ce63898338801348ec0044197832e00220b6c16d00111c0642b80088c331864004427584ea002237ece2f00111bee39a80088def1dac00444498892002216ac2d500110bd617a80088de31df400446738ce60022275c4eb001106ce0d9800889eb13d400446eb9d7e0022366c6cd0011140e281800889df13bc00441e183c2002235ec82100111ac692e80088d4b3e640044023804600220d5c1ab00111a069d280088cff4db4004467d9f5a0022095c12b001100f601e80088ce3441c004466d9c720022334d229001119569ae80088c934d1c0044633a1e20022318d3630011187671280088c1f1fd4004460da6a60022305d3510011181e9ba80088bff4c4c00445fda4fa00222fdd28d001117e694480088bef498c00445f5a3de00222f8d1ed001117be6d780088bdb495400445eb987e00222f4c93f0011179e84480088bcb48f400445c58b8a00222f1d1410011178680780088bbb42bc00445d5963600222e7cea5001117366b380088b833b9400445bf9cee00222decda7001116ae76980088b333694004457d9e4e00222b0cc0d001104b609680088abf38b4004455d8d0200222abc67d00111556603800882fb05f4004454d941600222a5cbf5001115266b580088a87179400445418be2002207ac0f5001103de07b80088a7f17b4004452b8bc20022265c5e9001112de2f7800889671c2400444ab8e0e0022252c53f0011128e37d80088933179c00444958bc60022075c0eb001103a60748008890f16fc00440e581ca002223ec541001111ce2e0800888ab16f400440fd81fa002207dc0fb001103c60788008888f150c004440b8a96002207fc0ff00110ebe3808008873b1c0c004437d905e00221b7c81d00110d9e40a8008866b20a400443318bfa002216dc5f500110b062fb8008857b17e400442bb8bfe002215cc70d00110a9e2fd8008844731a40044207983600220e8c5610011060e412800880430a1c010411b998a088a04dcbe506de0dc2010c00d0042024614681948043003406f80210136271c3a5934902860244031807f00d201d4090810d22ea046c26b909082370024413811b087e05b42228221229e060c912840d10d90246006809109ae0c4c8bd810c8123003414682bd021a0244090c1d7016f370c160409b8042003406f84e7051a026c031806900ea02dc48f866308264d241f783ed07ea11dc6e18c090a3a08840eb86ab04ce04346e5840d0262209c4468321058a0bcc8e586490b76060c196914f088a04820c1cd2d06c104860048529044a2b7c2cc8c550bf102de04d802105760f2c004800d01be01a42738853028645ac05b811f1e4e0a3415d810d03ae018c090843f04421d145bf82628243002440c84e710a6050c8b580690a522b745708cbb1a56261c1c781210d7e228c87289050fa2232c0c14121801213ac1d7411f873a111422340b78012139c429814322d601d403487070d0e13ac4ff80b700121c1c4158819128635345e5897122d218a205bc00909ce214c8b580b70a520fc40b682b91a660cd41c640b780122b7c56e8c551a5617e42c686288137003406f8021051a026c41382bb123e198c09080b7023e04c41109091038e098a094c91f2091047e00484e7030a28dc51a8a391476329465d8d3115c625441c7852907e223ec33a8c3e816f002448f80df09ce0a3437c87070e921aac1108129016e047c098837d038f07640dcc4990a39047e0c28a37146a28e470d8cbb1a62206c1c78675023d04a6146891f1582342c5a8873b025204c48ce826706fa00440eb81d9001e129428e412989ce3c240c28a35023e2f946b841218012026c15d882709ce003406f88331092213c09082070bf616ec890811f03090486004800d01be0a3437c87490c02088408f8185026243a4890837d019e075c0fe81290b0600b48e5411f8012209c51b8a3b1c3631545718ea706c214a41f8832b02da0d9a05bc009104e037c72f9091025204c40088185146e28e451d8e1b1a622b8c753836506c214a41f8816d0f2a34548a7409b801a0a3408f810d03ae026c48f80271eb202c682c837a8137003406f80b68043003401088630a36271c3a58d5b051a24ec29a8f67157200b47e288e680430efc146809b1aa211dc058802100c6372a058cd5108ee0efc0ba8865123e198c013865103ae37ec2c140218012026c6a883f509ae0484413828d001a037c0e380211e4e06e434288c90e660ea45eb80b1027a04dc493844503a22aea0dcc1b9088a0e7415384f0837314a42238ae3027a28ec0c240218012008435988c90aca1ccc4bb8beb17da34c45958e64804300243838827051a) (ReplayFast.packedGroup 6 0x23dc14986ab003601cc05487410306153400a86f905721e242458421154a0a3c19d855901521e243a585130aa6115c1b0856c851f211414780c30cd9108635580a905721e242458183173e2f8c44288411735005604a801b00e602a43a082870f12122c10f8421147e00542acc9e318c100562458741012a060c3a589310a26099c4a3813117be061458f8cb50576005439a442183062e7c5f18885128e210449840738e8202540c187e511122e7c5cb8a511522261c210845f00fa0c44187855920863b5448588a30bce043c03945e781ca03c407b80f5055e29bc53b89eb13fa011c0c9c1bd03e101ce3a080950fca1564149818311122e5c4c3842108be242c4518ed500fa064c5cf8a91147e2e5462a8185051a0a040988f8111d22e440db85bb057a01cc44941b7923e197411081b68ab3043c2ac45c3914a0aba2acc1930842153c48f865d0d560a0482444f18cba1b540944421821e064c149801b033b1c2414387128327064c0ce83cf81ee1c020fdc67f05a215320cec1930e82025414981830fca22245cf8a3f003601f4087845f172e261c5488067030a0a040988143026e14240ce84ab03f62e440d741fb8036117c34389ff25ee12f20cec193003601f404a874103061f944448b9f147e061409b80671522117c1878b97130e2e5462a82bb054e01cc73c8455033a27fc995878283271d0404a829303061f944448b97130e2e4c6958b9f15ce2a445ca8e1b08b60a34087819301ee0f3c0fd904d06c214a4255848d0486108c2108909061e2d240c0869b0d3a189c3168455090e20f488b41938e8202541498193050e278c2784547919617aa278c6d518c1064e3a082930e96064c28d84f103f60ae44a544f18daa03d43c8921d0f8209a20fdc45b012a1d040c187e511122e5c4c38b9f152228fc5ca8c5505760a9c243807300ce06744ff8c331daa2bcc76d406780ce13c2039c073003e0c420cec68b090e27fc33f8af30d3e154445089028327116c3a080950526060c3f28889172e261c5c98d2b028621141e781930956132c1df819d0c562424353873c83270f3c07280950e82060c3f28889173e28fc0a1865514262114871845b05262e5c4c38b931a56151c6198ed51212228c0a181930c621a8c39e4193914621140a18de90f6e064c0fd86a31bbd151e5c98d2b172a32943a080950306151c1df43cf812a1d040c187e511122e7c51f81430caa211422d8293172e261c5c98d2b172a31545988067079e0024153848713fe2bcc27f8c331daa3b6a27fc68b077d0f3e04a874103061f944448b9f147e2cc403381430caa284c42290e308b60a4c5cb8987172634ac5738b9518aa12ac1df90431daa14a426c8d5d15de33341e5c4870c190efe5a4828f8d361a740fd411b8dca1ba40db40a1924a172a04ac09502360f5405041dd839209820e1c5a5256106de32782631a3e15640e1411b8236025400d87a70e820a3c49e89d9036e0f0c958850909123aea0dbc5a505023aea08dc095079e0286149893d2699025604a8293021e0a1c4ec84ff0251025604a829313b21e9c0db83cb077e028421f845d0152046c8a640a183ba028456f449b97120aea050c741104e03dc14680a9014245320eec529021e0a1c14684d70daa02a48a687890b72126c2e18f671b5600bc12e81dc8b8718241d340a19c360d9414c80a087971694143828d0daa1d14824436b89ba138c12142a581ee3a5c0c280e3027a43ba121c827194a0a942e182b4836f1e9c04a8741104e116c121829301ee0a3436a8287021e27640db8063148a02cc1b5852915be2b745708ae31c3631545f28a8b1476140c38e8185027a27fc579860d08aa186c88e436b948a087404f8f6709ae490215ac8271c360a941b285cf0a061e7462941b78e82209c22d824301ee0a342db85b90ac614f478581b70a522b7c56e8e1b18aa2f941b082bb057a1be4255894f08aa2fdc6a6904512e6249c88b41b781ee3c2c22d882709ba138c1528a3715122c9c15a818100e6019c0db848705f3189c4b68628836f209c4f58ccd21de29046ae860706ca22942558a9f036e289a15ac0f7030a038c09e90ef06ca3a5c1848aa30fa62c847ef845505790a964138e1b18aa173c1b082bd07d6253c22a8634848703dc2738853028614a456f8add15c6386c65d8a3b06ca0e3c17c8b30812b0a1c04a411b8c120c8a050c609063d025604a87a70142169414985f281430254149891f057e3d6411091d31901025608782930486179c152811b0142355c04a8f67043a1d145b8411b8796320467c831f056a0dac08d42a58daa0a922f3c24307960a4c4ec87a7202a0a3432542438526090c14686d5098632042588d510eaa027c3a28f672121090e22d82930f4e1d042738853028614a456f8add15c6329465d8a3b16de3d8c1c7865505960a344ec86d50bce320464182432235179e36a89d9148a446c05986f913fe179c2f545f393b217ca325c6d50152192a3e0cdab1ecd015602a8cf48f4f1e9c40582870f4f0a4c4e389d90f2f043c75d4795898614422b6c51b0ada04323c8c09f148a3d9c1a1464b8b7216dc32581d08f173d641348e5f21191e261bd84608efb106461e462f97561a1c46489090c5e24123a0c2930e821c2c4ec871f1396444414687208e830a4c3a0435f8ea606fc1af4771891a)) (q (ReplayFast.packedGroup 6 0x2e7c5c98a1315ce34ac5f280a9051a0a4c0bf84f121c60e3c7b18817059618640b68bb7157607d42f440a983da04fc2d2807d01ea03dc00582930da60a3424180a9243a082209fc29304f1016e36c848300b604fa13cc1ed00fa03d407b800b0da60a34087921d04f2143c6a88d7f1d3109e63698791096235fc0b841f58e66195a0f6c3cf00f907a63c286c6833b002c149810f13b23df203ec293021e01f400581798da61242070c6d326a9030e4ec8eba813f16ec153409593aa3aea03ec293001601f438589d913aa1e5a03ec2930e16002c369810f0192030c04a807d030621044428b9f147e284c573809f0286139c598838f05f614a204fc0c300fa02540c18841110a2e7c51f806717262f945738b951c36002c385828d021e03843a286d302e2291410e80b3013e3d9c82d826707ea135c26184110a0614a448e8ccd088223143088d5c82e31184105850f0e8a4ed484840e1887e35fc2458183108222145cf8ae7172a315470d84b10a0614a482685cf06ca138c55d90ef15e20f2a061c00b0da6025403e81830e16043c14684830152108410488850e8a1c4c5cf8553122e284c0a184e7071e0b1419183e124390256149870b23b20a3403ec70b0016006c04a807d052607a406180e102863792061c00b05261c2c36980c302af043c064c7131259030e3858095003601f4149800b101207a40c188410ce62e545cf8b931c36315451f8be500ce06140718503209a0d844ff89f315e62a4c30684550c360cec2469038812b1c2c005847f012a0a4c3698578812b002c23f81830e16025442082930da6277465f8e4d028616943368d63172a2e7c70d8a3f030a018c6468365087239aa04ac70b00160a4c0f4407396ca2a4a038c7450ef101964ec804c80b710546c6400b8e82002c087817c8017043c00580f501ee030c25e40158a360e8a005c01505021d0403283af0016247c1108f81002a01cc04a818300e2278c0bc8885172a2e7c70d8a3f019204c40db91cd04c6176c73e85050a66355c0ef805b080d0326110891f030a018c29691cd1d3a05c40ef8465086e12f429c8ef880e31d0403283af00161be432e8015051a363a032c00b002a01cc3a08095030601c40618179110a2e545cf8b970526315451f8a13130e0a9c2dd81b7026205d47ac8185002201940f581ed02ae459c23980c5071a0e2c06484f30f961f5c9924157833a242448588cb118e22940ab82b6833b1f2c1d9847310060e341c584f320a105e641988430776392c7ad4071802a0a34005829311d23e02005c10f01861d0403882b90bfa030c3a08071057212ac04a800b108219b45cb8987173e28fc5ca8c551c362e4c00a8073030607d40bc877f033907d63a080710956025400588410cda2e5c4c38b9317ca2e7c51f8b9518aa030c00a80730f961f5c0ce83b31a9a1e0c59c86b70e6635d44b78e4f091e05b442f419d9a5621040c187ef08aa05cc15e8327033a0eec2848fbf02623d9c31580110e66224a0cec1430c620cdc0c28733234901c600a8281018617f43a080950186002c420866d172a32947a78071002a0a045cb8987173e28fc70d8073030605e606481850262050c7ab84bc819307ac0f6902280e3005414080950e82002c420866d172a329406187cb0bd9002e061801500e61d0428680710df20ebc15c88e90e9639348bd822122ee099c0ef817901920fb40054071818600540398741012a060c0ce8889172a2e7c5cb8e1b18aa28fc4c38293050223a47268d65028603dc153867d030a3a9c243807100ca07ac0f6916713fe242c5e98af3114624c4340419d83061f2c3eb8293050223a47268d650286211407b866d172a2e7c62a8a3f054e19f40c2848722ce3132061c28d002b043c04a801b00e61d0400a86f9075e0ae436a8709084219b45ca8e1b051e030a00ac01b002a0a4c0ce401580360a1c04a801b0e82060c00a8889172a386c14986d500e61564061c0a90daa1e2410f801b03061d2c28980c320d20e54133871301ee178c1f08365048a0a640fa8324802b0a4c04a801b00e61d040c187cb077e0a1c210866d172a2e7c6528ae7002a322c2f54015812a006c3a0807305260efc14384210cda2e5c4c38b9f15ce2e5462a827911da02a436a878909161f2c00a80c3072a03dc33e83f1256d10864228841018509e604a8741030609e21dfc0950e82060c47c827984f214da061c6d5018509e614986d500e60254422884101860a1c00d4015821e0052135c83708aa18a200ac6ab00e602a400a80f701ea09e200ac6ab012a01cc054874103060a4c00a865d0e121be41358889172a315424d426b8cba1aac47b85b90a7a108415d4015812a006c3a08183002a22245c98d2b05261aac039826b0df212ac15c83bf01860a3e4f191be84d7025400d8741030600544448b931a562e5462a82930d5601cc15d84ff050e006c2ac80c38e2609aa00ac2930d560254039874111ee00542b686f909560ae45a4869d0d360a3c13588410cda030c312426b81521e24287821f18121d2c2a9905b08ae3d9c24f802f0b6a09ac43789388adb060c1538421963e2f7c4a8401591ee02543eb87cb0d56006c03980a90e82060c22a89f917a20054255868b00120aec1438841163e1e245ef848b1dad005604a87d70f9611544fc8bd115a62bac3c18a99090e) (ReplayFast.packedGroup 6 0x10ac6318983101a12a2019ca1d1c99005600a85f1002a002c0198293021e0a34143871f026a26f475d855d04420d7c0ca8244826b04d4019816b08b6002c4d885b082d70054019828705260a34087816b0a3642d4200416b801604d4040803313621f8c0c0818517b22e74103816a83030054019828705261c7c146810f026a116c005808113621f8c0b585dd173e2e4c5cb8a9115ce2f944c3830f0622010c0c9855d026e06bc4208180835f116c87784dd0a51064e26387808303138c465933d23aa25da0b5c033050e0054264413580660054005810f001a0a1c04840b18162009a070c74502d501a64de874b009309a449a88ea80671c8400ac00b0fc6268c0c18033021e01244448b9f172e2a446988987002a037c07880f7002e020422d830f062201a431b8f530592186453b8bb71ff61acc46d89031142170a034c293002a03d407b810f01c24874019851b0801005600587e30306268c0248889173e2b9c5488a3f002a01a4040845b061e06141c1852880d3002c3f18183134601244448b9f147e005418080e1021e0a1c5738b9518aa386c1498033001a01a40c28b31026204d40d7906107ea11dc01381d7021a3a9c1b083f110362aec8a78b15016f111c03e4075843e1e22034c10f01c2012414982870066018c05b8181001601d4031810f001a00cc024829313461f8c0c18889050e03845cf8a3f002a0c045cb8987172634ac5738b951c36075c086836507c20d841f88299064a0cac8a7843f08ee12ec21a82a921ca104c2ba868e802b043c02482931346002c3f1818311120a1c5cf8a3f00661d2c28d8015010201a200ac10f0066146c02482931346002c3f1818311120a1c5cf8a3f0e960054034c98f03090056087800b001a00cc28d80e100920a4c4d187e3030622241438b97130e34c45cf8ae7172a329462a8e1b0e9601a403a840103ae0434389836506c200542ae87730d5610d40c9844526ae29bc156847d0a921924255835709d5064e62d89090a520ab42468423240103861468049821e060c4d1800b0fc6006c03f86cb0092037c006845f191201645cf8b9714a22a444c3830f0622410c87285e68093002c00d86cb00fe043c019850d0306268c3f1888905262e7c5cb874b050228fc5288d31130e06147e586cd0b4204c4252826704d20724024919d1486038422f904303250386005823b0019012602288e90016006c3658e4d08be242446286a71ab613bc43940338306268c00587e30092278c4f0801b00fe1b2c019810f001a037c07081c310862e8c5ca8b9f17262e5c62a8a3f17ca34c44c38301030a3f2c36685a1026a11f4252919d188e27fc0f691ad1aea4c1c279890b03eb22946ae41ed8d4212bc8fd82a68387002c0fc84bc81c301244f1880a80fb172c15e40499346002c03e801b0092116c2d8807d0036012422d80e082af1c4c3784049801601f400d8293021e1f8c4d182871d7615740c18889172a386c024800d01be009c0ab81d7021a1c4c1b283e10de20a64301415780fa006c0ab8445021e05b4005800d01be1f8c4d182870526060c4448b971a622e4c5f28b9518aa386c024891f02ea009c0eb810d0e260d94378836105321aac30085270e0a42449a785bb054e192425582ad14de32f466992171192249c41d897082af01f400d800b0fc6268c0c18889173e2b9c40b80e180161f8c0c189a300fa006c4448b97130e43945c7810f050e0a4c5c98be504421c4c3788eb90d5615748118ac3038a20d44928b5309ae1cec4ba407d851a0a04019800b021e003406f86cb00fe060c4d187e31c9a358c4218885172a2e7c5cb8e1b147e34c44c38ea7030a0c0436685a1028604d462389ff260e2bfc5c78b4f121100ce22f80328093060c4d1800b0fc610fc087870b0092278c4f08531003601fc365803308e2003410f80df17462e7c5cb8a3f1a62261c0c28fcb0b422e3c098804501c10126385810f087e268c005804900360a4c0ab85b1080a01f20cec47d055d055e087800b009211dc21f87e31346060c00d8889173e2b9c385881700fb002c3c08d510aba3acc0fe840080930a3421f80330526055a019c00b00fe268c02c86cb03061f8c6448b9f17262e5c51f8a51152234c44c3830f06223f2c36685a1171e4394821933d009219d42f38a03030a01f401988351fbd055e087870b001601fc21f818313461f8c89a8e4d08e200342978843043e037c4428b9f172e28fc6988987060206147e58b8f0262038627791cc80fb002c03f85a10d9a060c18783110092179c0c284ef2646357c05e80bf16810196018824480ab099c02a8dc4801701f40ce8157001601f4032898d0e1603844d686d313b21c4c7ec40e18e16055c005829301c1055e149807d00ca055c4ca819c82af01f44ec800b0da6070c3a28d7280fb01f40ab89350e16055c260800b00fa01944da898d0da630f446f874318e232fa0bcc6d302f21d0c2834179926e2ffc267415780ca26ac4d48157001601f4070415780ca26ac405413f85de1542054c36104260a9a03ec065001626444ce807d0b4a05e203ec065133e26442bd406580fa03dc07a84c90526002c032807d01ea1b4c0ab406580fa03d400580a900ca169414980c393aa030a032c0a900fa03dc005829300c902a603e80f501e2002c0c181ed027e169442184e7110a))) (q (q (ReplayFast.packedGroup 6 0xf0c7bf40678002275c72685a506fd00de4058399104e03dc005801b00fe00044c8829313ba00dc6448b9f021e28fc75d81850aba04c41c8850907be3a7a01bc80b073203dc005801b00fe2644149800113ba209c72685a510863aec89a88850aba2e7c48f83a08043075c6378235234d00061498000802b4c342d04001821e0054005802101021fa400080f7006e1d2c4e3806701a2116c071870b0e3e0d1c17386630d56050c5988a35147234ac5458d310e3a034c75185a1094a1cf43188bca81c70084068845b00ce00dc00080f700161fa4040810f002a05f41438091062605aa068c01b01a2002c01b810f002a271c3a5820281a3008422f800b0d96019c01b800101ee1fa4040810f002a209c0be870b0246050c0c28a371472386c5458d31130e3a9c0c04067802a00dc08788630a3631cc0108015021e000401b806708b603dc005808102fa0a1c0ce80210002002c0408015021e00dc033845b01ee1fa44138e97053a05f4143816b1d86218c4e3851b136e248c3a58d5b118a2a2c6988987061e034c872890903f61aac65986f91b7e0a9a033c74b10c6271c28d8d5b00360f0c09a853b091210bc74040378042000407b800b0fd2020400a803700ce116c4cd84e7050e02444e593490286214c598909b146a28e465d8a8b0e3a3a3a048c8271d2e3b0c294829b15be2b8470d8a8b10363a9c9d14067806e008400080f700161fa4040810f002a006c49e845f0e16019c38f87450eae198c0a18853030a28dc51a8a391c3632ec5458b6f1be24334132836f1ba1019e010801b08be00dc00080f700161fa404088271e52019c0a18853030a0ea451b8a39023a2a2c3f640678e16006c00a800b0cc606c2023cf53235211cc13240378042000407b800b0fd20204023845b1336024401b8a9f15c228e4294806701c6138c26e82a521de0dbc1be831106b60cec88b8a8f1526159c50789f3015f111c2cf4037806e0004010804708b6002c040899b050e1c7c0878091002a272c07b87e9151634c418891a1061e0a7406891bf0016020407a80af090e4c32068c047006e0a1c3be4091802a00dc08786630f59011e39080378042000407b800b0fd20204087882702fa1c2c048803708b63a5c0238ae1147214a403380e309c613748774047804200040058081006e116c07b88270fd23a5c14d829d1d861c2c048810f02fa2a2c698898703860c3c06990e503f603440c281ed146a15a40238d2b0b3e0da431440d180421c2c0488d3101a600dc00080f70386002c040845b104e1fa474b810f02fa04f409b811f054206ba057c00b01021aac07a929b261a04dc0f64037821e1c2c0008827004203dc00587e90102005400d893d07861424365845f015e14ec6468e97085610b414c80d11a6205d475182691b8a14f47b38237047600da068c0f7153e28e41b080d1030905d608787448123043c0be8001104e008407b800b0fd2020400a886502ea247c33186510c9e158c2dd809108b603d43a486f90a6a0a9c26b903f164503d600586ab0b4234c40ce409190ca198c48f81750c9e0f0c2849371239a203c2534001821e000407a809107320a341ca418186221bb41874123938e1d2c33180c18e261d5a000c76b00020e640058021010203045988a3b15c6043c22d89a7050e0a34294921d0325034e00587e901021acc2b285a08183005404889c706320e62048c00100420e6422d800b0fd202044cd84e7050e02440a1885322d63e9416480c101ca03c4666852915c2261c26490e51a150306005808109ce116c4cd80c1166102460878399050e034c06f828d243a02447ac81bf1edd034e087800b004202041cc845b133600042738287051a48740488131030a030651d81228123247c71e400180420e6422d810f002a02440c080c1131a272c4e381f9243a1d14000817f01a62b84927852880030054048810f03f203044e389cb131a0084000839883f30604048810f09861e02060c0150c0a043c00a809103020304010839908b6266c26481f902fe48740698ae10a52064e26b840081a703c4072800b0fd202045458d31130e0c3c5c78193261a167c2a080d3108e2134158419387ca0fa40c941f9802a043c010809109920e644cd80c10003116c0058081000206765708a390a52061426b81310a6900064cd845b00161fa40408a8b130e0c441878b8f21ca00040ce88a5054607ec0fc8569027a019c51a8a3b1a562b8c17c852883f31fa44cd845b130e43945c78db325bd067600081c300161fa44cd845b130e43945c7808115160c3c1888d31033a0014033819314761374091cae30a5100060e1800b0fd2266c22d898721ca0204545830f062234c40008003088e1ebc16f812314f90676005867f03da04dc9868c470b3e29dc0ce41ed8016061451a8a3b1a562b8c29484dd05f235742b391708387002c3f4899b08b6261c8728b8f01022a2c18788cb09c60b3c481852911422b745718b0917ca28ec4b989710c4606120c9c00b0fd202045458d31130e0c4418782cd14de0abc23e88a10b3e240c465930c83030a341cc40c187723b22048c287073100860878015001600340c08021134e030409580908183043c0c0800b002a00844d380c08303043c005800d002a24f41bf812b1ac505ae4e39348826b0f0c28588630a76323425c84bd085e) (ReplayFast.packedGroup 6 0x60c09b415780021f8c0c18119022e038c26b84e309ba149c1448b8f0d96378c21a8d3300cd04f62228451024d013e000811701c60a0c027867b07a23e42027c00101c6013c273813d0572045c0c187e3108622245ca8b9f172632945738951129a14a41f88de108b6026c3328ef0809f0004071813d0572045c1db804f05063e4433d866503061f8c420887f172a2e4c62a8ca50136407c2a48f4f1bc623f46a68bcb167a0b3c16c8cff01be1732027c001076e038c09e82b9022e138c02781830fc60a0c2938f91111219945cb8841130e2e3c503404f800205941db867b1dde067c7768745009e31aa09ec001022e038c13d867701c2060c77884e71086116c3f2813792fa14a208bc0ef022d048e4249118822f000407184e9022e19ec1e881230232177c563813100c604dc095900d03aa3b9c61480b30e72214c22d87e922d63e9416582c90a522b745708d2b1516261c318831121ca2e3209bc0010246045c08c8ac701c609dc05241178002038c274818313c6048c09581370fc604f4421887f173e2e4c5098d2b17ca050c39c815102f61b7c822863122a634642d788cb2732045c16e8a7f1525050e00086651d6d04f600080e313c6048c09581370fc604640c184e902521ce4420887f172a2e4c5cb8ca517ca026c698898712ea25dc4928927119637ac09e8d7514061bdc21a82a30a921aac3c986f90eea1bbc954413d8002046435f90e5089211d209bc0010e26387a095c27701c504a60008119076e009a070c001076e0382091c27101c712f400d828501c5043e0b69282821b0dc48cd81e51721038e25e800101c60f3410840f78d6a4bfa071c001079a006c48380170126038c0b38665123e06840cf8eed01eb013c965864481c71f8c36581830572210443f8b9517262e5c6528d31130e15244a8894d1e9e407c4938cad1bd62f2c22586c30b4207941b840e1800219dc011810907f23bb2069c00101be3bb401c85aa812700041e689dd180102062258f1c806f00044ee86d30cee491a013c00102d219940cf4023800219dc81b4017800219dc779400d994a3bd2000c2930001002e1d784c880030004005810f13aa034c00681ba80170004069810f0016245c006c70b0e25002e00580170fce00dc19a808101a6003407b899f19120a1c5ca8b9f0126386c51f8a9115ce173c0c2904d016a008c753881b06021f1c0444023801a0a1c389800d0016005c01b899f050e0434069833519122e5470d80f701022e7c51f818502620d8419383e300021b5c08780270ece157482d8ffd01ea0fbc23d81d708c23c8469c825700460912013c00101a61b5c087911a802f0004069810f006e003400580170256009c3898916804f00dc006800b021e005c095800101a61b5c01380e30691009e00680e109ce043c069800109061b5c01b800b002e04ac40990bb133e024c1ba891f004e071c72f40e1801a002c087801701a6000424186d7006e04ac40990bb019e119c19c810d01c21d9c2ae909109f2145420881230ca621c493b41238002002c2c187c512390386091800d006e043c06980010dae002c00b848308ce04ac0708339133e05c403180f7025219cc4208527172a2e7c5c98c55147e2f940c281350c36375c5fb4135832e25d44bb8927083e118a091c037001a002c08780170256034c0008339021a1b5c241846701c2267c40990bb019e048c3b3855d212213e426b840d082214a45718cb50cda20cc329891d0f8a42b2091c00d006e043c06980010dae002c00b848308ce04ac19c899f025219cc5cf8ae70a52047626b8534821b000406986d7021e055c00540e3821e0034071800a81e3209c40d8dd10faa099201bc10f0002034c36b870b006e275463040e58faa1f840728f3b0f0503963ea87e10bed019e2558686806f0394087800101a61b5c086870b243a024c08e8037173e28fc09a812301e200344d58037173e2b9c3e38b9317ca284c0c1800b0002139c42185b102fe065c68c8067071a0b2c1648927235a45144b88baf0d46236209ac10f001602045988185123e04c471e412393a612c41f9410d8002034c36b810f0e16487408e8d51021a3d9c85c8e8a823b11ec74c410d821e14d207ac0010dae043c7fe878108f62852072c00d0016043c00b80d30002204c385810c81c7265438140d3851a0032068c3f70652118a049c001139e002c38f807f0aba3a1a03fc9cf0e3e1b5c049402986c20a9c33e802880cf03941f58abb15261ff430c4037801a002c0c189ab191100361498001006e003408784c100ce14341a54067800200dc4e8810f1d060e6407b800b003601fc00683c31efa198c0a1818507aa28dc70d860b14722a2c03384531cea0a6c0d4836f06b60c2437d8e1880cf0034000803713a2043c74183c31efa198c0a1800b003601fc1cc80f710a60ea41ea8185146a32ec5b78df1146e386c3058a3b1a662eac34388b303550036000803713a20e64005810f1d064dac006812b098100de1498067000200dc4e2880b00363ac4087850d0e963aec4478d5b04420152033c293000200dc4e2880b0016043c75d855d074900de1498001006e275c4058399104e03dc005801b00fe019c06885a51d76198c0a18853030a0ea451b8a351472386c65d8d310c16173c7538b6f157634cc59c81ad094a1b042b3859c81a3)) (q (ReplayFast.packedGroup 6 0x59c413819b0922037c16c87a510360d8401c80210656110c2d9914f162e007c03e415d82ce058c04683e2810f01340b3891f057a00ec0438211051e06742ea808d014e033c5ac8e88810f0ae401d80ff007e209c04384e71a3a210c5ca8b9f0012386c62a8ca515ce157c81087a510360a9c29483f71d25021e15e803f014610e2026c2bd009a021c1088163011a09e416c815d033d058e0c9819d02c60b62043c03b007e013402784e9057a209c68e8843172a2e7c5c98e1b14262b9c5f282770a52050c140819713c612442318135083a092c68c404f857a08dc0138439011a0b62026c271007f00ec413801b04560bbc0be804d057a0a541d78155010e059c89a89e1007e210c4428b95173e2e7462a8ca514262d8c4a6875f0e4a1ca44b2804f20e609e2043c17d009a021c15e418585de2dac646417d80360a14177801b00760af41fc8907123e059c0ce85d5011a032c8e682630a0a077a071c03b104e21fc98c8d74809f06642b082d905760a9c01c8a330445013617783f9020e0b6413c8163033900ee027810100760a44071403b80760a8c02789d5038e33aa01dc0e30076139c0278101108619b45cf8ae7009a04ae22c8528809b038c01d84e7108601343368185173e2b9c0958b971a62284c08c804f02020c040b6814100c609e40598c810a5210640f7817d23360a1e2d18255044505f607188430cda2e7c57384e70a522e4c5f28b95194a060c02781010f9a1f640be8db5129a25c439984ab1f5505b6180819902620c5415988c082830adc0538192809b061408c803b01c6013c08082bd009a11642d886d326750136180836904f2064a01dc04f00760a8c026403b85f2013c08080e3030604ac0b280e1030a046409481991082018c01d84590fce1ac470e8b95173e2e4c5cb8ca515222b9c698830f23360b1429484d709c6137414383a7064e0d040b986130f52129c0a081e11e7205b2253c94d1292019c1ff8d32859f19d4167816d8d82280a0a0c2b102da2c2201dc16502820602000c0010075126e0008ce489230004348448d8002171a244c00121fd11e60008682807f000401f43b580020ed223ac0010e5508ae000822a86db00041b641d58002075211ec001047904e6000813888c300043d8445780021e4a229c0010e99112e000865a80af000402b444980021baa21cc0011dc51086000901a8837000477641018002040220ac00111c509ee000827a8827000466844118002440a203c0010ba10d160008344880300048cc43f980024e821f7c00125890fb600092a887c7000444e43e1800249821efc0011f990f660008be687af000495243d580023bea1e9c00108350f460008658879f000482343cd800246d21e5c0011c6d0f260008e1e878b00048f343c38002486a1e0c001243d0efe00091b8877b000491843bb8002352a1dcc00124410ede0008cdc8767000490543a9800248321d2c00124310e860008ad8860f0004183439980022dca1c8c00123e90e2e0008fa282b700040ad437f80023fd21bac001204d0da60008eea86bf0004773435780023c521a5c0011d890d260008eee867300047c8433780023bc2047c001011d058e000816282c300040b04319800233a20b3c00102cd057e000815e862b0004657408b8002022a089c00102250c4e0008c948233000408c430180020f2217cc001076d0bbe00083d2811b000404640a580020292053c001014d0b660008dd2859b000463d42bd8002199215bc0010ced0a9600086608547000433d42a1800219e214ac0010ccd0636000818c85270004633428f80023092146c00119fd0a2600084d4850f00046f34281800230a213cc001197108de00083bc842300041eb419b8002066a0cfc001033d07f600083cc83f3000443a415d800205720f6c0011869079600083c4838f00041e841c380020f620d7c0010c8506b600083c082d300040b44165800205920d5c00119c506a60008df4834700046434159800205620d0c0010529063e000818e831300040c44109800204220c3c001030d041e000810682a700040a940978002025a04cc001013106660008198833b00040d04115800204520c9c00103450616000804f02020a0c0714181800232e419f83b7074e0c54613417f88f235420bec925124e21da095c001009e04ac080417b894a05b636085a280f301e40368c46826f172c16d847d022f129445a404f8002038c08b804f075e04dc08c817b04f61b140b684e705222b6439688530ebe2d745ad8b5f194a2f944c383fb024646b42a48d7502ee114487287e9185212c41bd85c682f7000408b81370232013c1d780e3030605b44218885172a2e7c5c98b9d194a2b9c5f28b63052205d40b886c50ebe1ca41f88de282eb139c1d7872d07f641142a34171800202949ce416d8002045c09b8119009e038c1488141051104de071828b009f000408b80e3009e046409b84e702da19ec1e8827b0bbe2b1c7788f91026232bc0b3806308b61fa4365801110a601648b5852915c22a2c4c3831120864394718416d81c604dc273804f022e060c4f1884302ae1f8c4408b95173e2e4c6528ae717ca14a41f88451024e026c0a14157800219dc75d41378002013c08c811701c60edc0b280230252177c42081830fc621fc5ca8b93172e32945f2898702ae026c09e88410fc6) (ReplayFast.packedGroup 6 0xd02029c29503ca0d5c1e981070625014602c8047052202ac04380ef02e2041c02886d90cbd014601f808700b20ebc055804701de0a440b881670896139c22d82131921011e055829500b20ebc043803f0076209c00d927502aa04e40e1830702ce020c3f4819f02c60f8c06f811300a2014c2cc85d7094a109c02382a71646315455285cf01e1011e22f85bb0a421d7c5b38a91008d03c65448b5d1ea641743af40ab80b20ebc043803f0076209c05580f1052208ac3f38c89172a2e7c62a8ca51522284c573894d1e9e249c09b88430b621f1c273844d017634cc55d81b9162e001416485cb061a0e241a982a6826f00fc02c80f10076021c055829104561f9c4138c89172e261c5ca8ca5075e3d3c117894d124e254470d8503173a2d8c5cf8ae718aa02a4075823d0a5208e4271896500de04dc3af89ff11624a9a11ec03f00b203c401d808701560a4411587e7104e32245cb8987172a32941d78f4f045e315470d844d088204da11cc03f00b203c401d808701560a4411587e7104e32245cb8987172a32941d78f4f045e2e7c5738a9118aa386c18885290536138c09b422f8d8a116c811422b82ce0a941ef83dd014a0f5c2bf81d700c20e4c97940f1807e00ec02c83af010e209c00d815502721f9c6448083172a2e7c5cb8b9d194a2a446988b63048e168c3af84a50e5203c441881cb94062532078c059075e006c0aa803f0076209c043813919122e745b1875f01061f9c5cb8d310b4612945148ba90e4a07845cf8a91048e2e5465280ab0a12397c11e89e11a8902ae0778059810e00fc01d80590156072c11580f109ce116c2948adf15ba2b845f28987045e1fa48728b8f05ea2b0459c8b510e7608e2117c91f02ce0af475d83df111a0afc32882e9028b16a482440f184560af400d81b1027102ae02c891f057a021c05580f11d76278c36b904881e300ec0558087007e116407883dd0b620f7a078c03f0156116401d8059010e209c0788c89173e2b9c29484d7074503c615e8ebb13c61b4c32040ab807e00ec02c82bd010e209c00d81390fce02ac644808310862e545cf8b97152234c44c380f108be32ac36582f5171e1fb499185a3225611cc11140f193ba3aea02cc087057a00fc01d805909d205140e5822b01e2116c2948adf15ba2b8470d8ca517ca261c8ec87e905ea43945c783410df22ce411c87250ee61aac48490231196206c117912a86831fa44c38b8f21ca2a2c01d8827129a25446f18925161237ac1638f531822213c2c88b3e85d30e2c13ec2bd03364a5416c422b857a275475b42138076209c652894d124a00fc70d850318aa021c06f82d906c20a9c01c832b1d41072e15e81e502d221940b18027020e0b64028805307561284407864c828b016404380f10286278c0a241378076209c4a689511e9e249c55d8cd3162a2e8405480eb026d051615e86d70c8103c613b8058818b0d8415380c5222d016604382bd007e00ec413801b076a020c10981c3127a0c1c44c8ec9079e117c27b8059028a386c6528c8d0832072c37c84ab0eae1c942928d75033e2fc406f8a911d4e03c20e5cc8d0832006c36587e90076209c4a689511bc617b44928deb0e6e072c2b582cb0d521ef20a2c4f70d961fa422f808315122aa45818bbd061e1b342d08b911d1e05146af4213803600fc1da80830076209c3f38c89172a2e7c70d8ca51522284c12380ab09ee210c4188d870a06453c2e2836107120a7c0758de92256132c7a741b984ea0a9c0048a33088e311a055c03f0076209c6448b97130e34c45cf8a91172a1f9c00d8083010e0af40d680271efe058c08382d908be4bdc36582f517220f4401c830f2646357c19984730155021e043828b010e038e142801a810f0ae401d80ff007e209c15e80e3010e059c48f81b90426139c213822b05d2116c2948adf15ba2b8470d8c55194a2f942e7902110360a9c80f85bb0b963a443278b11106609f41f5422b807600fc0718087050606e2109c2bd03ca2194013819d0c9e033c2ea41b9923e059c15e801b038635cc0cf819d0baa033c05685a91a3d038e15e82b9007603fc01f8827010e059c07181b9084e210c1ee8d1d0012067c0ce8b95173e0a0c2ea80a514ba386c57380b3088e12942e787c70bb106e60718087123e00fc01d82bd104e0a0c1098b95191206e43844213857200ec07f88271c3631546528361054e17fc4938212837300ec41388850dca2042071c087007e00ec15c80ff104e006c0718427108622140048b95172e386c62a8ca50a06173c810881b054e25442e5869516222c5c5b283eb226228ac2fd40e382ce0af428481ad239a067c0ce80cb0ba9021e138890680fb0ab45398a92807f021c115803f009b0a54108815c807f00ec01f834109ce021c1158167009a0ebc4138d1d10862e545cf8e1b18aa32945098ae7052225342948281124e065c03e82a501c6118c3a79091083206e2071c4e70076209c68e8b9f15ce14a40cb83af172a32944a6892712a2210c3f183f121d6228c82e80e28683021c1158167009a00fc148828d05020b6401081d706f611dc10f82508043008416c422b81de0132043c04d051600fa026c03f0076209c15e804d123e021c02784e702ba05f41088d1d10862e545cf8e1b18aa284c573807d0a5105f6140808d0c7a09e203ec197087e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e429481bf176103c6281904d001200a434a813e808b035436980ab00760054413803f108219b45ca8e1b0a062e4c6958b9f15ce0adc22c852904ee138c26e80f10df212ac5fb82b512fe132c312862b008a04368d1815281e3005401d803f108202ac3368b9f15ce116429484dd09c60ecc5c98d2b15222e546528e1b056e209c7a7894d12ca25fc078810d01be066c03182e1061e091c14f90ef05a23d02086c8270cda2e54652895100121a5415a40f1904e1f3c3ed91171ed63d0206ac03f1082005401d80ab0cda2e7c5738b95056e116c4f187e50a521da41b580ff1d7502ae00a8237006602061388050806708dc0b28086802b006c00a80ab24ea070c040803313ae348c1428c8c8103005400d80ab03860352019c03f002a1cb41d7801b02aa1d7c5af898716c228345ae8ca516b600cc01d88270fd204340408de2815700fc055801481ab49d41508285011d02b623e829f0c0d01c600d8057089202b475e85d5033d005600a893d008f0a8c01bc1c319d50056019801b007e00ec41388410cda2e545cf8b971c3632945488a131a62005428180bf006e1f9c041919b1062091c023894d00ce27fc69984ed1ec5011e041919b104e249c50185f90d824a6a01bc03b104e00cc01f88410cda2e5470d8015017e140c5cb8987173e2a4400d82b7006e1be425582f108be1f9406a4037806e0adc00a80470da6277403840bf81d61c5a023c03f108200cc01d866d172e261c00d87e508be2e445cf8a91172a3294413894d12a23d3c8758de3124e011c13281e7145500de00a803f108200cc01d866d17262f9439c805702a246b407f82b90ce200da047c3e102b20c541ec81130325005601f8841006600ec3368b971a622e7c5488b95194a315400d8827035a005404787e70106091c8cd80bf13ba3dfc1e280ff057217fc21f8555059e0c3a05fc01b0066020c01f8841007619b45cb8d310fce466c4c388270d9602045038db11956095483e8066811f00542848165035a00fc4208033007619b45ca8ca518aa006c41382b7004601440ce80df057217fc1ec808f0576254449380cb0d2a078c20c82b4802b00cc01f8841007619b45ca8e1b104e140c0d68b931a56006c39c897f017e00541368f7e802b006c01980830fce00fc420803b0cda2e5c4c38d31104e1b2c0408015195502fe0d6801b04da0142019c01b007e00ec41382ef00660ebc39681550ebe2d745b08b5b18aa32945958be5017e49d4078811712a2227c0a3847f092e275c6a38bfd1231051e01d8827075e25344928951007e214c39690eb114a073445180fd179635d40a3862c839b00fc429872d075e00ec41386fd0bde111c2528d750b7a051e279814f0bd1045e01f82ef00661cb41d7801b02aa1d7c5b08b2b017e49d40788a0d16ba329462a8b5f16b600ec4138165129a254449282851c9a275c87588a31bd62f2c08b856100c636c42f64117930e00fc01d8827022e1f4412a810d0b99045e2f585550b56073456840f18542029c147819d0262059418a8853005e3c0431640bf807e00cc055c72d075e006c0aa875f16c232d401d882726b100ce1778033054640aa019c03f0156214c01982ef003600ec413866d172a386c62a8ca5017e028423f89dd1d3e118407f82b91cfa0d9400489510d7a0fd400f84a5055a3dec45a40bf85de209c0538141010e037c18a8011022600b415c8bc106ca43ac0048951203e0ffc05ac2ad213e1542055c03305de006c0b284810a12021c05082a3127a4c240ce8d4708e2023413c822903c50286365803f0076209c42087e310fe2e545c98b971c363294698898704aa04343668081021e378c2558067140629e44ff8d33047e03ac19782ad06c5021e15b80a7033900ce177801b007e00ec4138739120e015c0198f7f00a2210436587e310fe2e545c98b97194a34ac698898704aa043436680811bc612ac033867f13fe01660a3862a80a30adc01183e1022607e2023c9251146435c811403f807e00ec413808700b20ebc05580470522014413f8053017e113422080bb0372084c652894d01421ab435c8a028143011c01f80bf089a110401d882700b20ebc028808701560a4413f8053017606e41098ca5129a249c6998bab162e2aec4a88e1b0a06315407884e7022e2c2c6988a1316be1d7c5148961094a22b474782db016a028208bc1e1022e168a109c0f109ce00ec4138a8915522c0c5ae8be904262f8c552822f0d5a1ae43ad8a0302461cc46498dd1175e2edc13a8ad505924312117c03b104e140c1d7875f0b46168439484a50c661a1c05a804513fd084e5ae83af0076209c4a689271a662aec10986ad0eb639b2109cb5d16061d7c2d184a5145106e601d88270faa1f841818f41129a2f8c5528fe306b902fe0238087015600fc02c83af00760a4413f805309ce059c0288295104e14a456f8ae51c3631546528b63129a249405f81b9026e1ca4356875e8373209c2948adf1c36140c5708a8b012203ac87b413780c601bc2fa836105760cac11140bf8076209c02c83af008e2b7c652894d124a00fc70d850315ca2d8c56e8cbb18aa021c055829104fe014c27380510faa1f8462680bf0ebe1ab433540bf8fc21f546268b150e5225841588e8f05b602fc2e540f189ce00ec1d788270d8a116c3f4852918ae2b7c57088a1194a) (ReplayFast.packedGroup 6 0x17e45d58a9506760d7414f8303116a1a1435c8e6d1a6e4a6a088c03b104e005402283af01aa32944a680cd013200fc015828b04fe0594148872d15c62b9465a8b630ce61d7c0f286ad0d721584501811f07ea354206ac0cd00e600b400a800f007e011439683af00562b7c5ae8be90a521d7c22686ad0d72280c3988fab12e5033601d809901d601cc0168015001e00fc022872d075e00ac41383e507d211042948adf15ba2b9470d8ca517ca2d8c4a8916f0ebe1ab435c8cbd1cda2e8454c88b506764e2204cc073005a005401d800f008a0ebc01f802b104e044404c8ca518a2035204cc03b007e00540158045001e01cc01681110e5a0ebc4138b5d17d203343af844d0d5a1ae404c8a030e621552088c3af104e0fa4220852915be386c62a8ca500521bf44a88a93094a2d942fd4073808a00fc0158015007609fc0b2829109ae01cc08880df023e06ac2fa855703c9047e1898097043a0d1413381f30dc606a2088c01509ba138c01d800f008a0ebc01f80d50a4e033206ac8271c3631542e792f10051033601d8827001e00ac01f8045075e02b43968a8916ba1d7c35686b901321bf415384470b2e1654050c1fb061d0266022802b0d721ab401d800f075e209c5918b1f154a2f7c2e781ca80e701141458014801f011400a823700e6003c016848301320a34786828b05b102660778044805b00fc022872d075e00ac01d8015104e1b143af8b5d16b631546528be5129a2544875916f208a228c2f58c4d16120dc40e782750b55003e0398281046e01141d780150076135c1d984e909c6122404c819d0142120c7868323064a33e4172802d001e39840668879075a222c48c40a1807e011439683af005600ec41386c50ebe2d745ad8ca51bc607741b84073808a0a4400a404580e60a8c0f280a106ae02ac16c82b9008a275436b923908a502ae0b08374808b00ac02287e9002a116c03982a303ca02841ab80df007600fc41380ad015605941ba819d05b2018c1898e970196033414e80d509ae14a456f8ae118aa32945458987054e407c1878b8f03f503560b283ad074e373421b8e32815700fc01d8015104e13a439c852915be2b745708c5517ca261c153904521ca2e3c2a640a180e60a8c00a80ab014209dc04a40a1808a02ac0158083002a116403981e5054600ec01f88270d961fa406a8165033e0f8c06f80391d2e3ca414d80a1023e019c08889ff023a14a41128add066605ca08ec4e30ab502868cd8b37172101ce00a803b008a00fc0158827108232245cf8b9315ce2f9409e80a1027e01cc0a984ab023a14a40d0844d0882299c55a8ac1124e1ccc4ba4153808a00ac0508073027e04f401d8827002a32245cf8ae7172a32944a68927023a14a40d0844d088229ac55d411d82ca0472039c02b0076209c00a8c89172a329462a8e1b0fce00fc42080ff057239d42f285ff0d7a00241b0867d12a2121c49384a5067601cc45a413f8076209c00a8c8917262f946958b9f15ce2e5470d803f108213a439c852912ea25fc2268441124e17e42b4814d0c59028609e803b104e00546448b97130e2e7c5738b95194a1f9c22d80a1171e14a42718de30572019c53681a0827b00ec413801519122e5c6988b9f15ce2a445ca8ca50fce00fc420845901063874294830f2336091c14f84e309ba129c1678f40808b005401d80450546134402d4045802a00fc420866d173e2e4c5738be5008a026425582b901e213a439c852912ea25dc0cb8135088a097a078c281051a0b640eb8dc309a5028601f8841007600543368b9317ca2e54652882709d24cfc09e8768813300fc420803b002a19b45c98be5173e2b9c5ca8ca50056209c4a68951124e01f406f8401051a0ecc39c852912ee23c409a4045807e210401d866d172a386c01580d502ca011405086f90572016c08b808d04f2026410e81a917f6103c6a880f0822f059411b88270936158416c87a506c20b8c14c8327063605fc1d34045807e00ac06a8165108200ec00a866d172e34c45cf8ae7172a3294413894d12a23d3c493889f008a02ac02d807d01be126c0468279043a03c426b8d510a520fd422181ef1576357413a8f9d04a903c60f18dcd04ce11b421d87670ec6246a06ac277002901f6413866d172a32944a88c551c361af400487a50052111c1ff807c80b708dc0ad810705b209e40b0819c808b005413b80a080570054015829104fe02940b2804503ca0a840ce404580560ebc01d8015008a00fc148827f02ca0294396882713ce210433680f1172a2e4c5ce80df01fe32945f28b6312a21d7c44f86ab0d1a016c368869f22da2b2426b90910dc6096412291df1b19016e01d8827002a0ebc5ca8ca512a225345ce8b63173e2b9c01f872d08b6174c29484e31bc1011600a802b046e01141508dda808b029c11b803f00561cb41d7803b002a209c4f388410cda09fc5ca8b9d02ca15841488e1b18aa32945b186fd00b61e942e982d50abe007c27a402b856e01140f280510156029436a8357033a05940fc81610056442a055c2830029011600a803b01560adc01f88410cda2e545cf8b9315ce2f9406a86d3008a029408b80f10df212ac5fb813f0a5225d42208927056904fe27184dd056903c601f8841007619b45ca8ca518aa386c413894d12a2249c07841178076005407f85f50766)) (q (ReplayFast.packedGroup 6 0x32945f281750269000e0158003057212ac01d8015001e139c01f8853104e00b40228adf15ba2b8c70d8cbb1a5632d428180bf1ec6347466682a31a161ccc2b2809b0c5a054404a40458056000c15c86f90076005400784e7007e214c413852908b611642298227027e2e545cf81a11c36284c5338503017e3d8c003402d8056000c25586f90076005400784e7007e214c41380991c36140c05f802d15ba2b8c65d8be5196a3d8c68e8ccd1a161ccc4bb88c90da60ef2016c2b70056000c15c803b002a003c273852901aa10fc22c90d907ba02941f08467032500ae00184ab0076005400784e7007e214c413802d00562b7c56e8ae115c6386c6528d2b17ca261c65a8d1d0546108404d8d0b008a01cc4528949124a030c3d280df09961eac1f740c38552335c044c7d113f101ce0338be50956005400784e7007e214c01d8827140634cc4a48971065205cc6f540458df2005400784e7007e214c22288cb12e225dc4a08bf70d562412015c03f005a000c15c84ab0076005400784e710a6209c2948197005601142108885172a2e4c5cb8d2b1a6201cc25b84cb0f5644ac044828108c61b5c2458788811307ac0f7859d0b461f645e540739c36065c41391431d4e34cc6ae846300ce3e740f5919a808b00ac00a803b001e139c294843f005a000c15c882708ba0a040228d1d054608440c9819d0c720b62022c197002a003c273803f10a600ec4138b95172632945f2809b024d00b615b8003057212ac01d8015001e139c01f8853104e01cc70d802d15ba2b8c6958be5196a347410884210282023c06f82d90e721eac99f836500721fcc155867e805b00b40398e1b014e0adc00186f90076005400784e7007e214c41385290186065c4428b9f1726284c5f284911a66019c399897711921b4c231877304ee1d12016c2b700060ae401f800f10a600ec413802b15ba2b8c5f28cb51a3a0844210808f11961ce487d402b80060ae409e40038076005400784e7007e214c4138045005600b40018e1b194a140c05f894d12a22494493808915ba2b845718cbb15163d8c2fc89ff21de065c45780e51bd20c2a044c03b104e00540018ca5129a249c0078e1b017e00b4015803f008a139c429852908b6436422685f9059215a40a78f631a322abc15189d5165a1de4392862c800700b4015803f008a00ec00a800f09ce214c4138a8915522b7c5938b9517d23d8c2948d1d08b6436422680bb054627540dc87790e4a048c8d685e9000603f40568088805b00ac01f80450076005400784e710a6209c1f284410f8e0b1c2d88adf15ba2b8457182a31c3631546528cbb1516140c05f894d12a23d8c5b78925199a311c4ff8131174e03942c0830b026e0a7c342809b116900ae01f8015001e139c01d8827005a32940a9811115ba2b8c5f28cb5019a00aa088c03b008a00b470d8c55104e00546528951129a044407e8153124e249400780bf007e139c4298529032e3574666814f02aa118c21081ef110a3e745cb8d3104a9055601f8015001e139c429803b104e45ac6f141118076209c1b283ff0221054e01d8827002a00b4652895118aa386c01f8045001e139c42983e50222037c07f813d15ba2b8c5f28cb51a3a0a8c21083ef21d6228c39c8d74827b106401d8015001e139c01f8853104e14a41f88443083a108414086d71a32302409881511a0a14d2088c03b104e005400780bf007e139c42983650bde0aec22384a5055a29bc53a8cbd13d62e9c0a7916b116900b601f80450076005400784e7104e2b7c5ca8be9005a14a468e81970546084421080cd08ba2f8c5ef8281154a2c7c0c980df0076003c413842719a629bc2be83650576111c15640d5856e005400784e7007e14a421f845b08b243644ea80a5079608242df805d0b0903366f185eb0e664112061c00f056e084467580a7002a139c294843f1b16021c0c986d508cd011615b803b002a003c273803f10a6209c02280991c36315465280bf129a254449380cd016a037c07f80c30a5210fc22c90d9089a0294104820b0bf20fac0e481bf029e3d8c52a83cd155e086439c8a6304a5030e01d8827002a003c04c8e1b017e140c273803f10a62b745718cbb196a3d8c68e85f9114a22bc7d380c2816b209c28185cf1fc202d2066c03b104e00540228099194a25440078e1b017e140c62a82b709ce00fc42984410f8e0b1c56e8ae119762a2c7b18b6f071227ac0988aeb016a037c1a9819b00c60c2205ac2bb18924d2a04cc2b70076005400784e7104e2b7c5ca85291a3a10fc22d845921b2275405285b9041638443d09064808b0adc01d8015001e139c01f8853104e029c02280731c363154652894d12a22494493801f01be03f40cd81410262084468c8885173e2e4c5098ae71a5616bc2948353032e1714699939905ae1e0c31688ad0e66280a00fc33d003d01ce053803b002a003c273803f10a6209c5548adf172a14a468e843f0422021c19181311c15011605382b70076005400784e7007e214c41383e5005a386c62a8ca512a2007c06f81410336084409888851a322e7c20e903e803f0d9415d879b0d2a007c05a402d80760054007882715be2e541f8802b9a3a1082007c03b002a00fc413802b008a0ebc396800f00e600b404c80eb019a035470d8ca5129a25444928927022214a42268d331aba) (ReplayFast.packedGroup 6 0x1fc00180ff1d4e06e4273828305160d9429483f107ee2aec38881cb01362ce40e6c4b3094a00220e5c6d5056e446a0dcc01b05de33b41428956822b000c26481b900360a2c00781b90036139c03f830106720a040ad8843002e1f8c6898b9f14262b9c0b6841b022a06240eb8745003609a482c88d70a3906e6001801502fb0a0c264415b80fe000c0b3815b02e605f40dc81c5a16a45820dcc28b003505f6001807f02b605cc142829105de274474f4173857a3df20adc07f0006056c00d828102fa0a2c85a81811b7201fc0ad801b001e139c4218173066a1d84442419f887e14a20c0c28102ce0f540b8802105b20c5c2bf806082fb01fc007884302b6006c0b983350502059c001891f057a17d438887090bba2e545cf8b931c3631545738be502fa05fe11083c282fb139c0018ea706ca40841b0852907e20fdc1968abb1a66183c5ea88c9265905ce00d816706020ce424482bd051604620adc15b0522056c141800f00fe247c15e817d036205ca0bbc473100905ce0b382bd02e6066a0adc07f00060bbc6768957050a04f20a9c2a3042233aa03fc00300fe03bc091c2110546409203fc03b001e13dc001884302a605d40ad833501de1c7c0bb8885173e2e4c5cb8a1315ce2f94698898702fe1c9439c8737049601fc15e8d19254603b43f187730d564cf4294845107d6048c5e7932c82ff003c0ad833502ea03bc00186df118a05fc36b8483241d05fe007803b02ea056c0778177066a1b7c421888517262f945cf8a13172a386c27b933f1ae2232c0bf845111ea06040a881370b5d06060078843066a22145cf8a13172a386c14082bd03020ca46c18361026217d20c0c8cb0fc6003c4218335110a2e5c6988b9317ca2e7c5098abb0246288c57e80ed2736305c000c0010b4105fe19a8843110a13dc073417782b60cd40a98175001e210c27b80030e3e1b5415b81ed0ee61c948ec81510ce61b7c68c8b95173e2e4c46388cb1192284c69580ed00b2454c9cc8f9b1af641443eb82ab114e102c3cf417584ee00ea0b9c2b705b2044c2bf82e90c3a1e1c9b4415b82a600920a0c119060205020aac2bd06bd049e1b3812682a709c401d41478afe106a01fc2a319d500ee483813c801f000c11b800f007e051c6cf803b02ca35440a9818b007e08dc001800f0516051a0a9c003007e08dc0078291028d0376140823701b9051e93a9070807f003c11b8003007e00ec486805b028e155c14880a7035642d416c8dc3047609420a3c0030076243401f800f0522059411b8281035642d416c80211b860e6c128413d8006130209dc0031a6618ba01fc00f000600ec145890c807703bc00740258006132200ac003097d003e001813d004a000c00a800f007621043398b9f17262b9c5f2813b028e0594294803f02a6055439281db2121055600189cf219625da0a9c1651176354429a4147800604ec4e78025002a00ec3398b9317ca2e7c5738841001e1ce44bb88c50a5209dc21f8240827700940018015007619cc5cf8ae7172a386c19a800f046e14a421f845d0502051c0b28561027504de001897712ea124c09b414780060054012803b0ce62e7c573800f0a521174140844508a210fc5c98be5172a386c4208335046e1ce4138897712ea04dc249836106ba037c14c831b02220b8c83741379aba04dc53a877f10020d8409fc35d01fa0ab209bc8cb026d016624380588077000c00a82bd02d200ea012c003004a04f6151870c826f34cc97c41358d3e163c14b8624804b000c26280030992000c01282710029049e55d83eb16722f3c25284b30dfe0b6a091c8c7157605dc57e847d182d04460df845681cb09c414180d58f6a106c14640cd977e2422012c1651aa206040124015846e255c00a8c8f0b91003e11b800309ae0054274800f008b0a8c3d6400f89ae000c11b801509d20ecc0078535007f0a0c280400f800608dc26b80150a4e000c11b84d7002a13a401987e3001e00ac3398b97130e34c45c98d2b172a315470d8841066a13741d98b8f008a0d941b0803f064e0e9c7df8cf90fde30f42598cd7018704743434045846e037c07580fd0ac2100403186cb0b46242412a854312d60434315403f80520aec54984a5158500ee11b805b01460672015c237004e0af40e28439019609e200ac9570a761194740400f897e135c11b83b309d206041b6849a800700ec413803f002a003c42984e700060ebc396827f19520a441458927005601143e38529089a00b46ae81b90176084c70d8503017e333404cc569029e4c5c7b14045805600ec00a8827001e139c00183af007e214c3968adf15ba2b9470d8ca519762f945b18503017e25447b186c90ebe333434f868d1a1500b6052843f08b61b641058209037e075c18a82d9033606641ee82a08057000c00a803f001e139c01d829110a6209c140802b1a3a084401680450186120c19183250a520b1414c8adf15ba386c65d8098818700fc001800f0076209c00a802b1a3a0ebc273802d008a0844148828110a61cb46548927087e065c2318135064a10745f48bf10532386c50980998f4a0e3c039c1310ac1011601f80030e5a0ebc00786c50ebe2d745b08b5b18aa32945958be5028d00ae00a800f09ce2e7c015903e805b0a841088dda8057000c00a803f001e139c01d82910e5a214c4138b951726))) (q (q (ReplayFast.packedGroup 6 0xe2448282d5065a33ca030c0450246078c0e580150006059c14a8127216a0184392866f04d2416413183130a3a0c64214919080c3078c0228061024e0e8400787e900521b1414a8167002a072c273845b00fe079c0db890b0a522b7c5708ae51c362a2c5b182d502760a6c8d088a900c630442fa836f06c9079e030800f0fd200540e584e708b606dc5c7407f83c6018409383a1001e1fa401486c5002a072c273845b00060fa416388cb1212033403f8bc51092213c548830b053e0d3a030c1e3052a01140b381230396003c0018127014a05c485a83d70afe01840f38a1705da3734215919083cf0a5442e92948277005400781cb08b6000c09d892106520df49c441e3802a072c273800f08b61f9442180e7110d073e0b8822b0231072e0228003024e048c0dcd0b503b605fa0dbd03f178905fe0b2826082ef04641dc412780520a4400a412380520a2c00a404581de00a60018123008a003c00a845b024e16c40938123000600a40b2817702fe42d44034195840a06a4189417f801e00543f28d13172e261c6988b9f1522210422d800301061b2c70e8fc303c20c3c94d8c3312120ffc252929682ef048c093800300521c7c48f817f057a06c2093c123000600a400a800f03ba40b400780150fca00a4001871f0246049c6898b9f15ce116c294802900061c7c0918165056e3ae426b911b02b71d94848412782ca077438483a3036e0e5c13e85db07b1048e00180290e3e003c00a845b09d2048c28f815b0fd2049c15189cb0ef61d5c709872502ee214c0a880cd0dc21bbc4628c3d032a14a41228add040207dc65d8e0b087905de00180290e3e049c15189cb1d69049e007815b002a049c091415b802a000c014871f056e056c4e582772221056e0ad8015001e048c014800307ba08b41ef4123800600a438f812302ee0a8c4e581e50ef61b840ca835682ef003c00a815b02461fa4274845b01ce081a055c6bf094a30cc34982ba804f0af401380ab05b1056e00180290991048e00a8029001e116c02881e50fca1da401482b7002a09dc3c7411d9396038e388839881530df414f8c4908fa2cd2014c0030052038c022409b83ca33aa014c00f002a116c00187e50246038c0ad809b01fe0cd42ee8b95173e2e5c70d8c5515ce261c73a8529171e047427184dd1756357454a80a9005212cc34340a9a09a0cd448f82bd0e221dcc3558c33185602a20adc123001e0054093c45b0b61026e071800f0fca005422d80f51a262e7c5738529001e00543f280e301ea344c5cf8a910136116c00184d7024e0b1418780630772106c17592c2824f0be40b283a7067e499418983c1075103d617c8165123e0af4013834901ea106a091c00f0fca005422d80030136038c3878d13172a2e7c70d8c5515ce048c07080ff066a39d4281904d06c214a427184dd023a35745798a950c1a121c22a833a8247003c00a87e51a262e7c573845b102d038e138801481370a0c00ac0030982038c00a82a30386000c4ab8cea802b000c260800f0fca006c22f8015066a000c01d890d108622045cb898717222e7c54887ed1a622e5462a8e1b01fe3a9c73a809b01061b2c366903d04ca20c48a7812702ed026e0078015066a1f94001803b121a210c440895700361c1c04d87450345026e00a80ff001e1f9400d845f172e261c5c88b9518aa0cd448589090136231c15d82a70d2a1e642a64115920e1302068c2b71ea9026e00787e500362e5c4c3845f12162e4400a833501fe2e5470d8e75000612cc826892080ff4554484400f800601fc068821120e2367c00789cd0246132404d8281090642d46378325064606fc73084070586246421885448137000c03f80d1001e01cc108829120e101ce1518f7c801f003c00180d1042201fc83884e7022a048c264804d10a61cb41488281216a023c0ad852915be2b745728e1b197634ac5f2809b16c60fec8228db505aa1d744658a8317a606e4497877f0c6201cc3f941b990a6073a0adc281087e36e209ec21107de04de0ce815f05b1023e150808e8247045400180d1042201fc1459070822b000c09180d180fe003c001884302b6045409b84e7027a0a2c14882810202120c85a83350ce608246378b95173e2e4c36c81bf1c362b9c5f28557062a1b242fa852906c20d9420f80d0827b000c0dc813d022a01fc7be8c3d03c6072c3a2818f212210cc71e41e3800601fc08a8137001e056c09e8673173e2b9c273852903721c7c5c98be5139e210c4aa8923219625c20e5cc3d08da131c4e788b90e8a0d4485584371d3906e6007800300fe045409b815b027a19cc5c98be5173e2b9c5ca8e1b066a139c42180ff1d4e0d9429483f70506118c36b841f274e478209ec0030992045408083010006273c6b0413785de3e1a08ac15b001e210c08a8335110a2e545cf8b93172e2e7470d8a1315ce34ac5f28d3116c604f427381b90e5a0a443648d7105aa232c46481e30fc61b1405f852908a211e456081371b0629f40e541e38d922324465872d05aa139c6b8852908a223d43af8ac10d0e2bdc69992990652132c1b041b980fe06e400181e30e3e08843a283c283c7003c09e84e71086045419a8885173e2b9c22e852883bb0adc047413d837204f20e7c3291b06072e1c4814f05b906e60078843022a056c19a888517262e7c5738b951c36) (ReplayFast.packedGroup 6 0x131c0be809d02fe25d45648441089a23645d78bb7156a09d44958ad516720df425180ac82171594356812b0c4a1d7c58184cb0932042a054c8c50882113421f829102021f843ea80a9197e2aa455786ab1c362cb45b1875f023e128c0a7854a82ff02ec220844d17d22fc470d8a9114263d8c0548b4305ee05fc165817482ff0ca4196832b1e060df42fc417586ba0d6c1b780bd86fa09d462640a98fc21f5417e8fe3071102760c58003002a003c01d80af00521cb40618291098e05f4086810102fe2b7c56e8ae115ca2b9c70d8cbb1a562f945458d3116c62b244ba8f63013a047c09a80a90f720e241c7830b065202f487740a991b22ebc5db827500fe02a456a41358aca1ab4312859b0a561d7a08fc7e10faa04d43af84a31f561594312811f0932140a04ec0290186003c0bf8add1976062c0018015007602bc3968291098e05f47b18be515922b84545810d0202438c21288d502920e241968175013a0c2a0bac7e102ea31348768308831700ec14580ae82ff00ec061852882fb00ec05782910006053485a8d5102fd04d635c813482eb1f543f082c700de01ec2c9811f165e284c87183890292400208fc62d0c4a052422a89fa821b00ec0578291002a1b64052814d00060a2c08690b508de0822086c0c5054200ec0578291002a0efc36c80a5000627340a6828b216a36ac0f481d0818b0054007803b015e00a41488101018a155c08683dd1bb5043600780c50fce00a4057855701861cb400a803b052204043398b9317ca25d45648b971a6234ac5cf8ae7172a386c1458335029a000c0b2810d089a110405d812b02ea124c1b085f503b6047a0bacd3317aa2ee437f81ba8257159435685a0821b00a405780c3002a00ec148810101ce19ca062c0c3005202bc00a803b052204043398b9f15ce000c0a6828b216a029436c819f0411030e01d80af01860a2c0a6803b0766135c001818a818700ec14880af829a00ec0148015001e000c4e7807310823df415b87e7110e2e545cf8a5d1c362b9c05787250e66030c062810110460cd437c871f01fe14a41b08e750012110420b8697046503160618029001e00ec001814d002a01cc4208f7d056e1f9c4438b9f15ce04aa061c0af0e4a005400181ff02ea00a40578733001e00ec001814d002a01cc4208f7d056e1f9c4438b971a62116470e808302f60a6c06140af801e00ec001814d002a01cc01488411efa0adc3f38887172e34c45c98be51a562e7c5738b9518aa273c057897712ea2314086812b0dae05f40628bd3176e06ec0f386fe837718942b387b311b105f60148003029a00540398841001e3df415b87e7110e2e4c5f280af12ee2e5c6988d2b0aca1a7c469862525364e542438455088e11f44fd410d8052000c0a6801500e62104007803b1efa0adc3f38887015e2e7c573812b020102be007803b0006053400a8073005221047be82b70fce221c5cb8d31172634ac5cf8a91172a315470d84e709c613740ba833502fa02bc0628abb0a4e25fc281829b06164c34188862d00de0432062c0731efa0adc3f38b4d018a01bc2b4929b0b3e129436740c580e60cd47be82b7139e09d42e686f9037502be69885650c5a189424380c5021a01ec05740c588aa1594698806f2536010c2cf869f08fa14ac2a18b3f018905f63f38887172e34c45c98d2b173e2a4422c8e1d010605ec187829d053e0a6c8cd81fb1aba18ac3128a810086159c16f41758076000c00a817d020105360778015000605d40a681c58e22114a0a6c00f007600540ba81010dae000c4e780290e7213a442083350ce62e545cf8b93172e31545738d2b17ca34c402c897712ea231413881ed0fce07140f1814d0d12072c0f3c48b1afe32fa0a6c569029a454a0f1c029001e4a6c39c8059007613a411185a3017614a20e5c0290006173407e827517a61bfc16d84a51889071600787e70052210439c856506e61a7c4698625272a053429585430b5500ee001801b23d600ea0dbc1fd180100ee001801513a200ec23a800f121a00a400d80931efa0cd433982b7172a2e7c5cb80830fce05ce70d8a911a62466c418824702f6130409dc0ff1d4e2af2093c26d00ad048e15b871113b503360d684fd008b27442344029800600a402280cd01de0a2c0b381c481c714f400440cd808a0a44014404580520054001817304ee011203fc32d06de0d82030c3351911011615e923680530054001801b23d600964e880e2802b003c00a845b0052072c27380610e5a214c02286c50fd2033446588c7119200940db890b0a522b7c56e8ae115ca386c65d8d2b15162d8c7b182d50276342c8d088a900f6152c0a48ccc804b048c01240458246000c0228015001e00a414890b503c6023c15080a500fe1aac1db8209040a066c2048485046a10a46e6407f808a078c13d81cb00c2214c014872d002a139c007845b000601fc09381b703ce242c066852915be2b745728e1b197634ac5f28b631ec636d416a875d17a604ec6bd83e70dfe18920f3c1270396018442980290e5a0054273800f08b61f4c3ef852915ba2b9465d8d2b17ca2d8c7b183fb1b6a0b5414b8d7b0c49049e03080150396139c007802908b623241fd903f17e101fe0e5806110a600a4396801509ce003c22d800307ca0b1c46583fb019a2fc45f58bef0fa61f7c509898716c6)) (q (ReplayFast.packedGroup 6 0x214051845d0d9614a421a825512121b341f884d709b223146ae8d33193633344918149090e253431586290d42019a051c00307290216001800f00e2005c3f18183134e0cdc43f8b97130e03545cf8ae714262e546528c55057a0ae44a8894d1246028c21f845d11e20a0408584d720c205b404280d3058a159c59f410b80061d2c47584148147000c19b82bd0e9614a426b80a3136e326c47587bf04d20ddc0af831505663bf206ac0030e96269c28d816501aa099c22e86cb1212231437a8c9a80e301c401f40ad80060a8c44d4071801e02b422d80710fd2269c0c1887f173e2b9c086810b022b1394294410d801e060c4d387e910fe2e7c573827108b62e5c4c390e5172634ac5ca82f50a522afc12681430c5a159c2a5410b8006003c0568183134e01c43f4887f173e2b9c138845b172e261c8728b931a5604a42948abf049a136c27083730c5a2ce46e3856725c903de3f4818310fe2e5c4c390e51a622e7c5488b9518aa00242f782a7088e03dc3598597014103de3f4929b013103ce0c1887f173e2a445ca8c55001217bc1538447090e0abc62380cd80de0c42056c0ad007d03164a8894d11464a4205dc9510b9a0b4c6ef40ad801e02b4272827104ee050c0a880ba818709cc03e88c105321e9205dc00f0306269c4428b9f14260e3c162828115ce02be7388528815b02b41518e0c8133026448440ad80e2003c4d381830fc621fc5ca8b9f172632945738d2b013a09c402782770502016406f840102620dcc03e848b06f602a613784cc80fb000c4d3807d0a52065c2228d331bbe2f540338cee80fb269c12684e10c56132c770405984ee0a044d381830fc621fc5ca82711c360d9414c805909160dec18d8cf905c60fcc0e0906e80b309dc0c189a70fc621fc5cb8d31172634ac5cf8ae7172a386c03e84ab00b214a40cb84451a6635740338a21000101661b0824d0492016431680f306e618ac2b38569024a19fa000c7e30d6615941b9800127290276007809304ee026e08c82810802044422b8161246902662d588cd0b99024e138800e81030204007407383063432038c00f056e09c402bc27719b101560078271028101165718cb50cd9009622a8930802b06cc5ca400f8006006c474800f002a009406681790052020c02281fd03861f9c19a8883172a2e7c5cb8e1b152234c4418817b00aa091c8cd8f7d0e9604ec03840558036020c0a8805701fe03dc73a813a808b000c7a28044802b000c00788e900360054049874b00760154413804705460af415b80830fce220c5ca8b9f172e386c5488d311062091c8cd817b02763ac4038c18f073d005600d8071057a005409381ac80e3000c007801b1ef209b438940158006003c00d826d1d61003e038800f000600543a588e90406006a00ac2b7002901c600781148053000c1778f42802b1c4400a400f8006003c474801b00521d2c0d1803b05460adc4d181830fc621fc5cf8b97152234c44c3804700aa117c04190e51212466c6d8883125cd0156001850d0e9623a400d846108e2119424e82cc808f000c28683c502ca09a4202842d1b2d00ee001850d0e9623a400d8d8f00061ba4373803780aa326a014c00311d2011c001800f11d2006c4d1818300520adc36587e310fe2e5c698898704aa241c02b8e4d08be020c6d88c8d083232ac7fd82df14022ee2014c183001e268c00d80290d961f8c43f8b9517262e5c62a8d2b1a621b3412a803700ae054415c83730b9a03a44ff81a704461a6434340378006006c01486cb001e1f8c0c189a310fe2e5c69886cd172634ac5ca8e1b11d2241c3898e4d097a32343ab808308321c942d0897f261a32aa014c00f120e015c0d68050802b000c7eb400f80060af447487470ef2006c370800311d20af43a3875700360ed40b3811a8007000c4c68029001e00544cf89950546026c429811c802b00a40078037002a214c04c40378052003c4198003131a265c0e182a3113100a6001898d134226644c9899d24ea11d2007c0030052003c4cf8995038a09dc039400f806e00a40078003131a026401d809d03860a8c23a841300e212fa04ec03b0052026400d8037001e027419a80a901061f9c4418b95173e05cc5cb40a9805200ec091409d897e00ee001898d00750266001898d019a00ee4c88046806f000c4c68037133e054a01bc02900062634177847f08c200dc4c890b1097d00de177803e8053000c4cd89970546070c713400f8006003c0148015133e265408e4029801e0af4001898d132e266c01b4015801e000c18389910049003e00189a1000626644ce83068007000c014803b029a02bc00788530522062c0dc400f818600a4057872d001e000c086818b098e05f404c800f002a00a401d80af0e5a030c00180c5139a04340c58291098e05f404e810102fe2b244ba80a90176110422680ad0f72159c469811f15562abc5458d31165a0c342cf8625053a129433f40ad801e0054014803b015e1cb40618003018a2734086818b0522131c0be809d020205fc5648975015202ec056810b1a6e04aa08fc7b90ace0e245a1914f151e111c507859e8217003c00a8029007602bc39680c3000603144e6810d03160a44263817d013a04040bf8ac912ea02a405d8441015a04ac66f810a815b030c01480af0e5a003c01d801505220404086818b0006) (ReplayFast.packedGroup 6 0x60c43f8b97130e34c45cf8ae7066e04641f8852909b204340598279023a066204ec003007e271c0078023002e1f8c4c689bd030621fc5cf8ae7172a329470d8a5d004e1d2c1f88009066e1dbc1418281023a122404e841b20c211dc3d1409d85021224134826700b304241e04023800600fc4e389bd004e1d2c007851b02ca034c13380e50232087413c849a802f000c013803f137a271c0c1898d001e077400b82b901fe008c02c8073172a2e7c70d8c55194a2b9c753895107e202d202cc1dd002e03fc15c81830cda2e5470d8c55194a007c4a8402380060adc3a5851b02ca008c133819d01960f62013c003007e26f44e38183131a003c01384e500b21f8c43f8b9f15ce027422d8528813b000c007803f131a271c01384e500b21f8c4de818310fe2e7c5738277172634ac5098b95194a386c0498281013a02bc0a88373018502be15e8162813b000c007803f131a271c01384e500b21f8c4de818310fe2e7c5738277050205540a88d19058a02ba02cc003007e271c007802709ca024c4de898d056e0f843368b9f15ce09dc36a80a50326067c23340278006024c01f89bd138e060c4c6800f00a21f8c43f8b95173e2e4c70d8a9115ce34ac02c845b013a14a413b8099004d0276001803f138e003c02c845b012601443f1898d137a060c43f8b9f152209dc0ea876f00ca07e40c68069837e3da2032c003023206640318313061e0cfc1628795074d0166001809300a200fc4e389bd001e013c02d876d0ede027402c827701be0a04088820b048a12741bd403f8006019401f874b00d202b61518a8480d3000c032803f0e96031c00780ad00d21c7c1a382e7057a1aac84380030fc626c44438b97130e34c45cf8a9108ba1b3412a8c2f121203540418e1d10620c3c0f0867502f63fec1ff92a1116d03563f189b1110e2e7c57380d50006132419a88c50fc626c44438b931a562e7c5738b951c36356c64d893306ee1ea43c287c3187a131c1f88529017e0d4426c8007188e10b45d78abb04d2236c45588a902621a8c2a54069801e019401f80c70fc626c44438b97130e01a408fc11f0006116c3a5871500061aac48489350265047e22d87e31362221c06ecb9f15ce035626b85288093000c024406980060194007803f018e02b41418055057a1f8c4d88887173e2b9c5098b951c360a0406a833501fe0d9414c80690262057c4608efd09ae31cc06e837680d3000c14080691be6418206ac00f00ca00fc05682830502015406a811d82b2057c18a81891ea103763e1831e81ab000c03484c520c1031e38880c6815b00fc03280ac81a3000c0b2851b04f2126c16c811905c6417c1d38869069902b6001874b0a360594024405580061c443bb403f807e003c02a845b00ca26c405684e501261c7c29180c780060adc3bb40ad80aa1f9400789b108b6221c5cf8ae70a520194049805500a2132419a8143001e1f944d88887172634ac5cf8a91172a386c22d809989c2136c126824912fe18b42818569261a43bc185408584ee003a040c711079101c624380c680ab000c0328055054606ba02ac065001e26c402a87e300e213944438b95173e2e4c70d8a1315ce34ac13b82810126050c0a8837309920cd4139852907e223042288d3315760a6434383650d7e129413a8569272901c6032800f012609dc02bcc3d08d6037202ac0a70102015400782b700ca0344224805680cb000c00780710e96019404282a30ef21d5c05680d51d761fa437c86ab08b6269c37486e70dc20ce441380ff0216135c294809115be2b84031806f18aa261c04c83d28217000c4758dc481ab3aec2688016810b003c22d89a703061f940398b95173e386c5488ae702160354042811d0a0602fc29483f109b246a4041806f03423334534411d8006021400780d502160e5408dc003134e01cc5cb89871a622e7c54887e508b61b2c0418e1d0d9a078421a86371ea60abc63a8ffa810b000c3f2800f134e01cc5cb898708b62e7c57380d521ca042c5c98d2b15222e5465281830e960ae4294894d09ae248c0428c9b04d223140988167062a242407b80110d661a3c074938f061d035600180d48217000c00789a700e62e5465281830e96146c0b2826704d20214110408780061d2c28d816504d2003c4d38073172e261c69887e50306116c07a921d0d96020c70e86cd253607844848435195636c4157842514e20b7a042c003134e0ae44a6892311d5019600180710e96019415186470ef21d5c043810b00060a3c32386e90dc20eec14080850339042e001874b0a360594448408785460a3c04380a70066057c042c5a7062901960018071001e269c0c1808501a6042c2ee8b95173e2e5c52e8e1b194a2b9c6988987017e0fc400480650a521174140812104420b64389848907da0c52032c003003a135c26c810d0502048418282d904421224192871300ca0c52086c7e30d961b3412a84351885007615e815c8013060c4d382b901fe00244a88ea706c21e9400e88a5082e08ca085c003001e03563a582b71d760f1c3bc40d38006003c0c1874b134e146c0b280330056099c3f1866d172a2e7c5cb8e1b03662b9c4c380f1043a117436582790a5210d4484856108461dc427d40858006060c038874b001e269c19b8017057a1f8c43f8b95173e2e4c5cb8ca515ce34ac698898701aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c011871f068e0b9c15e86ab063a11743668255185e242446280bf07e214a44ff8ccd09ae13646ae8c9b1ab60ffc454893306ee0d743d48c1c8047000c004874b000e08441808335002e1f8c4418b971a622e7c5738a13172a386c00789b1046e00044de80ff050640841f88ea700aa0af40c7804909ae418438883f505ce1aac0e684788013000c003821106020cd400b87e311062e4c6958b9f15ce284c00789b1046e00044de84e504e2050c0a8837304e60e3c29483f108a22ad455d8a7d16721afc25293950ace4e6416e4001800600040048023138e0a8c75d402380460024000800f134e005c003805f010e0f74051405f80060024000874b008b146c0b2909080470024000800f134e005c0038211046e0c040c187e311022e545cf8b971c362b9c6988987017e008c001809d0e96088438983a50489008e00189a707e21f8c22e86cb0d9a14a421a84d91a66357455d8bb9199a01e42b78ffa8013000c000874b001e269c00b80070572002422d87e90046271c15181c703ca1d5c797882701fe315c45286e90dce042c26b852901222b7c56e8ae100c601bc03d8e1b194a32ec4c38491204244f448488cf0bf1008e00b800f000e000400487e908b60ae44d3818300e60a0c5ca8b9f194a2a445738549129a2544294848f114a135c01183dd07e2357455d8a75006203cc07d80e9199a0abc955403180061d2c15e80850626022c06c40238006315415c82f9036603fc15e809f193d00264d38211046e0c040c187e311022e545cf8a5d1c36329457383f100110006001800f134e005c00382710002116c01181c703ca209c272852915be2b7470d82f51976140c747815102d5008e000800f0046269c0398b9f15ce116c08a40238006003c0038001134e01cc5cf8ae704ee2e4c6958a91172a386c00b81830fd2116c13882f90a52135c04c8747057a05a41498873003b193c00e806306260c3c06d83b0803b0f5c2fa805f232d0006007800704e2269c00b8211046e0c040c187e309ca220c5ca8b9f172631546528a1315ce34ac29483f1032e000415e815106e609cc1c7807d1a66019c05d400189ca269c0c187e311062e7c5738529032e0fc413b8281172e34c45c98d2b14262e546528c551c3612446998d5d1576288400e815100020e3c033807d017500760018b1717aa060c3f18883172a386c05f8b9f1426329462a801d02620e2c076838f0022467c62382d70f0500760c180bf07ae17d401c881b016e333200bc003002e26f4063401780060adc003800f003a00c436a80a5008a1d2c3bc8773138e005c04e802319060f746404017934e01cc5cf8ae715222e546528c550fca060c37c80a508b6407c294894d12a2152426b848f114a005c1ee83f11a6635745798a75010a01d418a80110aa20abc15d82db061603a422a8de880eb01d40cd408582ce0c6403ac26903ae106a00bc0a502ca0be42fa8016808b000c018800f003a116c4d382b704e233644e38073173e2b9c08a8003001e001c00e89a700620adc1388cd9138e01cc5cf8ae7172e261c5c98d2b172a32940c1845b05f214a455f84db09c209348ec82430c5618b403e84550ae21a9c34e92b68063000c007801d08b6269c15b8007004e021475d89c7030601cc5cf8ae700460f7408c8529006204c41c1819b00c632aa018c003004e0adc0428ebb138e001c007801d00460f7408c89a700e62e7c573845b0fca2e4c695852909ae011426c83f1172e261c3a590490d5600c4485890904d61a9c6ef40458006059c20183d90335008e001851b02ca008a013c283001d007600e8027007f000c36a82b70e864122013c0070422003c4d38045010a003c22e801d000e269c29484d70046061c01340318d56043c484890b1a6622846ef88cd0f05009e00180a700460c540af81670e960adc11091771ede0b3495e8031085a472c2c2402380060adc75d874b02b6412200ec007001e269c15b82830daa0c0407f80a70422005e2dc82b90306038a003c003001e00fc4c689bd138e060c01380170fc621fc5ca8b9f1c362a44573801d08b6008c03a8087015e02fc28183f10a52068426c8a67235201bc00340af813a487419c876d0ede065204ec00313be06fc18a408788b61f8c0c1887f173e2b9c5488b951c36046c04180bf106246a426c852880eb000c011803f138e003c00e845b002e1f8c4c689bd030621fc5cf8ae715222e546528e1b05720fc4294895109b2229455d8075204246a403780f880eb000c01f89bd131a271c0c180170fc621fc5ca8ca5001e0ae44a888a500462e7c573801d07e2116c29484d91aba29d42a482831522055407b80fb01d20abc0668ccc8047000c01f89c7001e007422d80170fc626344de818310fe2e7c5738b951c36009c3a5851b02ca09a413381c90046021c10e85030a5201d40eb831305b206aa03ac0030fc6060c43f8b97130e116c8728d31173e29443658083086a32ac0f88675017206f47ff8ffa8047000c3a581650a3609a4133828303ae3c8406b8313033a0f040d982bc803b000c00b8027007e271c4de898d001e008c04e801d015e0a04061815f062a0b64147876d0ede01d41f640c380060a043a58489033a0e943b78074815f1f8c0c1887f172e261c6988b9f15ce2e5470d845d015e02fc1f8852909b20432057c45d0fc6) (ReplayFast.packedGroup 6 0x8c022801b01fe00ac01783dd07a900be0018027003600540078001108a011415e802310660dfc2dd801d01fe00ac1408319019e04b40178cc880571f8c2f2401d8006009c0008015108a0af4419800f02ce3ba400e814702e100760078001002a2114022802700360af419b845b0046060c28b8c8901ba00c200ac003001e0004419851b18e6000c00e803d004e006c007874b0a3605941338001106626ac01d802b002a0af4379837e802b000c19a8015046100f6001800f0067146c0b287fa8057000c01d8027003626ac00e800f0a3603c4019802b002a177201dc003001e1d2c28d802702ca099c3748916803b000c007874b004e146c0b2826904ce000407a82f924e20c4c1e0400f804e006c000800f108a20e427282bd18be008c0c1801d007600f422d83dd0a522b7c5718e1b18aa329465a8503017e01841ef80ff00be41341fe403d804e006c138803f0006009c000800f108a00ec15e8023003600740c18c5f0e8e13943f185dd172a2e7c5cb8e1b194a2b9c6988987017e14a41f88451007a11f487588a10df212ac37b877305561aac48085a30b3601043538c44807b060c0818a791a660ca409f8ea68077000c15e8747138618ea011c003137a015200ec001001e2114013801b04e247640c1802702020004007884502aa0c0400d845b057a317c27280e71911004e187830b00260aba007c003004e006c01e8335007601244d8800f137a02043f185dd172a2e7c5cb8e1b15222b9c02b845b003a0a7c23e871d166601bc4548c3d0a52413420c84db01d617e200ec0030092009c00d8001007a00ec00789bd0102015c22d85dd173e2b9c5ca8e1b028620f441b89b1066a15dc29484db261e0a6c1ae806706c9003e013801b009226c401d803d066a0004007845b003a47641188b95173e3294573852909b61384011824321d612dc416401d8006012400787e5004e006c22d803d136200ec19a8001106617745ca8b9f1c36329417a8a9115ce14a426b80230e8e0af40b4801d0525008e4d888370aee008a007c003007a009c00d8049136200ec19a8001009e08dc41b80510fc617745ca8b9f172e3294573898700da439429484db0046003c2bb86b32582467a036c003003617745ca8ca5106e26c419a843f08a21114034848b1aba34cc760857680d30a0411b80a90035019e07591168093009c01d804880cb14ac313404384ea311c1978360807b00ec26480270202006c17c803b0136116c07087e302aa0754000803d173e2a4403281f9031a01a4355803d172e261c5cf8ae708b626c40078528807705bc013c0030002009c3a5804311d2011c42282bd0075010e0018027000220cc0218845057a059c7748563008a0a0c033806d07be15fc1ee82d9014e066a036c3350fc61b2c2ee8b95172e386c698859b0b421b3423e806d02063ef413a871a80cf000c14180011066009c021884502ce0af4774874b0232066c0a28001004e010c42282bd050606c4022405f81fe0cd415c901f066243ac2a88af11f790116001800110660af41bf86e51ef1010e00180270e96146c0b2826705060882013c003000220cc136827711d2009c4228747057a0302013c0030a1606b429d84bd191a12b4215842f1dfd008e00184db17a24c3c4528b9a801f26c462d8435041d001e7ce8bd112610006001800f0002008c00382a3004e0252003c003004600040078007057a019c013c05f1371001e00180230002001c48b87130006010c0078001000e040419a80230dae26e415b87e711062e7c5738b9518aa245c37c874b01fe0aec25291e10006386c19a80ff1cea32944d581b30f8e25447538cd3174217ea003c003004600044e180271d760644001802700461d2c02280030002270c011802702ae010c3f380830306003c4d58885173e2a4422c86370192000c0218083172e34c40bd919b172634ac01186ab000e07840a4873d0a95019e00182bd13863ada021c0010842000c01180011386003c02182bd13723aec02fc2830dad010e00180230002003c021810109061b5c48b82810416012419a86f90e22069407f89ab110a2e5452e8e1b194a06cc1198ea700fe28142ff40438006008c00089c3004e3aec0c880010046009c02180031862144c48840438006003c02f8335135622145ca8e1b0002008c3a5802713863aec03380bf172e34c45cf8ae71426055c03a807309ae418429483f503d6110c00387cd008603b440d832d029e03f44724043866a3e7436e8d5d06523a9c9518389008609d203ac003019101ce001874b13863aec03982211d3a4244166818f1d09019e001851b00e6045a02fc0230002017c31f806680e709e40c68db680cf000c08c83370e9612340468279031a087413382630a32077a02fc003060200044e18d608093000c4e183da8047000c04980011386003c13b83da802f09ac49840098a9a165416d4007a3361aac143400180060004003874b015a000c0078009002e1fa44d88887172e261c0038001137a047a003c003000226f400382a300a9001e0048001000e003c01183dd01261322011c003000e005c00487e9001e26c44438b931a562e7c5738a91172a386c22d8001137a0be419a8271028602642944009800600044de8017000e003c1088237060226c43f1833511062e545cf8b971c362b9c69889870012)) (q (ReplayFast.packedGroup 6 0x400a8007008226d40148845066a22145ca8ca5173e2b9c1f8801d00460024052801f0d561abc3c4848b1dc1007e00d800100820cd44da8029108a22145ca8ca512a2002470d8c55003e03f4003805f0e4e0152020c041003a132200cc7510031010600a8009014a0074011801700821aac7b44041802a006c0008003000e007401189b5001202940bb88450cda2e7c5098ae700821f9422d8b97130e2a4476a890b00be410c48488a300271c9c00940418002006c0018015001202940bb8845023226d40b684d71295006600180150a3605941dc82f9075201641344009802a006c0008557003a008c01480170032002437c83af03520c4c01c83dd026e0a2201cc015002e06a418990b522be31ba004c01b0002000c00a8019066a00740118017000e1f8c01489b5108a221c5ce8b63172e34c45ca8ca518aa386c362875f004e1c9439380090502111c02a90b51b8631bc830837b043e371200cc001003a002c00e8019099100be00191328033006c00080070d8a26d43f18029108a221c5ce8b630ebe1c9c5cb8d310046155c19b929b08b6261c5c98d2b173e2a445ca8c550306410c8728c5b01ee002468580190446150c53a81490c520abc2c68310801f140c4bf89fe800f000400e802f000e0ebc00a80030db200e2003c0150036000401786d9014a001c00e8101066a26d40208023008e00cc42283dd005a22145ca8b9f1726386c62a8ca515ce34ac4a887c70a52136405a85610262013c393800e809f000400a875f0c5a1a3434e86d08067000c0194047802a42d400b8204801f006c00a8003005a02944a689510f8e14a426c80b50ac20c540df800f0087115419682db0a7a33ea020c001002a006c001801d02020cd44da8b61196a22144228023006500e625a87f8805f000400e802f01de00de0008003002a0ebc843402f8002006c00a89b50202001c0308b9d16c62e5c6988b9518aa1f9c2ab801d066a009c356802300520f74144802b81be0b6401c85cc8053000c011801d0065009e000929b0ebe1c9c00480510b99001e00a8001003a0a0424180070db2009a003c003002a000400e8281090600a43558007075e03bc8434029802a0004013c20b01de005e00a8003037e1d4418a9372800f006c0008003002a001c0808335136a00742ab805b108a22145ce8b63172e34c45ca8c5505021d7c07787270012421c00080150036000c2528b3917a6040419a89b5108a22145c98d2b173e284c5ca8ca51c36155c248894d017e088c2b4814f002d00262cd861505b5001e00d80150002040419a89b5003a155c02d8845110a2e5462a87cd0fb2001c35686b90011001e0008003002a006c3e68101066a26d400e855700b621144428b9d16c62e4c6958b9f14262e546528c5505021d7c077872713a615542fa8131254630f44a6800708aa00bc13540078006001a00ec01b0516000200dc01b002b000c013801d002a27240e19266802b000400180290056117c011801d0ea6009c286816704d207242a787e5135e013c19a8285111204e45cf8b97010629445488d31130e07c400a8247061e05ec2d08909037a10943dd86a714822eb446d402b8002000c011801d0ea6009c2868029138a0c1c0db8047066a010409c802b0fce13044d48411191a2e5446f8ca5214d00760018023004e1434020801d1392070c29d8c8d085a45da00ec041004e13040008037003a26bc2a7802908be1f94027833511122e5c4c3890b173e2a4400a8b9d16c62e5462a83af1daa228c3af87270d0e342c27a8aef01d615444ff82db00d6028201bc001000600744d7854f0052117c3f2804f066a22245cb898712122e7c54880151a622e5470d8083025636c412a830f048e109446d8baf176e010c55a40138d0e2ce453c8bb71fd6004a00ec0030046009c4e281b7003a104c19a804100560d2c4228057000601040118751006d017e00089a9194219b201bc003004e271402f803680af000c00089c50826248c02b89a90b0e19b202fc0230441015e0018934803b0004013805703860a1400e40378006008c013850d006d015e00180010052020c0138023138a06dc2a783350fce0104015834b13122e545cb8c551a6216842d186cd04aa078409585670b820146075822280930de40ba404583ca4322014c0010006008c01380290ea6059c14280508053000c0008023004e00a41d782ef0a9e0114020801d24f626940c18049172a2e7470d8ca516c61d7c3928727009e014418a801100ab000400189a5075e25442a4894d114a228c59c8bd314ee0ab41ae83292721014600182ef0a1a099c10e827904760662027c027008212f2024c0030002009c014804124f6060c022884505de00744d28884808b000c01382ef004614340b28041007a3c8c4bd818480830a14000403f8c5a18c4461403d800608dc0b2851b04ce087410f80d080770004413844f0a0602fc4ff403180020ebc2cd82db0aca159c33f88ad189900be2c582da80571784000402785220002011c0ef000100760018eb0801f24c45e787f707d50006001800f054600044e391c6802b01dc7f2400f8002009c00d800f002a211415e8167003a008c01583dd06ea0f8a015c0030046003c0008015108a059c15e874b004e0a0405881d707ad008e001801d000220cc0078015108a0af41bf85bb004e) (ReplayFast.packedGroup 6 0x2d7462a8019005603bc146402b803a00aa012c00100360054001800710c6084400e80090df20ebc4dd8d9f0a2230f425a8cf918c60e447a5880d07da1bbc4c040198006001c00488271805004e000801d0e4a1cbc01e401180060054000801d000e270407780170022029436c82a1041616dc102847b1afe075c830821f05b20f5c2c2824504ba216c77b40118002006c004801d01de012c41389ad006a00dc00980310eb61c9c00884d9065200640a4814f0c36188c310822305b62c8c58e8a1315ce34c41c4852905f6167200cc0010036004c004801106521364018875b003a03bc0258827135a00d401b80191c3631546528503017e0d744a6829f125237a41c38aab155a34c45718b610a520c0c01340198002006c009800900220ca426c80310eb60074077804b135a00d45548adf16060e1c1c6852905f60bf430f85a08023000400d80310e4e1d6c00e80ef009626b401a8013004a15a403780110f8e2b745708cbb1a62167400c814f21c5006642588510561004600d800100060024009801d01de00dc01a804b00621c9c0088e1b194a26b44138951008e253462a8abb1a662ce45ea84a500310096000801b0006002400e80ef0096209c01b89ad002232944a680131c3602fc01a850318aa00c43938c4704462f4c00cc02505b50046000801b000600c43938009003a03bc0258827135a00d401b801315be1f1c0088149029e186c11182db009e2c8c58f8c47154a2f7c5e9824f1575004600a80010006006c56f8a8900621c9c3928009003a03bc0258827135a00d401b89d3002601141fa844d20c20fcc294821f1b8a0724020801101d602fc76385cc8023006c00a80010006001c4e080ef07ea41840188725003a274c1f9821f002e127c4ac88550f1a099c18a801102b20c4c01a800905361134393804b104e26b401b8013188e33345e98d0b116233bc5f18bdf154a2c7c1ae804306f20062022c0010036005400e80ef009626b40098009006a2b7c3e380310e4e209c55d8a59149a2ce410b81d3094a013c0208c4704ea453c2438a1b017d010600080ef006a004c2b4806f05922822018c0010036000c004801d01de012c41389ad006a00dc00980410292053c01886850d5a1d7c5ae8b671c363294573850312a21f1c6238bd31752093c68885c480630054000801b00260024022832909b20f9c1f48041029e052400e80ef0096209c4d68035006e088c0278c4713e627ac4ff8a55148239b43438215036a2d745b38b6116b62d7c35c8ac5145a386c62a8ae7141a24a42e28529060600c2027c00100120074077804b104e00d401b80fd053a181a022c01b0002000c0098041029e0524004801d01de012c41389ad006a00dc11180451c363154652850305b625346238455251d011600d8001002601040a781490446002400e80ef0096209c4d68035006e2b7c5ae87c71cda43bc4ff80fd0c0d0106000801b00120074077804b104e26b401a80370026013c02284d906520104356875f16ba2d9c70d8a1315ce0d741c382f70a51010600d80010026002402780450652136400e80ef0096209c4d68035006e010470d8ca50a0602fc1ae894d053e24a46f48387155e2cb45b1801f21661d7a020c01b0002004c004804f008a0ca426c801d01de012c4d68035006e2aa456f8b03164e2d74951838719ee14a4318875f10a20bec17b82fd02ea0ac4551859f1642185c020404f8002006c004801d01de012c41389ad006a00dc009844d0536013c35685650ebe2d745b38b611c362b9c595835d0a520e04316404f80360004004801d01de012c41389ad006a00dc009804f1c3632940238950809f006c00080ef006a002414d801d0096209c4d6803700262c9c5ae875f0d72342c00f87e108fa22bc17f8b3317b90116000801b0006002400e80ef0096209c4d68035006e004c0278ca5129a0114356875f16ce2d845738b2b0f8e18c44fa40458036000c0008009003a03bc0258827006e26b40278ca5129a00d4009804509be0b1c3e38add15ca32ec5b183870ebe4e4435c92c0808b006c000801500120074077804b0026209c0278e1b017e26b401a8abb1a6617e45268e6d0ad201bc1648044809f006c000801d01de012c4d68035006e004c56f8b5d0f8e1d7c69986ad1cd9012e00a8003210d011e000801b0006209c4d6824f11624b02022c1d300962d9a01ac003002a007400b89d30026001c4e082810906084463783230ea2075c179803505b2096c24440418012189c2c485690ace0b0405e82da807f000c0038c0280330c2c18487d500de27ea009c003000e0112004c0010012007426480150036000400180070046006400e803f020209ec3f4845b0d8a26cc0208adf15c22b946528a8b130e2d8c2a4904312124394009875e8083006c0008015000e008c00e803f020209ec22d8119038e0ce44d9852909ae01040cc83150db60412020c015062606341a1403f802a046491680150502123200cc0150006071c431851b02ca0eb419f83130031007e31891bd007d002e3ee8088800f00540018001000e0ebc1ce8023210d00261ce800a800f000c00a8023003a421c000801b136a00a44228041066a22145cf8ae714262a445ca8ca518aa386c004800712a202fc1f888a5003e116c3f2852909b217e405a82c9029e46ac185401f8036))) (q (q (ReplayFast.packedGroup 6 0x2fc2818951000e1a1435085a100c601bc2b08c47175217ea005c01b0002008c014828b00130054001800509060a040b3875313a6005c0108c6f0ff6075c12b9061048a10343728321002a001414082f324661f2432940078006001419a85ad0e7e12945a88b5515ea001c5ca8e1b18aa329405f872305b5001e3528f9d040d00160008005075e03bc007400580360054000800300162d9c5738b5d194a386c5ad8007000a0a84052801113660074004801904fe0fc4047813d001e004c016882712a2253429480bf114a248c3a8822109ae13642fc8dc50216377c2b981c9111a1c9c4c588c50d562b3a00cc007000a00740f28023011d002e01180130d56002a009c01b002a001c00282a1014a007409e80170022082c64184050909002e00a80010036002c00480111366008c0078827000e001415080a5003a04f422d808f03ca1d7c62b87271146228400984d90a522b7c56e8ae11c3632ec4c384911212212c4ae40138002005400d8009001e209c003801d000a023c0f282a1014a04f400889b30026377a005c0150036000400480111366008c0078827000e001415080a5003a04f43e987df00161abc35d8e1711ee153429e89511b7a0b6a005c0150002006c00889b30046003c00380050542029400e813d08b6023c0f280090ebe1c9c00584d9065214a456f8add1c36329465d84910076188c67b400b8002005400d8009001e209c003801d000a023c0f282a1014a04f400889b30016004e26f83f115be2b7470d8ca5197600d401d832d029e33da005c01b000200240078827002226cc6ef92030015003e0018015003a421a005c0010036005400280070542029400e813d011e079400887d30012374406f83cd0fbe116c00b89b31bbe25445ef8bdd163e261c021802f12090016000801b0052004400587e908b6002436289b3000a0ebc009800f07ce1364194852915be2b8470d8d31130e140c05f835d2536242c623829f175230aa007c00f00722d9a009c01b0002001425180290022002c3f4845b00121b144d9836f06fa14fc24c8bcb0b362c2c5808ae71a5614a43ac93610c4d003e00d8001000a128c014801100161fa422d80090d8a26cc0078adf15c2386c69889870a0602fc94d8909199a342c2b288cd11a2166c25b8dd0801f006c00080050052004400587e908b61b144d9852900321d645858b2f001e159409a859b070a0192007c0010036000c008800b08b61b143f489b300322f14485890916164a6c597800500121d6401483f109460ebc59c8687176e2aec46d88a910a204bc54e800e800b006c00080030052004400587e908b6002436289b3000a0fa426c852915c22b945738a8b1a62261c5b180271212242c3af882706de0df4393812f005e129484b400580020054011801d003e1c94393802b16ce004c57390b5000a0062015c001002a000c00d801f0e4e1c9401180290022002c3f4845b00121b144d9801d006242d401f836f06fa001456e8ae119762a2c69889871212242c09784a50b36159c30f862121c600ba002c001003600241be836f004600a4008800b0fd2116c36289b307e214a426b82691b8a04c4106800516162cbc5e28909005e21442b38629092a166a002c01b0052004400587e908b60024548802b000a00da015c01b15222a94014801100161fa422d800900560d641aa807121dd00fe013803995ce0062013c01b0002004400587e90d8a26cc0048b0b1646009a00cc0010036002400580111366116c294802907e21fa45528a91017e006401bc06f207900c6000801b003e1c9c014801100161fa422d80090d8a26cc4138c571bbe0fc456f8ae118aa34c4013401f8002006c014801100161fa422d80090d8a26cc3af8b5d16ce2d8470d8a9115ce2cac50683f10a524a6c00c837d00560a6c8778d5d0292007a015c30b0596012200cc0bf21de0d741bc830a8027006c00080110d8a002c3f48b61141a4a6c4d9800900522d9c57383f116be261c5ae8e1b104e410c05f85f88017000407780150016122c1bd800704220a0400e801718de07646e583f28017000400e800b0df20ebc077803880170004009802b00120074005882701de0092005c00100161c9c00c402b8006005400382110502007409881510912005c16c811303ae370c637906106f6087c1a2400b8002006c0018015000e084400e80190e5e002c6cf90b520c245da005c0150002006c00180190e5e004c00382110502004436289b3006200d45f18bdf17ba2b9c58f898707e200ac6ef80371216464c0058bb4806f006c00a8001000e08442448159003a005c00886db156500d600d8001000626cc06240318002006c00e8017001200444d9884b065a00c46ef895117c62f7c5528b1f00fe010c18a85608063000400d89b309be34941f840198002006c009801d04fe0064012c7190071006600d8001002226cc00486c50ebe2d9c57383f116c22cac5ae8ca521d6254400f81f48027000c000801b002a0074003821110c600dc00886c51366004c012875f16be261c5b08b2b16ba329400c80090062159401f8041006a122c1bd80688083006c0008011136611543f88624806f000c00a851b051a417c16c40358002000c00d86c5136625444a688a512622f3c5e883eb001611140a540318002006c00a80110d8a26cc00980250ebe) (ReplayFast.packedGroup 4 0xfc033807f011201240368085019e01c2000c00f010600540308b9f066a2e5470d80bf0a062a4465287e7001600c401789510006000465e804713fe2e84164806f0435005600e801380a20194009400b80ca0144005801d002700ec036801100820054009804e802b01441eb805d00e9001600a8005039e006a047c0ab00350136002804c811b001400a818080a7005400280528117006c00a80050455022600a800502e1021e00a80050f15021600280150cbd020e00a81008103005485a40019cda0002001c005000616b203fc015000a0f5203ec0051abd01ee36d800080f300541d240778bba006a03ac00522c101ce0028003182501c60028e8880db0014001886080d7000c002887280d300540eb4067802a1b62032c0030ea1017e00280031a1d016e001851a80b3000c28c40578006256202ac005063101460028166809f0054189404987ba006a022c0150415010e00a80a4808300140018e22807f0014152403b800a0a5201cc01b10fa000201bc015050100d6362800080631ae4000402f8d5a0002016c45b003500ae1d78000804f14a400d4021800226d400d401f802a025a00cc75f0001004e00285da80230014327400b802a001400d800100460a2c025875f0016059c0808029066a0f7403087e7172a2e5c70d8ca51a62)) (q (ReplayFast.packedGroup 3 0x1a8c0478002800f008c00e802500120004011801d002201dc5cb8987001600d400c87e3002e001c3518909087e01ec022401180220164640401180ca0144848400b80a22d8465a800b00ee003e01f804301160f5c034808c80172d8465a811901121f8c20884c88013008c0328051000200ec0208563003a01340168009006a1fa40058063003e16840438b0b09ae2b9c013400b80460194028806d0076004402a86f300f1002601d8051008601cc1eb40018046000400e8032800300045b08cb50046020c00e80090016019c044808b020e0212005c083001201840094001804600a4000801d0011000603280830002) (q (ReplayFast.packedGroup 2 0xf43348081000a322401c8b95001a015a001c02300a2002400e8011001e0004011801d0022002400587e3006a01dc00c8b9f172e2a44698800300c600dc0278fc30b4200b405984470d4201f4187400380120004011801d002201dc5cb8987172a3154005803500321f8c19a8051000e00b402489090ac2) (ReplayFast.packedGroup 1 0x20074011804a800300ac000802100da00ec95740018002008c032800300d6016c02f801d00a6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700403 : (runProg 6 (evenMask 217) (s700403,get4 s700403 0) p700403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  intro h16 h24 h40 h94 h109 h116 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2699 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z607,Z3328,Z607,Z607⟩,⟨(R u25 Z1298 25),Z3902,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1951⟩,⟨⟨Z160,(R Z2862 u24 24),Z160,Z160⟩,⟨(R u16 Z788 16),Z3503,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1439,Z2079⟩,⟨⟨Z268,Z3073,Z268,Z268⟩,⟨Z1003,Z3652,Z1003,Z1003⟩,Z1583,Z2343⟩,⟨⟨(R u16 Z358 16),Z3258,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1163,Z3789,Z1163,Z1163⟩,Z1801,(R u49 Z2495 49)⟩⟩,⟨⟨⟨Z61,Z2746,Z61,Z61⟩,⟨(R u109 Z648 109),Z3355,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u25 Z1352 25),Z1995⟩,⟨⟨Z183,Z2957,Z183,Z183⟩,⟨Z897,Z3531,Z897,Z897⟩,(R u89 Z1484 89),(R u41 Z2181 41)⟩,⟨⟨Z291,(R Z3104 u116 116),Z291,Z291⟩,⟨(R Z1039 u116 116),Z3677,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1604,Z2375⟩,⟨⟨(R Z404 u80 80),Z3274,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1190,Z3842,Z1190,Z1190⟩,(R Z1843 u40 40),(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2795,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z715,Z3412,Z715,Z715⟩,Z1399,Z2020⟩,⟨⟨(R u1 Z211 1),(R (R Z2996 u106 106) u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z933 u81 81),Z3570,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u94 Z1542 94),Z2238⟩,⟨⟨Z309,Z3164,Z309,Z309⟩,⟨Z1072,Z3712,Z1072,Z1072⟩,Z1724,(R u109 Z2410 109)⟩,⟨⟨Z497,Z3295,Z497,Z497⟩,⟨Z1235,Z3861,Z1235,Z1235⟩,Z1881,(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z139,Z2821,Z139,Z139⟩,⟨(R Z771 u80 80),Z3458,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1417,Z2063⟩,⟨⟨Z249,Z3034,Z249,Z249⟩,⟨Z967,Z3616,Z967,Z967⟩,Z1559,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z332,Z3225,Z332,Z332⟩,⟨(R (R Z1119 u24 24) u30 30),Z3761,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R (R Z1763 u97 97) u106 106),Z2464⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3311,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,⟨Z1251,Z3878,Z1251,Z1251⟩,Z1929,Z2644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2719 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z616 u80 80),Z3332,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u89 Z1317 89),Z3908,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1972⟩,⟨⟨Z165,(R (R Z2866 u24 24) u40 40),Z165,Z165⟩,⟨(R u16 Z792 16),Z3509,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1444,(R u41 Z2118 41)⟩,⟨⟨Z276,Z3077,Z276,Z276⟩,⟨(R Z1010 u24 24),Z3658,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1587,Z2347⟩,⟨⟨Z383,Z3262,Z383,Z383⟩,⟨(R Z1170 u24 24),Z3801,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1820,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z658,Z3363,Z658,Z658⟩,(R u89 Z1368 89),(R Z2000 u40 40)⟩,⟨⟨Z187,Z2961,Z187,Z187⟩,⟨Z901,Z3538,Z901,Z901⟩,(R u89 Z1491 89),Z2195⟩,⟨⟨Z296,Z3114,Z296,Z296⟩,⟨Z1044,Z3683,Z1044,Z1044⟩,(R (R Z1628 u24 24) u30 30),Z2388⟩,⟨⟨Z471,Z3278,Z471,Z471⟩,⟨Z1196,Z3848,Z1196,Z1196⟩,Z1853,Z2575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2802,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u16 Z732 16),Z3424,(R u16 Z732 16),(R u16 Z732 16)⟩,Z1403,Z2024⟩,⟨⟨(R u65 Z221 65),Z3005,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z942,Z3581,Z942,Z942⟩,(R u94 Z1546 94),Z2242⟩,⟨⟨Z316,(R Z3180 u30 30),Z316,Z316⟩,⟨Z1083,Z3725,Z1083,Z1083⟩,Z1728,Z2417⟩,⟨⟨Z512,Z3299,Z512,Z512⟩,⟨Z1239,Z3866,Z1239,Z1239⟩,(R (R Z1896 u33 33) u45 45),(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z148,Z2828,Z148,Z148⟩,⟨(R Z775 u80 80),Z3472,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1427,Z2067⟩,⟨⟨Z256,(R (R Z3051 u107 107) u121 121),Z256,Z256⟩,⟨Z971,Z3620,Z971,Z971⟩,Z1563,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z336,Z3229,Z336,Z336⟩,⟨Z1124,Z3765,Z1124,Z1124⟩,Z1772,Z2472⟩,⟨⟨Z580,Z3316,Z580,Z580⟩,⟨(R u25 Z1261 25),Z3882,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1933,Z2648⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2731 u118 118),Z35,Z35⟩,⟨Z626,Z3338,Z626,Z626⟩,⟨(R u94 (R u89 Z1321 89) 94),Z3914,(R u94 (R u89 Z1321 89) 94),(R u94 (R u89 Z1321 89) 94)⟩,(R Z1976 u118 118)⟩,⟨⟨Z175,Z2886,Z175,Z175⟩,⟨(R u16 Z796 16),Z3515,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u25 Z1464 25),(R u41 Z2122 41)⟩,⟨⟨Z283,Z3088,Z283,Z283⟩,⟨(R Z1015 u24 24),Z3665,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1594,(R u109 Z2358 109)⟩,⟨⟨Z391,Z3266,Z391,Z391⟩,⟨Z1174,Z3823,Z1174,Z1174⟩,Z1827,(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2754,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u16 Z686 16),Z3384,(R u16 Z686 16),(R u16 Z686 16)⟩,(R u89 Z1378 89),Z2007⟩,⟨⟨Z193,Z2965,Z193,Z193⟩,⟨Z920,Z3543,Z920,Z920⟩,(R u94 Z1534 94),Z2230⟩,⟨⟨Z300,(R (R Z3131 u45 45) u57 57),Z300,Z300⟩,⟨Z1051,Z3697,Z1051,Z1051⟩,Z1639,Z2392⟩,⟨⟨Z478,Z3282,Z478,Z478⟩,⟨Z1200,Z3853,Z1200,Z1200⟩,Z1866,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2806,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z741,Z3439,Z741,Z741⟩,Z1407,Z2028⟩,⟨⟨(R u65 Z231 65),Z3009,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z946,Z3591,Z946,Z946⟩,(R u94 Z1550 94),Z2247⟩,⟨⟨Z320,(R Z3184 u30 30),Z320,Z320⟩,⟨Z1095,Z3752,Z1095,Z1095⟩,(R Z1736 u33 33),(R u109 Z2424 109)⟩,⟨⟨(R Z533 u9 9),Z3303,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1243,Z3870,Z1243,Z1243⟩,Z1901,Z2636⟩⟩,⟨⟨⟨Z152,Z2832,Z152,Z152⟩,⟨(R u16 Z780 16),Z3489,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1431,Z2071⟩,⟨⟨Z260,Z3056,Z260,Z260⟩,⟨(R Z986 u81 81),Z3639,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1570,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z344,Z3233,Z344,Z344⟩,⟨(R u94 Z1135 94),Z3773,(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z1782,Z2482⟩,⟨⟨Z589,Z3320,Z589,Z589⟩,⟨(R u89 Z1277 89),Z3886,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1943,(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2742,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z643 u9 9) u45 45),Z3343,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,Z1341,Z1990⟩,⟨⟨Z179,(R Z2890 u118 118),Z179,Z179⟩,⟨Z883,Z3525,Z883,Z883⟩,(R u94 (R u89 Z1474 89) 94),Z2143⟩,⟨⟨Z287,(R Z3100 u116 116),Z287,Z287⟩,⟨Z1029,Z3671,Z1029,Z1029⟩,Z1598,(R u109 Z2365 109)⟩,⟨⟨(R Z400 u80 80),Z3270,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1184,Z3829,Z1184,Z1184⟩,Z1834,(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z88,Z2791,Z88,Z88⟩,⟨Z704,Z3394,Z704,Z704⟩,(R u89 Z1382 89),Z2015⟩,⟨⟨(R u1 Z201 1),Z2983,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z924,Z3559,Z924,Z924⟩,(R u94 Z1538 94),Z2234⟩,⟨⟨Z305,(R u109 Z3147 109),Z305,Z305⟩,⟨(R Z1067 u17 17),Z3704,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R u94 Z1647 94),Z2402⟩,⟨⟨(R Z482 u9 9),Z3291,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1231,Z3857,Z1231,Z1231⟩,(R Z1870 u116 116),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z763,Z3447,Z763,Z763⟩,Z1411,Z2059⟩,⟨⟨(R u65 Z238 65),(R Z3023 u57 57),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z956,Z3611,Z956,Z956⟩,Z1555,Z2269⟩,⟨⟨Z328,Z3221,Z328,Z328⟩,⟨Z1114,Z3757,Z1114,Z1114⟩,Z1754,(R u16 Z2439 16)⟩,⟨⟨Z544,Z3307,Z544,Z544⟩,⟨Z1247,Z3874,Z1247,Z1247⟩,(R u109 Z1911 109),Z2640⟩⟩,⟨⟨⟨Z156,Z2836,Z156,Z156⟩,⟨(R u16 Z784 16),Z3496,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1435,Z2075⟩,⟨⟨Z264,Z3067,Z264,Z264⟩,⟨Z992,Z3645,Z992,Z992⟩,Z1576,Z2329⟩,⟨⟨Z349,Z3241,Z349,Z349⟩,⟨Z1159,Z3782,Z1159,Z1159⟩,(R Z1789 u33 33),(R Z2486 u80 80)⟩,⟨⟨Z599,Z3324,Z599,Z599⟩,⟨(R u25 Z1291 25),Z3896,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R Z1947 u40 40),(R u49 Z2692 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2700 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z612 u80 80),Z3329,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1314 u30 30),Z3903,(R Z1314 u30 30),(R Z1314 u30 30)⟩,Z1954⟩,⟨⟨Z161,(R (R Z2863 u24 24) u40 40),Z161,Z161⟩,⟨(R u16 Z789 16),Z3505,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1440,Z2081⟩,⟨⟨Z269,Z3074,Z269,Z269⟩,⟨Z1004,Z3653,Z1004,Z1004⟩,Z1584,Z2344⟩,⟨⟨(R u16 Z364 16),Z3259,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1165,Z3791,Z1165,Z1165⟩,(R (R Z1815 u97 97) u107 107),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2747,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z652,Z3357,Z652,Z652⟩,(R u25 Z1354 25),Z1997⟩,⟨⟨Z184,Z2958,Z184,Z184⟩,⟨Z898,Z3533,Z898,Z898⟩,(R u89 Z1485 89),(R u41 Z2182 41)⟩,⟨⟨Z292,Z3105,Z292,Z292⟩,⟨(R Z1040 u116 116),Z3679,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1605,(R Z2381 u106 106)⟩,⟨⟨(R Z405 u80 80),Z3275,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1192,Z3843,Z1192,Z1192⟩,(R Z1844 u40 40),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2796,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z716 94),Z3417,(R u94 Z716 94),(R u94 Z716 94)⟩,Z1400,Z2021⟩,⟨⟨(R u1 Z212 1),(R (R Z2997 u106 106) u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z934 u81 81),Z3572,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u94 Z1543 94),Z2239⟩,⟨⟨Z310,Z3166,Z310,Z310⟩,⟨Z1076,Z3716,Z1076,Z1076⟩,Z1725,(R u109 Z2411 109)⟩,⟨⟨Z499,Z3296,Z499,Z499⟩,⟨Z1236,Z3862,Z1236,Z1236⟩,Z1887,(R u113 Z2614 113)⟩⟩,⟨⟨⟨Z141,Z2822,Z141,Z141⟩,⟨(R Z772 u80 80),Z3465,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1418,Z2064⟩,⟨⟨Z250,Z3043,Z250,Z250⟩,⟨Z968,Z3617,Z968,Z968⟩,Z1560,(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z333,Z3226,Z333,Z333⟩,⟨(R Z1120 u30 30),Z3762,(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z1765,Z2466⟩,⟨⟨Z565,Z3312,Z565,Z565⟩,⟨Z1253,Z3879,Z1253,Z1253⟩,Z1930,Z2645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2720 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z617 u80 80),Z3333,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u89 Z1318 89),Z3909,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1973 u118 118)⟩,⟨⟨Z172,Z2874,Z172,Z172⟩,⟨(R u16 Z793 16),Z3510,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1447,(R u41 Z2119 41)⟩,⟨⟨Z277,Z3078,Z277,Z277⟩,⟨(R Z1011 u24 24),Z3660,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1588,Z2348⟩,⟨⟨Z385,Z3263,Z385,Z385⟩,⟨(R Z1171 u24 24),Z3803,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1821,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2751,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u109 Z659 109),Z3368,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u89 Z1369 89),(R Z2001 u40 40)⟩,⟨⟨Z190,Z2962,Z190,Z190⟩,⟨Z902,Z3539,Z902,Z902⟩,(R u94 Z1528 94),Z2223⟩,⟨⟨Z297,Z3120,Z297,Z297⟩,⟨Z1045,Z3684,Z1045,Z1045⟩,(R u94 Z1634 94),Z2389⟩,⟨⟨Z472,Z3279,Z472,Z472⟩,⟨Z1197,Z3849,Z1197,Z1197⟩,Z1857,(R u49 Z2576 49)⟩⟩,⟨⟨⟨Z113,Z2803,Z113,Z113⟩,⟨(R u16 Z733 16),Z3427,(R u16 Z733 16),(R u16 Z733 16)⟩,Z1404,Z2025⟩,⟨⟨(R u65 Z225 65),Z3006,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z943,Z3582,Z943,Z943⟩,(R u94 Z1547 94),Z2243⟩,⟨⟨Z317,(R Z3181 u30 30),Z317,Z317⟩,⟨Z1084,Z3726,Z1084,Z1084⟩,Z1730,Z2418⟩,⟨⟨Z519,Z3300,Z519,Z519⟩,⟨Z1240,Z3867,Z1240,Z1240⟩,(R (R Z1897 u33 33) u45 45),Z2633⟩⟩,⟨⟨⟨Z149,Z2829,Z149,Z149⟩,⟨Z776,Z3473,Z776,Z776⟩,Z1428,Z2068⟩,⟨⟨Z257,Z3052,Z257,Z257⟩,⟨Z979,Z3632,Z979,Z979⟩,Z1567,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z340,Z3230,Z340,Z340⟩,⟨(R u94 Z1126 94),Z3767,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1773,Z2473⟩,⟨⟨(R u16 Z582 16),Z3317,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3883,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1934,Z2651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2736,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z632,Z3339,Z632,Z632⟩,⟨(R u89 Z1322 89),Z3915,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1977⟩,⟨⟨Z176,(R (R Z2887 u116 116) u118 118),Z176,Z176⟩,⟨(R u16 Z797 16),Z3521,(R u16 Z797 16),(R u16 Z797 16)⟩,(R u25 Z1465 25),(R u41 Z2123 41)⟩,⟨⟨Z284,Z3091,Z284,Z284⟩,⟨Z1017,Z3666,Z1017,Z1017⟩,Z1595,(R u109 Z2359 109)⟩,⟨⟨Z392,Z3267,Z392,Z392⟩,⟨Z1179,Z3826,Z1179,Z1179⟩,Z1828,(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z696 u30 30),Z3385,(R Z696 u30 30),(R Z696 u30 30)⟩,(R u89 Z1379 89),Z2009⟩,⟨⟨Z194,(R Z2968 u57 57),Z194,Z194⟩,⟨Z921,Z3553,Z921,Z921⟩,(R u94 Z1535 94),Z2231⟩,⟨⟨Z302,Z3133,Z302,Z302⟩,⟨Z1052,Z3699,Z1052,Z1052⟩,Z1641,Z2399⟩,⟨⟨Z479,Z3283,Z479,Z479⟩,⟨Z1228,Z3854,Z1228,Z1228⟩,(R Z1867 u116 116),(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2807,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z750,Z3441,Z750,Z750⟩,Z1408,Z2029⟩,⟨⟨(R u65 Z232 65),Z3016,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z953,Z3594,Z953,Z953⟩,(R u94 Z1551 94),Z2266⟩,⟨⟨Z321,(R u94 Z3200 94),Z321,Z321⟩,⟨Z1101,Z3753,Z1101,Z1101⟩,(R Z1737 u33 33),Z2428⟩,⟨⟨(R Z535 u9 9),Z3304,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1244,Z3871,Z1244,Z1244⟩,(R u109 Z1905 109),Z2637⟩⟩,⟨⟨⟨Z153,Z2833,Z153,Z153⟩,⟨(R u16 Z781 16),Z3491,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1432,Z2072⟩,⟨⟨Z261,Z3061,Z261,Z261⟩,⟨(R Z988 u81 81),Z3641,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1571,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z345,Z3234,Z345,Z345⟩,⟨(R u94 Z1138 94),Z3774,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z1783,(R Z2483 u80 80)⟩,⟨⟨Z593,Z3321,Z593,Z593⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3887,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1944,(R u49 Z2686 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2743,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z644 u9 9) u45 45),Z3349,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R u25 Z1342 25),Z1992⟩,⟨⟨Z180,(R Z2891 u116 116),Z180,Z180⟩,⟨Z894,Z3527,Z894,Z894⟩,(R u94 (R u89 Z1478 89) 94),(R u41 Z2171 41)⟩,⟨⟨Z288,Z3101,Z288,Z288⟩,⟨Z1036,Z3672,Z1036,Z1036⟩,Z1599,Z2369⟩,⟨⟨(R Z401 u80 80),Z3271,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1185,Z3830,Z1185,Z1185⟩,(R Z1839 u40 40),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2792,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z705 94),Z3395,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u89 Z1383 89),Z2016⟩,⟨⟨(R u1 Z205 1),Z2985,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z925,Z3560,Z925,Z925⟩,(R u94 Z1539 94),Z2235⟩,⟨⟨Z306,(R Z3153 u121 121),Z306,Z306⟩,⟨(R Z1068 u17 17),Z3706,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1657 u80 80),(R Z2404 u45 45)⟩,⟨⟨(R Z483 u9 9),Z3292,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1232,Z3858,Z1232,Z1232⟩,Z1871,(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2818,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z767,Z3449,Z767,Z767⟩,Z1412,Z2060⟩,⟨⟨(R u65 Z239 65),(R Z3025 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z957 u17 17),Z3613,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1556,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨Z329,Z3222,Z329,Z329⟩,⟨(R (R Z1116 u24 24) u30 30),Z3758,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,Z1757,(R u16 Z2442 16)⟩,⟨⟨Z546,Z3308,Z546,Z546⟩,⟨Z1248,Z3875,Z1248,Z1248⟩,(R u109 Z1912 109),Z2641⟩⟩,⟨⟨⟨Z157,Z2839,Z157,Z157⟩,⟨(R u16 Z785 16),Z3498,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1436,Z2076⟩,⟨⟨Z265,Z3068,Z265,Z265⟩,⟨Z997,Z3647,Z997,Z997⟩,Z1579,Z2340⟩,⟨⟨Z352,Z3245,Z352,Z352⟩,⟨Z1160,Z3783,Z1160,Z1160⟩,(R Z1791 u33 33),(R Z2487 u80 80)⟩,⟨⟨Z600,Z3325,Z600,Z600⟩,⟨(R u25 Z1292 25),Z3897,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R Z1948 u40 40),(R u49 Z2693 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2705,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z613 u80 80),Z3330,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u94 (R u89 Z1315 89) 94),Z3904,(R u94 (R u89 Z1315 89) 94),(R u94 (R u89 Z1315 89) 94)⟩,Z1959⟩,⟨⟨Z162,(R (R Z2864 u24 24) u40 40),Z162,Z162⟩,⟨(R u16 Z790 16),Z3506,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1442,(R u41 Z2085 41)⟩,⟨⟨Z272,Z3075,Z272,Z272⟩,⟨Z1005,Z3654,Z1005,Z1005⟩,Z1585,Z2345⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3260,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1168,Z3793,Z1168,Z1168⟩,(R (R Z1817 u97 97) u107 107),(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2748,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u109 Z653 109),Z3359,(R u109 Z653 109),(R u109 Z653 109)⟩,(R u25 Z1356 25),(R Z1998 u40 40)⟩,⟨⟨Z185,Z2959,Z185,Z185⟩,⟨Z899,Z3534,Z899,Z899⟩,(R u89 Z1486 89),(R u41 Z2183 41)⟩,⟨⟨Z293,Z3107,Z293,Z293⟩,⟨(R Z1041 u116 116),Z3680,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1606,Z2382⟩,⟨⟨Z459,Z3276,Z459,Z459⟩,⟨Z1193,Z3845,Z1193,Z1193⟩,Z1846,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2797,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z719 u80 80),Z3418,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1401,Z2022⟩,⟨⟨(R u1 Z213 1),Z2999,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z936,Z3575,Z936,Z936⟩,(R u94 Z1544 94),Z2240⟩,⟨⟨Z314,Z3175,Z314,Z314⟩,⟨Z1077,Z3719,Z1077,Z1077⟩,Z1726,(R u109 Z2412 109)⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3297,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,⟨Z1237,Z3864,Z1237,Z1237⟩,(R (R Z1892 u33 33) u45 45),(R u113 Z2615 113)⟩⟩,⟨⟨⟨Z146,Z2823,Z146,Z146⟩,⟨(R Z773 u80 80),Z3467,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1425,Z2065⟩,⟨⟨Z251,(R (R Z3046 u107 107) u121 121),Z251,Z251⟩,⟨Z969,Z3618,Z969,Z969⟩,Z1561,(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z334,Z3227,Z334,Z334⟩,⟨(R (R Z1121 u24 24) u30 30),Z3763,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,Z1770,Z2467⟩,⟨⟨Z573,Z3313,Z573,Z573⟩,⟨(R u25 Z1256 25),Z3880,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1931,Z2646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2725 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z618,Z3335,Z618,Z618⟩,⟨(R u94 (R u89 Z1319 89) 94),Z3910,(R u94 (R u89 Z1319 89) 94),(R u94 (R u89 Z1319 89) 94)⟩,(R Z1974 u118 118)⟩,⟨⟨Z173,Z2875,Z173,Z173⟩,⟨(R u16 Z794 16),Z3512,(R u16 Z794 16),(R u16 Z794 16)⟩,(R u25 Z1458 25),(R u41 Z2120 41)⟩,⟨⟨Z281,Z3081,Z281,Z281⟩,⟨(R Z1012 u24 24),Z3661,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1589,Z2349⟩,⟨⟨Z386,Z3264,Z386,Z386⟩,⟨(R Z1172 u24 24),Z3806,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1822,Z2522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2752,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u109 Z660 109),Z3370,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u89 Z1370 89),(R Z2002 u40 40)⟩,⟨⟨Z191,Z2963,Z191,Z191⟩,⟨(R Z907 u17 17),Z3540,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u94 Z1529 94),Z2228⟩,⟨⟨Z298,(R (R Z3126 u45 45) u57 57),Z298,Z298⟩,⟨Z1046,Z3686,Z1046,Z1046⟩,(R u94 Z1636 94),Z2390⟩,⟨⟨Z476,Z3280,Z476,Z476⟩,⟨Z1198,Z3850,Z1198,Z1198⟩,Z1859,(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2804,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u16 Z734 16),Z3428,(R u16 Z734 16),(R u16 Z734 16)⟩,Z1405,Z2026⟩,⟨⟨(R u65 Z226 65),Z3007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z944,Z3586,Z944,Z944⟩,(R u94 Z1548 94),Z2245⟩,⟨⟨Z318,(R Z3182 u30 30),Z318,Z318⟩,⟨(R Z1093 u81 81),Z3730,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1731,(R u109 Z2422 109)⟩,⟨⟨Z520,Z3301,Z520,Z520⟩,⟨Z1241,Z3868,Z1241,Z1241⟩,(R u109 Z1899 109),Z2634⟩⟩,⟨⟨⟨Z150,Z2830,Z150,Z150⟩,⟨(R u16 Z778 16),Z3475,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1429,Z2069⟩,⟨⟨Z258,Z3054,Z258,Z258⟩,⟨(R Z984 u81 81),Z3635,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1568,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z341,Z3231,Z341,Z341⟩,⟨Z1127,Z3769,Z1127,Z1127⟩,Z1774,Z2475⟩,⟨⟨(R u16 Z583 16),Z3318,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u89 Z1272 89),Z3884,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1941,Z2652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z640 u9 9) u45 45),Z3341,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,⟨(R u89 Z1323 89),Z3916,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1988⟩,⟨⟨Z177,(R (R Z2888 u116 116) u118 118),Z177,Z177⟩,⟨(R u16 Z799 16),Z3522,(R u16 Z799 16),(R u16 Z799 16)⟩,(R u25 Z1466 25),(R u41 Z2125 41)⟩,⟨⟨Z285,Z3097,Z285,Z285⟩,⟨Z1018,Z3668,Z1018,Z1018⟩,Z1596,(R u109 Z2363 109)⟩,⟨⟨Z395,Z3268,Z395,Z395⟩,⟨Z1180,Z3827,Z1180,Z1180⟩,Z1832,(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z702,Z3392,Z702,Z702⟩,(R u89 Z1380 89),Z2011⟩,⟨⟨(R u1 Z195 1),(R Z2970 u57 57),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z922,Z3555,Z922,Z922⟩,(R u94 Z1536 94),Z2232⟩,⟨⟨Z303,(R u109 Z3134 109),Z303,Z303⟩,⟨Z1056,Z3701,Z1056,Z1056⟩,(R u94 Z1643 94),Z2400⟩,⟨⟨(R Z480 u9 9),Z3284,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1229,Z3855,Z1229,Z1229⟩,(R Z1868 u116 116),(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2815,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z761,Z3445,Z761,Z761⟩,Z1409,Z2057⟩,⟨⟨(R u65 Z233 65),Z3017,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z954,Z3596,Z954,Z954⟩,(R u94 Z1552 94),Z2267⟩,⟨⟨Z322,(R Z3205 u118 118),Z322,Z322⟩,⟨Z1102,Z3754,Z1102,Z1102⟩,Z1750,(R Z2433 u107 107)⟩,⟨⟨(R Z536 u9 9),Z3305,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1245,Z3872,Z1245,Z1245⟩,(R u109 Z1906 109),Z2638⟩⟩,⟨⟨⟨Z154,Z2834,Z154,Z154⟩,⟨(R u16 Z782 16),Z3493,(R u16 Z782 16),(R u16 Z782 16)⟩,Z1433,Z2073⟩,⟨⟨Z262,Z3062,Z262,Z262⟩,⟨Z989,Z3642,Z989,Z989⟩,Z1572,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z346,Z3235,Z346,Z346⟩,⟨(R Z1144 u118 118),Z3776,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1784,(R Z2484 u80 80)⟩,⟨⟨Z594,Z3322,Z594,Z594⟩,⟨Z1288,Z3890,Z1288,Z1288⟩,(R Z1945 u40 40),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2744,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z646,Z3351,Z646,Z646⟩,(R u25 Z1343 25),Z1993⟩,⟨⟨Z181,(R (R Z2892 u116 116) u118 118),Z181,Z181⟩,⟨Z895,Z3528,Z895,Z895⟩,(R u94 (R u89 Z1479 89) 94),(R u41 Z2172 41)⟩,⟨⟨Z289,(R Z3102 u116 116),Z289,Z289⟩,⟨(R Z1037 u116 116),Z3674,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1601,Z2370⟩,⟨⟨Z402,Z3272,Z402,Z402⟩,⟨Z1186,Z3831,Z1186,Z1186⟩,(R Z1840 u40 40),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2793,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 Z707 94),Z3397,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1392,Z2017⟩,⟨⟨(R u1 Z206 1),Z2987,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z928,Z3561,Z928,Z928⟩,(R u94 Z1540 94),Z2236⟩,⟨⟨Z307,Z3158,Z307,Z307⟩,⟨Z1070,Z3708,Z1070,Z1070⟩,Z1712,(R Z2405 u45 45)⟩,⟨⟨(R Z484 u9 9),Z3293,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1233,Z3859,Z1233,Z1233⟩,Z1874,Z2600⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2819,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z768,Z3452,Z768,Z768⟩,Z1413,Z2061⟩,⟨⟨Z244,Z3030,Z244,Z244⟩,⟨(R Z960 u17 17),Z3614,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1557,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z330,Z3223,Z330,Z330⟩,⟨(R (R Z1117 u24 24) u30 30),Z3759,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R (R Z1760 u97 97) u106 106),(R u16 Z2448 16)⟩,⟨⟨Z555,Z3309,Z555,Z555⟩,⟨Z1249,Z3876,Z1249,Z1249⟩,Z1913,Z2642⟩⟩,⟨⟨⟨Z158,Z2840,Z158,Z158⟩,⟨(R u16 Z786 16),Z3500,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1437,Z2077⟩,⟨⟨Z266,Z3070,Z266,Z266⟩,⟨Z998,Z3649,Z998,Z998⟩,Z1581,Z2341⟩,⟨⟨Z353,Z3246,Z353,Z353⟩,⟨Z1161,Z3784,Z1161,Z1161⟩,Z1797,(R u49 Z2490 49)⟩,⟨⟨Z601,Z3326,Z601,Z601⟩,⟨(R u25 Z1296 25),Z3898,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1949,(R u49 Z2694 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u113 Z2718 113),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z614 u80 80),Z3331,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u89 Z1316 89),Z3907,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1971 u118 118)⟩,⟨⟨Z163,(R (R Z2865 u24 24) u40 40),Z163,Z163⟩,⟨(R u16 Z791 16),Z3508,(R u16 Z791 16),(R u16 Z791 16)⟩,Z1443,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z275,Z3076,Z275,Z275⟩,⟨Z1009,Z3656,Z1009,Z1009⟩,Z1586,Z2346⟩,⟨⟨Z382,Z3261,Z382,Z382⟩,⟨(R Z1169 u24 24),Z3794,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1818,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2749,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u109 Z654 109),Z3361,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1366,(R Z1999 u40 40)⟩,⟨⟨Z186,Z2960,Z186,Z186⟩,⟨Z900,Z3536,Z900,Z900⟩,(R u89 Z1490 89),(R u41 Z2184 41)⟩,⟨⟨Z294,Z3109,Z294,Z294⟩,⟨Z1042,Z3682,Z1042,Z1042⟩,(R u16 Z1612 16),Z2387⟩,⟨⟨Z470,Z3277,Z470,Z470⟩,⟨Z1195,Z3847,Z1195,Z1195⟩,Z1848,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2801,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z724,Z3420,Z724,Z724⟩,Z1402,Z2023⟩,⟨⟨Z218,Z3004,Z218,Z218⟩,⟨Z941,Z3577,Z941,Z941⟩,(R u94 Z1545 94),Z2241⟩,⟨⟨Z315,Z3179,Z315,Z315⟩,⟨Z1082,Z3722,Z1082,Z1082⟩,Z1727,Z2416⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3298,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,⟨Z1238,Z3865,Z1238,Z1238⟩,(R (R Z1893 u33 33) u45 45),(R u113 Z2616 113)⟩⟩,⟨⟨⟨Z147,Z2827,Z147,Z147⟩,⟨(R Z774 u80 80),Z3470,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1426,Z2066⟩,⟨⟨Z255,(R (R Z3049 u107 107) u121 121),Z255,Z255⟩,⟨Z970,Z3619,Z970,Z970⟩,Z1562,(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z335,Z3228,Z335,Z335⟩,⟨(R u94 Z1123 94),Z3764,(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z1771,Z2469⟩,⟨⟨Z574,Z3314,Z574,Z574⟩,⟨(R u25 Z1257 25),Z3881,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1932,Z2647⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u113 Z2726 113),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z621,Z3337,Z621,Z621⟩,⟨(R u94 (R u89 Z1320 89) 94),Z3911,(R u94 (R u89 Z1320 89) 94),(R u94 (R u89 Z1320 89) 94)⟩,(R Z1975 u118 118)⟩,⟨⟨Z174,Z2876,Z174,Z174⟩,⟨(R u16 Z795 16),Z3514,(R u16 Z795 16),(R u16 Z795 16)⟩,(R u25 Z1460 25),(R u41 Z2121 41)⟩,⟨⟨Z282,Z3084,Z282,Z282⟩,⟨(R Z1014 u24 24),Z3663,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1593,(R u109 Z2357 109)⟩,⟨⟨Z389,Z3265,Z389,Z389⟩,⟨(R Z1173 u24 24),Z3809,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1826,(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2753,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z671,Z3372,Z671,Z671⟩,(R u89 Z1371 89),Z2003⟩,⟨⟨Z192,Z2964,Z192,Z192⟩,⟨(R Z908 u17 17),Z3542,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u94 Z1530 94),Z2229⟩,⟨⟨Z299,(R (R Z3130 u45 45) u57 57),Z299,Z299⟩,⟨Z1050,Z3688,Z1050,Z1050⟩,Z1637,Z2391⟩,⟨⟨Z477,Z3281,Z477,Z477⟩,⟨Z1199,Z3852,Z1199,Z1199⟩,(R Z1865 u116 116),(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2805,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z739,Z3430,Z739,Z739⟩,Z1406,Z2027⟩,⟨⟨(R u65 Z227 65),Z3008,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z945,Z3589,Z945,Z945⟩,(R u94 Z1549 94),Z2246⟩,⟨⟨Z319,(R Z3183 u30 30),Z319,Z319⟩,⟨(R Z1094 u81 81),Z3732,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1732,(R u109 Z2423 109)⟩,⟨⟨Z532,Z3302,Z532,Z532⟩,⟨Z1242,Z3869,Z1242,Z1242⟩,Z1900,Z2635⟩⟩,⟨⟨⟨Z151,Z2831,Z151,Z151⟩,⟨(R u16 Z779 16),Z3488,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1430,Z2070⟩,⟨⟨Z259,Z3055,Z259,Z259⟩,⟨(R Z985 u81 81),Z3637,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1569,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z343,Z3232,Z343,Z343⟩,⟨(R u94 Z1132 94),Z3771,(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z1775,Z2478⟩,⟨⟨(R u16 Z584 16),Z3319,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u89 Z1273 89),Z3885,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1942,Z2681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z641 u9 9) u45 45),Z3342,(R (R Z641 u9 9) u45 45),(R (R Z641 u9 9) u45 45)⟩,(R u89 Z1324 89),Z1989⟩,⟨⟨Z178,(R (R Z2889 u116 116) u118 118),Z178,Z178⟩,⟨(R u16 Z800 16),Z3524,(R u16 Z800 16),(R u16 Z800 16)⟩,(R Z1471 u30 30),(R u41 Z2126 41)⟩,⟨⟨Z286,(R Z3099 u116 116),Z286,Z286⟩,⟨Z1020,Z3670,Z1020,Z1020⟩,Z1597,(R u109 Z2364 109)⟩,⟨⟨Z398,Z3269,Z398,Z398⟩,⟨Z1183,Z3828,Z1183,Z1183⟩,Z1833,(R u49 Z2527 49)⟩⟩,⟨⟨⟨Z87,Z2790,Z87,Z87⟩,⟨(R u94 Z703 94),Z3393,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u89 Z1381 89),Z2013⟩,⟨⟨(R u1 Z200 1),(R Z2971 u57 57),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z923,Z3557,Z923,Z923⟩,(R u94 Z1537 94),Z2233⟩,⟨⟨Z304,Z3135,Z304,Z304⟩,⟨Z1058,Z3703,Z1058,Z1058⟩,(R u94 Z1645 94),Z2401⟩,⟨⟨(R Z481 u9 9),Z3290,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1230,Z3856,Z1230,Z1230⟩,(R Z1869 u116 116),(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z762,Z3446,Z762,Z762⟩,Z1410,Z2058⟩,⟨⟨(R u65 Z237 65),(R Z3022 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z955,Z3608,Z955,Z955⟩,Z1553,Z2268⟩,⟨⟨Z326,Z3211,Z326,Z326⟩,⟨Z1105,Z3756,Z1105,Z1105⟩,Z1751,Z2435⟩,⟨⟨Z543,Z3306,Z543,Z543⟩,⟨Z1246,Z3873,Z1246,Z1246⟩,Z1907,Z2639⟩⟩,⟨⟨⟨Z155,Z2835,Z155,Z155⟩,⟨(R u16 Z783 16),Z3495,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1434,Z2074⟩,⟨⟨Z263,Z3066,Z263,Z263⟩,⟨Z991,Z3644,Z991,Z991⟩,Z1573,(R u109 Z2326 109)⟩,⟨⟨Z347,Z3236,Z347,Z347⟩,⟨Z1148,Z3778,Z1148,Z1148⟩,Z1785,(R Z2485 u80 80)⟩,⟨⟨Z595,Z3323,Z595,Z595⟩,⟨(R u25 Z1290 25),Z3893,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z1946 u40 40),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2745,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z647,Z3352,Z647,Z647⟩,(R u25 Z1345 25),Z1994⟩,⟨⟨Z182,Z2946,Z182,Z182⟩,⟨Z896,Z3530,Z896,Z896⟩,(R u94 (R u89 Z1480 89) 94),(R u41 Z2173 41)⟩,⟨⟨Z290,(R Z3103 u116 116),Z290,Z290⟩,⟨(R Z1038 u116 116),Z3675,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1603,Z2371⟩,⟨⟨(R Z403 u80 80),Z3273,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1187,Z3832,Z1187,Z1187⟩,(R Z1841 u40 40),Z2548⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z714 94),Z3399,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1394,Z2019⟩,⟨⟨(R u1 Z207 1),(R (R Z2995 u106 106) u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z929,Z3566,Z929,Z929⟩,(R u94 Z1541 94),Z2237⟩,⟨⟨Z308,Z3163,Z308,Z308⟩,⟨Z1071,Z3710,Z1071,Z1071⟩,Z1723,(R Z2408 u45 45)⟩,⟨⟨Z496,Z3294,Z496,Z496⟩,⟨Z1234,Z3860,Z1234,Z1234⟩,Z1875,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2820,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z769,Z3455,Z769,Z769⟩,Z1414,Z2062⟩,⟨⟨Z247,Z3032,Z247,Z247⟩,⟨(R Z962 u17 17),Z3615,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1558,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z331,Z3224,Z331,Z331⟩,⟨(R Z1118 u24 24),Z3760,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R (R Z1762 u97 97) u106 106),(R Z2456 u40 40)⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3310,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,⟨Z1250,Z3877,Z1250,Z1250⟩,Z1924,Z2643⟩⟩,⟨⟨⟨Z159,(R Z2861 u40 40),Z159,Z159⟩,⟨(R u16 Z787 16),Z3501,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1438,Z2078⟩,⟨⟨Z267,Z3072,Z267,Z267⟩,⟨Z999,Z3651,Z999,Z999⟩,Z1582,Z2342⟩,⟨⟨(R u16 Z355 16),Z3255,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1162,Z3787,Z1162,Z1162⟩,Z1798,(R u49 Z2491 49)⟩,⟨⟨Z606,Z3327,Z606,Z606⟩,⟨(R u25 Z1297 25),Z3901,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R Z1950 u40 40),(R u49 Z2698 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700403 ok700403)
