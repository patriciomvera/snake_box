import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s652023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905641107641) (lf 57349) (lf 57349)) (node (lf 10404369013426366930954) (lf 1638472) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 7084382990303170461848) (lf 48934106505241)) (node (node (lf 110510650499205) (lf 3416479) (lf 110510650499205) (lf 110510650499205)) (lf 29140078370853) (lf 34638576082975) (lf 105181121531399715726983196)) (node (node (lf 7527046286980775231620) (lf 3195179) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1053944578930204810) (lf 119310502125705) (lf 15705358564)) (node (node (lf 10182981059645284720644) (lf 3195219) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1532085) (lf 114912858316945) (lf 59930162339885))) (node (node (node (lf 11074084997) (lf 139105000128732) (lf 11074084997) (lf 11074084997)) (lf 51129237069845) (lf 16845856939) (lf 136903762043033)) (node (node (lf 80396297311661228071944203) (lf 3457297) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1026915284316102788) (lf 1441187619047702584) (lf 139103053652125)) (node (node (lf 87420906365067) (lf 3195187) (lf 87420906365067) (lf 87420906365067)) (lf 846773498580123812) (lf 129206509478091) (lf 6912794663)) (node (node (lf 30238247673863) (lf 3473761) (lf 30238247673863) (lf 30238247673863)) (lf 16443220149) (lf 8855378520966094717072) (lf 7449731119))) (node (node (node (lf 10134560903) (lf 1024097) (lf 10134560903) (lf 10134560903)) (lf 990878240020267148) (lf 68723570745373) (lf 6376104027)) (node (node (lf 42333143932939) (lf 3424537) (lf 42333143932939) (lf 42333143932939)) (lf 31338833174565) (lf 46734412128261) (lf 52232641437727)) (node (node (lf 7600842271574581174410) (lf 3350935) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 8781505959783715651750) (lf 121509793849485) (lf 16711983305)) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (lf 12819292311) (lf 102762974726248130400518164) (lf 132507124760752))) (node (node (node (lf 22541129293829) (lf 8120967233) (lf 22541129293829) (lf 22541129293829)) (lf 87421577519247) (lf 139100905971885) (lf 16846119067)) (node (node (lf 112710479093899) (lf 3473695) (lf 112710479093899) (lf 112710479093899)) (lf 32438747504683) (lf 12027736550504451858438) (lf 1585320401457348696)) (node (node (lf 114910844559497) (lf 3490121) (lf 114910844559497) (lf 114910844559497)) (lf 97318390276241) (lf 12322920488879339913230) (lf 16040943819)) (node (node (lf 119307280507017) (lf 3309947) (lf 119307280507017) (lf 119307280507017)) (lf 35737953443865) (lf 7986667591) (lf 8121147479)))) (node (node (node (node (lf 1106053) (lf 8255266875) (lf 1106053) (lf 1106053)) (node (lf 120407194837147) (lf 1966192) (lf 120407194837147) (lf 120407194837147)) (lf 4094124075) (lf 48933972287513)) (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (lf 55528894308389) (lf 4228309023) (lf 139103053766861)) (node (node (lf 25839664226315) (lf 3375405) (lf 25839664226315) (lf 25839664226315)) (lf 59926403964965) (lf 14027399305) (lf 7315693605)) (node (node (lf 117108525703317) (lf 3342675) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 132506252353743) (lf 62129856929871))) (node (node (node (lf 13221601413) (lf 139104597278908) (lf 13221601413) (lf 13221601413)) (lf 10478164980977407000588) (lf 35738222026781) (lf 136903762026697)) (node (node (lf 13624254603) (lf 3195157) (lf 13624254603) (lf 13624254603)) (lf 30239724216359) (lf 869299194305118384) (lf 1826911)) (node (node (lf 96216999387271) (lf 3326259) (lf 96216999387271) (lf 96216999387271)) (lf 846773498580074636) (lf 1053962173263995018) (lf 1892519)) (node (node (lf 47832447049751) (lf 3195235) (lf 47832447049751) (lf 47832447049751)) (lf 9002857885867424645268) (lf 185823505596500) (lf 132507192058031))) (node (node (node (lf 11208351879) (lf 991297) (lf 11208351879) (lf 11208351879)) (lf 990895282651824268) (lf 106115557187741) (lf 6107521051)) (node (node (lf 42332338626565) (lf 3244315) (lf 42332338626565) (lf 42332338626565)) (lf 10920724715757726105608) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 1224988445433233416) (lf 3473729) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 8781505959233624260750) (lf 8117504253868195217548) (lf 16174882985)) (node (node (lf 48932092846103) (lf 3277173) (lf 48932092846103) (lf 48932092846103)) (lf 16577388695) (lf 14564368533) (lf 13724936101521842143284))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 122608365592731) (lf 9298023808194401697948) (lf 68725718605901)) (node (node (lf 112709673787525) (lf 3309861) (lf 112709673787525) (lf 112709673787525)) (lf 58826892337163) (lf 113812943986823) (lf 123709890961617)) (node (node (lf 936845489248256140) (lf 3293515) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030833297) (lf 122609439694991) (lf 15772246187)) (node (node (lf 972878684850667668) (lf 3359103) (lf 972878684850667668) (lf 972878684850667668)) (lf 106115288719529) (lf 14967054551) (lf 136905775308983)))) (node (node (node (node (lf 1089541) (lf 139105067163835) (lf 1089541) (lf 1089541)) (lf 102815008776331) (lf 12819341499) (lf 66526963769369)) (node (node (lf 7379454317793297612932) (lf 3358983) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 55528894275589) (lf 106115691372719) (lf 139103322218709)) (node (node (lf 43431850270727) (lf 3522861) (lf 43431850270727) (lf 43431850270727)) (lf 11068316684945203691532) (lf 50033081294923) (lf 2007269)) (node (node (lf 117110136348821) (lf 3391835) (lf 117110136348821) (lf 117110136348821)) (lf 3557072917) (lf 132505178579145) (lf 7584210991))) (node (node (node (lf 1105927) (lf 974943) (lf 1105927) (lf 1105927)) (lf 86322065875085) (lf 35738221977645) (lf 123709622395033)) (node (node (lf 11476885643) (lf 3162391) (lf 11476885643) (lf 11476885643)) (lf 30239724199943) (lf 106115490054320) (lf 53332690001951)) (node (node (lf 96217938911371) (lf 3424567) (lf 96217938911371) (lf 96217938911371)) (lf 11142328850567594852390) (lf 59928551710789) (lf 16712081639)) (node (node (lf 100615985504407) (lf 3342691) (lf 100615985504407) (lf 100615985504407)) (lf 3825655831) (lf 14631485652) (lf 1080995317913796814))) (node (node (node (lf 7305658333200028598407) (lf 8389599345) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 52228882915351) (lf 139100906021021) (lf 14832853195)) (node (node (lf 24740957888517) (lf 3375389) (lf 24740957888517) (lf 24740957888517)) (lf 11342766217) (lf 1026937276696404100) (lf 122610245034143)) (node (node (lf 149534722342920) (lf 3211591) (lf 149534722342920) (lf 149534722342920)) (lf 132503030849709) (lf 990906280989720716) (lf 1117019166727536808)) (node (node (lf 10330428896601853558792) (lf 3309943) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772715033) (lf 16443416773) (lf 136905641205973))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (lf 122608365592719) (lf 35738356244511) (lf 53332555767837)) (node (node (lf 95118293049477) (lf 3309863) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318601226) (lf 1477229061188665412) (lf 123709958062288)) (node (node (lf 15944596496389) (lf 3457357) (lf 15944596496389) (lf 15944596496389)) (lf 7084346957107568115856) (lf 8191291231262545068174) (lf 59930564993069)) (node (node (lf 17044376608779) (lf 1179664) (lf 17044376608779) (lf 17044376608779)) (lf 106115288703145) (lf 16577716439) (lf 8121131065)))) (node (node (node (node (lf 4630814725) (lf 8389369917) (lf 4630814725) (lf 4630814725)) (lf 981886983952621706) (lf 12819325099) (lf 136904298930391)) (node (node (lf 2885787659) (lf 3522827) (lf 2885787659) (lf 2885787659)) (lf 95119098552453) (lf 105015642808479) (lf 139103322218653)) (node (node (lf 25840603750411) (lf 3457327) (lf 25840603750411) (lf 25840603750411)) (lf 97318390292621) (lf 50033081278475) (lf 16443547813)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 12416622741) (lf 132506252353737) (lf 61030076637231))) (node (node (node (lf 4764917767) (lf 8255299647) (lf 4764917767) (lf 4764917767)) (lf 103914386137229) (lf 68723839311901) (lf 8265118743802991411352)) (node (node (lf 1155085) (lf 3293463) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 42336097181701) (lf 6376087631)) (node (node (lf 113811198828687) (lf 3178813) (lf 113811198828687) (lf 113811198828687)) (lf 91277957943849737030778894) (lf 12249124496039062568972) (lf 16711999657)) (node (node (lf 118209782161559) (lf 3285391) (lf 118209782161559) (lf 118209782161559)) (lf 12819308727) (lf 6241820741) (lf 202317723713644))) (node (node (node (lf 40133315338247) (lf 8389533761) (lf 40133315338247) (lf 40133315338247)) (lf 10551960965571011592206) (lf 106115557073053) (lf 16846151899)) (node (node (lf 86321394720907) (lf 3490077) (lf 86321394720907) (lf 86321394720907)) (lf 11879653513) (lf 56630151028807) (lf 1008928926440472734)) (node (node (lf 114910844559503) (lf 3375433) (lf 114910844559503) (lf 114910844559503)) (lf 106114751783057) (lf 12322920488879339946054) (lf 7315742763)) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 1761367) (lf 139104664330421))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (lf 999903581552459918) (lf 4362592311) (lf 68725718556749)) (node (node (lf 6346382602072256233604) (lf 3424553) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 102815948431499) (lf 1477229061188648968) (lf 194620672491620)) (node (node (lf 29139004465157) (lf 3457359) (lf 29139004465157) (lf 29139004465157)) (lf 483381) (lf 8781650092016033906830) (lf 68727060930605)) (node (node (lf 50029725442059) (lf 1376296) (lf 50029725442059) (lf 50029725442059)) (lf 106115288604825) (lf 1777753) (lf 136905775554745))))) (node (node (node (node (node (lf 90117) (lf 16711884985) (lf 90117) (lf 90117)) (node (lf 10404369013426501148682) (lf 1671244) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 9150449853405433594024) (lf 66526426882073)) (node (node (lf 110511187370117) (lf 3424517) (lf 110511187370117) (lf 110511187370117)) (lf 24741763391493) (lf 4228341807) (lf 123709890977997)) (node (node (lf 7527046286980976582788) (lf 3244331) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 1053944579064422538) (lf 13490512009) (lf 1876069)) (node (node (lf 10182981059645553156100) (lf 3227987) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1532087) (lf 123709085573321) (lf 68726792233005))) (node (node (node (lf 13221568645) (lf 139105000128700) (lf 13221568645) (lf 13221568645)) (lf 51131384569883) (lf 16845856923) (lf 123709622493385)) (node (node (lf 9597722763) (lf 3490065) (lf 9597722763) (lf 9597722763)) (lf 1026919682362613892) (lf 106115691421873) (lf 8265136760400524181660)) (node (node (lf 96216999387275) (lf 3227955) (lf 96216999387275) (lf 96216999387275)) (lf 792728653582860428) (lf 113813212455051) (lf 1958119)) (node (node (lf 47830433718279) (lf 3514795) (lf 47830433718279) (lf 47830433718279)) (lf 12148056213) (lf 712789) (lf 132507192090831))) (node (node (node (lf 11208302727) (lf 1024065) (lf 11208302727) (lf 11208302727)) (lf 990895282651873428) (lf 95509714830349899919687724) (lf 6241869899)) (node (node (lf 42334217674763) (lf 3473689) (lf 42334217674763) (lf 42334217674763)) (lf 31338833158153) (lf 55530505150469) (lf 6376054815)) (node (node (lf 7600842271574581174406) (lf 3375425) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8781442908838841073806) (lf 121510062301325) (lf 16711983273)) (node (node (lf 13745439023113) (lf 3506545) (lf 13745439023113) (lf 13745439023113)) (lf 16577454263) (lf 14832836821) (lf 2007157))) (node (node (node (lf 40133315338245) (lf 7584096321) (lf 40133315338245) (lf 40133315338245)) (lf 105014032031895) (lf 139100905971869) (lf 1810525)) (node (node (lf 112711552835723) (lf 3522847) (lf 112711552835723) (lf 112711552835723)) (lf 25841543503883) (lf 12027736550504854511622) (lf 123710025212121)) (node (node (lf 792713258540826760) (lf 3539273) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030833321) (lf 131405532717255) (lf 16040943787)) (node (node (lf 119309428007063) (lf 3342715) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023593) (lf 5839052823) (lf 8121147447)))) (node (node (node (node (lf 1138821) (lf 8255135803) (lf 1138821) (lf 1138821)) (node (lf 102814874558603) (lf 2031736) (lf 102814874558603) (lf 102814874558603)) (lf 4094124059) (lf 66526426865689)) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 55528088969221) (lf 4228243487) (lf 121510733389981)) (node (node (lf 43431850270731) (lf 3391789) (lf 43431850270731) (lf 43431850270731)) (lf 33538124898317) (lf 14564270217) (lf 7852564517)) (node (node (lf 99516071190661) (lf 3473749) (lf 99516071190661) (lf 99516071190661)) (lf 3825639445) (lf 123709085573265) (lf 62129856929839))) (node (node (node (lf 13221666949) (lf 1007727) (lf 13221666949) (lf 13221666949)) (lf 10478164998020038606860) (lf 33539064438813) (lf 119311307448473)) (node (node (lf 10403045515) (lf 3277077) (lf 10403045515) (lf 10403045515)) (lf 25841275035655) (lf 106115624304824) (lf 6510338139)) (node (node (lf 113809185431687) (lf 3473717) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 1053962173398212746) (lf 16040911047)) (node (node (lf 10256777044238889312262) (lf 3228003) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1499191) (lf 1761493) (lf 132507191861423))) (node (node (node (lf 13355835527) (lf 925793) (lf 13355835527) (lf 13355835527)) (lf 1302559) (lf 139101174472891) (lf 8255135771)) (node (node (lf 24740957921293) (lf 3277083) (lf 24740957921293) (lf 24740957921293)) (lf 1333096278779019272) (lf 112713432342661) (lf 123710025162959)) (node (node (lf 1224988445433233416) (lf 3547567) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 97318524526761) (lf 936861435992506508) (lf 16711753897)) (node (node (lf 31337759285257) (lf 3342709) (lf 31337759285257) (lf 31337759285257)) (lf 9076653869361651826838) (lf 14832804037) (lf 139104933028069))) (node (node (node (lf 40133852274697) (lf 3195139) (lf 40133852274697) (lf 40133852274697)) (lf 105014031999119) (lf 9298010295745849426076) (lf 51133398229021)) (node (node (lf 95118293082253) (lf 3326245) (lf 95118293082253) (lf 95118293082253)) (lf 32438747488267) (lf 118211393151111) (lf 1013431976714764496)) (node (node (lf 936845489248256136) (lf 3342667) (lf 936845489248256136) (lf 936845489248256136)) (lf 106114751733905) (lf 131405532717199) (lf 1126030764498567338)) (node (node (lf 972878684850667656) (lf 3383707) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115288719513) (lf 14564384967) (lf 136356019618006)))) (node (node (node (node (lf 872488965) (lf 139105067032763) (lf 872488965) (lf 872488965)) (lf 120407194820747) (lf 12685107371) (lf 66526426767385)) (node (node (lf 7379454317793767399558) (lf 3383707) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 10773348927599102173188) (lf 106115691372703) (lf 123709890928797)) (node (node (lf 25840603766799) (lf 3359023) (lf 25840603766799) (lf 25840603766799)) (lf 11068532857727317475340) (lf 58829174317131) (lf 1876165)) (node (node (lf 954848893111279748) (lf 3539291) (lf 954848893111279748) (lf 954848893111279748)) (lf 93091568025198314593222676) (lf 132506252353741) (lf 62129856700463))) (node (node (node (lf 4764803079) (lf 909407) (lf 4764803079) (lf 4764803079)) (lf 121506572230805) (lf 35738221977629) (lf 136904298930329)) (node (node (lf 13624369291) (lf 3211543) (lf 13624369291) (lf 13624369291)) (lf 56628003266567) (lf 1613893) (lf 6510338127)) (node (node (lf 113810124955787) (lf 3473719) (lf 113810124955787) (lf 113810124955787)) (lf 11142328842320922066958) (lf 59929625469003) (lf 16175128777)) (node (node (lf 118208171548823) (lf 3391845) (lf 118208171548823) (lf 118208171548823)) (lf 4228309015) (lf 1744981) (lf 1080995317913796782))) (node (node (node (lf 1122313) (lf 8389599329) (lf 1122313) (lf 1122313)) (lf 52228882915343) (lf 106115557138605) (lf 16846135515)) (node (node (lf 42333143932933) (lf 3391773) (lf 42333143932933) (lf 42333143932933)) (lf 97318121808009) (lf 1026937276964839556) (lf 122609976598687)) (node (node (lf 149534722326536) (lf 3260743) (lf 149534722326536) (lf 149534722326536)) (lf 106114751783081) (lf 1695823) (lf 1925227)) (node (node (lf 10330573011789929414664) (lf 3342711) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 66524279136297) (lf 14295802005) (lf 136905641074869))) (node (node (node (lf 92918464454791) (lf 3260675) (lf 92918464454791) (lf 92918464454791)) (lf 855771350710796430) (lf 4362592315) (lf 68725987057741)) (node (node (lf 112710479093893) (lf 3326247) (lf 112710479093893) (lf 112710479093893)) (lf 102816082665643) (lf 12101460469257547055112) (lf 123709823844560)) (node (node (lf 29139004497941) (lf 3539277) (lf 29139004497941) (lf 29139004497941)) (lf 8855234388183685070992) (lf 8781587041621250719886) (lf 62129722662989)) (node (node (lf 32437673631771) (lf 1245208) (lf 32437673631771) (lf 32437673631771)) (lf 106115288703129) (lf 14967038103) (lf 66528305946681)))) (node (node (node (node (lf 78582687194285503361908741) (lf 68727329235005) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1286173) (lf 12819325083) (lf 123709622509721)) (node (node (lf 2885902347) (lf 3375377) (lf 2885902347) (lf 2885902347)) (lf 125905692598437) (lf 860289795624386718) (lf 139103053717709)) (node (node (lf 43432789794827) (lf 3506479) (lf 43432789794827) (lf 43432789794827)) (lf 103915460059277) (lf 12175328519691929477130) (lf 15369543845)) (node (node (lf 17044108140551) (lf 3375457) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 123709085524113) (lf 7449927759))) (node (node (node (lf 4765048839) (lf 14093861976347205419070) (lf 4765048839) (lf 4765048839)) (lf 121508719730837) (lf 33538661785629) (lf 9150593986187843240088)) (node (node (lf 24740152582155) (lf 3326231) (lf 24740152582155) (lf 24740152582155)) (lf 1035927981128999046) (lf 46734143692805) (lf 52232909873183)) (node (node (lf 6420178585566483398790) (lf 3244349) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524477583) (lf 12249124504285601153036) (lf 16712081637)) (node (node (lf 118209782210711) (lf 3375473) (lf 118209782210711) (lf 118209782210711)) (lf 12416639143) (lf 7852499029) (lf 16175194321))) (node (node (node (lf 22541666164743) (lf 8389402689) (lf 22541666164743) (lf 22541666164743)) (lf 10551960982613777399830) (lf 139101174472877) (lf 14967070875)) (node (node (lf 95117487743115) (lf 3359007) (lf 95117487743115) (lf 95117487743115)) (lf 12416524425) (lf 43435608825863) (lf 1004422578034032798)) (node (node (lf 97316510998665) (lf 3408201) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607919) (lf 12322848423038629232654) (lf 7181262891)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (lf 31339638497305) (lf 5973401623) (lf 1135043461982748852))) (node (node (node (lf 110512261111943) (lf 3326211) (lf 110512261111943) (lf 110512261111943)) (lf 999903581552427150) (lf 35738356146207) (lf 51132995575837)) (node (node (lf 7526974222789667537028) (lf 3457321) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 129204227498123) (lf 13490512069) (lf 1892581)) (node (node (lf 46731190509573) (lf 3490127) (lf 46731190509573) (lf 46731190509573)) (lf 483383) (lf 114912858317001) (lf 62129722466349)) (node (node (lf 50031738724379) (lf 1409068) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184553) (lf 53332287348809) (lf 16712130745))))) (node (node (node (node (node (lf 90119) (lf 1121531563521802424) (lf 90119) (lf 90119)) (node (lf 87421711769739) (lf 1687630) (lf 87421711769739) (lf 87421711769739)) (lf 9150418326558640242840) (lf 53332287332425)) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (lf 55528357437477) (lf 4228341791) (lf 139103322218715)) (node (node (lf 1171471) (lf 3260715) (lf 1171471) (lf 1171471)) (lf 1417261) (lf 14564270277) (lf 7852630117)) (node (node (lf 86321931657349) (lf 3277139) (lf 86321931657349) (lf 86321931657349)) (lf 12483739828) (lf 132505178595529) (lf 1957999))) (node (node (node (lf 10000375941) (lf 1139548161054572732) (lf 10000375941) (lf 10000375941)) (lf 51131384569877) (lf 1548349) (lf 136904298930389)) (node (node (lf 10403029131) (lf 3522833) (lf 10403029131) (lf 10403029131)) (lf 1026919682631049348) (lf 106115691389105) (lf 9298167940976811344028)) (node (node (lf 113809185431691) (lf 3277107) (lf 113809185431691) (lf 113809185431691)) (lf 846773498580123788) (lf 129207314784459) (lf 2023655)) (node (node (lf 30238650327047) (lf 3539297) (lf 30238650327047) (lf 30238650327047)) (lf 16443154597) (lf 745557) (lf 132507192090799))) (node (node (node (lf 13355786375) (lf 991345) (lf 13355786375) (lf 13355786375)) (lf 990895282651873420) (lf 95509714830349899919687708) (lf 6241869851)) (node (node (lf 15944059559941) (lf 3522841) (lf 15944059559941) (lf 15944059559941)) (lf 10920724715757726105608) (lf 11953940565911115702276) (lf 6375989279)) (node (node (lf 7600842271574514024582) (lf 3408193) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8781505959783715651726) (lf 121509793800333) (lf 16712081609)) (node (node (lf 48929945346069) (lf 3539313) (lf 48929945346069) (lf 48929945346069)) (lf 12282290327) (lf 14564368581) (lf 66528306044981))) (node (node (node (lf 40133852209157) (lf 14167657960940944228416) (lf 40133852209157) (lf 40133852209157)) (lf 122606218076311) (lf 139100905906333) (lf 53332555817037)) (node (node (lf 86321394720901) (lf 3178789) (lf 86321394720901) (lf 86321394720901)) (lf 58827026571307) (lf 118211393167559) (lf 123710025212113)) (node (node (lf 936828446616682632) (lf 3244363) (lf 936828446616682632) (lf 936828446616682632)) (lf 106114751766673) (lf 113813078204559) (lf 16846250187)) (node (node (lf 828746454143238280) (lf 3391869) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524816023577) (lf 7986667543) (lf 7986667575)))) (node (node (node (node (lf 1138823) (lf 13946297033705294348346) (lf 1138823) (lf 1138823)) (node (lf 120407060603019) (lf 2064508) (lf 120407060603019) (lf 120407060603019)) (lf 3959775259) (lf 66526963769417)) (node (node (lf 7379382255801213173892) (lf 3522821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 29140078338053) (lf 106115691405487) (lf 139103053766813)) (node (node (lf 17043571204103) (lf 3440941) (lf 17043571204103) (lf 17043571204103)) (lf 59927477723179) (lf 7969930299079227113608) (lf 6778560549)) (node (node (lf 117108257235077) (lf 3359063) (lf 117108257235077) (lf 117108257235077)) (lf 4094074917) (lf 132505178595473) (lf 7584211047))) (node (node (node (lf 13221798021) (lf 1007711) (lf 13221798021) (lf 13221798021)) (lf 85837127663780156267462668) (lf 68723570860077) (lf 136903762026649)) (node (node (lf 11476787339) (lf 3293461) (lf 11476787339) (lf 11476787339)) (lf 56628003282983) (lf 106115624304816) (lf 53332690034719)) (node (node (lf 96217938927759) (lf 3506485) (lf 96217938927759) (lf 96217938927759)) (lf 34637770743847) (lf 1679437) (lf 16040911015)) (node (node (lf 10256777044239291965446) (lf 3260771) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 4228325431) (lf 1794261) (lf 131407411798191))) (node (node (node (lf 11208417415) (lf 925761) (lf 11208417415) (lf 11208417415)) (lf 17044242358287) (lf 103916399599773) (lf 104576584825608357357895706)) (node (node (lf 42333143965709) (lf 3293467) (lf 42333143965709) (lf 42333143965709)) (lf 1333096278779002888) (lf 117111478853765) (lf 123710025162911)) (node (node (lf 1224988445433233416) (lf 3260741) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 106114751783085) (lf 990906280989769868) (lf 1117024664420122792)) (node (node (lf 48932092846101) (lf 3211639) (lf 48932092846101) (lf 48932092846101)) (lf 1515577) (lf 16443482325) (lf 139104933028053))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (lf 122606218043535) (lf 1564735) (lf 68725718605853)) (node (node (lf 112710479126669) (lf 3211559) (lf 112710479126669) (lf 112710479126669)) (lf 58827026554891) (lf 1035945575462789254) (lf 123709958095064)) (node (node (lf 936845489248239752) (lf 3391821) (lf 936845489248239752) (lf 936845489248239752)) (lf 132504104607913) (lf 131406606491791) (lf 62129722712141)) (node (node (lf 972878684850651272) (lf 3178881) (lf 972878684850651272) (lf 972878684850651272)) (lf 136902151184567) (lf 14564384919) (lf 135805122822326)))) (node (node (node (node (lf 2483200005) (lf 138004414546106) (lf 2483200005) (lf 2483200005)) (lf 120409073901723) (lf 12685107355) (lf 103972048137830297584173080)) (node (node (lf 7379454317793767399556) (lf 3424519) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 10773348927599370608644) (lf 106115691307167) (lf 139103322218701)) (node (node (lf 43432789811215) (lf 3408175) (lf 43432789811215) (lf 43432789811215)) (lf 11068532865973856059404) (lf 43435877294091) (lf 1876133)) (node (node (lf 954862087250813060) (lf 3277149) (lf 954862087250813060) (lf 954862087250813060)) (lf 12685090997) (lf 123709085556881) (lf 7449960527))) (node (node (node (lf 1543626759) (lf 909375) (lf 1543626759) (lf 1543626759)) (lf 103914386186381) (lf 35738221912093) (lf 136903761928345)) (node (node (lf 13624500363) (lf 3227927) (lf 13624500363) (lf 13624500363)) (lf 10847144912192706764806) (lf 46734412161093) (lf 53332689936415)) (node (node (lf 96217938911367) (lf 3391803) (lf 96217938911367) (lf 96217938911367)) (lf 11142328850567594852366) (lf 12249124504285601153092) (lf 16175128745)) (node (node (lf 100615582834823) (lf 3539301) (lf 100615582834823) (lf 100615582834823)) (lf 3691307031) (lf 5973385285) (lf 1076488969238724782))) (node (node (node (lf 13745036271623) (lf 8389599297) (lf 13745036271623) (lf 13745036271623)) (lf 52228882882575) (lf 106115557138589) (lf 14832853147)) (node (node (lf 42334217674757) (lf 3440925) (lf 42334217674757) (lf 42334217674757)) (lf 11879653541) (lf 1630279) (lf 1008928926708973774)) (node (node (lf 97316511015049) (lf 3293511) (lf 97316511015049) (lf 97316511015049)) (lf 97318524493969) (lf 52232104534087) (lf 7449976939)) (node (node (lf 10330573028832560988168) (lf 3424633) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 66524279136281) (lf 16443416725) (lf 139104664461525))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 110510650499207) (lf 110510650499207)) (lf 999886538786652302) (lf 35738356211759) (lf 53332555702301)) (node (node (lf 112711552835717) (lf 3375401) (lf 112711552835717) (lf 112711552835717)) (lf 96218878664843) (lf 1477220814650114056) (lf 843877)) (node (node (lf 46731190542357) (lf 3359055) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827363070096) (lf 8781650092566125297806) (lf 62129722662957)) (node (node (lf 50029859676187) (lf 1277980) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184565) (lf 16577650839) (lf 13872496543863466033208)))) (node (node (node (node (lf 9463472261) (lf 114852565098911132447113276) (lf 9463472261) (lf 9463472261)) (lf 15944730714125) (lf 16845889723) (lf 136903762043081)) (node (node (lf 5033385995) (lf 3408145) (lf 5033385995) (lf 5033385995)) (lf 99517413499013) (lf 1581121) (lf 121510330736797)) (node (node (lf 43433863536647) (lf 3522863) (lf 43433863536647) (lf 43433863536647)) (lf 103915460010125) (lf 12175328519692063694858) (lf 1892455)) (node (node (lf 30238650343447) (lf 3408225) (lf 30238650343447) (lf 30238650343447)) (lf 12685058213) (lf 132505178546321) (lf 7449927727))) (node (node (node (lf 79187223900077411688054791) (lf 1024121) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 121508719730829) (lf 68723570810925) (lf 9150562459341049888920)) (node (node (lf 42332338626571) (lf 3375385) (lf 42332338626571) (lf 42332338626571)) (lf 1035927981531652230) (lf 55530236715013) (lf 6376087583)) (node (node (lf 7600770206283894702214) (lf 3277117) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 131403384971407) (lf 12249124504285601103884) (lf 16175112393)) (node (node (lf 963870386017198214) (lf 3408241) (lf 963870386017198214) (lf 963870386017198214)) (lf 12416639127) (lf 6241820693) (lf 16175194289))) (node (node (node (lf 40133852209159) (lf 8121098337) (lf 40133852209159) (lf 40133852209159)) (lf 10551960982613777399822) (lf 139101174472861) (lf 16846119115)) (node (node (lf 112709673787531) (lf 3408159) (lf 112709673787531) (lf 112709673787531)) (lf 6789194545579406164104) (lf 56629748359175) (lf 1843297)) (node (node (lf 114908697043081) (lf 3424585) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849681) (lf 12322920480632667160590) (lf 109412288176133265261412394)) (node (node (lf 119307280507029) (lf 3244411) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119913) (lf 6376054855) (lf 1117027413064843444))) (node (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (lf 8191210140077751713934) (lf 4362592303) (lf 68725718491165)) (node (node (lf 7527046280383705464964) (lf 3506473) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 102816082649227) (lf 110514274869385) (lf 1925349)) (node (node (lf 46732801187861) (lf 3539279) (lf 46732801187861) (lf 46732801187861)) (lf 168229171806260) (lf 123709085573325) (lf 68726792429645)) (node (node (lf 32437673615371) (lf 1425454) (lf 32437673615371) (lf 32437673615371)) (lf 136902151184537) (lf 53332287348761) (lf 16712114393))))) (node (node (node (node (node (lf 141837671120900) (lf 2056315) (lf 141837671120900) (lf 141837671120900)) (node (lf 102815008792731) (lf 1835104) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 53332287332377)) (node (node (lf 110511187435657) (lf 3457285) (lf 110511187435657) (lf 110511187435657)) (lf 29139809902597) (lf 4228309039) (lf 123709890977949)) (node (node (lf 17043571204107) (lf 3309867) (lf 17043571204107) (lf 17043571204107)) (lf 33538124898341) (lf 13490495625) (lf 7315693637)) (node (node (lf 99516339658901) (lf 3293523) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 114912858284177) (lf 7584211051))) (node (node (node (lf 11074117765) (lf 139104999932092) (lf 11074117765) (lf 11074117765)) (lf 10478020865789331144716) (lf 35738222026797) (lf 123709622493337)) (node (node (lf 11476770955) (lf 3178773) (lf 11476770955) (lf 11476770955)) (lf 1368103) (lf 106115557171377) (lf 9298154428528259072156)) (node (node (lf 87420906365063) (lf 3309875) (lf 87420906365063) (lf 87420906365063)) (lf 846771849111306380) (lf 129206375243915) (lf 1892551)) (node (node (lf 47830836371463) (lf 3162467) (lf 47830836371463) (lf 47830836371463)) (lf 16443154581) (lf 745559) (lf 132507192058063))) (node (node (node (lf 10134610055) (lf 991329) (lf 10134610055) (lf 10134610055)) (lf 8117414155484147122316) (lf 106115557187757) (lf 6376087627)) (node (node (lf 24740152582149) (lf 3162395) (lf 24740152582149) (lf 24740152582149)) (lf 1333088032240467976) (lf 117111747322053) (lf 123710025195727)) (node (node (lf 1187857) (lf 3440961) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 990906280989769924) (lf 16712081577)) (node (node (lf 31337759301641) (lf 3178869) (lf 31337759301641) (lf 31337759301641)) (lf 16577388711) (lf 16443449557) (lf 13724936103172250566708))) (node (node (node (lf 40134925950981) (lf 3162371) (lf 40134925950981) (lf 40134925950981)) (lf 122606218076303) (lf 7084401006900703232156) (lf 53332555816989)) (node (node (lf 95117487743109) (lf 3260709) (lf 95117487743109) (lf 95117487743109)) (lf 32438613270539) (lf 127007486189767) (lf 123710025179345)) (node (node (lf 7674638247921714299016) (lf 3260747) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 131406606491851) (lf 16846250155)) (node (node (lf 972861642219094152) (lf 3416479) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524279021593) (lf 103367511432038939215052822) (lf 13798705064517816729654)))) (node (node (node (node (lf 9262121092) (lf 139105067163867) (lf 9262121092) (lf 9262121092)) (lf 120409073885339) (lf 94905178124558541550600218) (lf 53332287234073)) (node (node (lf 7379454313395251101828) (lf 3547567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 55528357404677) (lf 106115691405471) (lf 123709890928845)) (node (node (lf 25839664226311) (lf 3457325) (lf 25839664226311) (lf 25839664226311)) (lf 59927477723173) (lf 1663051) (lf 13134604257418382180388)) (node (node (lf 117110136316053) (lf 3178841) (lf 117110136316053) (lf 117110136316053)) (lf 4094074901) (lf 123709085556937) (lf 7584211023))) (node (node (node (lf 7231862348606289805445) (lf 974959) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10478164998020038557708) (lf 68723570860061) (lf 136904298930377)) (node (node (lf 13624270987) (lf 3326229) (lf 13624270987) (lf 13624270987)) (lf 30239321546759) (lf 106115624272048) (lf 6510338135)) (node (node (lf 113810124972175) (lf 3359031) (lf 113810124972175) (lf 113810124972175)) (lf 11142112669538808283150) (lf 51132458688581) (lf 16577781927)) (node (node (lf 87421443301511) (lf 3309923) (lf 87421443301511) (lf 87421443301511)) (lf 3825655847) (lf 1794263) (lf 131407143362735))) (node (node (node (lf 13356032135) (lf 794689) (lf 13356032135) (lf 13356032135)) (lf 34636696870935) (lf 139100906021037) (lf 14967087323)) (node (node (lf 42334217707533) (lf 3326235) (lf 42334217707533) (lf 42334217707533)) (lf 11342766245) (lf 1026932878649892996) (lf 123710025097375)) (node (node (lf 149534722342924) (lf 3342661) (lf 149534722342924) (lf 149534722342924)) (lf 97318524526737) (lf 990904631520952460) (lf 1080990369708572840)) (node (node (lf 48932092846089) (lf 3252619) (lf 48932092846089) (lf 48932092846089)) (lf 35737953558569) (lf 14832803989) (lf 139104933028021))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (lf 122608365592727) (lf 35738356244527) (lf 53332555767885)) (node (node (lf 112711552868493) (lf 3260711) (lf 112711552868493) (lf 112711552868493)) (lf 10994736881380184383498) (lf 1646665) (lf 123709958095056)) (node (node (lf 1220629) (lf 3440973) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 8781650092566125297862) (lf 62129722712109)) (node (node (lf 1269787) (lf 3277185) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 14967038151) (lf 2039929)))) (node (node (node (node (lf 4630683653) (lf 2072701) (lf 4630683653) (lf 4630683653)) (lf 981886983818403978) (lf 16845873339) (lf 123709622509769)) (node (node (lf 1138699) (lf 3358987) (lf 1138699) (lf 1138699)) (lf 99517413531813) (lf 105015911243935) (lf 123709890863261)) (node (node (lf 43433863553039) (lf 3440943) (lf 43433863553039) (lf 43433863553039)) (lf 11068532865973856010252) (lf 50032947060747) (lf 16443547845)) (node (node (lf 954862087519248516) (lf 3293533) (lf 954862087519248516) (lf 954862087519248516)) (lf 12416622757) (lf 132505178579089) (lf 7449960495))) (node (node (node (lf 2617434119) (lf 778303) (lf 2617434119) (lf 2617434119)) (lf 121508719730843) (lf 68723839311917) (lf 9150593986187843240136)) (node (node (lf 7453250302387237781643) (lf 3277079) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 10847144912193109417990) (lf 55530505183301) (lf 6510338079)) (node (node (lf 113810124955783) (lf 3473723) (lf 113810124955783) (lf 113810124955783)) (lf 11142328850567594819598) (lf 12249052438445024641036) (lf 16711999689)) (node (node (lf 118207768879239) (lf 3391851) (lf 118207768879239) (lf 118207768879239)) (lf 93696104730989123407757334) (lf 5973385237) (lf 1974385))) (node (node (node (lf 22541129293831) (lf 8389533793) (lf 22541129293831) (lf 22541129293831)) (lf 10551816850382935736334) (lf 139101174472885) (lf 14967070923)) (node (node (lf 42334217805837) (lf 3473693) (lf 42334217805837) (lf 42334217805837)) (lf 11342749833) (lf 47834058006599) (lf 1008928926708908190)) (node (node (lf 114908697059465) (lf 3342663) (lf 114908697059465) (lf 114908697059465)) (lf 132503030849705) (lf 61029271330887) (lf 7315742795)) (node (node (lf 10330573028832560971784) (lf 3449251) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 35737953542185) (lf 9003002018649834291348) (lf 139104664461493))) (node (node (node (lf 92919001325703) (lf 3293443) (lf 92919001325703) (lf 92919001325703)) (lf 999903581552459926) (lf 35738356211743) (lf 68725987057693)) (node (node (lf 112711552966797) (lf 3408169) (lf 112711552966797) (lf 112711552966797)) (lf 129204361732267) (lf 1477229061188665352) (lf 876645)) (node (node (lf 46730922074117) (lf 3408207) (lf 46730922074117) (lf 46730922074117)) (lf 450613) (lf 8781650092566125265038) (lf 68727060930637)) (node (node (lf 32437539397643) (lf 1294366) (lf 32437539397643) (lf 32437539397643)) (lf 136901614280857) (lf 9076798002144061472918) (lf 136905775554777)))) (node (node (node (node (lf 10000343173) (lf 139104664395965) (lf 10000343173) (lf 10000343173)) (lf 33537051025429) (lf 12550758555) (lf 119311441666201)) (node (node (lf 5033517067) (lf 3440913) (lf 5033517067) (lf 5033517067)) (lf 1026919682631073957) (lf 4362575929) (lf 139103053717661)) (node (node (lf 43433863667727) (lf 3162419) (lf 43433863667727) (lf 43433863667727)) (lf 6936768500368374268044) (lf 120410416455883) (lf 7986798631)) (node (node (lf 47830836387863) (lf 3440993) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 132506252353681) (lf 61029808201775))) (node (node (node (lf 9597689991) (lf 1024113) (lf 9597689991) (lf 9597689991)) (lf 846763051944411276) (lf 68723570810909) (lf 1794139)) (node (node (lf 24740957888523) (lf 3408153) (lf 24740957888523) (lf 24740957888523)) (lf 1384489) (lf 55531042086981) (lf 6376054863)) (node (node (lf 7600842263877932630150) (lf 3309885) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7010555477762724118670) (lf 112713566560397) (lf 16175112361)) (node (node (lf 963870386419851398) (lf 3441009) (lf 963870386419851398) (lf 963870386419851398)) (lf 12819292327) (lf 5704818709) (lf 16174948529))) (node (node (node (lf 13745036271621) (lf 8121098305) (lf 13745036271621) (lf 13745036271621)) (lf 10551960982613777367054) (lf 103915996946589) (lf 14698504347)) (node (node (lf 95118293049483) (lf 3440927) (lf 95118293049483) (lf 95118293049483)) (lf 1400875) (lf 56630151012359) (lf 6510321753)) (node (node (lf 114910844559501) (lf 3457353) (lf 114910844559501) (lf 114910844559501)) (lf 106114751766697) (lf 12322920488879339945998) (lf 16846282987)) (node (node (lf 101715094462601) (lf 3277179) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119897) (lf 6376054807) (lf 1135041811574325428))) (node (node (node (lf 92918464454789) (lf 3391749) (lf 92918464454789) (lf 92918464454789)) (lf 1351717) (lf 4362592287) (lf 105181121531399715726983244)) (node (node (lf 7527046286980976582794) (lf 3522857) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 129204361715851) (lf 14564270279) (lf 1925351)) (node (node (lf 46732801122309) (lf 3162451) (lf 46732801122309) (lf 46732801122309)) (lf 1499317) (lf 132505178595533) (lf 68726792429613)) (node (node (lf 50029859659787) (lf 1572928) (lf 50029859659787) (lf 50029859659787)) (lf 136901614182553) (lf 66526426882121) (lf 16712114361))))))
set_option maxRecDepth 524288 in
private def p652023 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cc6449888112ea25b42b0855f0a7a2cbe26d84d7165b144428a8a4c9653201439887bf0fda2c8624984ae95eb173c2e681e9100a1cc457a41e59642295c0f286f30dde189c36485b083cb07941f983eb070a112c24787bf095907962c485991642295c5928b290c4e1b9c2d881e503620e1422b8b2b8f7e12c20f2cb251656079459683a7073e20a2596c385092612bc13b827b06b608241098197001204fa595cb251656115c1c28493095e09dc13d835b042600fc09f4b2b89561254413866104ea00fc09f800b011d2ca65928a570dda1b242d88b29164e07aa594cb25036209bc1c2845709552c9e0f4801f0312063c047800d007e2c8a592c44b091e12aa591c217070a124c1394b218b5616bc30d86cd03661bb437886990b32162459081eb03d2007c0478197001a00fc1c0821704e92c861f983eb070a112c24784ad04ee09ec1ad8211027e002401f819703cd2c7e0b4816d024201fa344c69b0d1216c2456c87911592c76271800712a2276c4354aad8af62ab258dc7cf163311844144b178226045458b4ab980da05422bfc57f15712c5e50289fd0afe1eac1a887c0925324a42d4887d13112c56492837c96270e142288b118f9e20a2587c4c50306253443a88aa961b2bbc44f4a2394460df2567cacf048209241048a830b6206c431681e8824f04840934b0b8f5a27f2471c88f11c521ee003887d10f52c2626d84f6960f12641c24b0586fa1be44928b03937226b24afc88912bd2c061f28a3a9447001c5118924868b0d144fe4af38e721d0c31687fd15e61c0257fc877133226ba57ec62d0f9a175a57dc713099d284e5098a0295f32bac4fe4af791c225e64e0897895eb06c43f64af38b62203c4104af1825a058a577c9d712b90ae61a58347068a0ae4179838495db15fc5024aeb8e6a1cfc38083630f4a0bdc1a082cf06452ba601082a295432a840c04ae78afe14842a54ae5958a226a571c37d10fa24a2570c36100fe0b5c17d8322806b096c12e8035000e219c435886910da229c45981810b4606aa54dca9b03012b7e4f5897494d707a4540837f079229aa56ec7cf08c2208a544ca8900e205b256dc2f713f92b664ec89a695af15c45024a6580e2299256acacf13e5049e093800e80ff01cc03f4acf8c4206cc0f44a8982d205b40908a64843b02e410e8a89159e27d40b781ef04821a6450686930d0e16c411f8ab508aa29dc3f4ca4b07da1fa2537c49314dd2b4e54189fa959f27fc544821d13ea07bc0b780b9159d298e3988a629427284c5024ad182a20cd4543889a959f090434c8acd9086283251eca090f8227f451e89f8919b26644664acb822a0542522ca4514112b262cc8a0094c30e542088a60958f29ac1d08804958b27ac46d4ac39126226a554c201155216a2560c9f9057227f2548c4f915212afe155832e957b21bc0034abb82a229fe53f84a095731eac3e04aa7800e0804553886e8f4f1e8c3d38700956f28245008a0514671f043d187a714652ad622484550709233e43e88ce875b067412f83ad03a92ace4e789828347068c0ea4ab185ee2abe39f87350e0125664ba89eb12b12ab628f854c8c23183c3088aab954a2802554c983154f273c4644aa58e8a282a2cec59d14011d2e3a589f89547247c1be4aa191562a7e5118006945f1cf4517447788ee2a760d2825e953716a445389d912fd28f63d487a514792a660f383bd03d92a5e3d487a50e012a564ec88c6811302244fc4a938e8e27e2548c74514012a3e4e088a094ff29fc4504a8d836207a2544c16f017208744fa81ef047e281c544845d1082283247dc9c111f52a2e5358a0a9513281c42789fe950f27ac489407f80fe003a542c8c9139e248a541c45f089a0e12540c1e903da01040df4a7f9382252253ec9d7118123fe44788fe8fd31fa45354a7b87d606e45394a7994ea29de41e8a0a93d327ac4f44a75949629aa539c61b03d129c64f389e494df1a1c34985b103761b3413b4a6d81022802535c8050b9a1c443ef4a69892606c41f5827703d2299e32785c30bd216c2532c07d001d298e39d870094c30ee41c24085810a27e252fc8c713b2229a200c3810706100252ec4ad0962123c24983f50709296e52d86f10dde1a145254a5b8d921b345258a570de5296637886ef0caa292a0e1c1c3038a13e252bc6910d0a16c2524c59b0d322852231c43514920a5448f89d911c911462318451070929560cc816f0386294e0f289f2949718645254a518f9620a2527c17102ea2892526c4b9096a28960038a250b5113b639384ec949718942d84a49886610a41be4a478252048c00742eb85d6046419a4a4580d201ac5008a438e9227e2520c7230a9a15443b087130e0128fe51d89f8947b1cfc38047378e821cdc3804a3b8e8e282a51aca0b0e8a1d1c51a4a3991ae243e4e0890e946f279c4b64a3593f201bc5004a338e7a1c02518c7c1141128be3998700945b26bc37c4a2b85c20cd24e3c9d9138d1d2e3a58a0094531a0c2d8470b8226053a382c7050e160c5a513c00710f221da238c471094128964c28a23937221ca510c3e907e20e1250fc7a513f928764ce8a1b93ce234a50cc6170c4616c250bc62f0c6628044f9806f03ad285631786f2942714842a64a118baa0e9c3ee4a0f8af6132c2b78523001d13c6057852a806713e4278803309c5) (q (ReplayFast.packedGroup 6 0x155e4ff8a0314120d6c1b6836713fa27e44fd8557141620bc3e4c3e7019e01a42fc8a570d32176430b89f51402054c44d889f1126221444b88c111f225740ea81d7059613dc1da803702e205d415681ad116622dc436887510d626044a980070b52138c0fc851502160b8c0504557941227fc1b389fb019e0db44fc806906b627f4374866313ee296c5258a0d0c7e1a1c3c189f50882054c44d889d1126220449788d3121608ac117831501361034101817102e605d4464887110de248c4c1800706fa16a415583d103421f9424383b68aab27cc4ff8a030dba28243fd86f10dda16642c486631402281403587d30f920d6c1b6836713fa27e44fd8117019e053444d889d113e224c4408885122625b447c895d0aaa20dc41986b90d7e0cd419b82e305ca0aac1568a4d0a7a1e0c3c088650df22b644f645558c260f9c27b82cd0aaa155c29d8309106e0cd23e4c9f313ee1fec3788599140201ac2c48a050dda280c3f48a0b0c2629bc4fc8b3f07ce12b4258846d0926125420289fd070e045c3d0883d10621afc506869913ea03340a6889b113e224c4428913118223e44ae89d5066e075c0ea82cd09f21fd415482ab02ea1c340d687c9138e22c23f4ca5d16622ad43f483850896123c20a827704f2011c0de85ab0b5e1a9a3f4cb3114ba0fd43f447d3941227dc4ff87fb0de21bb45018b4114161f4c249848f070a0fd43df8a5d0fd30e8459485af0b562ad422b86a68fa7282450189f713fe1fec37886ed1682282c4f98599140201ac2c48a050cc61b743e98a0d10ca295c34c89ed0bb227d443480cd134e1fa452e845708962cc41c247e986b60d9c0a989fd13f6226c44e81170f42224c440897512da15842af84d909b6144428985150df229343c0853c8fa727dc3fd86f10dda280c5a08a0b13e61664500806b0b12281433188170fa616ac2d786a70fd22ad452e835b06da0d9c4fe89f913f6045c57a80cf0f0612d40a6853d146e22723f4c5af06fe1fa23e9c9f70de21bb45a08a0b13e61664500806b0b12281433187d30b621a1c32a89f504ee09e4066804713ca2cc40de4b418b3228042c48a050f7e27cc309806b14de27e459f84ad08da12544fe81170f4220f45068a570d3217644fa80cd02a6226c44f8893110a244c4ba895d066e157c27c82ab16592cfe3f78b3f0926123c1c28457105d2cfe2578395080a0e0c1de827704f6195411b80ab042d29be59e882f907a28323fdca0313ee27cc35486cd0d9e1b242d88a050ff61b942cc8a0100d61f4c5068a6f1416184c549882f13f22cf659d845708960e145108b20967712c4256848f144120be4f9806b1416184c5498a0d057e27244fd80cf105d272622d84b1095a20a424987d9080920be1f3806b0c262a4c50685b302a6226c44f8b3311262214288897511f225744ea82cd059613dc1428281054e136459d855f0f2a20bc37c87f5135a1f2443a89c89677041408b89fd092a0d1c19f84ad0f4a1ea420988150e021f544104b339136227c449888512ea23e44ae82cd09ee13e414284d909b6135c52685a90a2a042c4c2855f10ea1e54597c9ad0df12a4e1ad836713fa27ec08b87a1019e053444d889f112622144ba895d0ac2157c59784f894df1f3459483f507da0e1422588288fa701ac2d989f7107a282c54989f915ea297459887d3079a0fd453783849663124c1f684ae95eb0d6c1b389fd13f6045c3d080cf0f06053444d889d112622044ba890b12da15842af84db09ae144428a8a4d0b5214f44c2881910ea0c5c4398283000d29be0358ab5088e27d44fd80cd0cfa1e0c0a9889d110225b429d851314dd26ae4d586f88fa701ac59487d3070a123c25584af156a27d4066867d13c92a4e1b683fb095e2ca4249848f0fa60e123fdc9f70d9e281436486cd0b621aa450186f30cc61a4c52b85cd13ea283441e8a0b0e8a280453187530ff620141e683f507da0e145498a6f880e03344fb806913ca2974212844713f61e0c0a9889d113e220444288d3121625b447c822b045e0c5429d82cb0c9202740b882031192232c438887510de241400382ab05e127961ad836702a627f44fd889b113a045c3d0878316611fee39887fb0fda0dfc1c18493095612bc1b3846a84671b3c50241e583ca0fe41b684b1095e124c247838508ae283441e8a3a83cb280c0f28a0d04661b244f286ed0c6629da4f2c6c90c7e16bc0f28a0d0cc61a1c32a89f514de06c453b863307fa1bc44f28385091e1efc25749e583ca28345378af507e606bc4fc89f10de207b42cc858900a6023c5008a050016279413c84af06b604fa4f2c0cd08da12544fe81170f4220f40a68a0b11362274594889311021f0c1d0891312ea25b44f284b1066a0cdc1b382ab13f61e0c22082e30a7a2074526882d1657135c2b04af587e607741cf8b2b0de129be13b8493091e0e141f9883d141618cc37881e9074e2ca2119ca0303ca28344fc89f116662bd42d8861b03661bb43538b371676061c1198a6f07092cee53d8a7316730fcc1c24b37891e081c13b4af593e227e40f28a0d1666189c3768af5166b0ff453b4af594ee16ac57a4b338d521b3436785b1140a189c41e8a0b07fa2bd43798599140201b459487d30baa07a40d8826f070a12bc255844706b611244fd89fd13ea033c3c181170f4219f40a6889b113a) (ReplayFast.packedGroup 6 0xd244fe49d5924a21e44d7c6f3135b16b450c8627012521e60758878924b113403b85ad007e003c011801d003e175c5258a0b0492119422c8a0d112f21544ff444d81be113444b859f04821724379489781be11344928896934f097c12e819b154d24be0ce819b144524960c48240912f003400589250119113606f80b3089a164c2a6444d81be02ac43c85ad112e286422649258e92022a44bc00d001601dc046862703122bec2eb48798b3e0da40b4444d801a002c03b844d0bae062437985990b3e0232226c0df0de6003400585990b3e133c047829b124901de2d685c70baa01dc43c824104922a0c22688970b32167c49783ef03d22b3c0da821900161d1c047492f88b227fc2328a0d10aa282a492c00b001a02c404783630645225e2e386f290eb21d459748798b8e21e437985990b3e1d1c049409595ca0972049c0950012024a43cc0770baa0924388892490ef06b4436c5a911661f6e4ed898087631be457f80068637045c23e8aba86331ae435f85a880ef086c2d980530172007406f80f701d6003c50189f1006201dc4f9892f05be0c6418d89d51416279450080950c261c4439a87010ea61d8c17b876713fa1f0441385890fb628141c381170296226c44f8893110a225c460895d09ee13e426c84d7096e12e437c86e9134e26a44d689af10d221b443a8879114e22cc4c28877030616a400381d303ae02841d881ff035927962cc87110e661c043b187c093ab1d1c3a2809493931664379492f80ee0074075892f012a1c443a28a0b138e24941908367109227fa4e3c3a5054524be16b83630e221d1c1908925874211943ed48f390f213cc43b84b9000d21f643e88f2923f0df40d6892113b622ca463c14b1136224c4ba88198ac2157c26c840389ae1ba21a8c2f3067d01de00e80df001e00fc02080eb13e202e42ea85c700a601dc3fa83511506113411a845907720fbc13989ff1032282a1a8c5d5048607bc1cd85c70de61bb42c486a9140a100c1b3835102a627fc4fe889b022e224c46d88c7040e27dc23d825c918f0e141f787d19092282a201c5d504860e6c201838507de231a201c39b0706106c20f84ad08061f441518320918f16b438887db0546209c1908767102922c62af8871829a2b0c4ba486f86a22822432c2b706fa23b44ed8920903317342ea85c70b5a0864379859301f603f412187fb88ca215450647f583d207b402087e5803a003a3e4c1e913e51ba628885130dc716a437c86cf960626122abc7930f7115563ff87110ea1119e1e68843141a12744108829084a105c1ca846709420e14424846d08fa0eec50589fd14c60bdc1a0432d8172033c160c32913f5079639084f6834327dc50186dd141227c44ff81e513e615542ab87c913fa1b3c525862f0c7e1b2450086ef00d6162450282c10dc62974598848f084a2ad43e9838513ea27ec22b8a0d0f0619f40d042c193e601ac08b8a0913fe0d9c4fd80cf029a227c442895d113a22044b6890b1136224c489836d13f21fbc2fc87a10fd220c419683cd07b60df448f892510d221d44f6887310ca1ba416084f9066e12d441b8af48dd31e0c18b8313084a206417184ab0a7a11b425c83370556001a196c11713fe28241b689f906ce27ec067814d1136224c48987a110621fa444f888511f22274440890b0fde1fec1be8281058a10f450688650dd227bc3f28875084a1fd41968310887b1e0c21e831690630aa424383368ff71e8408b8a0913fe0d9c4fd80cf029a227c44288f9113a22044b6889b1126244c1b689f9123e2494434887513da21943c187f5106e2bd425a86790a791fd64d68873066a0cdc17182e505560ab400386f9051e0b323f4c2e109060cd23f2c4ab100220a2374c493091e128c58883848d9f28244fb89ff0f9227f42fc89f314161ba450c8a0100d61f941b689f907ce1fd436787e88feb28244ff86ef0b121fa6502836d13f20d9c4fd80cf022e053444f888512ba13dc26b8a930d721fa23f2ca0b13ee27fc50487e50dde29bc2c48a05107a282c4fc89f307ce01ac4ff89f7141a1fec4fd80cf02a6227c442895d09ee135c3fa47fb88b612b4258882909260e6c20247f58f42045c03580cf02a6226c44989750fd21ae4288855e8fd3227c442895d09f212d447c82cb0556226c44989130f42045c5998a4d106e0b8c19a47e593e601ac50586a90d9a1b3c2d88a050b66045c41e87a1141a2cf44fc89c907ce27ec067815311362ccc449851112ea157a3e4c49506b612b43718a0b0dd21f2436686e70b62171c41e8a0d08961f0441087a510291f26505835b092a12b4257839514de10141c183bd04ee09ec055821708ba20ba374c5ad0b5e1b2431e85990ddd1b8e25684af072a292c59886190d920e1420a87e48aaf15544f989f713fe280c50486630dc61ba42ab87c914b6292c52c862f14ba2cc430c8a0d0c7e1a1c500842513ea01ac3e989fb0f0606844fe84950fcb09dc13c8047037906860668153113622744498881125e234c485896d045608bc0b8817302ea0c5c18a853d0e1a0b8c1708203118e2324434887111ca21bc4918983000e0df42d487e5090e0a4c0d082ab07a20eda3e9c44708a60e123e4c6e90dc627cc4fb8a0b14de2cfc4fc84ad0962124c2478495080a0e5c4fe883d141a1f244fd83290f820c8405387630605))) (q (q (ReplayFast.packedGroup 6 0x16ac52b8a0d04ee109421c831f13fe12c41f583f3095a10641c24401803a03ea13bc0790b32167c3d2809300ee1a3c501869313ea27c406686e50b56295c506866308a609dc59a89fe84ef077c1e689f100a6054c44e88a1110222244698949045612840f7846d04ee11fc4fb435186a227f219ec4b1118212ba040c88f118901e603c87330f4a024403d87c10f4a1d14399807b0b5601dc52b8a0d0d26020400e8a7714c61cec3b186cf06420e54045840108d1022e1f687d281031c8c3d2874500f602045058a630e761d8c1928323072a2ba2040c7a5011627c403d80790fde02043a889ff0e2a0cf40b447a585b61d1603d845380ee16ac52b8a0d0b5a1d1425884af0fa6114c1e18a788e9307cc0f88a228e8f067c4174745810227fa39ac9850b511cce04589f100f601dc2e18a6501b6180c0b481250b5a16ac3a346cf872e0a8a13ac27513ed19b613b89f68117022c03b85c30de1022e03b8079028e01ec2d58a57141a173c2e1808113fe022c33687a70e7629da336c07b0f81022e2d685ab0d9e1b6c16b8092810301dc2d58a57159901ee03b85ab14ae28341b389d480f301dc34989f50d1e280c2d58a57141a014c04089f1019a022c004800d00f601e407d89f913e61d1439e873314161c043368367112d19b61f38153113e1f04442876311f20c8c13f82cc811701dc2d58a57141a022c5028a3306ce19b44ff408b80ee02042d58a57141a173c2e185530e8a282c42a89ff06ce1f0439187490e7a1c0436787630e6a022a367c5ad0b561bc436d89af091e09bc249838507e607a2044c08913e5020603b80750102003c1b480db0c061b3c2d585ad0b861d1e36d86f08d9f0da4519466d90aa2a92301c12102d115460cf860303a9126625984f885a31e9416843e5951227da1a3cac302a50d0e33681f504550ca6445896086331fcc27c42f786fa2a1410142d185ee0d0a03bc5ad068e0b442e2808d00ee164c2a8854714b2038c3b0852a85af256424c408d8b1227b203bca0305a2189c2fc807713ea0d1c3a48a01011a01fc4f887d114de162416b8a04834321540d042d78b6603341b1805305ae2abc1918753156227f408b87a10296227c442895d10e613e425b88c70df21b3c18c408d85a2189c1a3874900160034046859f01b629ba168c5ad0b561bcc2c486ed0db60d1c1b182d1093227fc1f28843141a0ca4413838510222aba1f2c363093227fc1f28385089e2b3239ac021003a0c8a24cc7d316750f9656683298fb22c62168c6ed00ee27d41a386f30b3e27c43548593140603342c48a050e92280415f85b300a60eac168846d093227f408b87a10296231c458889b0dea1444449891312ea0cdc2b084db09ae0ad42d487db11d90b461a382db068e01dc379859f0b261d241f282d106c61f4416b832887cb0d1c1b1895913fe01dc379859f13e2164c2c48a050e92014c21282d113e61f443a38aeb141627f41f2831a85a30d1c2d581b10e8e0b4439a87eb079525661f48b209183124c3e947d1803a1f4407d487389b213da3bec77d10d312dc29e47d1801a02321a3c5ad13920d1c049859f0de616b45258a0b0b8e0da43e887c0905f16a44c289b9033621cc00347d18b5a230441747bb8ac2256427b470989b2135c20186e912ee28dc29d461583ea07c45264467946e256a201c55f0806158219ec6fd0f820c8c194833d088e0c0a1a3ca0113f201dc4fa86dd0b66014c0e086270de61bb42cf85890b261aa44f88a05140603343df87bb12da27fc0a9889f1142221444488f912922a0c546861513fa1f440c7834703d20e6c233434784da09bc1a3461582a6227c442895d11f2226c44989751226045c3d0847d066e0aac2b0855f118e135c28884b70e1216a427c82cd12fe0f8c434898f0c291f464f2834105ee298c3e84a8d93f2014c15380430e520b2c04782bb079a007c5464a838b5a16ac36d496d8b5a16ac54186da8e13227c442895d113a22044b684b70e120a2c29c84f50a2a144426b8a24904b20945064a83889a189c2d68367135e09c4137848f16460fcc59349af895a12bc1f587d2935b135c2ed84f6924b154450148c190522084227875f1029219e1a389fc8ff7219c003409180160034048444d801600340474077924a21e403b858913da26ba03bc92510f21fec03b8a93141a11342d68acf118208c411a85d7149626b450583631506086420d84ad112d2a0e1b182351526283459d8896918301dc5498a0d11822a0c492887915b201dc5498a0d0486062404983631676275251dc9fd13cb125c58348c1940a249443c89f10ff62b6450080b900a627dc08a8aff02de06244f9809313ca052c44f88851182075c3098a3a95ff2b3c03b8a93141a16b42eb8a4b1416090c22c8896959f2b645674af5895a27fa1f7c3ef07ee0e1256cc5ad139328644e44acf8ff603dc00e8afa9587223c4524aa7893227f23fdc077152628343fd89f303120924541c45913ab210c4ff47fb93aa166449288790382024c1b187fb13fe11642568a83048a106c5104a9388ca20a23fdc92510f227542cc81c101260d8c3a38a0b05ae1fec19449e586c60f344f28a8388b212c24eac9d514df296416b83630e7e1cd43808763064529661b187c093df0d0c4fe49ed86c61cfc3d387c093cb2c044ff45298ae215dc3b085288693) (ReplayFast.packedGroup 6 0x162c4f8459d941216744f8458d941227c42c68a048c7b1fbc50843058fde1faa152c7ef09de070431e421b860a0a92081c3050436051c296810281f7086c296814701f512764fe8a4713e10dd618282bf028e1edc24e837481ff086c182852d028e03fa3a7c4ef0f6e0afc3a7432b86561edc3d947df902e1f7a14fc2bf060a0a7a267c52d09de133a3eec7ef0fb915ce2b98a0486830d044fe4249849227d239bca0b0e6e2802278c55309e11ed619585530f69085e10d8216848f091c4fa4243848627d211fc23f13e9090612089f4848b09144fa4301860a0c024e4cadb13f50bee17d89fa85eb27ec17a89fc85fb0bf44fe42ff85fe27f217cc2f913f50c0e19583029047208c50648219042283215dc2bf05750cee19d89fc857b0cac15e449b8656092c24d41bf849606fa235c21b102e0c1423544058fde0afc0e08404889f283422789fa888f27ec22389fe85e727f417989fa8897283422589fe9027204c506420f841e27d210ac21513ed09a613489f6894b12944ff44a3894627fa246c9fd091a27fa248c9ff092227f2137c26f13ed09ae13589f684e309c44fb49af954e27da24bc9f7092e27f224ac9ff13ee12544fe449393fe124c4fb448f93fe123c4fb456f8ade28122bbc577140915e62bc8a048993280c2648a00931f280c5028a0f1401131e50184c7140113362668a008997280c2658a0089f713ec5004805900a282a0f6c1ed13e507ae0f589f2895f12bc4ff4321864227ea193c32713f520a64148a0c904f209c5064325864a27ea4c2ca0b14a22832258c4b113fd12ae25589fe895312a44ff45a18aa61edc277852d028e1682191c32313f513f627e8a0082bb05744f8415782ae27c2041ca01010627ca0f0c1e113e5021e50089f1010e27ca4bfca6d13e101f64f8807d13e5056e0ad89f085a70b4c4fc408981122802039c9f100e627e20b0c16113e1024e15f81c1028e13bc049437386561edc0a382bf060a0dca151c2bf05450a8615f830505411d463f784ef057e1d423a6c2bf0fde1edc3a64975940e285c505453f8a7e280a293c527140514ae2a9852a8a4b149450145239406148c502408f828e13bc15f808e82030c1410d852d020103e610d8305028e03e207ec3050a5a051c07e413d8aa6051c125813c82770cac1258147027504fe1958553028e04fa0a0c32b0496051c2a9814082c7058c4f8427984f227da13ec27d13ed09ee13d89f682cb05944f8416b82d627c22bac5751409134e29684d2832f086c0cb4195838206520c9c21b0382064a268c4ef09a11876500861d141518665038619141506ee0dd89f6836727dc0d989f288b327fc4fd845913e9117e4fa845f13f511964fa89fb08ca283222dca0d13fe116c4fd40f193f603c44fa40eb81d627d2077ca0313e203bc4fd436193f627e41b089f0869727f44fd834b13f10d9e4fd89ff06ce28221b2c9ff13e20d944fd434d93f627fc1a689fc81eb27ec07a8a0281cf27c407389fa869f27ec4f8834f13f91b6e2a9824b0db505161958553049605120a1c32b0496154c0a3814286e30cac24e82bf028e0c141b8416982d227c20b3c16713e105b60b689f092db282c4fb8a5d13fd03ce50180f313e9160650189f10b0228122beca03140e15f450240e39406038c4fd40dd940603744f840e9940603a44f845959406281c2ca89f08b23282450085911405164e5018a090b26281a2cbca0913e2165c50149619416292c50346a18d4227d22a0c541140515162a28a028d23281c3488a0c8d3f283434f89f48d3327d45068699140d1ebe5068a57140d1a0e5018683140d1a76501869d13e91a6e501869b14191a3e501868f140d150e2a18a028d2b280c503869514191a8e10d852d0dba1a8a352c6dd102e086c352468d941a1a344fa468b94061a2c4fa4697940627d434b8a068d9728143658a068dcb1b9450346e78dce281a13bc5530dba092c13b46d193ee1b4450246d393ee1b4c502426d84da27da119ca07046627da366c9f70d9a281a364c9f70d92281a379c6f3140d1bae3758a068de31bc450346a7902e086c29686a68f5b27dc5058a0d14b6281a1adc9fd13fe0d6c504435386a627fa1acc9ff13e20d644fe436d93fe28241b689f886df28244f8836f13fd1b563d687af0e0109ce13d82730cb61b52075c9f101d627ea4aec7790ef61a8650686a1140524a60a9814f00d2044c1a9491d82a6053c034811706a727e41a989fc918b189c30d85b0918301b40348a010c6318c44f948a380d6054a44bc5830c5e1bc2449c5830c62223e37886f30d96295a445c3910301222634a86310de5221608a814e9103045c3f448718cb220523f9c8710ac11f961fa83ed07091ec639187b085ab0c9416a83268fb7295c37747d191a6279c45f47c1855a0aac1d845718a4615c23d2c88f12391d1623f8733822a1b1412f46d989ca15c20f3c1e713e51b5e4d188a28b33028c3f244ad8d1e28a2234c58f0dde1bc43418a18837b06f4026827288a705b4074812702d51006494837c837b09cc13c85f303790c7e089848b15a109de36b85af0db107a618a831705c20b941408285160901ee1f58b3880f309cc4fb407780ee170c2e780790b32167c3d2844d012601ec13b8021001e01040f487150d9d09de03b868f0d2601e42cf85990f4a1134200809313ea)) (q (ReplayFast.packedGroup 6 0x2cf44fb47f593ea27fc59b89f68f4f281c4fa89fb13e221e450446d9940a1b64500452d940a1e9c50441a194122abc4fc4147828e14b40d08a068a532814296852883831fd44f941bd838206f44fb4a3b947627da1a8c35113f51f4e4ff87d313f52a2e50689fb152627d216bc9fb13fe27dc16b89f8811b28244fd89f9140a023450342d1941227ec16889fc8c0727dc30189f0867b27ec4ff833d13ed25664ff89f712b227e2544c9ff13ee2cec4fc4a8593fe283459289f688a727dc501845313e101ee4f9807b13fd12b650184ad140d024615f84ef03820242226c2bf09de051c22644699406281c2348a009507282c4f98afd14190ae64fd89fd057227e2540ca0b141a2c6c4fd4a7b940627ec58b8a0894c728245318a0a94f328244fc8af913f501fe4f8807f13f129964f88a6513e529de50689f914162bcc4f94a75940228145568a0294e727c44fc8b1f13ed29be50589f516262832276c4ef09d929b65028a0915ce280a535c9fb13f22b844f8457f941227f4502857f14050f964f983e513e1205e4f889fd15e227da125ca0b0496205c53589f294d3282c56a89f694bb282c5068add13f51a2650186891419296e29684ef15f5049e4f8812713ed29664f9824b1501295e5048a91141529464fb89f314d227fa525ca0913f627f455889f8949327d455a89fe948f2a644f94a4393e627fc53d8a068c2318445044a41902e282c53a8a06947f205c5454a35902e2b1c5054a3395a627d2514c9f314e6281a3d4ca090f5227f2510cb0b1409287e50f8a088f4728143d18a08901f203c50648119022283211dc23b13e906460c889f4840f27d410389f6841327d410489f68fab1f5450647f78fee282a3fcc7f914151f5e3eb8a0c8f97282c3e58a0c84c309844fb426584ca27da131c26313ed0cfe19f89fc8f9f282c3e78a0c8fb31f64506445593fe11544fa4219849608620c6c18d13e506164f9818513e906264f9818913e9061e4fa818713e5063e0c789f28317062c4f941b9837227ca0d7c9f3035e27da0ecc1d913e506c64f981b113ed139e50084e7140920064008a0a87d727fc1f589f287f327cc4ff83f913f10fce4f983f313fd0fde50583f713e50ffe50589f907fe27ca0efc1df13e50fd650583f513fd0fb650583ed13fd076e0ed89f283c7078c4f943fd941627cc1fe89fe9433290450147fd8ffa282a3a0ca0b0e82280216dc2db13f11ce6505873913f1200e4018a0a8fff1ffc505473b94121cec505473d94121cf45004a17946a2822398ca090e62282a230ca0d08c227ea22bca0d08ae27fa228c9f508a2283222eca0d13ea11744ff481f903e283211bc23713e9129e25389fe889327d422489fe942b282c5008a0d13ea27c45248a068a0f141c50045038a06280231aca01141618d44f94a119556282214dc9fb053627e2167c2cf13f10a7614e89fa8a1b1434500474393f21d0c505474b8e96282a16ec2dd13f10a5e4fc829713f50a664fd829913f10fc64fc83f113fd0fa64ff83e913f1283e4fc8a2113fd02164f9808513e10fee50589f907f627fa39fca090e7e27e24f6ca3f141127965008a431411152e2a58a028a9f153c50141b5836a27ca0dbc1b713e501d6500807513e101c64f9807113e1082e10589f4842308444fb4213842627da102c9f5040a27da2b2c5651409099e13389f68adb15b4502412393fa048c4f8412993fa04a44f8412b940a04ac4f84125940a04944f8412193e204844fb413193fa04c44fb413593fa04d44fb4137940a04dc4fb413393ee04cc502412d93ee27f409689f08d27281c34989f48f9b282c3e68a0c8c57280431589f28c5b282c31689f28c4f27cc3138a0689cb28142728a008a4328142908a028ac7158c50245678ace28122b4c569140915ae2b58a0489d328042748a0489d713ac50247ab940a28243d589fc827328144fe813913ed04be50289f1025e27da0acc15913e10b6616c89f882ab05544f8435593fa27e41aa89f086d327ec4f8836914110d7e4fd89ff06be27e2437c9fb10de27f23dfc7bf14111ef63de8a0886af27f4504835713f10d764fe8a0906ba27c21b5c9ff13e20dac4fc436393f628241b189f88d0f281c34389f48a3f280c28f8a048d8f28143638a06841b08344fa454d8a9a280a2a3c547140515262a48a0293ab281c5058a1514011bb63768a068ddf1bbc5034631940218c450341dd83ba27ca282c5051401187e4f9861f140118864f986211415186e503861b13e5185e503861714011fbe5008a19140d142e2858a008a03140450046339416281c31989f28c53282c3148a008c4b281c3128a0a89ff13fc5004623940e188c500462f9402281c3178a0a8c731b740e084ef0c7118ee0e086dd0fde18ea31bc6dd09de1fbc31b40f793ea280c07b89fa81db27d450180ed13e108f611e89f4847308e44fa431d863a27ea11ac23513e9037e4fd80df13e9036e4fd80db13e1057e0af89f0846308c44fa40e593ea03944f840d993ea03644f840e1940603844fa4685941a1a1450345098a1228022c3ca0113e2161c5024583940e28142c18a008af7280c500857b1409163e5018a070b1e28022cdca071402166c4f847eb940e2b245044585941228042c28a048f6728245768a028b13282450385891409167e5048a070b3e27c22c5ca07140a) (ReplayFast.packedGroup 6 0x12541a24bd187ca03745324bc987d6124c5e44bcf95ea12c4247807a979b04d40074a9381c22a4a5e5c4a71492128c5e4c1b107951a7634e868b0b612f1e0d8827a978b125409c8866978709241228185040a003a099c133001d2f062cc8572977f148c2b94bbd8c9e16c25ddcba711121a144604bb985520b2a5dbcba7095a186c36586f0976b131c2d84b4796862d1c3f7482f8aa220bc0ea4b3988562ce25d9c28105992ec60cf86b104bd2ebe0d3825e975b2bd4257844b00f52eae1fc84b096d32da436e83e9149124064ed89009753115c2258384974f1bcc37786c711812e963f7850c91b708ac12e8ac511a1234e57a84af072a11ac1c18404917b22fc45e89e713d6234c46d8ba382e208ba233c53d08ce13e25d0c4b1095e104424d837f08d52e7e0ea81d7033a066c0b9817114452cb629d8b2d0a792e3625a84f8803f1a5c00f45d38ba603a406e849d16b329940b545d382da05a40918a64848313542fb401f807e174c0a2800f003e008c12085490cbe2e322e9c0af015615245ac85d304812e7637786f30bd20a945cdc5ad0db511265b4807b091a112457a4b998922123403d838508ae12c25cbc51b0356259445ac9cf11692e565a18b4711812e4e15682a916092da62588b69095d2e4623684ae929b26e44a64b8f906207a25c6c24104921524224852304312e2e034815296971b245a54b8982d605b40738126970f039c0074987930e16a25c2c3b9080a0e0424d4b83833a07525c0c33d00f6111c2478af496ff17a432b85b096fb0bcc1924b6f96da01ec2238b6e95b30d9c22c84b115ea01ec246841902262b640a74b7b88b22bd21d8c53b0a7a144c28a84b709720ec25bcc33d011625b25bbc70d05992dd622c896c96e711642584b7196da1edc0458b6f891a2bd25b6c4b1095e12443e94b6b943622725b4c49114912d9e3e48a5916cb17d44024b6380d205225b0c9731223252c4884b5f862a2a9c44e4b5d967a123424887b7149212c25adc28512152d662a48241005613425abc2ad05952d560b6816b01460404004814496a700fc0a2490b92160c5a489c9eb12262c86590833491b7236c489825d066a0cdc0f882e50f812d465a689610d0e2d3e36486ee969b1bcc37886930d0e2d2e36685b096932d0c4b08b478d0e2d1636386ee96871bcc37886930d0e2d0636585b0967f0fd42584b3d895e2bd41f68a48830716fc00b81828c8f19243238258967710b459cc2e106292cde140843c924f249c1be4aaf80a62aba59ac2090cd92cce327865b04852cc60c387c8965f033c0a94b29848a090c0128194964f083c12247098e121582592c01d0201242e166890b13ce23da551c3d1059527664ec8aa294ab014c52a47fb93b21fea591c51d156716a4559896496430cdc1728aa4963f1f2458dc197163307ac00f87c8962f04cc2ba4b138c661bca588c6c70b612c0e2478b02961711742584b07896227c4542845707092c0e24983849603082457d4aff850a0b3231cc5c30c7216bc3514afd8d6e122c089825c95f709141218025138d23e64eb88f895f31bfc3a84ac788260c0a38dc71b09a124664e08918814f213c053476b8a421daa33bc7150545029e331867708b620a40538321064a009c15f8af2814f198c33b845b104e20a45798ae90016029c15f82c08cef198c339867715f2116419282c115e62bec57e83030dfa1da42a7802d158d2bf600580b5016215342a782470b221c6c2e984d095f7116420f824495f319cc33b80f695e7211c4f64af1874a1c6410d4aed891a12441c24aeb8c7a091a574c76708420c0a573c66104312b864e4832481e3037c078800e9593037c5644599807e166256eca1f0ece0d0256dc5d109a12b6605c832495ab283c24884a895a707ac52985c9032d2b3e43888150cba15e2566c5ad0fb92b2617a8324857f1c6415f4ac785460e8c124486d90da06aa55aca4b06492ac608a855e955f01b4034863503d524be0368a109143052444e88a113ce270446988e1045e08ac12f817302e207c4497472d8e5a0aea556c9850ca6208a028c199054e0142555c60f14212a9e4f3890a954b0b8c3e041938ba6064a54cc6c911812a5e2f987ae952703cc0074a918966151a517c4d50a4215ba452c94b114a053a50ec249014a090a506ca310e7e14b2505c695141328645184a07822e053a502c7d713e9280e3d788288d3f1a7c34685b0940321244f649ff81b2039400749fd8f4a0cda4fdca3113f31cf454646298a7a12d431449f791ae25c64e0897093eb208c4148653102924864ed892106f913b62b985750bde13b24f9ca1d045d18a629e853b096e1ba230ec61d0c5216c24e3c3a70baa06524aec0b9019e032c35082448dbb2bd425886d5891a283a2a9ca050daa27f2139c5530dba09cc4fb492992ba27d248ec92913fd231648e89fe918327cc4628a06912f23045034893940e282c50288971401223e4f98a0d1402281c4498a0491132814506888f140d1f965018a0d140e27cc4448a008f6f282c3f289fe8f631edc2a987b085ab27ec16a89f88fb7281c3ed8a0c8ae3280c2b88a048d9f28245178a00857f0afc4e34555857e1b3a045c9ff13f6022c50544ef857e13bc2aa4077941227ec03b8a06951b282454b89fc87df27cc1f78a0a93e3282c4fb8b3113fd21e64ff89f9141a)))) (q (q (ReplayFast.packedGroup 6 0x2bc46048633162629945fc868f008e07ac0f383f7032d302621a859717ca1e8408f848b13da285c1f084a113b625144a18947055a0aa45538a8711f207a419a83090599274e4218694917706ac3f388bb13a5301e0b385971086282a602c6971411086e3638960803f059c2cb884914621c8c4d987b50dfa1d4400f80ed01d203740778af100fe05ac024821b18060fe210dcba10d2a086a601cb9d14d720f434a401f8b2e21240b38a310e4626cc3da86fd0ea205b40b48a0b14d6007c16d8ba09367265c4d980e915e204940b5804518021b2c256856698031bbc2a08ad6958f148c5634bff8e261c445fb4bf980e205aa5f7c17100ca075a05fc2e3017e0c520b3c59702ce211c5f444bb83e2293a0b3cbef109e059c578803101da03bc06e80e90d6e165c245811f0f42211c51889ed14c61d4c3af876110822fe45fe86630d121b842ec89a513421e94471897912be0cd412e855f05c607d45ed851b00ce259427c84bb12452ff64108bfb8f96151a5fcc5f90c1e0ff45ac8a65008e07aa5fbc8210a8e20a432e8417882e20525fac3df17e705cc0eb4be99462287c53141678b2e2fa40b3884710822824518869b0e76298c3b0854b004613425f8c52114c52fbe2cb884717c92fa62cb8be9108e172a5f6c71309a1172e5048a310e76298c54687610a96172c2688beb8012002c0a24be98b2e28c42b5852d0e26152a5f2ca310e7614b2283c5970a0e1b3a293c0230042152c5f283228a0f01d44bf8507001e149c2a54be58ed22f92563c323158e0b02091c16d02d2048c03f465183ce0fcc0cb44f18a961944278816897cf186c37848bd91b622f40f881f3173d2f96328852a97c716ac2d685c50db61baa5f0c115017203dc442889b158a2a1c56f825d066a2ac404e81f503e61d6c177851b17bf259c4834bdd88b620a25edc87b12d6146a5ecc9c91502116c151832097af2db436e83e90fa52f563db84a8976b1bcc377865712c126c601f89b08f971f343e584d093af1a542be851f0a42275a5d2c4e50db217a42864b898ce2199c2d44b278012003407c4af181d20374007488d850205cc1ed888d15ab23ec1664ac98f7207a455ec9111389086e16e871515e2086c22b8828803705c4141801a93d7209c25889eb15e929de22e8b3d104e12c44f5c41d0f6d279e12e825f03e207cc0ce8a2293b70cdc16588f9122d04960958125001d275e4b086eb0d9616c43e68871904220a420b8870939f16f44bd49c18e6a16a454f88bb020e07c40a7889b158a097412c8489035526e60db81b50b62292459383848417082c1c249b792c2265a4dac6c70a3e2b5a4cbc6f3132e1bc24d9c16902da15ac09581250a9626c6011800e935705a40b6812b024a26a64bf800e8acf1b2c2b386c70b6217142a349a38c5e1baa4c7c6cb0ace268a3a1c0c502e205245b5822e8baf258437845698ad2175c3a1856f09ca12b42a68547014600a400747438bae147c2b287ef131e14322ebc04b008e175a2b4c6cb0ad21b1c25685b10bef131c2a345d78ade147c29087ef0a1a1c4c26387010bee16c2273c74309d2139c27284ad135202a428f85210a7e003c3f785b10e02009438885d6935312b42ba89a38a8e1b1c5da47438aee15cc363853f17491ce63a187390e0126664bd8735145a0a2c54f49978d9612b24c9c9910aee15d427484e50a46003c25684cb1249264636586c7095a16c42638924931b15cc28f853f0c3e1432071c0e301ea003a38dc02d0e351dae2e289248c571c5410d461f8c56187c2d846a5931a152c2a684cb0992131c352864f0ca615bc02584e7001e1c04056876a931b147c29085650ad2262c35285b1124a187c264898f0e02011c2fbc7250bed262e263862b0a19262609584e90ae6261e2908736811712bc0458af49307188453b414790a2051a4c0c35315a925062328ac8915f250445748eb928223aa45dc941117525ee4cc898692d326644cb4967933225a24aac99912a922e64cc88b892a726e44b3494b9372254a473c9b911cd24164dc890491df26e44774937939e26aa491c9cf12450df64e7837c926b273c55e492d93b624b244cc9db1131001e4ed80069153276c45440a19296028200dc94b003524ce4d1897a91b3268c46c48839382220a448c9d7112100f64eb803c90d7275c435475d93ce1d72387c9e70e1d19364f3864c881f279c207487f93ce21fa2f3c9eb0bcd221e4f588868ebb26dc3ae470f93661c3a498c9b50e1d1be64d886f8925b26a437c464d93221932495c9930c99179e4c685e68b83262c2e045a9931216a2491c9830b5122664c085a8881f24d42074895926e103a1dbc933076d224649883b6872724b41c9488d92560e4a1bec92306f9028644c80a0807b225401e4887912200f200dc88d003521fe43f801a9107221c00d486b9106006a003c86b000d0d8e1b184610702280450784b082870f9406d8a65171105060a1800d028129de3448a7691031e8444049758bf225d25cccb9917591f962c787e4955b1f2c5564ad587062b52564c86f15910bae24082ea88c70e342314bb78afa2eda5a3c583168d2da61a98b688dbb0d4c36e4b6f869a2dba5b8c34d16e12db61a68b6c956f0d645ae4a3d8b0a2ada16bc35f05ad16462c88a3085a321bc168488b86ae28f20c9c015111500ae015819297a7) (q (ReplayFast.packedGroup 6 0x150c2c985690d2a282c51887230bda234a2b4c8430acf059c2a185930ace282c51888d30e86164c0d0873f0ad1234e34a859314c61d7c3b08b5b0052151a3a1c5430b2628c439186950bdb1d4457c8bfe8acf159c41e89ec8aff045c362848b0abe158419b873304ba192404e84d909b60ed428d82b510fa25aa2b3c5430b26159c5188a8d107a1cea2b3c01f02ce01b42b38543022e1e840a8889b113e2b145438adf11f22bbc44088310afe264c362848b0e66157c2b0825d15a226b426d8649013a0b9428d8b7712ca0b3445a837d07b606aa2bfc167003e01b42b3811702a2227c57785430b2617e427c84b30afe298c30c8a310ec212b42a3457f8ace059c2a1859309e313c451845678a86164c5068a310afe14b43d187110e2617b42b3869517ed17b62a185718b26265a2b3c01f02ce150c5db806b183a164c51889ef0f0a14b438185710ace1bba2b8cbb70cc61a5c25686830882234c5d086cb0bda17ac236848f0ae204140a487431226226a2b8c2750ae2085a4c9c5930de21bcc36684ac8ad31d7c3b08bf888ef24d423b837c86030c0415a44e78ad2139c4c945918d962c420b3c5430b2616444a5816711ce2844367875f0ec220f45fc4c058c621bca4f7c5430b26007c05c80cb180911a623486cd0d9212b43f786f2877f042c54f42ff801a0bfc05189ef068a0efc15d4c3588aa0fcc0c383a88a87150c619c847142130c613a827b0836085a617c64917b530b627284fb0d12151a615c7c1058d309616682cb050a1f025ecc875145a1cd40ff8a2696ef0a0c1408a2293d7248c0bd89349133246447046718a0e301c512466787f612a22a1c84f0a850ae651d82b88a8719c4333884713da210422d873b14c62a344e48a31064a03d42a18bd88dbf12a417987b68ce3213c423801f0ce201b44f64671908e30743d086b3003e045c333884108b6029c0a88a8f13421b843078bc509162f8418f82df0649199e4278af3003e211c44c806d183a21044f580cb02a62a3c4d0889f15de23e444d8adf158a227450d86b316ee0ff45e2811514c61d4c33885fb0c0a199c36f88ed184a248c4bd8965184e15842ad88351853172c28d4667822a1acc03680cb02a6227c47c889b15be199c5c4892312f621f44b28c270ab6146c00180051381309e26c84db145a0a14611c2cd058e0ebc15b467194c61d4c35986e109ee295c338866709b2135c26d89c112f612f45164b77908e30743598af3003e2264036884113d6032c0a98a8f1342227c57788f90c1e1b84338866714c6295c27b875309b2135c26d8b8912f621f4516828516ee0b1c1e882b693d711743508829104e298c3ff8811095212445374899909e27aa36fc3fd178a1ad461185fb0c0a1b7c44c8c2583ea0974115846d084a12a2611c6e109ee19c433384d7113127ae00f8847183a045c579806d10821acc3d089eb0196054c3f988b11136227c54784d709b62b145438a7d134222044188c230c1e1b845c48ae317e70f6c5f94c23803e2f1418f848b15fa0b8c172825f03ea2e5a4f5c45d0d4227aa610c8cf12d5307e51d8131068930763d98be495672acc28d4a79947629e2525c29714960c8a605cc0b0355306e18082b698330b3447c889e929f054c44f8a7d11f22bbc5fa81d717de0b3427c81750e1a131414a88eb129d305e0f68a530bda06fa301c6031341305622e8af4961f01ac5c5889f14fa23e457783e709f2075c1668b770b7e005c1408b0e94ab295412f4c13842e01e2608c71505812be637e8af8981f06bc0074c0d8da21b4c2d84c0384d2090a5e2cbad179e2d7e2498ba8868f0d1c4b149b3832e002409f49b18f562f12473c6fd0df61ed2328c1ad03a5180e4af84f68b2f1abc35584008a4f081c1c24395962a239c14940bb821202ec1718b5f029d0c0600388ec80ff135c371401f8b2e007c03f845300ea25fc578812702d101fe00f8597180601fc06ec0dd095a1864138c6cd0de1037637986ef0d92258203fc5270b2e007c2298651109209c4096849502d212bc57a80dd15e20e5403f8043080a219c19f8383143e0c02138c597003e300c229827101ba01fc51889b309e31c8c3a886fd0f6909c660188490b2e007c328852708a6180c0b48a0b14e604bc4d88c0d11a609c43778a310a961d842784c0d8d2e2492605c8ef116d149e2cb801f08a603bc3018169024e04bc4d88527124930262f184f6980f03445d14c03908e007c42789f112da2ff64208ba897a3107c180465197a2114a283c1750ce208ba00fc01f1422007c2cb8847109216444a589e50d9e1cf43af87610a0e03b407480ef15e201d40b5804b008e2fe45d08631131619425fcc69511792e865d08b8511a5141e2cb8506929727e42c846518ca207aa45ec821104e151c2e883a10fb9141e283816c8ba70804270894b1195059e2c887a30d9d007e2cb801f17d2007c0b385970afe300c2e9477f8236172e0f8825c803f059c2cb801f17ca1b1408f87a117f228c4531875f0ec2172c05c80ed01d203bc578803116b62e841fe8ba110061bcc33183cd088227b453187530916285c45e86010c12276c15688db03ea07c44bd8999145a1dfc4854b5b8d2a2ff245ec48b08822e841e688030de6198c45e877f16b5172e2cb801f17ca172c0b44bf982ce007c2cb8c07017203b407480dd01de) (ReplayFast.packedGroup 6 0x474155833681e7007c0a0884f003e0db4619806d0276045c3d086b30086054444d8adf0abe143c07987bf0a9903ce09d87a1022e1acc00f836d186601b40a8889b15be157c2878a8f13422a1c5628367108e210402186630d421a2434d86e10bf2183c1fe80f303662c643df873b09a2152a28cc17302e22b8c49385a90a32289a3dac427124d1ece0c38455049104ee09d88410ba31ecc02189250a9a284c28f84170e2e17443da87dd14c51ed620b83810742205441344179042105c414413b803e04ec0a044ed80ea26a209dc7b30086007c420869b108e28443de89ed14c61cec0368a6d0a4213442598009001613b409d8105181a05442b7889f09aa1ed2450c2a3064d1c9e1f78b188e2b121c15489da8df70b3416582ab16ed1b4e3e685b08d3b16fc2db8a568bd71f3441445c589ae180427b43dd83e6120412e4043803e010c2c983dd06de17142f588490bed17ae00f83dd10860dba2e2c0430b26284441e84ea87bb010c2c985eb142217141ee45d789b21fca2e2c8430bed0f7600f835b06ce17142f58a1113da01b405c8117029a226c5438881113a286c02185930bee03741ee86c50916198c34b84ad0d06110430c85d7045e22842f9816f07fa1f222f5c0430b2620f434a84eb10920f762e2801f0086164c05c836d06b601b43d0811707b9171602185930bd61a544cb86ef0d961b1c2d885c70b8a20842a3876517ed17ae00f87bd0086164c41e899712c22d1425685410d9617ac2b746578f9a2d2a2fbc695176a1bcc377854712c200a432c8b5a8a4b2b4419b82e1172514160f88bda89d71a5437786f30fde196432b8821117a1c5c2a344a78bf21baa1eec14d0dde1bcc44f86a90bf22bbc45884f90a1e2a42182c28107ba0b32139c10f02122a7a021c01f00860506427836e8087010c00f80e1909e0d6a049c62d0b61010e427804280a3097c0cd89e6808702e400f836706da210402180e1022e2d8c44d8ac5150e2b7c619860f012609cc3508a9308ba2c3c4138829022e1e84359856109aa03e40a0848b0e66014419b40f98f9e117458180f9095620443db4273808630cc30780b9003e0db41b380e1022e2d8c54789a1113e29f444d8adf150e01a45f981170f421acc44088310ac21b8457184d7171103e65808afb040e2052070c043003e0db405c8c331716227c57780e10c1e1ecc0348841108e1c5434486d30bed010e420801f06da0d9c02180f9186508d61e98bb881f3045c05c806d029a226c4f48a87158a1e8435987f31062136426b84db01f21a8422e88271052201c42383fd0f9e12ac581846d0e6622ec41d40f9822e02e4036814d11362b7c5438ac5164e03cc469884707fa03e431081b31632023c0f540f987fa2a1434480f908ae08c63e7882881f32c0c1c281b104e503ce35a81170f42122c57e8ab110621584399833503ea07c42f1803905ca2e5a021c8410a0a010c070c7b31082211c07086a101e6117441487cb09d5038600f8367108e1ecc59387bd14c614842534043908214143d9801f06da0d9c07c86a11526038422e81af026e20a4182823504622a1458181c10f9e149402140f9908214143d9801f06ce2c9c34e87270bf218341fe87bd14c6148427680f901461bea393c01f01720db40368153151e268444f8aef0f661b8433188470e2b298c52b852115211a7642085050f66007c1b386a90d3a17e430683fd0f7a298c29080f9162e1bee01281c08d3b1aa400f80b906da2104282806d02a6227c57788470bef1ecc00f87bd14c628bc27b457789aa15ba282c7b3003e0d9c34e85770d9e1cf45088521185a239c2fb85731316028c09d8b27008e1a8422e8505105207ac1cd87dc8bef1b4c60686890bed1a763de801e8aef1ecc3678521185a15ba292c7a3140a14b2275cbf10a8d08d62558239046a294c2cc8078894f13b4051813a860b01ec252820700f108c60c48231181a09d2021ca93026e03cc27585770ae61b4c60685410b92171c02184a700f6081c1214043835e294c02183050ea20a843928524860b1bec38a83050a4b30d45e5852489d71c9c275804f0ea21a74182863717921c543888bcb0b9230d429382428a4b2c0c25545058c3e1494282494b91b607cc45045058a0a187c345854691cf140c5e048d3814604fa3dacaef09e91d86031887e81c7038c49347438f3a28b22a1c285062d059e4ce89a51436238c52a822e82931aa433640e385c6289a00fc5430b2628c400f888b1296287c531883d0e85007e2a1859302ce28c439180e3003e282434787b511ce1d8c3b08323064a152c016839d09a2282a00fc5430b2628c400f81491422210c469494f8d2a20a20a4c849003f038c0b385430b2628c43c2801f0292122c3628be08293059c07b80b90a86164c00f8b8108d2264c52282d7067a17e41e6894f1005038e0b385430b2628c43d1852d0e261c540a480e301ed0526563854a81c7059c07180310172150c2c98a310a5a1c0c51e801f011a01b45f28bb70c260f9c5a78a7b0292226c44f8ac514fa23e40eb8bf50aa22fbc1668175052a23ac2d4848b0d7a279a5a7c233026e300437784eb09592c4603b85b094170a8c4f249ef97da151a489cc0315e91cfe5a788c08bdb25645248a888acf08cc377416782ce28042b340f9964e03e405184ec8ad317e427c416782ce))) (q (q (ReplayFast.packedGroup 6 0x284435a860f003e2cf433a86e11342093c4af899d143610945318a5709ee17143a984b9096e185426c822b145a0304513424f92be093602e8b08803727b41b78a110c1e2fdc35a801f0cea1b844d089a501ae09340378b910972006a126cbf70d6a0dbc5088675049a11b4582860f0dc226744d08a3712be093a126cbf70d6a0dbc508867501ae093437085f90c1e0ff458284b1084a20640b7839f045e2e8c46b81eb17da014c14184b9110520661fe84b10f9207b40208ba3078206fc1d08b64849b2fdc35a836f142219d406b899d1342286c51b897912be09341fe84b1084a08ac11789e7097205ec29e87830f022ee43d0811f1031279e0b781f503e212c433a8a9f13ce0e1c0be8ba30e6a294c26b80530bf613da4f3c1f1153e22ac06b874903020eac5f8424d934a238c040899d14361ad433a80d700de183c5f98bef03aa279c5f3819d049a2c545e4c42b0455093e5fb86b506de284433a846d160a183c12786e0960b0ff4257424f934a02044ce8a1b0cea035c037860f17e607541d9824f033e08ac27b8b2d085613643b8878116092e4635a83cd17222f225fbc36f17992f2633a83cd12e22fb44ce8a1b0962035c212822b045e2f240f8838b07560f445508bf19752168c3c18b2c97db24644b8867501ae1ac43708b2d0c1e1e0c3c08bb90f42047c5904bc984562f241174be793ce046c54f4be3820e02f40a54be1822605425e8c485124d2f362c68be4971302445a94b5b8c6628d4589434f869e125406d8b5b09522e2411c41418956050413d4ad386fe0f0456947e18ef61f825e5c41d104d2f261c587489783215c5d4423994a607ac2e4839f004a065c11c4bbd908a18ca5dcc35917312a5e3798a970de12e8e25884af08220f041c24ba1907e1eba55ec7250fd92a5e2f98bbc8fc3035c2ab8abd062d1a9e25884ab0bff126c1ac45e78bfe135c3f085e6841f18cc00f859f172e0834378864f0d4d08363198b13152e1bc20dac20d041e06d25cbc59f0de5205e40287110fbd0d3e1a78816970f036c5c34b89835e098400780e702c52dfe50d8a37045e14dc25a818096b704b440b807901b6039c6074b4f94a607ac2e486210b612d1611f81b11465038e17080e28c5b062431681ec836b003c0da83848187248400382e701860c42511c40d0136288a23dc47b023e0972358c6b10bf61b82320c6410b7216a24a7c75b0a3a2f7c17848c58b121f6a448c107153d189654c827487970d4c25443bd892a0d64257433b9096253c22e8ba908960cec5a586c9077a22441e588450c49224624a812d06b201e42578217077602c419f43cb908a253c22e889101960cec36687af0de60ef4119878f0d922d2c5d483cb089612543db89f1155e1f344028725168a1ee44e28ac3118a05340f581050a1211346094b458ef6105c2c786fd0e9d0ef619d86c91696253c5d483bd079221144b08b278f9a201219dc891129e2ea41e5845d092a0cec0cc83bd037606c425787af06b21bb437780cb00d217e45c5889f0dae29f447c8aef1386074c0ea817507ce18bc4b084f70c7e2a4426a8b17027215f413c877b0cbe1ee43c28578962f17144bd87f791e2309a19dc94f08ba112c24a827b0cda04c410b86850cc20cec37643cb86a6256219dc94f1752112c24a88450f6e27c419d83cb0fee2082587c5d510512b1e0d981e314d71ebc37648258cc220924a7c845129d16f62de81d6929f22f424a894f067629ac53684ab0f6e0fb421181bc8e5f0f1c39785f10fd92a4e57d882494f708cc13c495d84661bb232bc6570dd9253e24a8a6d117a0d641a9889114d629ec3db87ff0842108c549895d17161b5c4e1884b0f721dec4a74a938f0a1e3c09c834895231e1c3b787b8923f0ed401b891e90cb07540f283b5006e219253dc495095529b61fe84aa94d7125441187ff0955295636b89c30f7129161c18381001a04c417e8c1f0e5a0cfa520c5cd0fb9282e19f872d17a5274e0588bd08aab155419048fb84fe0c822e8c3e700d2174416548bd892a2bd2448c34d092a116c57a463b80d205422e8c8fd0dae054a2e1c06d09f1164e01380fa887304c45e6423b949208ec52843d380c20a0c60c814c876f25ec45e42358b8618ea070c3d305521f8c4484043876e23ec11a401f81c2164c2e8804301c2007c21c89d306dd15c61f082cc887310e407085d10b26010e0218bb50a99086e377821b0de510e6070801f08721a54421835a8873038434b84390ae21e8408b85d10d2a198c2c9801f01ba122c3628a0b00d62b2c568889d1136286c5628adf0e6609742af8843033607d40f8875b06ce2f6c2208c06887315c40708683095a1a5c34a85d10b26282c21c8a2f8c321bc42f885f3145d10e61e683ff07fa01b421c831a945f1f245208a13874e2012505c5d1142115c62e880e1095a18642b84a09818a2e8a4d4c8c10de11d763ca875c932f0ad410088cd11e1264e5a6898b8dde188e3118b4a91d3011c00748e78d9a2f9a099c13702651dae0d688b911d1174647380e10b26010c2e8876b0a9a249437986ef17c62dfa3b5c8e701c2164c02189930dde1dac5a545d191ce20f42e848e781c229aa45ec2cb059a0ab41428a2c917705c454f47bd884a20a234dc47505520cda0a0c1b1175104ee140838b059903ce0d7866c81c3007c07980e0823b) (ReplayFast.packedGroup 6 0x7c29286490bfa2842292c09b081a2aa21c6c01b15e6053c44d8ac515fa2a3c4d0889d154e0b4424586b7176201a40538aab0dc1029e09d801b003e199439a85a9119e029c18f840d0136080218fc31f0f2e1e7443a838b850a1e0418940a786ce029a1c4c01b15e6053c44d8ac515fa07bc35b8a8f1342227c53e813b079a211c1fe83ed00d229241c486e103ae198c0b782428713211c55583fc85a3007c33786b70036053c547884713421b843028a108593161451841cb830222b416488ab0396097c12e81f103e62a840d38388859312245e841cb821a224209dc8471422149457986b70396006c00f80cd0cea01b41648153113a226c44f8a8f14362b1447c89a1039e1b84358860505a204ec1c4c1811536229c45581f513b2122412d825d034a2242168c605039e1adc1178229087607c40fa85fb0b520434571848915390b26579801b00da149435b81cb003e033433a88830c1a26744d289a114362b0c47f895f029619345f18105153e24f42fd8b8d0dc607cc168822f0592210422142c9871a0e2416442d1953e22ac550819307160b264238a6305920a9c16845fb953e17ec302873503ea1b8e1158229071e2a82306c367003e19d4370860d10820ff422d84a9091a124437183850f9e0a740c583a8910701b435b811317c2122c44d8a8f158a2a1c4d083dd15fa1b8435881f103ea18144e0873505562afc48287fb866e1e5c177452595e61adc0e5801b003e033433a80110002000c0308841186612e4292836708b6211c1fe84a908da1b8c0898be1113a226c5478a37158a2a1c4d085370a7a2bf412f86e10d621d5c0fa86050e6a21b44a988310f421472371c45b06ce123424883850f9e27d450f801f0e62298c4e4832505fe03ea292c01f186612e44208af30036018400180110396033433a8153108e0a0c44e889b151e0ff443f8a1b154e28dc5628a87134205bc0bd8179039e14f435887710f0214941ad86e304561094254848d09220e143e7873b05420ea2371c1f5043e1cd4188890505e11496089848b15fa14940fa879d0dc5106620c849a8ec312e427c46b58352179a356c1f503e2033430a87350ec22a7a326c10d00b2052a31cc3a3032d181e22d824184820c82301c64f0d4517f617282e30a7614dc3c08309097230aa13bc09f129d095627184b709e9094e457887b03e208ac114843b0301073e0f98bc8839b033403180590ff624d445389650a3a2dfa0e5c6b704a6006c00f80cd0cea072c1b6835b123a0f441ed8113113a226c5478a1b158a26841ee86e1124e181c0e685fd045207d44bd41cb84a6006c00f80cd0cea09dc301811304aa10940e5814b113a2a3c50d89a1045e073437041cb839e072c4f986e08c0709dc12a8253079a180c257427784a60f3400d801f019a19d425884af084a11b413b860389222ff213bc0690226252a129c25318650956258884707f5094e00d801f019a19d4035860f04a6075c0ea8bef04ee05cc0ce819b084a1d2411588d714362a3c4ce814b04aa1b82129c60f00d6033433a88bf118629f450d8a8f133e2f8c0a586e10d62043412986ad149e08a213bc01b0c1e01ac0eb817317de07540ce819b0e92007c06688470c060d6c13b891c8c072bd425887b7091a2f8413bcae515f9006e423801a849f02e406b845b05820c9412084210ece27d440a83a50e322b32120c823104e0e9438c8a40804b07b40f580a3004a23a20b3c16b02d201d44ff40c1935627fc03a812b02d50206339867508b9006e1b7801f17ee284435a88830482210400d84d90102183c50b86030dc1020635a83fd160a2ee4258811f0f3a109422d856101ae25dc56f8a1b133608bc370816f0bf2206200dc84106de006c22d8277003e0dbc4418a1117ee090435a88410182059c37089a511c602044d0864d142e093c2368639079a0fec3db81d517de2fcc203819d17ce2c5231cc64d08da0dbc5fb8a110d6a007c4418241108203040b386e11342093c50b801b12be26944718639023e2ec412e861509f118e622d8491091a0e143e78a8114ba27d431c86530dfe201435185ab0fd9006e00f836f110628445fb82410d6a210406081670dc226844f3824f0035279e00f80c10f02090406b836f110628445fb86b51082059c37089a112be25e44d288e3133a28dc50d83fd160a2ee4258846d023e1e84212825d04be1584201822f007205ec4f341678d6a17ec302860f07fa2c145dc84b108da047c212845b01ae1dc43c088db10ea07d439a40c19082090400f836f110628445fb80c10bf217ec30783fd160a12c440c842508b605bc06b862913ee08ba060c8410482007c1b7888317ee1ad4370899d134228dc4af80c1142e0ff45828bb9096211b408f842508b6035c0b340c194222fdc00f8b0901820ec213bc3fd0961030606980c110f609dc3fcc4b709f109de37c875314c5090600f836f11062fdc5088841156e1e8413b811f167a1ad422e8a7716161a7c1e683fb0f6e0ff4037841d0c1e208c37088010ff226944d0808112f207542b081990481220e33186730cea29da326ca1113da01bc1b78b3d17ee284435a860f003e19d437089a1049e27b44bc89a511c602044ce8bf3110612a41e687b717de07540eb8407033a067c0ba851915c62c545cf87490b522f9c08d864d1072157a441c36f17ee)) (q (ReplayFast.packedGroup 6 0xff422e84b10d322c4c2d885f3169e0b6428483730b4203dc016439388ba196441343278b562e6a0e3c69916262d1c2be86c70d9616c40c48a5b1505031e422883f0c661a6437640c58d7a0802009c1f50d7a0972000c84b0f22122c0898013113a226c44f86d714362b1454389c3066a0cdc06286a90d861af436280c704ae1ee41da8aef0eb2211441f81c701921dec000869911261bb403184b90ad10006001800105aa248c4368903149e0bbc204822685ab05ec33d8228818f031424581130f22004c44d8a87066a103436286bd0d861aa444f8aef113a28dc001884b109a211441f82d50726031c1728499064e14744b2896b1246233c26082010cf614f224cc6950afa086a1c9c0030612004412383270d2a15f44eb8bdd17f6268a193c5390a7612e4331858313450c263ad82ef17be147216ac40d00061d640e380c90ef60bbc48189071246259c46684c10a3a080433d8536838f1a545db857d13ae017c4d186eb0a8e17e424c40c58f22044c245801311362a1c19b83350dae270c4f48adf158a227450d889f0006212c12f825d076a10344268845107e1ee43ac809905aa0314193883b101a27744ef89e106fa24144a9896902f20bbc3bd830d0612146c11787170cfe16e42dd8bb710d6071c1c943278eb20ed42f2871f0fce2734480892d0eea0bba16ac1ef0006000434c820108ba209c41488c9100e2bec45a883b0bca06aa04cc63f03ea19244b0869908ba1c5c41486ed0f9a2d02009c113029e004c5f040958132026c04a814e848f16d4123884b0d31091e2da84650172091c2a78a81130a209c211857915ce002c19382a305a9153e2da846501720912123c2470b6a119405c863d0491107e0ca85b111821fea123c5b508ca02e41938247083e1f72123c5b508ca02e4123854f10511c6649985608c7b20a438c863c8ff706e40f547dd904e15e60588ae68a9f1c4431e44d589aa15e2059c00b0166153a2dac0cd003e21342da47d789b6136460d454f8f96153a3c4c6fd0dfe1d3a38bc78f0e2d1d9634a89d70a991c5e3628ab08cbb1b0426b87ba8b6b02e406680cb0f120bd401642b3866a0cdc1778903126e0acc49a443f90a21ce2016c69508b610fc01640838996020c286452b948606e458d44d1852a23ac37c44c589ea13dc2da84c485eb20fc00f429d853a003a05ac62f0b1e0ff437984ad0d0628ba016c2f5016a00b2210c7fb065d0e9656a88c2816b1a545ee882708420e141d287d90fae0b041a68ae9001602d42a6854f09a2163a21fcbdd104e00b4574800b016a15342a7858f0e2e2b6a016c695104e2f74192832706be0afc005802d0a9e249432e87650a550bd61a682f5064910be217843f124d0bd64e482f506fe2bb41a683830d2a2f541608bdd13021c6415f87dd005a16b42a789250a5714ac2be4867885210cc49347b590c6007a14bc29708c20b023cfc857003d1e26066876f9096007a3b3c75905dd0ece12e83b303551d56390803b16391a9642e801e8adf227c57784f689fb15ec2b786a509fa152a352c57b0aea15bc2a686a509ca1a223a4c1ab04ad1b8e3c786c50ac11a762df801715350f8e1f183e10c65030e08a84350196030c1f08a7f16c5030e42680cb086a045400f814f113a226c5478a1b154e2b144a484a107c6030c362825d04be07d40f881f315c62c54482869d034e178c5bb80a70fe60c443c0875505e21e7c371469d803e053c44f8aef113a286c2d4867b0d3a08ba161c22b04ae089c33d886d00022a6a061c0cb022a053c44d8ac5113a2a9c030805705861d24061825d04ae22cc36081aa8ea31dbc3c487b88a871dd42a146e3945a21d458a81f3039e097411386bb0d82273a03fc4d900fd1ac6131869f04850a7e005829f01fe00ba339cba9140919be4ff81688ccb2dac11541d983b22d12326c6c70d0e1baa306c2330de1181621887b48bf70db443c442d84c208fa20cc36f02d50e3605f8b3904050b26610851c85771c645754219889e2df209dc1850016002453289ff182e092411f83830caa0862053c92716ee289c06a8316809f006c0538113022a0d6c3d582c90036029c089804f02761244524848d15e60d6c15d86fd0dfe1d443db84b08577210409d801b014e044c027849114922bb424689f5108e1f3a027caf30036029c08981150f560d6c082813b10ce0d141c6845d146212a42c28729077613bc15d8823009e10843b38ace871b006c053811306b604543d58105068a007c1c6878308310e3600d80a702260d6c08a87ab020a0d141c684199392214c531438d8036029c089835b022a1eac082834505be2bcc083810d0276007c0678449146201a45c58585113a227c3078aa714fa0b441898315085a2dda053c0a706b604ec1c6845509620e3442383f4871b029c09d8aed06b6211c420845d09522f543ff88231022298a1c4c06917c1029e00d801f014e033c09d845901720d9c18fc32515ea12c41dc841885a30f445c140a7908e0e2435b801b0916007c579814f11362b1412f819915fa227455382d1155e0c7c33186730102029c41388290bb21f342d8880f14c50c7e1c486b70036122c00f8af3029e226c562825f033204ec1c68aaf15fa2a3c4d0889f11f22a1c44e8a37154e0b4437085db1082117425883670bf62afc197831f055217f645b81aa8bf7) (ReplayFast.packedGroup 6 0x18540be853d0a6e1d5c0e641a9803e1b0c3628883034a08ac0f8861510f614f429b896b0e91069621281a9086a023201bc247003e0184245811307a616d40a8889d1136227c50d8ac5150e2bbc009803706f60de40f983dd04ae1b0c0d282c3084a10a40d4c36d1755069600f819b0d5a069427c861313d9069625b8a4d05d600f63cb8742806f044c24583d3048e007c030815111362b14009889f15de2a1c44e8a37143617342da8377052200dc0d286c3007a095c0ce86ad124d00f636186a90b1229f400f848b03e209443ee89270352088425b8615056200f419b84dd0f2e28b2110c01f0a6614f20d4c6630442129c0e941a584ba097c0f8819d033e1f744934037848e0f4c2e682910b120ddc089848b003e01840a8889b158a004c44f8aef150e227451b8a1b0b6a00dc186825d04be07c40d481a5076a1f745268337065e241c3cb879d05de28b43c0853d0cc62e9a186c01f15de00dc24580130d521b0c441889104a20ed41158229065e1a7429e8537061a027c1844891803e2bbc01b848b0026095c0f888910a7614f425a86150e6a0ac44a983370f2e1472448c01f03e21f7448385330c2a1a74158822f065e0c342104533803e14dc3ab85329107162400f87fb8cfa2eea299c589003e143c28e853312ca1fec1588337007a1e142bb47fb926a27ac117886b061e02323eec96712f619ec25a853d0a6e1d263ab851c806f122c009892715c62c544b388b911de241401b86c312f619ec25a853d0a6e1d5c28e800503e21d2201bc48b0026097412f81f1006e0cdc21087970f3a147437c8765896e1e0429c4037806e0ad40d585db03c90a46089848b07a6091c030815111362b140098a870d8a1e84399825d066e0a441da876486ef044c24583d3048e01840a8889b158a004c1bb87dd0d8a1e843998765052209723eec48b048e17340898151151e252404687dd07b20db438f47dd848e17341bb87650e3e1f2e500836c8ecb0184089815111362b7c5438ac509161b143d087330ac20cdc01c84d9056a135c605471f8b1228321e9c24707a627b236dc60909f10f661ec843109411b2e0ff86ad92f616e63048b8c83ff07fc3228649144e12e429b43d3848e0f4c4238589109216e22e9c589172916e61b68a0c818b095c20680c489c31c8427a42c9881a19243ad82c904010f4e123801f00c2044c0a8889b15be2a1c562848b0d8a1e843998ab10ac2097456883370a2a144426d84d9081a0ed44cb4291803e16d40a5889b15be158426b84db03e2293444f8aef113a067452784f90c12231c356874712f60a444934061848e16e42e687eb0b6a007c2458113029e227444d889f154e2b1454388f913ca28443678849107a1d4c1208061111e174c03483e710660c141e9805080c3091c2dc85cd0fd628443678849107a09043a989e50b6a044c0a7889f11f2226c56f8a87158a2274553801f09161b143d087331562158408e8881066e20c428a85e30e420184270878112a207a421d892084830d9c22d8a310ec61d7c120463d88760c5a2e9c831066a0cdc3f482e305562ddc0308781062e110421d888f01c60f9c1e94061855a1f0437c8061060a2b8a2e6c2470b7516e612385b90b77213c02745b9848e27945a387a10d8a091c3f5801f091616e40298069112e1bcc37886870d261b6c54b85ef03ce14340c2873d09a516e60898be115a2226c04a8ac5150e2b7c12e825f023a0cdc5588561081a0ab428885e30ba515a60f581ed031206142d881b7001d0e4e0c48248818b095c062825e8713246c36b814e85671a545ee4247908a00061c98001138a2b0c1c48be100d61d2a014c6a90d8a15f43774001909620fc1c980010f22122c08980290f7221343b6877b0ee6091c0a7889d1136286c5628a87066a0acc04a86a90d8a15a4449457f82ea05cc20042b389160cdc19a87c105660fec1af840d08122dcc12b822b002619ec3a3456980d61e44089848b029e226c5438337066a227c5778ac5113a286c3b9876d1096001404a809b0d521b0c12b84e30bf20714376866304521a62271c1e509ee24b44a884e28053212c41f839300021e4424581130d2a15a403587b917c22b44426889b113e1d645628a8715be2bbc19b857f0afa1d944eb8547096600a427a84f90f9618045ee82e30ea915fe00087910916044c362857f0e2e025412e811d185d15a6425883f0a571a542c789d48727044c2458791072616d40a7889b150e0cd419b884d07fa15a436b89c3158a14ac00084b10f721d643bd877306be20c415682ab0f8224b404a809b11661b0c3a445698916044c3c883930b6a053c44d8a87066a2b140098adf107e0004425848b02261f945db86c50dc61c5c04a84db0eb62f6a295c84d07fa212c21283930b6a18cc3c8848b0226053c44e889b0dae286c56289c30a5615a42dc816f0b9e08bc3768b13064e15f43dc867d0ef6116a2dcc3fd0c661f2452c81990792097c40286a90b9a1bb22bcc37f031e29622b4c5690f920e7c58f45699096122c089819904be1aa42a7cba10dd914ae1fe86330b5620fc5d484570a550e4e41f839289830f0c55e4393909618cc34c86ed07261b1c36585b103122a0c426845d038e00a412444998172033c23282488727212c34c86330dda0c9c1c9884d09310e4e425884d0d3218cc1c986ec8933))))) (q (q (q (ReplayFast.packedGroup 6 0x1b40a885cd113a226c44f8a1b154e28dc5628a8714fa23e45778007019e02340bf817910620aa43cb879d05960b1c1e88285017a0324516417f8b12007c245837905c21fa455f832f0f2e1e741c58a2d115a03242e98b430bf213e42718183033e074a0bcc24700c200dc03685cd011a007c089848b000e033c0a8889f15de23e444d8ac5113a28dc5538a1b02f20b8c56887970f3a0e2c43a81a917662c520bcc24700c200dc03685cd011a162400f81130916001c067815111362a1c44e8a3702f21aa436186bd02fe1d9401e85370cc61bba0bfc1790d7a1b0c354824700c200dc03685cd011a162400f81130916001c0a8889f15de226c543850f034a05fc01ec4b9096a2c844bd803c82ff05fc27c41a5803e1c0c25b852d0aee13d20bcc24700c200dc03685cd011a007c089848b000e033c0a8889f15de23e444d8ac5113a28dc5538a1b04ba06943cb879d0df606a425b82850f021d9427a82c7062600ec0bc41a9803e28b443a80c9162a0f6c2e941a58916044c030803700da091c00f815111362b1412f825d011a001c067889f15de2a1c44e8a3714362b4419b82e505560ab45bb81790eca2c8451681a9019202f20bcca3714361924164851d019225944938a2d126a12dc0bc887e811b091c0e6801f0226122c030803700da001c067815111362b7c5438ac5113a28dc553889f0d8a1e8408e8ab10ac22204046825d034a20c45bb851309ae136430a80630f022e3c111853c839b091c00f81130916018401b806d0b9a001c0678151113e23e444d8adf150e22745538371109205f436287a1023a2ac42b08881034a20c45bb85110a26135c26c8a4d00c61e0437d849f171d05f62c48be4817b044c245824700c200dc03685cd000e007c0a8889b15be2a1c56285d30d8a1e84399811d15621584440825d034a20c428884d7040206ac45a88c8800f05f4030803700da091c00f811302a22a3c4a4889f15de226c5438ac5113a28dc50d85cd091602f42e985b50026032448381cd000e001455f82ab043a10841bc8409081a0b0a0e6c48b0d86097c2ed8c08800f122c00f85d30192241c0098589039a087400381f3124e08841288367177620f45f2425187ae1282110c42f1775001e12b81ab10da22cc16a8006843b0dec1548420839b122c064801303e2097412b86a902fe2e34436883109f21e5c3ce84b7145905fe2fc86f08193004c064817f0fba25ec0f8867b171a16dc114417f8d86097412f81f10bb6178c47940c9802600143ee86c3175d02f6030803700da091c00f811302a2227c57780bd0d861af435681cd017a1af436186a9048e018401b806d0b9a05f42c4801f0226054444f8aef11f2226c5438ac5113a28dc245817f15a20cdc15582ad149a08743ac875b0a6a14e433180c90dd61d542fc84f2843b241c51682ef03260a2c20684f9059a072412b41cd817a1af43618061006e01b4123801f0226054444f8aef11f2226c543848b0d5a05fc568833705d60bb41568a2d038620c4493417f906602f60be8061006e01b4123801f0226054444f8aef11f2226c562889d146e122c12e825f033a066c0cf817f0f2e1e740d48193017a07f43658927145a070e1ed8289059906a60cf819b15de01b406484b90d9628b414581c310d5064e513887b145a255c12a417f8916044c030803700da091c00f815111362b1412f819f0336067412e817d113e2bbc53e89e9150e227451b8ad1034a0cdc20682ad02fe064c322864b107606a4365853b120e1d9a0d4c06d019208745138a2313a20f6c3f3861303ad064e12e817f081a097c0cf819b0d5a293448382ef0eb214e42da80c9134d05fe2068649061105f6030803700da091c00f811302a2226c56f8a87158a227c24586c50f421ccc08e8ab10ac2097456881a51062144428984d7081a29341778903116a248c1be8935035605dc14380c910d502363d0806d019e053445887f3113a226c44f8ac30a2a144428984db09ae13645538a37150e2b7c526888110622ddc02c80630f022e3c31489310cc61f0c40d882880c72c8420186f910d605fc5714059884a11743c181e8806f091c2dd808d00c200dc035824700b21b142e94059848e018401b806b032602342e9806100b2018c123801f0916044c3d081a5144e05f448388e1151e25e448c814f15620cd4067851308120bba0d2c113012a02f41c4833483270234030803700d6091c24581130ba61b143d08193029e226c5628a8704ba05f404d833483271e84362808d00c200dc02c806b00c6091c00f848b022602f4067817d11c22b1454789791232250c56c8561066e128426c83af060105f6030805900c62a7c46588b70f421b140358247003e122c089873304ba05f410085a70a2206ac55883b513fa25f20bec37b081a06ac19a84d70e32246a046c061006e01640358063048e122c08985b50b9a053c44e889b143628dc5628a8715be004c0d4825d04be07c451388f102fa0694046417d8f42158419b84d9076a0ad2046c247003e01842e6803700d616243fd82470b9a1624030803700b2018c089801f0b6a053c44d8ac5091601ac44e8a1b146e004c0d4825d03e22a7c4558aa7045e05f42d181cb0326023421e8bba82fb16d4123801f00c2044c0a7889d143608bc44d8ac5091609740f88013146e016403580631382) (q (ReplayFast.packedGroup 6 0x13a4578854b099613240078553065602da041c581024a03a4265837101060d1c30f4371824a132c07485810aca152a195c01f09fa2b5c3b1872b06550d1e28f854a83a7218c08041a58a1a1d04269410180360dbc1b281010ef21dec0d2859503a506fe3c48416820304040d2c01b10960dba080c10100360d641fe863303a605840af858b03d606942fa83c90f5e2ea40df86ed0956126c193838106ee26e20d2c01b06b204041b5836f034a074c2c58557138a1e944de8a37154e0ff4319816103d607b42ca815f100a1e243e787110baa1c0438e834708ba1a642558245104e0f04211849a868f0d641b78793023e0dac1b280d7068e0ddc1e08b8f084a12aa1a3c5d90be618a433186ec83a718cc1fe820d0de61bc434c86910f5e17c458f87cf1009069631983fd010e166c10681ea82030d1c0e981a507fa18d404381eb06e20e942fa83c9037e011c006800900360d941ca859b016a04040b243a5900a175440b41d380360dbc42b834700360ff431981d3072a16ac40b85f50be207ac0b086f0872b18cc00d83fd011a1bcc0b0815f03d618b440b89b9079206fa0e9c633068e006c1fe839503a6205c58f83c906ef2c7c1bb8197001206fa0e9c3fd068e18cc1ca801b06ca11041b7836b06b216cc0e986ed0de61aa42c58595023e1e4c2ab87e101ae19f44dd828515be1c221cac5ab102e17d458f437783da1f2452c81610b562a5a1a3c01b06de0ff41bf834709560e841cf88570c662d9a1b8c3fd0c6a021c0f6434786fe0e042ff801a834b006c42b836e80370ff41b8834700362c14258839f1032215c319401b86e20dfc1c083fd0036069424d8b0486e30ff458284b115da104424d83c306e20ddc1c4c84b0c650de6287851f023e157a1bbcb0515da0ff4258841109360f0c5d18819100a1c442ea87df163e2c2a1b8c3fd0036167c31986f316b6207c402434786fe0e041fe8ba90d4d07e64568a27030207e4300897a86830c5c5b0853c802f005c1c8870d07290c4e3bd8556861b144c3cc855e861311d425083af066d0bbe1e7847509410bb6035856f165d0bae14083db074a2fca164c72905b90b0e1fc8b03056b0db425742b18b121832148c83d0c650a2e0d9861b03d50a1e046824284af07b40f5818b181d095651d827b04f206c429341a7809e069a125c6430c9208a2111c6470a0a0962110ca39062d0876004800d01f5024e310809282ff07c428d4037806e05fa100c7cf104507fe36b89c30ef2155a0e9c6330f5e173c12541cd90ba013a0e5c785068105fe1a983f902fe013c0d2883d1731069631984b1095e20641cf8aec82ff0d4c41f8b9882f309fc16e41138a1a1c4c269408d8d0e1a4c2d84061800e1eac046804f0b120182046c84f02f20234089842706f205e450d858908fe033c03681531092226c5478843158a252425083e107c6174c0e781f30cf6198c11386eb02de1aa42c881cb1506004439d84ce82f32274089806d165d0236553808c812b033c08a80950dea053c44e8a37039902562dd86c5022a033c003809506b6069c036814d113a226c5618aa7146e2b7c06181a502f228b443a817f166e1e0c58a83b10cf219a433e897b0d6a2d720bfc0cf012a001c2dd81a7022a01b40a68ac3113a2a9c51b80c311362b7c0bc8875034a227c47c8ac506b605fc1408b15075612245d481d305960ed439941d3879a12c20bfc0cf022a01b40a68ac3113a2a9c51b80c30df221f444f88f9184505e636287950a262ac2061c4b7050a1e04498853d062e1f0c331881b0f7902562dd86c5022a033c23f814f1086227444d889f146e2b1447c8745012a01b40bc80c315fd025608a80cf029e226c5628745113a2a9c2dd884308fe1b1400387eb02fe1bdc142878107160c5c04a8431086a0bc434c8903180a06741be417f822a033c0a7889d146e05fa0e6c5bb0d8a045406780070f3606a40bf81a6835301b42eb41a58b761b1408a80cf000e015c0a6889b113e2b7c577817f034a1e6c26f8560834b06940d3c7eb13f201820d2cadf000a1b1426d85610ab61e5443a8937120613d417884b50a620c4c3748281034e2c54157888682ff16ec4248843142205e608a86c508fe033c0a7889b158a09743998a8f1292227c53e806d018612842128431086a1a640bc819d0336067c1be892715c623240ff82010b52145425a86090b7a14da0bcc06d022a1b1423f80cf029e226c562825d03de2b7c44f8243048a05bc0c280fd012e054423b88c90402169c2d28511118e156c3cd879509b62f620a8c283097221aa061c199022a033c0a7889b158a097456f83cd07ae0f3c1f083e301860df449388c911722c640f5808f006206ac0ff84d7040214542ad408d811a001c3d5858500c2044e4248a10811b033c03685bb068e001c3d5858900c211fc067806d000e1eac2c4806102a62a3c4a4808d020e0434089843504a212841e7837d16ee029c48183110ee20bc2089c7ab0b1201842e9884907c2128421284370d3202f2046c0cf00da001c3d5858900c2054c44f8a7d11362b1451b808d157610c421a84370ba61a6408986a90d861af437586ad0bf20b44493411384ba097c0ce819b033e1b2c49340bd8b1220a43e687fd0b221baa046ca3714360f5c1e783e1124e03242e9406186b628c2003c1130916091c00f8061006e) (ReplayFast.packedGroup 6 0xdb45c587c104f2226c0828a87065d07e60fb848305c205cc06589ed17161f0444d8a8711020cbc1988be5021e1e7423b858503f228b223bcb8b151e268441986e088eb11a4344845d1752112c0bc81bb08b6109442586030b9e1aa40658663108e28444f6806d165e22745478a1b134208ac37081ef0c1e2942237c36d0b0a2832234c45d1752112c0bc81bb0b5616bc22fc6a30edd06ee24986850d221ebc5a581bb037319b413d80ab042d05e622b844b175211740bc843d0d0a1a440dc87ae82f305e42ec843d0f5d05e65d483ab08ba116c06584250cc610c446b8a8f087a1c2c0bc443d9096013a0bccba90756117422d80cb08ae112c21286630d2a1a1434887af0bb206e4218843d11ae069c547890f0ef624745c58b2f062e0fa4560805302f106e6460807b03722c7a21ec0cb0862235c54788a28863073c115822f03ea15fa0e5c2a7039510be1218a1d009910b6170846f0669108e3b885130a7510861b7810116062c1218ec59f02aa2e2418e441f86ce2dd21ffc3ff0d32195a208c6ed04f208244b043ff8d322a2a1c7c9c915c20c840138676820708a40ba822b071e100207fc0ff0016040a01ec4b70079030e4b980c280b3016422c434587060d12059c0a501650f8e3398384878b05d428c41b7887622320a8c009036d019e03381508783163c275439d8cf60f021c4c1150dc50d862d5857885ab033424c40298d6e00a2069c0d305a9031e42580c686a31afc2f340e1890e038217fc3b915a50bee37f82fe859316d4442423b86ce2e02012c599004903062c380c0816b02d43f24237892e291206ec59501b908d62cd8c0483b3162c5d341d3846e08ea0a3c35b136104ee2c78468824715f411a40db86aa048a058c853028d01362118ae6803704ec00d836914ca036c03e804d016207640e940b18162076617d8a6282af28ec058c1570649006e05888570035055e1ce8322803702c409d801b02c20d4443183e2816304ec00d815702c20d4453280db00fa021c0268633059207641b0838905f202c41e284610f9e20143928c110e9d0f161c281b100f22c7c1e18b268713074c230832486c3006c09d83510592058442c833c840b1aa437641d994ca036c03e8127040a07643e48275028706245a5401b909a0d9400d814286a30ff41a8884d06d10d4609d8a6507de036c17c832507fa210c227434586a20af6396834482770af409d884f07f90d3e3ff8822857b0af4107836902760fdc319859f172e0c740a186f101d6039c5c3864f064e16c40dbc5ab036e065c0f342bd827621341fe41858e82228209dc13b030a213c080420f86d22f3209dc13b0c6607ac0f682bd172e173c10742bd859206160c2863303d606bc5c382bd063b0da42cf816c857b061431981ed03d606bc5c3828b057a049c0b1884d06c90af6319818d1696153a105c18f03d9061610581851702218c105c369109e2e020dac18b14a506164318364827704ec1b48365036a06140f688630c6506d609d836506d20af4075831d0c5a18cc0f581ed030e06d41228699011a17d451f41b583da061c0da8569083e082a18ec13b06ca218c1b442bd90b2119209dc0eb02c604ec0938101057a011c0f5884f0c650af609d80eb02c6003c15e80ab030e117c11f413b81d6058c0c281ed14a618cc09d846510b6116209dc185027610b215ec0eb02c6013400780ad03a719dc191404d93da0e24080834f01d60af406d800f07fe02141b081d30c6607b40f5804d05ba0c7431c85cf0baa216441441d383a60e2615e834f01b6003c1ff808506c206bc11c81eb0c66218c4b6434f857a02141b08163024e0b264268100857b0d3c1ff808506c2002414c82c905ba0af41e2838916310d3e42683ff010a0d8400d834e87c7006c58343d3904e20a440786d287931dcc43443c1896a18240ba85c08437086c444868512c10ed659c8a39039d0ebe21d8173045d0e56140863c86ef2b8c58a85a90496145c45d43478c1205d40eb432b9022208213ec01f1252249211ac9b70d8e1a0c377415586ca05a203ac0750ede160400f8845136d03a615b887d0df1005616582cd055a0e4400a84d080eb05543b785ad0b0201d428f80e90b5e12b44f741558b02007c2d7851f0a9a12b442b868881070f1413e40758106160403a898713122bc42a584cb09f604942b940758106160403a81550d4a139a0aac155046901d60418581003e0d1c5788075065626221a3c58113550cae42e84e684430a0c0688221180d08d6041858109da140c5df40838b02020c092856b01d2132c2a540838b020d1c389874106560ddc041854b0a4613b40b2408381061604578854100ea2e94286823509590dde1a3874106561c4c2c0801f0a8e286428f80a909da143442e87ee868f1c8c2c0801f0e0214841958ad7068e2bc403a837102d60dac3a683770ede263a1bbc64f0a8a18742864371909a007a1a3c7230e0214842c0832b15ae007c42589908657160428184e909f613fc578834681070cac1b88a7506e2020c2c08af109d21dbc4da43718656020c0438581003e187c1bb84c70b6213941b8853f131a1b64425898e86ef0cac04385810a1a13a457889248657021c2c0832b0c3e0dc4578854509d214321b8c0830b02021c0b243478a96158c286432b8106160428f86830d16193c32a857515ae))) (q (q (ReplayFast.packedGroup 6 0x9d4099832f00ae16bc1458a2911ce1fac2268217030d015e3d785b10cc2209a021cb0308ae2f3c007807b03661ebc37781330f7d00be05c80cb019a00b2012c00f00f60502007c48f017603cc0ee800f150a112c1fc8179158e09ea007c00f03ba03cc01280bb091e0e0c1c0883d07fa18cc5368477082a1f4c53d80cb03c607b415a82d505b1003e2478b0503ba03cc01280bb091e101c1c1838115ea2e042578425082a104c06582bf079a0fe453d827900f21aa45a58199035e077c0ed8a0b022e015c021867d01fe14ec41f853d0a1e12cc05b800f053e00bc036827f1215010e3d08117003e04ec03681a900862b2202bc0cb12e625bc561891101c2053418b80bf00ae2dda105c2f3068907760ee848f041620f4582420b83ba20fc1b741e387060e0455e83a483bb112c1988bcf031b21141b740f3817603cc10a841504ce23040c68bcf02b21bc20c6c0bb01e6105424784ab07f206340ee849f08d1077605d818d01e6085446082670dda11d434a418d891e03cc20a84ab07f229b40c68bcf10a212620c6c0f304ce02ec10a88c10dda10545e78261042200941c082b106b6125c09f81e70012173c0cb40f381e607741c18ba901760a42079c0bb01e6078c5a5826d0319078e07981dd0176123c0f186f102b212ba0f1c38303c503ce1c181dd17521f4c15f8425020a009405d848f080e0e04065849b169603cc33681b30b6218fc37686f10cc612b410582b1056a0b0c3f5806d029a227450d8aa7146e0c5429d822d093e07b2105c20b03b908b63ad809f02de065c116800b0406232c482895305e204fc28e420b8706082a24fc0b107f9126e1c181dd175202ec24d883f0561126e1c181dd0fa6009406580bb091e126c24f85cf0f9207b413682430de1127e1c181dd0fa6009406580bb091e1bb4379826d048607aa24dc38303ba078e1fe883d1751077605d81dd16962a64136818d091e12ac1fc8179107a29b20c6c121024e29940c681e683bb02ec247866d03ba078a223c44d092d078e25581e30dd90776247866d036602ec3d784ad03ba02c453641dd8176123c57a81590956078c37840258176123c1c18a49040e10843fa827903660234143824503b60774012442196961b340c48286817702ec2478421088e0dbc57a4447888e10861c18ba910a602ec1c0842107062f02223c48f098d0cc62478330817702ec00f848f088e215c198444781761a92198c44b14d9010e15487e3090e010a05dc3830176292424f40bb891e02ec198844b098d0cc642b80ba830304e43d58bd28177123c05d844b093502ee2478331088e0afc2208675019e123c203885307fa12bc1ad80bb0992227450d8aa7146e08bc1158b37062e14f429d82830b7e19240c08a5f040513264978152888f123c22384c915e91336288851514491326223848f06ce131e42e8a6c853f007c0c684cd0e7a0a7a15fc7830ef2007a07ac0f5057d129e00f83250b260c8224fc48f0937211c536449986e60cea24bc03f027d11de2d581b3163d11d65c0846f907e0d9a234c45b17020d9c1b28133108a0ff2099c179177a1bc437687af0d2a1a6434281b305162c64234888f0266113461844698b421422197c6270d221bb20bccb4b15321a44379817900f6017e414805f09550b5641f833b06e612bc5af84b0856b090c029801f05aa06c40ef81e1152e0ad425784ab0de201dc1ad842517521aa408b87a10f0605343f988b1113a226c28a8aa7150e2cec59b8831171e137c05342d58486239c3368b4b15321bcc3d785cf0f9220f41fe424384861fac16a866d00f22a64197833187f20ad2197c03f089a023c09f8b1906b60ff441e8bc485ab090c3f5801f00a606c40ef81af056a12bc255844d06b60d9c5248ba9022e04fc33e8783029a09e444e889b15861aa45a58aa715be030c2d987a10e11090e121866d00f22a6401f82d507f20b6425742d5908a0ff458c808f0a11090e0d881df0956082e41f8ba883f316c4460820a83771e443dc417988962d2c34885eb0466112c2478af516961a442d986a902f21f542ea882710221c0438e8845003e0d6c1b387eb05aa045c3d0806d029a1fcc458889d1586135c55380c30dd105e65a58691089620a202acb4b0d22117402a8207161e090a02ac45d16961a44414805500bf1f64581405596961a4422e88290b8e1bcc02f85b304661aa40a38af5079a1edc507807b02be01a402a889d1136227c5618aa715be23e4422801f06b60d9c3f581170f422d5c061840280bf2c3c124405580aa0d6c1b6811716c501565a585b30d520cec3c78117029a0154035805f00d204ec16b877b0aae27144dd87a515be27a43f48561061a157c288851510f6278c2d4880d0bc220ec236884507f6051e22e84aa810711745d4844b02f206ec425847508ba2ea422581790376124c22d80cb084a198c0fc835b178a1844197889d151e286c4d0822b0dc207bc35981470272020a197c0cb065d07e623a845d175205e4249845b019607e446b8a8f029e281c0828bc701962e2c451846e83f311d4234868908ba2ea422581790376116c06584250cc608ac11781ef02de2944504850703f20cbe5c588a313c907e65d4861108ba05cc1d5889d151e2a9c4d081f90b2e1b820fcc1ef08ba2ea4249845b01960b8424181f716721e043b8884703f2) (ReplayFast.packedGroup 6 0x2408088450052020404383f900120404027836f0b3e13c404c408187f20024014810101022114052c00900520404027836f1772167c11a84f103b1020604083f300520024052804f06de2ee42cf87af013205ac0b6861b02a2028c0a240a5801200a44228100813300a42c58bba8103002401481010102073434c408180f6112c5e58029001204040c68bac80f30b943c5833480c305bc1174037821a041c513402f887a0022014c009087a002401b80090052001c0d3802f00c201e4040883f111d0206004878f14aa0b22030c0090052001c0d38845016900be014802f0b1e1a5c602402f801200a400381a7168e1e3c08a8b6f00f2033c52a814e805300240038029005e00a4004800700c2045441f8845018e11741fe86330b2212ac1b08aec80c3002455c86d71386226c5628029000e018403c87b9106620d441f8845018e097c1fe863303322c643c781c680f31ddc3bd834d17310186014869700520024003884507fa20fc22e882909561f3c57640298012001c03685b500c22e645b7835b02a6226c44f86d7158a2b7c47c89c3152201e40408695176e00a438b88450712135c26d87f712ce22e404c851b000607c41d98222813300240038b9906b602641d98646810316d403681530dae270c548889f15de226c562889d146e2a9c50d80070ef61ee441988350f1a1e3c12e80c903e607c44838a2d05e20e2a03cc009000e01845cc8b6f06b616d403681530dae270c548889d146e286c08a810d176e1dec3dc878d108a18cc03c86630dda1b1c2c887cd037d01e63bd853d079212d425c82530df1018641f80090b6a001c00f867d16de01842208095022a1b140f9848511b500be1ad8448804b1bc437685a10d2900660f5828b003206c4098838503f2084c3648278803307ac12b8018801300bc004400f836606bc03c4009803e009400480b1001d00660d88384801f0024040823b004a0294581801f019e0024007807b0032061c1d384410cfa024c0d980ba8033003c03d80a5160602fc4b6836d0476009424a846d001229a43e481ed0126098c02987c3003208fc0e0844d1421006600f80cf057e110433e8153113a226c5538a3714e22a1c18b853d103a0064142884110562c8408b82b0817f0e7c1d08a6901250296007807b095608ec00480a5070a11ac0d881d3108218cc37681430f910296007807b095600241bf839f074229a44208633100a1cc43f64025801e01ec012802f06de12ba017c83f001100960048841001e01ec581802f001220fc012409389822012040c8410c6501e60468bc2807f1cfc379402f8242299401740259606003c03d836f09620e7c2cf83e508322d6405280250c4a1f22012c26f03c21bc2010ca95071900362d78c3080130034007807b178a00fc010814709562ea422b845b0362032c04085ad163e17e40048675004a1aa432d86e100f2269408288a4804b0034007807b0042051c0048675178a00fc255845b01962ea40d88425004a19b4044c10503de19940a74009801a02042d7800f00f600842558457028e2ea40d885ad163e024c31b8bc5007e020c22d801f06761264044823914a6065c004800b099602fc012866d027e197c2bd8548817f196c368813f00f102060498bc5007e003c03d8021028e12ac22d80cb175206c4212800d037202fc04086a4817f1aa405d85f90bd21b842d889a50b922b0c529805302a502ee3e481eb02de014c1178b6b02a5024e5e2803f001e01ec01081470956116c0658ba90362109400680bb01262d3c3e4805302de054c16c889d0932286c00f8675045d02ee007807b004212ac5d481b108b6115c2128147178a00fc00685ad163e17e405f801f093202ea05fc0cb0cea212c1b68aaf02a622745478a1b134208ac37081ef029102ee010800f00f612ac5d481b108ae051c2d68983163d00865818bc50946008400680bb0ca6211c10040bb801a2f1442380b78946015e1188b0280432f142518b03001e01ec0108187016e015c3e440b783661ac202bc0570019007600e80fc80bf045c0a64021801a008402bc847012500860068bc509462c0c007807b00ae16c40c787d903da0ea401082d300be212c1b3405f89260a8437e83e280af00345e284a31606003c03d85ab03661f241d3845f1051010e53387c90b9e2c7a01fc36f10960032017c26b036a049a006cbc5001e01ec00683bd005e2d2c021858b0b3e1e4c2ca859b06d60d940ac815f02c21dec012828b0aae11b458184a30f5e16c44de89c5137626fc1c387b30dda18fc5538a370f4a035c3198b39023a00fc0cc835101c22cb4493867b12f500fe5298275074e2092017c00d001e01ec31386910de6017c5d4849303622eb40b081ea801b003c03d803f16961b241198a990d221bcc017805500be2ea422d849303622eb40f58b190486085c0068057093202ea02bc00f00f600fc54c8b4b0d22017c5d481b103d6124c16c8bac805f1a4405c802f08ba0e4a01fc03f10f20db45de803f001e01ec43c86ed0f5e0b64145404391ce1f6a01fc32f001e01ec02b803f1752117422b845b092606c40dc8bad0cda16bc1098499118a0d6c4d980b6807f015c007807b09562c0c24a8043026602dc1d3818b14060a2c473803f0177023c3f540b794521f2452988c5088e18c202bc00f00f6009458184570086)) (q (ReplayFast.packedGroup 6 0x484098884b01ea1a5c255846d0926123c04389c50aae0afc5374087822e2b0c3d2814d0616021a098c01f1096048a090c4950795044e31986ec81e70824079410181c60cca07ec249178606240c3813516960952000c371000103e62f58b4a81a3289c5bb80d1062d031e34a859517390206422801e8003007c42282f5000200b203ec3dd1132031a016c01f10961a542ca8bb50bee1532015c84b0059000600f802b05ea01f41b98001014d01f601582f5003e116c3b7869505662a043e6800116062d2c3768801095500ae17a8009003e0cec03e807506b22adc3b786950b2a1bbc5da83270a8e1c6c015808101672bd4257844b0f6d0206246849115da1edc5d487cf075101f617a801f0676002403780b30b6a054c44d889f0dae2b1453e88f915de270c3b78695010202fc09181150ea21e3c362807d0f7206a41d684f90e0e21d458a80f783e6121412e407d8c12007c03785b502a61b5c4e18751113e2bbc2e2811511f2226c56f8ac5113a286c38b86e300fa2c5c0e2824a81032f7422d834d1502020457686de81670bd400f833b001211743508829104e2bec059804c81eb1a5c07b8459048a082410389610f6e1bb413484aa81e705bc14340ed85522a8a044c66d011209ea075c3d1055e0b2a072c22b045e0d0c25d40e18f0e1e3443a405b8556016c16540d986d612ba01fc8e70f5e00fa06ac5af0c661b24535409b881a026c17b40c58ab222c426d83be818318cc5cb40bb95de23e427082c680cf035403340ab86de029e4b689f11751029603287608133218402740878f260cd2040c32501ea0c8203ec2590c8e07c4559407b9096184203cc23705e6129a02cc82901f2209a025c0bf059a02941654049969a264c30b808c805f03041b7884b168d00a60cf825a804710f4014802306de00bc4f682db107a2c2a017c0230b3e00a40248a110a1600bc37940498046167c1b78a310f0a007c014811f001202445a987a702d202e44ff8099009200c459e8a63079a200c3ff848b14c21d7c37988230cc6023415f85d900b1008e0148009010e012c1b2816102b601e4040807d0aae01ec011827c80f300a40258365010e01e43c98053023e002405d89c511fe1e94062404b810e00a4004804b09da166c4bf816701b202ac0538245047e1a4c0ca83990961029e22e8851149211742cd8b3d0c5e27541f683c31469021e1b5808680f301e4053808680f3029c014804b09da166c0b380d9015601e434b89d5048a214422e4079814e00a402584ed01b2166c0b380ad01c2025c0298313137a271455388ff0f4a01e2070c4590649012e01480e10b2a0574040804a81c300a4004809116a605a4075808101d9029e3c9802906d60d940b0815b014e25f44e280bb01021a5c379854d108a1b141bc8960817700a40b0836506261a5c4ea88510781029e014816106ca0dac3c98053023e244447f87a5017613b404b80e100f31dec08f8793018e00242458831023a01e419b833516ee0ab437c81c30aae276407180a7137a24e406a84c3088a28dc387881b0a79038606380090d2e20c437d83e713a902ee3c98053023e002404086970dde1bcc35485f90f761364245807d00f2155c3ba86f8810300243bd80ba8053047c00480290b3e16542cd879301020dac1b2806f0ef6155c4e289bb137e23fc3d28adf15de01c405a80c50b7216a2062c0c7017e03141e88ae2818f120451540c5859a0b2c142828305522c842408ae2817f0f6c5d940b58a221aec2af40818052167c2cd8595001202043bd80b5017701f42ab40b58b3e021e42283fb107e2c2a042c3fb09610206075804b88b20c7a014c02906ca03ac0b640298102012c422836f0052020402580870132021437786f3064e1fbc05a883d08b902d632d800909622ccc1cc8b28814b0a145c9409993fe00c407680b90012184c04c836f09e10266004806f023e1e4c3bd865d0aae26f44dd89bf146e2b7c5778b2d09f2198c29786ef0d52157a043c081009606340b64085811a1a4c34b86170de217bc089408181ca2fac0b2404b8052012c1b7807b0c5e1bcc378808d0d261a5c2f781a480f7002403d807d0aae20fc49488271052271c217407d891601bc3c9811f138a26fc47188ff0f4a2bbc3f48831023a0cdc19a807905c61bec1ed8b9301c6249c25e88cd09f20724062407b907e1172025c16b02da27fc025803101da02e424587a10052047c0048049079a200c37986630d32023434982bf0bb2069402cc06f165a276c4b982ad0552244447f87a503d20b341838334809303b405c848b0f421b1408f800909622c2c2128a49047a0afc1d586f30bf218bc4b0806f0c7e19743dd84d915920164484890d150e2bbc01e8a5680530dac0b5816d17d603ac4ff804900f60fec014407b86d605ac5f5800906d605ac0b689ff009203ac01483e9141e0fc45248af5083600bc3778327165100be41e869880530dac25882dd08aa18aa004c02f001200a441e810080e31b04595402f801200a4080818d00e22c2c03884b100f6002403880290202115c5d1802f108a02942cf8685008626a203dc009005204040e68029010a0dac03d80710012026425884af1616115c5d482ff17462fac11c816280f700a45dc4071805201ec1fc83eb010201f45328071010e0d64246849d05fa0af419f40878052) (ReplayFast.packedGroup 6 0x2c255846d16062b441c3809b04561024081400b8bb2002422d804907ea1edc2528407020607bc13c866d008e04fc469800b05f2061209ec0a3009220fc425884d000e1d2c053849908b618bc07c40a3909a012405180cf0b6a0872051c84d001201243a5806902a61b5c4e180a3028604f43c787b8827b20fc024884b0c5e160c44440a3909a20fc19d80490e960024034815311362b7c562889d14360874100878f0d8a045438b80b502ba028c2368aed0e6609741c3819d0336067c0f9837d03b2293c49d8165088608ba051c83f109a08041a68049043a116c3a5833b17aa08640e6820b014604f2100c04904020872111c699000e03e607c86ec843b0d345ae421786c62c0c33342158d320154376420180921d2c22d834d0e6e28844e4838f064a0c840e682fb053907fe21b8316809320f4024400f81e2003a024c8490091042e0858111153d069e188814905e100965a5842103120092041c14f028a28b2024c083034e211442387eb000e0122041c1a7010621740fcc45d009e0d6c45e4083908a020a0bac1750c16075a0d3c8471092069c00381f90012019c42287eb0422080433181fe8427074c025421184821b3a100c06907ce16d4503889f11f2226c543889d146e074c440804a834f211c422884901071fac0d3835b092a2bd404181ff93161bca0fcc84513c9019e2c182330ace1bc434287ee8003019c00040b5816a00020f1cb5500010296052800083c31fe400041df8792000200ec01d000107761ce800083b7133400041d986ee00020e9c4230001073610e800081ff03fc00041c9871600020e3c6ad0001018e0318000838b1d94000403d807a00020c9c19300010326064800083871f7400040c3818600020dfc341000106f61768000812b025400041bb849e00020dcc77d0001034e0698000836b1f8400041b1964a00020d4cb370001069659780008347119c00040fb81f600020cbca5b000106562678000831f1684000418d8c2a00020c5c5290001061e374800082ff100c0004179865a00020b3c8c70001033e067800082cb19ec0004163896a00020b0c5110001057e335800082bb1454000415b897e00020acc4b70001055e25c800081af035c00041558cea00020a8c7810001053e3b9800082931dc400041458eda00020a1c77b0001050629b8000827714e400041358a7a0002099c67d000104c629d80008253293400041238eee0002080c0010a221ae445840ef8d72157a066c4d70d7e1fca040c42517520c5c11783ab002d008600080cb0012020416b80cf0042228c36b89c300021dec0dd40218196037400080cd01960024035808106da21e416b867d057e1104597889d14362a9c51b8a09045e08ac18b877d0a7605cc14986490042239206ec36d0bd9036e08b800111362b7c44e8a370df2144c18685390a7615742ee8640818f1a6437740878c660ac2007c1b11466003a040c081019604cc1a989ed10f2000415f80cf10a60004004861300d612541a98b69151212bc4ac867d079a283c20a8413018e036c082808702962c3443940db837a0cfa065c84d140102c60588000818f08cc09c8278815f0004057869916a208242d0896112b902be34c8244815b00040358b2e81030204056833b06960a5c10c8385015e0c8c4e4885f0e7102be5608a3b06960a6c14c843905720cfc2a989c90f6102b604080ad139210fa056c34b06460a64167843902ae0cfa043c14b0002227444f8a3714fa18a40d183b0810329e41a58a4a80eb0a9c1a4402d820e172a000c081000100ae57b855e804b09940f3400185ea00043b7852a803f0d4c36e84af09222ea2001cae30df2137439081008003007c3b7800105ea0dc40048003000e031c03a401f80020bd40018007005900061b8800106a6007c3b7802a803f007c4228003010e0454000837116d2002400f85b511461b5c4e1889b15be2b1444e8a1b06a61e3c38b838900e2136426d80030d8a007c3c7802506e2002400087510f721dd45168967015a11b424284890cce0f14212824b02fe089a056c0131851021e00f8845026101ce01b80508057165406d8af100e604a40b5402586e2007c04380ef00561e7c04380ef06e216540aa807500060094000835f02da2d4c05680af064615342a5868f0e35021e00f8003048e00961b8800117ad00162d785ad054a1932001c0250002000c1b58879004a0004001836b0f3e0012012c00301b900162ca845314e601cc5784003803e21141b8876f024604d40048025003e000416b80cb1146226c5438881010e029c34a8793022e0fec36b89c3113e2bbc53e8adf113a286c03585570b8a1d443ba80b709562ea41d58005129a21d426c84c50fe613dc2ae80030d721824559408786e21dbc09180010012009400f813505ae032c0ff88a2800b265446588b7004a0dc4004806b0ede021c58a8173044e08bc322867f0406168c30480050ca104d61b88001003e04ce19d885106a612541fd84ae81eb0cac20b4025803e21141b8876f0d2e0bd407a845d0012009400f412192c21bb2012c829104e1f3457d866116962584012408780021094043837106d62a2206ec01f0f6a217c06e4087803e21141b8876f010e109400083fb05ae12ac2208b030d2a08c2043c01f108a021a07ac57d0acd021e1b8800900d61094000801f07f6)))) (q (q (ReplayFast.packedGroup 6 0x168c0b18609006500de00a800b001201ac0d2889b158a227451b8143019e077c09a8131145a055c0b1803704ba097c04e86490e8d00a60058247002a002403581a50dae270c44f8a7d11362b1444e8a37154e050c0678073072a2a443dc878f106620d4040815f02ca00a42a181c9038a10ac13b40298f1a0384033873503e600a2040c0150016002403581a50dae270c0a187b9106a1e343c78a91113e2bbc44d8ac5113a28dc50d80cf03be04d45168157006e0322039c00b002a002403581a50dae270c0a18a910f721e3c039816502be0054005800900d6069436b89c3113e2bbc44d8ac5113a28dc0a180cf010205640e287b909f220cc41a8601005a2c8a040c07302ca057c00a800b001201ac0d286d71386227c577889b158a227451b8a1b0286033c3dc878d01c220d4516873501921804052803680e7002c1238353004a0fec00a800900d6069436b89c311362b1444e8a37154e286c0a18049019e073c0ef813502ae0204254846d15da0e1c54887b90f1a20cc0398a2c80cf28b437c897b15c6180416840499082009441f8049002a0afc067800b001201ac0338079000e2d442c481170f4205340668101113a226c44f8ac3154e2a1c57780c303522cec418892715c625ec06d81630c121364279407986b62d72033cb69000e0372024c83f026600542208009057e033c005806b0092054c110889d113e286c5538a3711f208ac0d4831502620274206864900ce0bdc10188c901d624d2033c095000e09da024c83f0099005601280150092019c425841e80cf00540aa85b500ce116c004807b001601ac0418367013201e4451889d1136227c5478a1b146e2a1c53e8aef13422fcc0f086e1106e20cc35586b30d5e027c0578109021e070c527893f045e08a42058442815f002c0358335066e1d6415681c71459027e00581350262055c0b1873504e60cd419b809f0eb61f0204cc36700ce116c0128049042d020e425801480f3012424a8025095201e43db401580ce0124005802516f20d9c00a8b51031e08cc22c80af0d3203c405b81370821019e012804908de2de200ac5b500ce00940248b710012002c45186d71386227c47c8a7d00d61e443dc812308b6029c00a83cd09562a1458180b714ba1a143c48814802b05140a780ed16ae016c00a808303ae074445c860103590126003804880cf012400382d6809b00944f6404996e2009642380248077057c43b4025909200940268099019e002c0368049108a00241f3803b01d2019c34c80550dde162408b87a1029a227444d889f154e2a1c47c883111022d5c025814903d103a6004803b009a0f9c0248845004a0264067800b00da019c02a80c70b12045c3d0814d1136227c54388f91062220416680bf15fe2d5c571830f01b500ee02683e70016184c0128099019e01b402481a5113e2a3c17581bd0ba229f401d82a902ea2fbc0ea80e30bc621dc48f880b090610ac0fd8894804b2124012401d803a1bb2012c84500ce013404c80cf001601b4024800906b6125409f861307ce2bd422e8ba9034a0eac44e889f05d606f42e88a7d11f22bbc26c84db09ae05d45f78aff10ca03a40c387d710120b9c0a4875c803b2d2c0c4802501fa287400e413f8f56162411981390aea0d6c24a818114f61da44e9400f835e003a09ec6270d26062403b86ed148e28cc01240df90de2b82058c86f01450266424804d00922114005800906ce0cf404c80b108b22dec581848f072e0b0419080df15f20c0a058c3e70016184c03680490b6a228c2e8889f05520aac53e88f915de2fd40ea8bef059a078427b82950bc61daa04cc84506ce012424a8af508b6019e02480b0809b2124024800b0042211406e80ff05ad0126003804910920022024c049108a0262024c8450092033c43785b50172019c34c894108ca2a2c4138179009a0aea033c06700922114067886f10aa16d4067845902f22dcc57a839707721012033c0490b6a033c05c884516d22154437846515690126422809900ce0f9c005861300d601240a985d1113e29f447c8aef05a2075c0ea82cd0b8607940cd8391056e060c45488ec8093019c1f3800b0c2601ac02481530ba2227c5478a7d11f22bbc4a482d117ea2fbc16681e110ca118c238404980ce0f9c005806b108a0d6c05181150296226c44f8ac3158a2b7c53e800b0c262fbc0358bf5022a1b14024848500a1028e3d585891461019e422809900ce21245b440679092002c035884506ae1c7c08a814b11362b1436280f700cd01a60f9825c80cf002c035884506ae1c7c08a814b113e29f4309889b158a1b141d68bf515de2b7c5618a8f124e0124033846d0e66004c016819b033e25ec094831903b9019e42283570e3e002c035811502962b0c44d8ac515be227c53e8049079a184c36283ad17ea249c5eb8aef113a286c25484250b8a13e4218816302be25ea024c00b0c26045403586c5075a2fd4493834717de15445cf897b00a207c40ae815f016a20e4495400b8092002c508404788ba00243468b011051005e11780170269002e024883f1096213431780a3000e1d2c053849908b6002c2da82228017212c42680a3000e0124317883f042a028c3c88049107e212c42680070e96019c08b800900d2053444d8a871062227450d8101014e126422d87ad027a198c3d786e50bb2) (q (ReplayFast.packedGroup 6 0x2274553889f11f21b5c4e18055004a08cc2c487ab027215d4531876900ea0b2a007c007002a009400c8633001e210c1ff400f8032001c012804901aa00a40078015001601b42da8153151e252401a82ef113a286c0108087022e18cc23e831b0f4209441e6810115a2026c113816f14d22c440f64035800e00840128019010e003c0148015085210cc005806d0b6a054c44d8a87113a28dc50d8117000e11f43d0869b0202033408e8ad110ce2b8c2d4809b02c60594069814102ba289a00cc00f004a008400a8029001601b400383e100322d442c48035063500de00380250bf225840ea8199166900d600c80070052003c010802516a2162408b863b113e29f4212804700920ffa00cc01500520f84007800b0b6a228c5478949003211f42504019802a10a4219802907c2002c03685b51146227c53e834711362a1c0078019022e1e8434d8101019a100200cc019002a10a42198021009200a41f0800b00da16d4451889f14fa0d1c47c889d146e286c0078025000e08cc2c486eb0cc61ebc2ec8a6300b603b4165875303b22e4c0ac81408033003c00a847d085210cc21280490b6a00a400588a3113e2bbc53e889b13d2227450d83e1004a01b42fc896112ea00d40f081d50c7e1a1410f82250e3a209c540880710260e141d58b15020621d42ef85e50f2e20ea007c0250042001c01b86330032003c09e80331696009e51d82550cda10e410387268033009401b8633000e008443780290092035401383ef009a118451d847716220062013c007046e0bcc227821901f6009c19040378042009400380370092119402b4037806e005401483e10042001c058800b00da16d4451889d113e2a3c50d8a7d11f225241a384a1106a11e4239883700b218042b88067051205cc0b381d1045e044401d40678b6a005400588a3113e23e403683e111362b7c53e834700b218041658007162a2b8c48f85a903a205840b880c480b300541f0800b00da16d4451889f14fa0d1c57781e117de2fcc0b3810b162900de0108025000e109401b804900af0ffc3988034808f001c00a83e1004a258430c80f312e900de212802110de009400a8029001601b42da88a3113e23e453180370ae100d64b086190d0a2ab41e9870080670fdc5984007800e00b64278014800f001c012804900ae18cc0148021008e00b434c85d3040a045401980cf001601b40a98a8f1292227c577889b158a2274553801508fe02543a284a104ba0dec0fe8199079a10340f58b190622023c1418031153e26b42fe402d8052008401681150066033c005806d02a6226c562801508fe02543628068805b00842c48047006600a4067800b00da054c547894911362b1444e8a1b004a015c3198049002a11fc12884a1079e01640e781f30cc6089c375816f0d521644541802d006a00440cb4059802a00cc067800b00da054c547894908fe12841e78251113e2bbc44d8ac5113a28dc5538a1b06fa249c48180c9021a041c0688b77034d015e00a8033001602b4547894900520f84023847f0941015600a80cf02860dd418a82cb0f720b7c0e54047805200cc00a84270042025401080490066005421a8699084a009405e403982c61b6a019c015109e005423f80330d8a0454014800b00da2b2c44d8ac504ba1d1444f8aef11f20084003886f004a011c0248a63135a272402a83cf07ae0134232801303e6248449388b312f606ac0b1803909e901364378a63009a287c4e4863301be0e3c19082fb0746070202ac015001601b455d82cd084a23ea026c3f707de113c1c7404990860052023c033002a00a4005806d1596227c47c81150042001c437847f004a0f8455d842514c60b3401bc9c911f500ce0108007002a213c0584029809a00864268015801200a403d802500920054067800b00d600cc01b80210bf607e40a9889d1136227c5478ac3154e28dc5438aef1342030c02386630d3e1b842ec883710661aac04f80af0212043c0948a56808f117402c8008804300cc004802900f60054067800b00d603fc0aa802102a6227444d889f151e2b0c50d8aa7146e2a1c57789a101861b8441b88330d561acc3578047013e05240578109021e070c3388129145a0c3c05d4047805200240aa807b00160054067806b0066054c54789a10dc21acc3548025006e0d6c09c87ab0302298c0de876909a900de4258028806710f4014c02500920054067803300521a6402a8047024100a601280490066029c00a80cf00160024035802906b61eb42c48117029a2b0c1b6889d154e030c44f88f9006e0f6c1ca8281087605cc0a48311058a00045524037805200940248033014e0d6c3d68589022e002c004806b002a033c3d08101019a0db40a6889b150e20c44408ac3113a2a9c0618a8f15c6272c2d487c703b900ce0128029002a033c005800900d6001c1ad807901460454362814b11362b144f680f7012900a60128049002a002c01480a709320fec01080ff08ba1a6402b814680530054005800900d6069436b89c3113e2bbc44d8ac5113a28dc0a180cf048e00a454887b90f1e1e344198835006e00cc2d386450c86096c12e813b0336041c0ab81928067002c00a81430dae270c5b487b90f1e2a4444f8aef113a28dc55380cf0066150c0e481c5081209da019c78d0f1e0124004800b01c228b44ca89550d02) (ReplayFast.packedGroup 6 0x5600a8845109220f4026804700760024010806f0c26001401486c51462287c54687030e2202843318699015a035c01580a9020a00d43dd801109b2136c5138051145a237451b81d2802b2114424883d009a011c01d8009004201bc30983e700520014236883715ea12bc22e8ba9001a0eac2428a310f52287c54684ef0e06028400a86630151011e014845b16da2bd4518848d15da287c045403b90920024422804d005220f4002808d003e21e423680230d8a047c4f281bb14620684309802b0ea61d7c3b1860700f6014c3dd800f09b2136c04783df07aa1fc401d80a502ae05c44ad896312be21fc47181dd051e004c03f403b80a20c0407188e112320ce2002c077008e0014012884d1086021c05a803b00ea026421a80d707c211f425089451286251c5538ac514fa23e401f8a1100de0d1c00080570d861af41db405780de0254612400182e20002002c04700ee015c4228849107a00a405a8a3d00ce01e4048800500c628c4212845d175214b43d180d7015a0eac3818711020a15b403280a1118a004433185d9164210c446c891a812301dc4228849107a019c014804700ae116c57a84b100c628c4581848f0f46022e1cd89f480f301dc4228849107a019c014804708da122c57a800508b5019e01480a2808f01dc0238025109a1f2c0be402580ee019c41f8024808f21140234077909e211c4258066806300c45f4404981ae2ce4200804182be05840984037806e022c22d84b10f6e10741a74027804e02cc5768457167d00fe1728149062900ee018817c804b015c10d40218092024a006c04d007e00940188021007602b403b809100f22d2c020800d0fb502d60268bba81630544142870502b224c2049c03113f501661f3806f0f421c5430980d700b2249c140843b036e1f14182890b11fa052419488731459016606b80930f4201bc05780b112f6058c27c81a312c6052402c40b182c203ba057c97712fa28dc47f8212815b00ec0108091036102ae02680ab0c2e09c2055c04d0f5e1f6c31186f281532fcc3e8803c814321c4377401581ae2c5400a81f1023600bc0ae87bb12fa028426c82e910e9027e50d8430802b0054493409d809a1eb204dc8290d321f3457d8b4b0412048204cc0570f59011e3e580471419025608c85ca8127057c0b2897a811f047c30987bb09b600ac04788e111be25e44af8a7d016a02940ba882e811f09741ee818d173e13e44af88c2807b035c1d7402f82ba00ba015c15d0efe046c0154015802a2e7c461895f049a0294513401f807a023436a801e811b12bc57a83e9175102260ac8285037d01b6004802300f602445a981b10075017e2128441004625b202cc8ff009501160148be8805f046c2af4019809a222a002c059010e08cc02f8057001200bc0148005003201b404880450315021e02b8b4880c700a40048af5170a12c202cc23300be015c00480290de200ec01081b1015202442808ad680330064010806300b1001e00380aa805f001c0174083800e0362040c0070181008e003802280f7001c0f14079800e2e1a03ac007041d006e003801a80e7001c18e406d800e19ba035c00709d901a60038b9680cf001c5fb4065800e0492031c0070255017e003812e80bb001c093405b800e0daa02cc00713fd015e003858a80ab001c2cd404d800e167a024c0070b39011e003858c807b001c1aa403b800e05a201bc00706c900d6003849c8067001c50a4031800e0d72016c00706d100a6003836e804f001c1ac4025800e04b2010c00702d5007600380e68033001c0b6401580ca0174513400f8c021972005c007026602e45c3803101c9001e0168035000e00640128021010e002c014806d002a003c067801d08fa017c08b87a1113a226c44f80cd02022a9c5438adf15de00f4440869b023a0cd419b84e105ca0b8c5bb80270d32044c3548b4b1162018c2d981891506076c38180110329009e15f81fe803b00940108007006a2d4400c8633001e009c089801d00922d2c22887cd135e011a013c025000e00d45a880190c661b9404681b30066009a01ac015001e002c014806d034a2a3c4a4889b150e227c21a8007003200940108087019e00d423e811711021e841848251019a0404568811d01c62b8c000817b0b5100d600c8007005200940078015086a012401f800b00da069444e8a1b019e00d433186e50f5e08bc0d9816f011228a41fb8a3a806b008400c8007004a012401f863302262d2c36687cd006a20140498a630f7e1cbc01d40358032001c012804902262d2c3e680d501ea0fba00cc01500520f8400c80070016003c0568a8f1292226c543889f00d6033c012847d009200841ec84a10f5a162408b87a1019a0404568869b023a1814071897b02ee000200cc01500520f8400380190016003c0568a8f1292009442186990f5a00dc01084a108da00d43768b4b0f9a20a42288047808e201453187bf078e00ea023c3bb14c61efc01dcadd104100de0038019004a0054007800b015a00a44218699113e29f4212804701f100d600c800b001e02b444f8a7d00d61b9c01b40198016003c00a80ad151e252421a80cb07c2128423e80150016003c056889f00d6032c1f08435151e252425088f908f211cc41b8835003202fc0334019801e005421a800b015a2a3c4a4800701960f84250846d00d6))) (q (q (ReplayFast.packedGroup 5 0x20c437d400f809a00c404e811f07c2000434c80690dde258431f865b0cb22a4c21284a11286251c5628a8715be29f423d842d066a00bc03889750a4a05dc4d3400187c210d406b84a1128a250c4a38aa7158a23e4000803f00ad002e001884d001a2842004c003109a01344218015001a00b45188a630e761d7c3b18a5d00121194001884d009a00b44218015001a006c1f08031142201bc04e847f0e7628c453187630ebe297400484250942251c47c82cd14fa250c5628005023e276c15682ab0ea6003c362802b00260d1c4cc4009864a0c8400e82a2800700540068005002e000c0048029009a001c508806d006d0026001800d002e002400a80050016050c008806f0f7226f44e289bf154e28dc47f8aef017e03b42e280390092117434c8023013500460058143001a005c00a800500060024019805513aa035c3d686630f5e122c08f83b50bb21cdc3dc8753137a271450d8aa7146e1e9401e8135066e20c4024815b1725002e00680370007003400b8009002a001441f8029009a2844037800b057e017c0368b5101ae04cc0568089020a017400880031642245448b8aa7146e23e457781a901da171401c80488007003400b8005002a20fc0148a11009a002c036800916a202b402e8011020a035c15f805f02660224531875300de11b441b8487090612bc1e6804b121602bc47a82810ac22a1c001400b907e00a4006804d1462298c3b187530e7600540048a1100de001400b8b7900e61b14245811f0046003c05c801d0266006421288db001607d446888d511ae2b7c57789710ac200e40dc807e803315542584017804e20fc0268044802b003400a884d13d9005600680050012016c1fd808501061094236801513da20fc0538b0b08b62ea4362811f01ae050c1d5807d00561d2c3dc81b5137a27144dd8a1b154e28dc4718adf002e010412f807102ca1d1c1468048802b007c41f8018801b00144228849107a00a4026803b001a0054010806d006a117434c80c715ea244c5a58191160500d6424800900de00144228029002a01b41f380ad01ae041402e8011006a011c41686bf00b20b843f4842b122a245c553840f11f200fc0fb8c24808f2124004806f07ce00d44ed82ad01ae184c00287bb09ae01643f4842b122a245c48d87a5154e2bbc49980b1007205fa01ac849001201bc3098005106e120c3dd84d700b1008601d800d000a21140268015109200241f38029107a02ac362811f00c6008c03d84251752035c029806b0a160eac03e80970de61bec33187af11ee176404f401590922114014883d09e20842006c03b10922114014883d0042005400684951829) (ReplayFast.packedGroup 2 0xe002800d002a000c4268843009a027423f86c50012002c00786330102083437886630d321ebc21a80d700260f342508011128a014c50d806103cd004e2f886331452284c02140118006210c006884d013a001400a847f0d8a0024005800f01021a640268031023e10d403e802b0942250c4a38a8711f2)) (q (ReplayFast.packedGroup 1 0x2745188031005a1f2c3d080871422000405a4007800a000c00380250f42005a003c00500061e144228029009a28c2002c84f108e2104425804f000d) (ReplayFast.packedGroup 0 0x500061e144198835000e21244268843009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok652023 : (runProg 6 (evenMask 217) (s652023,get4 s652023 0) p652023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  intro h16 h24 h40 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s652023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3094,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z643 u9 9),Z3907,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1441,Z2232⟩,⟨⟨Z180,Z3331,Z180,Z180⟩,Z894,Z1567,Z2352⟩,⟨⟨Z298,Z3519,Z298,Z298⟩,(R Z1093 u81 81),Z1853,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R Z483 u9 9),Z3699,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u89 Z1273 89),Z2060,Z2753⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3205 u118 118) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z678,(R u89 Z1491 89),Z2259⟩,⟨⟨Z218,Z3395,Z218,Z218⟩,(R Z932 u81 81),(R (R Z1627 u16 16) u24 24),Z2375⟩,⟨⟨Z328,Z3555,Z328,Z328⟩,(R Z1143 u118 118),Z1900,(R u49 Z2591 49)⟩,⟨⟨Z520,Z3761,Z520,Z520⟩,(R u89 Z1321 89),Z2079,(R u63 Z2807 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 (R u63 Z3267 63) 64),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z719 u80 80),Z1520,(R u41 Z2277 41)⟩,⟨⟨Z256,Z3434,Z256,Z256⟩,Z991,Z1730,Z2400⟩,⟨⟨Z350,Z3613,Z350,Z350⟩,Z1196,Z1959,(R u116 Z2668 116)⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,(R u89 Z1379 89),Z2143,(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨⟨Z153,(R u64 Z3283 64),Z153,Z153⟩,Z761,Z1544,(R u105 Z2321 105)⟩,⟨⟨Z282,Z3464,Z282,Z282⟩,Z1044,(R Z1789 u33 33),(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z398,Z3658,Z398,Z398⟩,Z1239,(R Z2002 u40 40),(R u113 Z2719 113)⟩,⟨⟨Z600,Z3871,Z600,Z600⟩,Z1411,(R u41 Z2184 41),(R u63 Z3005 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3120 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z648,Z3911,Z648,Z648⟩,(R u25 Z1452 25),Z2238⟩,⟨⟨Z187,Z3335,Z187,Z187⟩,Z898,(R u63 Z1572 63),Z2363⟩,⟨⟨Z303,Z3527,Z303,Z303⟩,Z1102,(R u116 Z1863 116),(R u49 Z2529 49)⟩,⟨⟨Z498,Z3706,Z498,Z498⟩,(R u25 Z1289 25),Z2064,Z2790⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3210 u118 118) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z693 u16 16),Z1503,Z2263⟩,⟨⟨(R u65 Z227 65),Z3413,(R u65 Z227 65),(R u65 Z227 65)⟩,Z941,(R Z1654 u128 128),Z2382⟩,⟨⟨Z332,Z3561,Z332,Z332⟩,(R Z1147 u118 118),(R Z1922 u97 97),(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨Z531,Z3767,Z531,Z531⟩,Z1340,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2820⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u63 Z3271 63) 64),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z723 u80 80),Z1529,(R u41 Z2294 41)⟩,⟨⟨Z260,Z3445,Z260,Z260⟩,(R Z1013 u52 52),Z1750,Z2412⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3617,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1200,Z1972,(R u116 Z2673 116)⟩,⟨⟨Z575,Z3847,Z575,Z575⟩,(R u89 Z1383 89),(R u105 Z2147 105),(R Z2971 u57 57)⟩⟩,⟨⟨⟨Z158,Z3318,Z158,Z158⟩,Z766,Z1549,Z2337⟩,⟨⟨Z286,Z3495,Z286,Z286⟩,Z1052,Z1798,Z2472⟩,⟨⟨(R Z403 u80 80),Z3668,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1243,Z2018,(R u113 Z2726 113)⟩,⟨⟨(R Z614 u80 80),Z3880,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1425,(R u105 Z2197 105),Z3035⟩⟩⟩,⟨⟨⟨⟨Z35,Z3140,Z35,Z35⟩,Z658,(R u89 Z1474 89),Z2242⟩,⟨⟨Z191,Z3340,Z191,Z191⟩,Z903,Z1584,Z2367⟩,⟨⟨Z307,Z3534,Z307,Z307⟩,(R Z1116 u24 24),Z1873,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z504,Z3735,Z504,Z504⟩,(R u25 Z1296 25),Z2068,(R u63 Z2796 63)⟩⟩,⟨⟨⟨Z88,(R u64 (R u63 Z3217 63) 64),Z88,Z88⟩,Z702,Z1511,Z2267⟩,⟨⟨(R u65 Z237 65),Z3422,(R u65 Z237 65),(R u65 Z237 65)⟩,Z953,(R (R Z1658 u80 80) u128 128),Z2389⟩,⟨⟨Z340,Z3575,Z340,Z340⟩,(R Z1170 u24 24),Z1930,(R u116 Z2659 116)⟩,⟨⟨Z544,Z3774,Z544,Z544⟩,(R u25 Z1344 25),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R Z2834 u127 127)⟩⟩,⟨⟨⟨Z139,(R u64 Z3275 64),Z139,Z139⟩,Z737,Z1536,(R u105 Z2307 105)⟩,⟨⟨Z264,Z3451,Z264,Z264⟩,(R u116 Z1025 116),(R Z1762 u97 97),Z2423⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3644,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1231,(R Z1976 u118 118),(R u116 Z2678 116)⟩,⟨⟨(R Z586 u16 16),Z3856,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1402,(R u105 Z2151 105),Z2986⟩⟩,⟨⟨⟨Z172,Z3322,Z172,Z172⟩,Z770,Z1556,Z2342⟩,⟨⟨Z290,Z3505,Z290,Z290⟩,(R Z1068 u17 17),(R (R Z1839 u40 40) u52 52),(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z470,Z3675,Z470,Z470⟩,Z1248,Z2025,Z2744⟩,⟨⟨Z620,Z3893,Z620,Z620⟩,Z1431,(R u105 Z2208 105),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u64 Z3174 64),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z670 u73 73),(R u89 Z1484 89),Z2255⟩,⟨⟨(R u1 Z200 1),Z3370,(R u1 Z200 1),(R u1 Z200 1)⟩,Z921,Z1596,Z2371⟩,⟨⟨Z314,Z3540,Z314,Z314⟩,Z1124,Z1886,(R u113 Z2557 113)⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,(R u89 Z1317 89),Z2073,Z2803⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z3226 63),(R u1 Z103 1),(R u1 Z103 1)⟩,Z714,Z1516,Z2271⟩,⟨⟨Z247,Z3428,Z247,Z247⟩,Z967,Z1725,(R u63 Z2396 63)⟩,⟨⟨Z346,Z3598,Z346,Z346⟩,Z1174,(R Z1947 u40 40),(R u116 Z2663 116)⟩,⟨⟨Z548,Z3823,Z548,Z548⟩,(R u89 Z1368 89),(R u41 Z2122 41),(R (R (R Z2863 u24 24) u40 40) u52 52)⟩⟩,⟨⟨⟨Z148,(R u64 Z3279 64),Z148,Z148⟩,(R Z746 u16 16),Z1540,(R u105 Z2314 105)⟩,⟨⟨Z275,Z3456,Z275,Z275⟩,(R u116 Z1034 116),Z1771,(R Z2433 u127 127)⟩,⟨⟨Z389,Z3652,Z389,Z389⟩,Z1235,(R Z1998 u40 40),(R u49 Z2688 49)⟩,⟨⟨Z593,Z3866,Z593,Z593⟩,Z1406,Z2170,Z2991⟩⟩,⟨⟨⟨Z176,Z3326,Z176,Z176⟩,(R Z774 u80 80),(R u63 Z1560 63),Z2346⟩,⟨⟨Z294,Z3510,Z294,Z294⟩,Z1076,(R (R Z1844 u40 40) u52 52),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z476,Z3684,Z476,Z476⟩,(R u25 Z1257 25),Z2029,Z2749⟩,⟨⟨Z627,Z3901,Z627,Z627⟩,Z1437,Z2223,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u116 Z3098 116),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z644 u9 9),Z3908,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1442,Z2233⟩,⟨⟨Z182,Z3332,Z182,Z182⟩,Z895,(R u63 Z1568 63),Z2357⟩,⟨⟨Z299,Z3521,Z299,Z299⟩,(R Z1094 u81 81),(R u116 Z1854 116),Z2522⟩,⟨⟨(R Z484 u9 9),Z3701,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u89 Z1277 89),Z2061,Z2754⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3206 u118 118) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,Z681,(R u89 Z1492 89),Z2260⟩,⟨⟨(R u65 Z221 65),Z3397,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z933 u81 81),Z1634,Z2377⟩,⟨⟨Z329,Z3557,Z329,Z329⟩,(R Z1144 u118 118),Z1901,(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨Z521,Z3763,Z521,Z521⟩,(R u89 Z1322 89),(R u41 Z2085 41),Z2816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 (R u63 Z3268 63) 64),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z720 u80 80),Z1522,(R u41 Z2281 41)⟩,⟨⟨Z257,Z3436,Z257,Z257⟩,Z1003,Z1731,(R u63 Z2401 63)⟩,⟨⟨Z351,Z3614,Z351,Z351⟩,Z1197,Z1965,(R u116 Z2669 116)⟩,⟨⟨Z567,Z3831,Z567,Z567⟩,(R u89 Z1380 89),(R u105 Z2144 105),Z2946⟩⟩,⟨⟨⟨Z154,(R u64 Z3284 64),Z154,Z154⟩,Z762,Z1545,Z2329⟩,⟨⟨Z283,Z3467,Z283,Z283⟩,Z1045,(R Z1791 u33 33),Z2462⟩,⟨⟨(R Z400 u80 80),Z3660,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1240,Z2015,(R u113 Z2720 113)⟩,⟨⟨Z601,Z3872,Z601,Z601⟩,Z1412,(R u41 Z2185 41),(R u63 Z3006 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3121 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z652,Z3914,Z652,Z652⟩,(R u25 Z1453 25),Z2239⟩,⟨⟨Z188,Z3337,Z188,Z188⟩,Z899,(R u63 Z1573 63),Z2364⟩,⟨⟨Z304,Z3528,Z304,Z304⟩,Z1103,(R u116 Z1864 116),(R u49 Z2531 49)⟩,⟨⟨Z499,Z3712,Z499,Z499⟩,(R u25 Z1291 25),Z2065,Z2791⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u63 Z3213 63) 64),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z695 u16 16),Z1508,Z2264⟩,⟨⟨(R u65 Z231 65),Z3417,(R u65 Z231 65),(R u65 Z231 65)⟩,Z942,(R (R Z1655 u80 80) u128 128),(R u63 Z2385 63)⟩,⟨⟨Z333,Z3568,Z333,Z333⟩,Z1148,(R Z1923 u97 97),(R u113 Z2613 113)⟩,⟨⟨(R Z536 u9 9),Z3769,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1341,(R u105 Z2101 105),Z2823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 (R u63 Z3272 63) 64),(R u65 Z127 65),(R u65 Z127 65)⟩,Z724,Z1530,(R u41 Z2295 41)⟩,⟨⟨Z261,Z3446,Z261,Z261⟩,(R (R Z1014 u24 24) u52 52),Z1751,Z2413⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3620,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1228,(R Z1973 u118 118),(R u116 Z2674 116)⟩,⟨⟨Z579,Z3849,Z579,Z579⟩,Z1392,(R u105 Z2148 105),Z2983⟩⟩,⟨⟨⟨Z159,Z3319,Z159,Z159⟩,Z767,Z1551,Z2338⟩,⟨⟨Z287,Z3496,Z287,Z287⟩,Z1056,Z1809,(R Z2482 u128 128)⟩,⟨⟨(R Z404 u80 80),Z3670,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1244,Z2019,(R Z2731 u118 118)⟩,⟨⟨(R Z616 u80 80),Z3881,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1426,(R u105 Z2198 105),(R (R Z3046 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3141,(R u1 Z36 1),(R u1 Z36 1)⟩,Z659,(R u89 Z1478 89),Z2243⟩,⟨⟨Z192,Z3341,Z192,Z192⟩,(R Z907 u17 17),Z1585,Z2368⟩,⟨⟨Z308,Z3536,Z308,Z308⟩,(R Z1118 u24 24),Z1874,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨(R Z507 u73 73),Z3741,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1314,Z2070,Z2797⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u63 Z3219 63) 64),(R u1 Z92 1),(R u1 Z92 1)⟩,Z704,Z1512,Z2268⟩,⟨⟨(R u65 Z238 65),Z3424,(R u65 Z238 65),(R u65 Z238 65)⟩,Z955,Z1712,(R u63 Z2390 63)⟩,⟨⟨Z341,Z3577,Z341,Z341⟩,(R Z1171 u24 24),Z1932,(R u116 Z2660 116)⟩,⟨⟨Z545,Z3776,Z545,Z545⟩,(R u25 Z1353 25),Z2117,(R Z2835 u127 127)⟩⟩,⟨⟨⟨Z141,(R u64 Z3276 64),Z141,Z141⟩,Z739,Z1537,(R u105 Z2308 105)⟩,⟨⟨Z265,Z3452,Z265,Z265⟩,Z1027,(R Z1763 u97 97),Z2426⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3647,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1232,Z1977,Z2681⟩,⟨⟨(R Z587 u16 16),Z3857,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1403,(R u105 Z2152 105),Z2988⟩⟩,⟨⟨⟨Z173,Z3323,Z173,Z173⟩,(R Z771 u80 80),(R u63 Z1557 63),Z2343⟩,⟨⟨Z291,Z3506,Z291,Z291⟩,Z1070,(R Z1840 u40 40),(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z471,Z3679,Z471,Z471⟩,Z1250,Z2026,Z2746⟩,⟨⟨Z621,Z3896,Z621,Z621⟩,Z1432,(R u105 Z2209 105),Z3068⟩⟩⟩,⟨⟨⟨⟨Z61,Z3177,Z61,Z61⟩,Z671,(R u89 Z1485 89),Z2256⟩,⟨⟨(R u1 Z211 1),Z3392,(R u1 Z211 1),(R u1 Z211 1)⟩,Z922,(R Z1605 u127 127),Z2372⟩,⟨⟨Z315,Z3542,Z315,Z315⟩,Z1129,(R Z1896 u33 33),(R u113 Z2558 113)⟩,⟨⟨Z517,Z3758,Z517,Z517⟩,(R u89 Z1318 89),Z2074,(R u63 Z2804 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3237 63),(R u1 Z104 1),(R u1 Z104 1)⟩,Z716,Z1517,Z2272⟩,⟨⟨Z250,Z3430,Z250,Z250⟩,(R Z986 u81 81),Z1727,Z2397⟩,⟨⟨Z347,Z3601,Z347,Z347⟩,Z1180,(R Z1948 u40 40),(R u116 Z2665 116)⟩,⟨⟨Z557,Z3826,Z557,Z557⟩,(R u89 Z1369 89),(R u41 Z2123 41),(R u116 Z2872 116)⟩⟩,⟨⟨⟨Z149,(R u64 Z3280 64),Z149,Z149⟩,(R Z747 u16 16),Z1541,(R u105 Z2315 105)⟩,⟨⟨Z276,Z3460,Z276,Z276⟩,(R u116 Z1035 116),Z1772,(R Z2434 u127 127)⟩,⟨⟨Z391,Z3653,Z391,Z391⟩,Z1236,(R Z1999 u40 40),(R u49 Z2700 49)⟩,⟨⟨Z594,Z3868,Z594,Z594⟩,Z1408,(R u41 Z2174 41),(R Z2994 u121 121)⟩⟩,⟨⟨⟨Z177,Z3327,Z177,Z177⟩,(R Z775 u80 80),Z1561,Z2347⟩,⟨⟨Z295,Z3512,Z295,Z295⟩,Z1078,(R u116 Z1847 116),(R u113 Z2506 113)⟩,⟨⟨Z477,Z3686,Z477,Z477⟩,(R u25 Z1261 25),Z2057,Z2750⟩,⟨⟨Z628,Z3902,Z628,Z628⟩,Z1438,Z2228,(R u116 Z3087 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3101 u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z646,Z3909,Z646,Z646⟩,Z1444,Z2234⟩,⟨⟨Z184,Z3333,Z184,Z184⟩,Z896,(R u63 Z1569 63),Z2358⟩,⟨⟨Z300,Z3522,Z300,Z300⟩,Z1095,(R u116 Z1858 116),(R u49 Z2527 49)⟩,⟨⟨Z496,Z3703,Z496,Z496⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2062,Z2787⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3207 u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,Z690,Z1500,Z2261⟩,⟨⟨(R u65 Z225 65),Z3399,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z934 u81 81),Z1637,Z2378⟩,⟨⟨Z330,Z3559,Z330,Z330⟩,(R Z1145 u118 118),Z1905,(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨Z529,Z3764,Z529,Z529⟩,(R u89 Z1323 89),(R u41 Z2086 41),Z2817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 (R u63 Z3269 63) 64),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z721 u80 80),Z1523,(R u41 Z2283 41)⟩,⟨⟨Z258,Z3439,Z258,Z258⟩,(R Z1010 u24 24),(R Z1737 u33 33),(R u63 Z2402 63)⟩,⟨⟨Z352,Z3615,Z352,Z352⟩,Z1198,Z1968,(R u116 Z2671 116)⟩,⟨⟨Z569,Z3832,Z569,Z569⟩,(R u89 Z1381 89),(R u105 Z2145 105),Z2961⟩⟩,⟨⟨⟨Z156,(R u64 Z3290 64),Z156,Z156⟩,Z763,Z1546,Z2331⟩,⟨⟨Z284,Z3488,Z284,Z284⟩,Z1046,Z1796,Z2463⟩,⟨⟨(R Z401 u80 80),Z3665,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1241,Z2016,(R u113 Z2724 113)⟩,⟨⟨(R Z612 u80 80),Z3874,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1413,(R u41 Z2186 41),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3130 u57 57),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z653,Z3915,Z653,Z653⟩,(R u25 Z1464 25),Z2240⟩,⟨⟨Z189,Z3338,Z189,Z189⟩,Z900,Z1581,Z2365⟩,⟨⟨Z305,Z3530,Z305,Z305⟩,Z1104,Z1866,(R u49 Z2532 49)⟩,⟨⟨Z500,Z3716,Z500,Z500⟩,(R u25 Z1293 25),Z2066,(R u63 Z2792 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u63 Z3214 63) 64),(R u65 Z71 65),(R u65 Z71 65)⟩,Z696,Z1509,Z2265⟩,⟨⟨(R u65 Z232 65),Z3418,(R u65 Z232 65),(R u65 Z232 65)⟩,Z943,(R (R Z1656 u80 80) u128 128),Z2386⟩,⟨⟨Z334,Z3569,Z334,Z334⟩,Z1159,Z1924,(R u113 Z2614 113)⟩,⟨⟨(R Z538 u9 9),Z3771,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1342 25),(R u105 Z2102 105),Z2829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u63 Z3273 63) 64),(R u65 Z128 65),(R u65 Z128 65)⟩,Z735,Z1534,Z2300⟩,⟨⟨Z262,Z3447,Z262,Z262⟩,(R (R Z1015 u24 24) u52 52),Z1753,Z2415⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3637,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1229,(R Z1974 u118 118),(R u116 Z2676 116)⟩,⟨⟨Z581,Z3852,Z581,Z581⟩,Z1394,(R u105 Z2149 105),Z2984⟩⟩,⟨⟨⟨Z160,Z3320,Z160,Z160⟩,Z768,Z1553,Z2339⟩,⟨⟨Z288,Z3500,Z288,Z288⟩,Z1058,(R Z1815 u97 97),(R (R Z2484 u80 80) u128 128)⟩,⟨⟨(R Z405 u80 80),Z3672,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1245,Z2023,Z2737⟩,⟨⟨(R Z617 u80 80),Z3887,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1427,(R u105 Z2200 105),(R (R Z3051 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3157 u121 121) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,Z660,(R u89 Z1479 89),Z2246⟩,⟨⟨Z193,Z3343,Z193,Z193⟩,(R Z908 u17 17),Z1587,Z2369⟩,⟨⟨Z309,Z3538,Z309,Z309⟩,(R Z1119 u24 24),Z1875,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨(R Z509 u73 73),Z3746,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u89 Z1315 89),Z2071,(R u63 Z2801 63)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 (R u63 Z3220 63) 64),(R u1 Z99 1),(R u1 Z99 1)⟩,Z705,Z1514,Z2269⟩,⟨⟨(R u65 Z239 65),Z3425,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z960 u17 17),Z1723,Z2391⟩,⟨⟨Z343,Z3591,Z343,Z343⟩,(R Z1172 u24 24),(R Z1945 u40 40),(R u116 Z2661 116)⟩,⟨⟨Z546,Z3783,Z546,Z546⟩,(R u25 Z1355 25),(R u41 Z2119 41),(R Z2839 u127 127)⟩⟩,⟨⟨⟨Z146,(R u64 Z3277 64),Z146,Z146⟩,Z742,Z1538,(R u105 Z2309 105)⟩,⟨⟨Z266,Z3454,Z266,Z266⟩,(R u116 Z1028 116),Z1765,(R Z2429 u127 127)⟩,⟨⟨Z385,Z3649,Z385,Z385⟩,Z1233,Z1988,(R u49 Z2682 49)⟩,⟨⟨(R Z590 u16 16),Z3860,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1404,(R u105 Z2153 105),Z2989⟩⟩,⟨⟨⟨Z174,Z3324,Z174,Z174⟩,(R Z772 u80 80),Z1558,Z2344⟩,⟨⟨Z292,Z3508,Z292,Z292⟩,Z1071,(R (R Z1841 u40 40) u52 52),(R u49 Z2490 49)⟩,⟨⟨Z472,Z3680,Z472,Z472⟩,Z1253,Z2027,Z2747⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,Z1433,(R u105 Z2212 105),(R Z3076 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3183,(R u65 Z62 65),(R u65 Z62 65)⟩,Z676,(R u89 Z1486 89),Z2257⟩,⟨⟨(R u1 Z212 1),Z3393,(R u1 Z212 1),(R u1 Z212 1)⟩,Z926,Z1606,Z2373⟩,⟨⟨Z319,Z3543,Z319,Z319⟩,Z1138,(R Z1897 u33 33),Z2575⟩,⟨⟨Z518,Z3759,Z518,Z518⟩,(R u89 Z1319 89),Z2075,(R u63 Z2805 63)⟩⟩,⟨⟨⟨Z113,(R u64 (R u63 Z3265 63) 64),Z113,Z113⟩,Z717,Z1518,Z2273⟩,⟨⟨Z251,Z3432,Z251,Z251⟩,(R Z988 u81 81),Z1728,(R u63 Z2398 63)⟩,⟨⟨Z348,Z3602,Z348,Z348⟩,Z1190,(R Z1950 u40 40),(R u116 Z2666 116)⟩,⟨⟨(R Z562 u73 73),Z3827,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1370 89),(R u41 Z2124 41),(R u116 Z2873 116)⟩⟩,⟨⟨⟨Z150,(R u64 Z3281 64),Z150,Z150⟩,(R Z748 u16 16),Z1542,(R u105 Z2319 105)⟩,⟨⟨Z277,Z3462,Z277,Z277⟩,Z1036,Z1775,Z2435⟩,⟨⟨Z392,Z3654,Z392,Z392⟩,Z1237,(R Z2000 u40 40),Z2705⟩,⟨⟨Z595,Z3869,Z595,Z595⟩,Z1409,(R u41 Z2181 41),(R Z2996 u121 121)⟩⟩,⟨⟨⟨Z178,Z3328,Z178,Z178⟩,Z776,(R u63 Z1562 63),Z2349⟩,⟨⟨Z296,Z3514,Z296,Z296⟩,Z1082,Z1848,(R u113 Z2507 113)⟩,⟨⟨Z478,Z3688,Z478,Z478⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2058,Z2751⟩,⟨⟨Z632,Z3903,Z632,Z632⟩,Z1439,Z2230,(R u116 Z3092 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3105,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z647,Z3910,Z647,Z647⟩,Z1447,Z2236⟩,⟨⟨Z185,Z3334,Z185,Z185⟩,Z897,(R u63 Z1571 63),Z2359⟩,⟨⟨Z302,Z3524,Z302,Z302⟩,Z1100,(R u116 Z1860 116),(R u49 Z2528 49)⟩,⟨⟨Z497,Z3704,Z497,Z497⟩,Z1288,Z2063,(R u63 Z2789 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3208 u118 118) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z692 u16 16),Z1502,Z2262⟩,⟨⟨(R u65 Z226 65),Z3412,(R u65 Z226 65),(R u65 Z226 65)⟩,Z936,Z1643,Z2380⟩,⟨⟨Z331,Z3560,Z331,Z331⟩,(R Z1146 u118 118),Z1907,(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨Z530,Z3765,Z530,Z530⟩,(R u89 Z1324 89),(R u41 Z2090 41),Z2819⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 (R u63 Z3270 63) 64),(R u65 Z125 65),(R u65 Z125 65)⟩,Z722,Z1528,(R u41 Z2287 41)⟩,⟨⟨Z259,Z3441,Z259,Z259⟩,(R (R Z1012 u24 24) u52 52),Z1749,Z2410⟩,⟨⟨Z353,Z3616,Z353,Z353⟩,Z1199,(R Z1971 u118 118),(R u116 Z2672 116)⟩,⟨⟨Z573,Z3842,Z573,Z573⟩,(R u89 Z1382 89),(R u105 Z2146 105),(R Z2968 u57 57)⟩⟩,⟨⟨⟨Z157,Z3317,Z157,Z157⟩,Z765,Z1547,Z2333⟩,⟨⟨Z285,Z3493,Z285,Z285⟩,Z1050,Z1797,Z2466⟩,⟨⟨Z402,Z3666,Z402,Z402⟩,Z1242,Z2017,(R u113 Z2725 113)⟩,⟨⟨(R Z613 u80 80),Z3875,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1414,Z2195,(R Z3023 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3139,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z654,Z1471,Z2241⟩,⟨⟨Z190,Z3339,Z190,Z190⟩,Z902,Z1582,Z2366⟩,⟨⟨Z306,Z3531,Z306,Z306⟩,Z1113,Z1871,(R Z2548 u52 52)⟩,⟨⟨Z501,Z3725,Z501,Z501⟩,(R u25 Z1294 25),Z2067,(R u63 Z2795 63)⟩⟩,⟨⟨⟨Z87,(R u64 (R u63 Z3216 63) 64),Z87,Z87⟩,(R Z697 u16 16),Z1510,Z2266⟩,⟨⟨(R u65 Z233 65),Z3420,(R u65 Z233 65),(R u65 Z233 65)⟩,Z944,(R (R Z1657 u80 80) u128 128),(R u63 Z2388 63)⟩,⟨⟨Z335,Z3572,Z335,Z335⟩,(R Z1169 u24 24),Z1929,(R u113 Z2616 113)⟩,⟨⟨Z543,Z3773,Z543,Z543⟩,(R u25 Z1343 25),(R u105 Z2106 105),Z2832⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 (R u63 Z3274 63) 64),(R u65 Z130 65),(R u65 Z130 65)⟩,Z736,Z1535,(R u105 Z2303 105)⟩,⟨⟨Z263,Z3449,Z263,Z263⟩,(R u116 Z1019 116),(R Z1761 u97 97),Z2417⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3641,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1230,(R Z1975 u118 118),(R u116 Z2677 116)⟩,⟨⟨Z585,Z3854,Z585,Z585⟩,Z1399,(R u105 Z2150 105),Z2985⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,Z769,Z1555,Z2340⟩,⟨⟨Z289,Z3503,Z289,Z289⟩,(R Z1067 u17 17),Z1818,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨Z459,Z3674,Z459,Z459⟩,Z1247,Z2024,Z2738⟩,⟨⟨Z618,Z3890,Z618,Z618⟩,Z1430,(R u105 Z2207 105),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3158,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z669 u73 73),(R u89 Z1480 89),Z2254⟩,⟨⟨Z194,Z3361,Z194,Z194⟩,Z920,Z1593,Z2370⟩,⟨⟨Z310,Z3539,Z310,Z310⟩,(R Z1121 u24 24),Z1880,(R u113 Z2556 113)⟩,⟨⟨(R Z510 u73 73),Z3747,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u89 Z1316 89),Z2072,(R u63 Z2802 63)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 (R u63 Z3221 63) 64),(R u1 Z102 1),(R u1 Z102 1)⟩,Z707,Z1515,Z2270⟩,⟨⟨Z244,Z3427,Z244,Z244⟩,(R Z962 u17 17),Z1724,(R u63 Z2392 63)⟩,⟨⟨Z344,Z3594,Z344,Z344⟩,(R Z1173 u24 24),(R Z1946 u40 40),(R u116 Z2662 116)⟩,⟨⟨Z547,Z3803,Z547,Z547⟩,Z1366,(R u41 Z2121 41),Z2840⟩⟩,⟨⟨⟨Z147,(R u64 Z3278 64),Z147,Z147⟩,(R Z745 u16 16),Z1539,(R u105 Z2313 105)⟩,⟨⟨Z267,Z3455,Z267,Z267⟩,(R u116 Z1031 116),Z1770,(R Z2432 u127 127)⟩,⟨⟨Z386,Z3651,Z386,Z386⟩,Z1234,Z1994,(R u49 Z2687 49)⟩,⟨⟨(R Z591 u16 16),Z3861,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1405,Z2169,Z2990⟩⟩,⟨⟨⟨Z175,Z3325,Z175,Z175⟩,(R Z773 u80 80),Z1559,Z2345⟩,⟨⟨Z293,Z3509,Z293,Z293⟩,Z1072,(R (R Z1843 u40 40) u52 52),(R u49 Z2491 49)⟩,⟨⟨Z474,Z3682,Z474,Z474⟩,(R u25 Z1256 25),Z2028,Z2748⟩,⟨⟨Z626,Z3898,Z626,Z626⟩,Z1436,Z2221,Z3081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3203,(R u65 Z63 65),(R u65 Z63 65)⟩,Z677,(R u89 Z1490 89),Z2258⟩,⟨⟨(R u1 Z213 1),Z3394,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z931 u81 81),(R u64 Z1619 64),Z2374⟩,⟨⟨Z320,Z3553,Z320,Z320⟩,Z1142,Z1899,(R u49 Z2590 49)⟩,⟨⟨Z519,Z3760,Z519,Z519⟩,(R u89 Z1320 89),Z2076,Z2806⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u63 Z3266 63) 64),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z718 u80 80),Z1519,Z2276⟩,⟨⟨Z255,Z3433,Z255,Z255⟩,Z989,Z1729,(R u63 Z2399 63)⟩,⟨⟨Z349,Z3603,Z349,Z349⟩,Z1195,Z1957,(R u116 Z2667 116)⟩,⟨⟨(R Z564 u73 73),Z3828,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1378 89),(R u41 Z2126 41),(R u116 Z2885 116)⟩⟩,⟨⟨⟨Z152,(R u64 Z3282 64),Z152,Z152⟩,(R Z749 u16 16),Z1543,(R u105 Z2320 105)⟩,⟨⟨Z281,Z3463,Z281,Z281⟩,Z1042,Z1784,(R u64 Z2447 64)⟩,⟨⟨Z395,Z3656,Z395,Z395⟩,Z1238,(R Z2001 u40 40),(R u113 Z2718 113)⟩,⟨⟨Z599,Z3870,Z599,Z599⟩,Z1410,(R u41 Z2183 41),(R Z2997 u121 121)⟩⟩,⟨⟨⟨Z179,Z3330,Z179,Z179⟩,Z883,(R u63 Z1563 63),Z2350⟩,⟨⟨Z297,Z3515,Z297,Z297⟩,Z1084,(R u116 Z1852 116),(R u113 Z2511 113)⟩,⟨⟨Z479,Z3697,Z479,Z479⟩,(R u89 Z1272 89),Z2059,Z2752⟩,⟨⟨Z633,Z3904,Z633,Z633⟩,Z1440,Z2231,(R u116 Z3093 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p652023 ok652023)
