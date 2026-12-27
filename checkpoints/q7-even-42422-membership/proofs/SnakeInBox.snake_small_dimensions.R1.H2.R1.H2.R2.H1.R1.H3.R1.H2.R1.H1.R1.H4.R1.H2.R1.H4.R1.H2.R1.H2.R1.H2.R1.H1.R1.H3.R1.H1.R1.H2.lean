import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s700452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8302034753247350751392) (lf 57349) (lf 57349)) (node (lf 48929945346069) (lf 140754468896988) (lf 48929945346069) (lf 48929945346069)) (node (lf 7449468943) (lf 3490135) (lf 7449468943) (lf 7449468943)) (lf 43435608825863)) (node (node (lf 40134925950981) (lf 1925227) (lf 40134925950981) (lf 40134925950981)) (node (lf 85837127663781805736280076) (lf 141304224686273) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16443154597) (lf 3187075) (lf 16443154597) (lf 16443154597)) (lf 59928551661581)) (node (node (lf 81000834017446539126980612) (lf 132507191861423) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 53330676293649) (lf 3408153) (lf 53330676293649) (lf 53330676293649)) (lf 9150418326558640242840) (lf 132505178579089)) (node (node (lf 1187857) (lf 66528440295481) (lf 1187857) (lf 1187857)) (node (lf 127005338443943) (lf 3359035) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372703) (lf 1663131))) (node (node (node (lf 2483200005) (lf 7047258181) (lf 2483200005) (lf 2483200005)) (node (lf 84122774184073) (lf 141304358985967) (lf 84122774184073) (lf 84122774184073)) (node (lf 1071961176664227982) (lf 3342691) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 57729259987013)) (node (node (lf 110511187370117) (lf 1126030764498567338) (lf 110511187370117) (lf 110511187370117)) (node (lf 17044242358287) (lf 3227907) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416639143) (lf 3408255) (lf 12416639143) (lf 12416639143)) (lf 1695823)) (node (node (lf 112711552835717) (lf 17181843694) (lf 112711552835717) (lf 112711552835717)) (node (lf 123708011454621) (lf 3359007) (lf 123708011454621) (lf 123708011454621)) (lf 12550758555) (lf 7852433477)) (node (node (lf 7674566190327676371080) (lf 136905641107641) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 89464347826474012186542088) (lf 3506497) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588483047582) (lf 15101304989))) (node (node (node (lf 1543577607) (lf 7986864231) (lf 1543577607) (lf 1543577607)) (node (lf 7969822190145161576584) (lf 70927023841377) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7583670289) (lf 3260781) (lf 7583670289) (lf 7583670289)) (lf 110514274869385)) (node (node (lf 5033517067) (lf 68726792233005) (lf 5033517067) (lf 5033517067)) (node (lf 87421577519247) (lf 3358983) (lf 87421577519247) (lf 87421577519247)) (node (lf 66524279136281) (lf 1835104) (lf 66524279136281) (lf 66524279136281)) (lf 122609573945547)) (node (node (lf 43432789811215) (lf 13724936101521842143284) (lf 43432789811215) (lf 43432789811215)) (node (lf 55528894275589) (lf 3522857) (lf 55528894275589) (lf 55528894275589)) (lf 33538661785629) (lf 66526963769431)) (node (node (lf 10182981046451145187332) (lf 140204713140411) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 10994736881380184383498) (lf 3424585) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 141300197744825) (lf 69825364418639))) (node (node (node (lf 11208417415) (lf 66527500755017) (lf 11208417415) (lf 11208417415)) (node (lf 10671579275) (lf 70926620958785) (lf 10671579275) (lf 10671579275)) (node (lf 1532087) (lf 3309941) (lf 1532087) (lf 1532087)) (lf 13893214411)) (node (node (lf 42332338626571) (lf 61030076637231) (lf 42332338626571) (lf 42332338626571)) (node (lf 53328528793629) (lf 3457297) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184567) (lf 8781650092016033906830)) (node (node (lf 96216999387271) (lf 69826975162455) (lf 96216999387271) (lf 96216999387271)) (node (lf 1026915284316102788) (lf 3162419) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823350956079) (lf 136904298930377)) (node (node (lf 30238650327047) (lf 68727329235005) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094009357) (lf 3457359) (lf 4094009357) (lf 4094009357)) (lf 55531042086981) (lf 12987084341976450695256)))) (node (node (node (node (lf 1106053) (lf 9445746396616225063072) (lf 1106053) (lf 1106053)) (node (lf 48932092846103) (lf 69827243728959) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015105904807) (lf 3375457) (lf 105015105904807) (lf 105015105904807)) (lf 47834057990151)) (node (node (lf 40134926082057) (lf 7315742763) (lf 40134926082057) (lf 40134926082057)) (node (lf 121506572230805) (lf 141303956119745) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228325431) (lf 3277179) (lf 4228325431) (lf 4228325431)) (lf 12249124504285601153036)) (node (node (lf 112709673787531) (lf 140203773452495) (lf 112709673787531) (lf 112709673787531)) (node (lf 123705863954589) (lf 3522841) (lf 123705863954589) (lf 123705863954589)) (lf 4228358203) (lf 132506252353681)) (node (node (lf 1140957193) (lf 66528305946681) (lf 1140957193) (lf 1140957193)) (node (lf 100617059360903) (lf 3244349) (lf 100617059360903) (lf 100617059360903)) (lf 140200686117023) (lf 53332555767885))) (node (node (node (lf 10000343173) (lf 7852564549) (lf 10000343173) (lf 10000343173)) (node (lf 119307280507017) (lf 140204578824383) (lf 119307280507017) (lf 119307280507017)) (node (lf 7583686701) (lf 3424615) (lf 7583686701) (lf 7583686701)) (lf 57729259986953)) (node (node (lf 110512261177481) (lf 68726792478797) (lf 110512261177481) (lf 110512261177481)) (node (lf 52228882915343) (lf 3293443) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292311) (lf 3539327) (lf 12819292311) (lf 12819292311)) (lf 52232104534031)) (node (node (lf 7527046280383705464964) (lf 17181843664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 123708011454609) (lf 3490079) (lf 123708011454609) (lf 123708011454609)) (lf 35738222026797) (lf 6376071255)) (node (node (lf 936836693155217544) (lf 1121531563521802424) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101716168319113) (lf 3195205) (lf 101716168319113) (lf 101716168319113)) (lf 4362592317) (lf 139103322218701))) (node (node (node (lf 4764852231) (lf 6912794663) (lf 4764852231) (lf 4764852231)) (node (lf 32437673631771) (lf 70927023808577) (lf 32437673631771) (lf 32437673631771)) (node (lf 7583834129) (lf 3309935) (lf 7583834129) (lf 7583834129)) (lf 7969930299079227113608)) (node (node (lf 11476770955) (lf 1957999) (lf 11476770955) (lf 11476770955)) (node (lf 122606218043535) (lf 3522827) (lf 122606218043535) (lf 122606218043535)) (node (lf 31339638497305) (lf 2080894) (lf 31339638497305) (lf 31339638497305)) (lf 131406606508239)) (node (node (lf 43433863536651) (lf 139104664461493) (lf 43433863536651) (lf 43433863536651)) (node (lf 10773348927599102173188) (lf 3326251) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 95507501207548606221221916) (lf 66526426882073)) (node (node (lf 86321931657349) (lf 140204578791611) (lf 86321931657349) (lf 86321931657349)) (node (lf 129204361732267) (lf 3260747) (lf 129204361732267) (lf 129204361732267)) (lf 140750441922744) (lf 15101321423))) (node (node (node (lf 1122313) (lf 62129454227529) (lf 1122313) (lf 1122313)) (node (lf 15944730714125) (lf 141304359002337) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639445) (lf 3252619) (lf 3825639445) (lf 3825639445)) (lf 15772278987)) (node (node (lf 15944059559941) (lf 69826438094895) (lf 15944059559941) (lf 15944059559941)) (node (lf 35736342749201) (lf 3195157) (lf 35736342749201) (lf 35736342749201)) (lf 106115288703145) (lf 114912858316945)) (node (node (lf 113811198713999) (lf 13798732086115580952630) (lf 113811198713999) (lf 113811198713999)) (node (lf 30239724216359) (lf 3309875) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 136354476007624)) (node (node (lf 10256632915856673923078) (lf 114852675792889672658288700) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 59926403915789) (lf 3195219) (lf 59926403915789) (lf 59926403915789)) (lf 11953940565910847266820) (lf 12987084341976450662432)))) (node (node (node (node (lf 1089541) (lf 194620672491620) (lf 1089541) (lf 1089541)) (node (lf 48932092846101) (lf 69826975227967) (lf 48932092846101) (lf 48932092846101)) (node (lf 131404458746027) (lf 3490145) (lf 131404458746027) (lf 131404458746027)) (lf 12027736550504854511622)) (node (node (lf 110510650499207) (lf 7181262891) (lf 110510650499207) (lf 110510650499207)) (node (lf 121506572181645) (lf 9482770506747171569856) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309031) (lf 3391869) (lf 4228309031) (lf 4228309031)) (lf 121510062301325)) (node (node (lf 86321394720901) (lf 9372026984762366017742) (lf 86321394720901) (lf 86321394720901)) (node (lf 106113677910161) (lf 3293467) (lf 106113677910161) (lf 106113677910161)) (lf 4228341787) (lf 8855446076609772716176)) (node (node (lf 88520417992841) (lf 113643749955258445950812216) (lf 88520417992841) (lf 88520417992841)) (node (lf 1035927981531652230) (lf 3211583) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 105015642808479) (lf 53332555702301))) (node (node (node (lf 11074117765) (lf 16443547813) (lf 11074117765) (lf 11074117765)) (node (lf 101715094446217) (lf 9445881521099734106302) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362461201) (lf 3211625) (lf 4362461201) (lf 4362461201)) (lf 57730333745161)) (node (node (lf 1138699) (lf 62129722662989) (lf 1138699) (lf 1138699)) (node (lf 52231030431767) (lf 3391749) (lf 52231030431767) (lf 52231030431767)) (node (lf 16577388695) (lf 1294366) (lf 16577388695) (lf 16577388695)) (lf 61028197523471)) (node (node (lf 1171471) (lf 68727597867061) (lf 1171471) (lf 1171471)) (node (lf 8265006124671624773776) (lf 3309861) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860077) (lf 7986733143)) (node (node (lf 46731190542357) (lf 69827377979499) (lf 46731190542357) (lf 46731190542357)) (node (lf 828755251310133384) (lf 3342661) (lf 828755251310133384) (lf 828755251310133384)) (lf 70922862583865) (lf 1135030266232406172))) (node (node (node (lf 79187223900077411688054791) (lf 16040911015) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1270046982769172490) (lf 70926889590897) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 11216124835161132335120) (lf 3457393) (lf 11216124835161132335120) (lf 11216124835161132335120)) (lf 972891882211803272)) (node (node (lf 13624270987) (lf 69826572574823) (lf 13624270987) (lf 13624270987)) (node (lf 8191210140627843104918) (lf 3260685) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524816023593) (lf 131406606491847)) (node (node (lf 43433863667727) (lf 138554908639412) (lf 43433863667727) (lf 43433863667727)) (node (lf 125905692598437) (lf 3506479) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 66526426865737)) (node (node (lf 98966516703364) (lf 68727732084845) (lf 98966516703364) (lf 98966516703364)) (node (lf 102816082649227) (lf 3391821) (lf 102816082649227) (lf 102816082649227)) (lf 140750441873568) (lf 123710025097375))) (node (node (node (lf 22541666164743) (lf 57731139051561) (lf 22541666164743) (lf 22541666164743)) (node (lf 51131384569883) (lf 141304358969537) (lf 51131384569883) (lf 51131384569883)) (node (lf 7852236853) (lf 3375481) (lf 7852236853) (lf 7852236853)) (lf 1679437)) (node (node (lf 42333143965709) (lf 140203907735787) (lf 42333143965709) (lf 42333143965709)) (node (lf 35736342732825) (lf 3326229) (lf 35736342732825) (lf 35736342732825)) (lf 136901614280873) (lf 132506252353743)) (node (node (lf 96217938911367) (lf 140204310323383) (lf 96217938911367) (lf 96217938911367)) (node (lf 56628540137479) (lf 3522869) (lf 56628540137479) (lf 56628540137479)) (lf 69823216607263) (lf 1827037)) (node (node (lf 100615985504407) (lf 141304224768221) (lf 100615985504407) (lf 100615985504407)) (node (lf 11611226276) (lf 3342675) (lf 11611226276) (lf 11611226276)) (lf 125907571875973) (lf 141302345474265)))) (node (node (node (node (lf 4630585349) (lf 15705358564) (lf 4630585349) (lf 4630585349)) (node (lf 84628054252200188107210772) (lf 115457138711704186634616894) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 855780147877691534) (lf 3195235) (lf 855780147877691534) (lf 855780147877691534)) (lf 127007486173319)) (node (node (lf 84122371432581) (lf 16040943787) (lf 84122371432581) (lf 84122371432581)) (node (lf 990879889489084556) (lf 3162371) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7986405415) (lf 3506557) (lf 7986405415) (lf 7986405415)) (lf 936861435992506508)) (node (node (lf 112710479126669) (lf 7584211049) (lf 112710479126669) (lf 112710479126669)) (node (lf 106113677893785) (lf 3440925) (lf 106113677893785) (lf 106113677893785)) (lf 94905178124558541550600218) (lf 5973385237)) (node (node (lf 114908697043081) (lf 136905775554777) (lf 114908697043081) (lf 114908697043081)) (node (lf 57728185999397) (lf 3375425) (lf 57728185999397) (lf 57728185999397)) (lf 7084410014100092207262) (lf 68725718556701))) (node (node (node (lf 13221798021) (lf 7449944167) (lf 13221798021) (lf 13221798021)) (node (lf 6789122479188201341064) (lf 9408965512754617893054) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3020234769) (lf 3457387) (lf 3020234769) (lf 3020234769)) (lf 12101532535098123534344)) (node (node (lf 1812062219) (lf 62129722466349) (lf 1812062219) (lf 1812062219)) (node (lf 86441664369572614550798350) (lf 3482023) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35737953558553) (lf 1572928) (lf 35737953558553) (lf 35737953558553)) (lf 12322920480632667160590)) (node (node (lf 17043571204103) (lf 68727329300565) (lf 17043571204103) (lf 17043571204103)) (node (lf 24741763391493) (lf 3260711) (lf 24741763391493) (lf 24741763391493)) (lf 68723839311925) (lf 7986667543)) (node (node (lf 29139004465157) (lf 1702428837122228282) (lf 29139004465157) (lf 29139004465157)) (node (lf 32438613270539) (lf 3293511) (lf 32438613270539) (lf 32438613270539)) (lf 4362543137) (lf 53332690001951))) (node (node (node (lf 13355786375) (lf 1108016365720617126) (lf 13355786375) (lf 13355786375)) (node (lf 102814874558603) (lf 70926889525313) (lf 102814874558603) (lf 102814874558603)) (node (lf 483383) (lf 3178869) (lf 483383) (lf 483383)) (lf 58829040082955)) (node (node (lf 7453250302387237781643) (lf 69826572574767) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1318945) (lf 3293455) (lf 1318945) (lf 1318945)) (lf 94300641436780481776877608) (lf 8191291231262545068174)) (node (node (lf 87420906365067) (lf 69827109511223) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517413499013) (lf 3244337) (lf 99517413499013) (lf 99517413499013)) (lf 35738356211759) (lf 53332287234073)) (node (node (lf 47830836387863) (lf 68727732019261) (lf 47830836387863) (lf 47830836387863)) (node (lf 1053944579064422538) (lf 3539277) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 42336097181701) (lf 17114587295))) (node (node (node (lf 22541129293829) (lf 66527500509225) (lf 22541129293829) (lf 22541129293829)) (node (lf 51131384569877) (lf 141304224751857) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416622757) (lf 3473785) (lf 12416622757) (lf 12416622757)) (lf 59929625469003)) (node (node (lf 42334217674757) (lf 132507192058063) (lf 42334217674757) (lf 42334217674757)) (node (lf 53330676293661) (lf 3277079) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184537) (lf 132505178579145)) (node (node (lf 6420178585566483398790) (lf 139654554501302) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 10847144912192706764806) (lf 3522871) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 106115691405487) (lf 1827019)) (node (node (lf 100066162565254) (lf 140754468946164) (lf 100066162565254) (lf 100066162565254)) (node (lf 1433647) (lf 3490133) (lf 1433647) (lf 1433647)) (lf 125358017388676) (lf 141302345441489))))) (node (node (node (node (node (lf 90117) (lf 9445746397716005191840) (lf 90117) (lf 90117)) (node (lf 31338296188951) (lf 2089087) (lf 31338296188951) (lf 31338296188951)) (node (lf 34637770711055) (lf 3539287) (lf 34637770711055) (lf 34637770711055)) (lf 56630687899719)) (node (node (lf 22541666230281) (lf 7449976939) (lf 22541666230281) (lf 22541666230281)) (node (lf 85837127663780156267462668) (lf 141304224555201) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16443154581) (lf 3195259) (lf 16443154581) (lf 16443154581)) (lf 12249124504285601153092)) (node (node (lf 81000834017453136196747268) (lf 140203773485263) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 88521357631641) (lf 3424537) (lf 88521357631641) (lf 88521357631641)) (lf 9150449853405433495704) (lf 132506252353737)) (node (node (lf 9346855575561) (lf 66528440164409) (lf 9346855575561) (lf 9346855575561)) (node (lf 100616656707719) (lf 3391803) (lf 100616656707719) (lf 100616656707719)) (lf 140200686117047) (lf 2056347))) (node (node (node (lf 4630683653) (lf 7047258149) (lf 4630683653) (lf 4630683653)) (node (lf 101715094462613) (lf 141304358887647) (lf 101715094462613) (lf 101715094462613)) (node (lf 3154485289) (lf 3391845) (lf 3154485289) (lf 3154485289)) (lf 40136939708425)) (node (node (lf 110512261111941) (lf 68727060930667) (lf 110512261111941) (lf 110512261111941)) (node (lf 34636696870935) (lf 3252619) (lf 34636696870935) (lf 34636696870935)) (node (lf 12416639127) (lf 3441023) (lf 12416639127) (lf 12416639127)) (lf 61028197556295)) (node (node (lf 112711552966797) (lf 16175186128) (lf 112711552966797) (lf 112711552966797)) (node (lf 106113677861009) (lf 3408159) (lf 106113677861009) (lf 106113677861009)) (lf 16845856939) (lf 5704818709)) (node (node (lf 936828446616682632) (lf 141303956054201) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716168335525) (lf 3522881) (lf 101716168335525) (lf 101716168335525)) (lf 9371806279240076607646) (lf 16980353229))) (node (node (node (lf 2617319431) (lf 7449927751) (lf 2617319431) (lf 2617319431)) (node (lf 7969822190145161560200) (lf 70927023841345) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362412049) (lf 3211631) (lf 4362412049) (lf 4362412049)) (lf 114912455598217)) (node (node (lf 80396297311661228071944203) (lf 110016824881924623630630956) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105014032031895) (lf 3383707) (lf 105014032031895) (lf 105014032031895)) (node (lf 35737953542185) (lf 1966192) (lf 35737953542185) (lf 35737953542185)) (lf 131405666967755)) (node (node (lf 43433863553039) (lf 139104933028069) (lf 43433863553039) (lf 43433863553039)) (node (lf 10773132750418941878276) (lf 3244331) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 68723570810925) (lf 53332287348761)) (node (node (lf 10182981059645553180693) (lf 16980599019) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 10994736881380318601226) (lf 3457353) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 141300197744801) (lf 52232641437727))) (node (node (node (lf 13355901063) (lf 66527500754985) (lf 13355901063) (lf 13355901063)) (node (lf 12550660251) (lf 70926084087873) (lf 12550660251) (lf 12550660251)) (node (lf 12483739828) (lf 3342709) (lf 12483739828) (lf 12483739828)) (lf 129206509478091)) (node (node (lf 24740957888523) (lf 69826438291535) (lf 24740957888523) (lf 24740957888523)) (node (lf 18144022437905) (lf 3490065) (lf 18144022437905) (lf 18144022437905)) (lf 101717107875993) (lf 114912858317001)) (node (node (lf 113809185431687) (lf 69826975162423) (lf 113809185431687) (lf 113809185431687)) (node (lf 1026919682362613892) (lf 3195187) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823350956063) (lf 123709622395033)) (node (node (lf 47830836371463) (lf 68726792364093) (lf 47830836371463) (lf 47830836371463)) (node (lf 7315365933) (lf 3490127) (lf 7315365933) (lf 7315365933)) (lf 46734412128261) (lf 12986944728738600517664)))) (node (node (node (node (lf 1138821) (lf 843877) (lf 1138821) (lf 1138821)) (node (lf 31338296188949) (lf 69827243663423) (lf 31338296188949) (lf 31338296188949)) (node (lf 96218744414351) (lf 3408225) (lf 96218744414351) (lf 96218744414351)) (lf 56630151012359)) (node (node (lf 79791760605869319544422404) (lf 8255299691) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 121506572230797) (lf 141303419248833) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825655847) (lf 3309947) (lf 3825655847) (lf 3825655847)) (lf 100344827939107644646129676)) (node (node (lf 95118293049483) (lf 140203773452463) (lf 95118293049483) (lf 95118293049483)) (node (lf 88521357598865) (lf 3162395) (lf 88521357598865) (lf 88521357598865)) (lf 4094124075) (lf 8855446076609906966728)) (node (node (lf 10035172900632860393480) (lf 66527500640313) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 127005875364007) (lf 3277117) (lf 127005875364007) (lf 127005875364007)) (lf 105015911243935) (lf 68725987057749))) (node (node (node (lf 11074084997) (lf 6778560549) (lf 11074084997) (lf 11074084997)) (node (lf 119309428007063) (lf 140204310388959) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362461225) (lf 3457383) (lf 4362461225) (lf 4362461225)) (lf 57730333745221)) (node (node (lf 110512261243017) (lf 68726792478765) (lf 110512261243017) (lf 110512261243017)) (node (lf 52231030431771) (lf 3318163) (lf 52231030431771) (lf 52231030431771)) (node (lf 16577454263) (lf 1179664) (lf 16577454263) (lf 16577454263)) (lf 61028197556239)) (node (node (lf 7527046286980976582794) (lf 2007157) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7084274890716363292816) (lf 3522847) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026781) (lf 5973401671)) (node (node (lf 1220629) (lf 1153058410315055288) (lf 1220629) (lf 1220629)) (node (lf 828755251310133384) (lf 3227973) (lf 828755251310133384) (lf 828755251310133384)) (lf 35738356260897) (lf 123709890863261))) (node (node (node (lf 2617434119) (lf 108203214782563847118569510) (lf 2617434119) (lf 2617434119)) (node (lf 32437539397643) (lf 70927023743073) (lf 32437539397643) (lf 32437539397643)) (node (lf 11215908652483279650832) (lf 3375473) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 936859236700815496)) (node (node (lf 13624254603) (lf 69826572574827) (lf 13624254603) (lf 13624254603)) (node (lf 122608365592727) (lf 3178765) (lf 122608365592727) (lf 122608365592727)) (lf 66524279119913) (lf 131405532717255)) (node (node (lf 25840603750407) (lf 138555110105316) (lf 25840603750407) (lf 25840603750407)) (node (lf 10773348927599370608644) (lf 3391789) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 95509714830349899919687724) (lf 53332287332425)) (node (node (lf 99516339658901) (lf 17114816699) (lf 99516339658901) (lf 99516339658901)) (node (lf 102815948431499) (lf 3293515) (lf 102815948431499) (lf 102815948431499)) (lf 1153027620231119008) (lf 17114603743))) (node (node (node (lf 13745036271623) (lf 62129454227497) (lf 13745036271623) (lf 13745036271623)) (node (lf 33537051025429) (lf 141304359002305) (lf 33537051025429) (lf 33537051025429)) (node (lf 7852204085) (lf 3277175) (lf 7852204085) (lf 7852204085)) (lf 13893197963)) (node (node (lf 24740152582149) (lf 110621361578709332567834670) (lf 24740152582149) (lf 24740152582149)) (node (lf 53328528793617) (lf 3227925) (lf 53328528793617) (lf 53328528793617)) (lf 106115288703129) (lf 123709085573321)) (node (node (lf 96217938911371) (lf 140204444672231) (lf 96217938911371) (lf 96217938911371)) (node (lf 56628003282983) (lf 3326259) (lf 56628003282983) (lf 56628003282983)) (lf 34638307647519) (lf 123159866572952)) (node (node (lf 10256777044238889312262) (lf 114852675792889672121417788) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 90673421238057828838834188) (lf 3227987) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 11953940565911115702276) (lf 12987084341976316444704)))) (node (node (node (node (lf 872488965) (lf 1892581) (lf 872488965) (lf 872488965)) (node (lf 48932092846089) (lf 69826438225983) (lf 48932092846089) (lf 48932092846089)) (node (lf 131403384971407) (lf 3514795) (lf 131403384971407) (lf 131403384971407)) (lf 127007486189767)) (node (node (lf 92919001325703) (lf 109412288176133265261412394) (lf 92919001325703) (lf 92919001325703)) (node (lf 720662262378037388) (lf 9482770506746634698944) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228309015) (lf 3416479) (lf 4228309015) (lf 4228309015)) (lf 121509793800333)) (node (node (lf 95117487743109) (lf 9372022478413690945710) (lf 95117487743109) (lf 95117487743109)) (node (lf 123705863954577) (lf 3326235) (lf 123705863954577) (lf 123705863954577)) (lf 8254906427) (lf 712789)) (node (node (lf 114908697059465) (lf 113643491687329514818043960) (lf 114908697059465) (lf 114908697059465)) (node (lf 1384489) (lf 3277119) (lf 1384489) (lf 1384489)) (lf 140200551833775) (lf 68725987057693))) (node (node (node (lf 13221601413) (lf 15369543845) (lf 13221601413) (lf 13221601413)) (node (lf 119309428007061) (lf 9445881521099733975230) (lf 119309428007061) (lf 119309428007061)) (node (lf 7583834159) (lf 3309929) (lf 7583834159) (lf 7583834159)) (lf 12101532535098123534404)) (node (node (lf 1006739467) (lf 62129722662957) (lf 1006739467) (lf 1006739467)) (node (lf 86440483642843358226989070) (lf 3416479) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9076653869361651826838) (lf 1376296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61029271330831)) (node (node (lf 17043571204107) (lf 66528306045013) (lf 17043571204107) (lf 17043571204107)) (node (lf 8265006124671624741008) (lf 3326245) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860061) (lf 6376054807)) (node (node (lf 29138736029701) (lf 69827377979451) (lf 29138736029701) (lf 29138736029701)) (node (lf 101166412513416) (lf 3211591) (lf 101166412513416) (lf 101166412513416)) (lf 4362592289) (lf 1826911))) (node (node (node (lf 9597689991) (lf 16577781959) (lf 9597689991) (lf 9597689991)) (node (lf 87421711769739) (lf 70926889590881) (lf 87421711769739) (lf 87421711769739)) (node (lf 11216124835160998084624) (lf 3482023) (lf 11216124835160998084624) (lf 11216124835160998084624)) (lf 1663051)) (node (node (lf 11476885643) (lf 62129856897103) (lf 11476885643) (lf 11476885643)) (node (lf 8191210140627843104910) (lf 3293453) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 66524816023577) (lf 122609439662223)) (node (node (lf 81604190059559036492267526) (lf 2023543) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 99517145063557) (lf 3522863) (lf 99517145063557) (lf 99517145063557)) (lf 35738356244527) (lf 48933972287513)) (node (node (lf 1237015) (lf 68727732084829) (lf 1237015) (lf 1237015)) (node (lf 129205167055019) (lf 3440973) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 140202833862815))) (node (node (node (lf 40133852209159) (lf 66528037642313) (lf 40133852209159) (lf 40133852209159)) (node (lf 18143888187405) (lf 141304358904033) (lf 18143888187405) (lf 18143888187405)) (node (lf 3557072917) (lf 3408249) (lf 3557072917) (lf 3557072917)) (lf 51132458688581)) (node (node (lf 42334217707533) (lf 132507192090831) (lf 42334217707533) (lf 42334217707533)) (node (lf 53328528777241) (lf 3162391) (lf 53328528777241) (lf 53328528777241)) (lf 136901614280857) (lf 123709085573265)) (node (node (lf 113810124955783) (lf 139654621749478) (lf 113810124955783) (lf 113810124955783)) (node (lf 10846928735012546469894) (lf 3408183) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 96111964126363120197550110) (lf 1810635)) (node (node (lf 100615985488007) (lf 139105067245789) (lf 100615985488007) (lf 100615985488007)) (node (lf 95119165653132) (lf 3391829) (lf 95119165653132) (lf 95119165653132)) (lf 125907840311429) (lf 141302345474257)))) (node (node (node (node (lf 1409392645) (lf 1876069) (lf 1409392645) (lf 1409392645)) (node (lf 84628054252196339615170568) (lf 115457138711704186097745982) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1071961176664260774) (lf 3228003) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 126457260597382)) (node (node (lf 92918464454789) (lf 16846250187) (lf 92918464454789) (lf 92918464454789)) (node (lf 990878240020267148) (lf 3187075) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7986405399) (lf 3539325) (lf 7986405399) (lf 7986405399)) (lf 990906280989769868)) (node (node (lf 112711552868493) (lf 7584194665) (lf 112711552868493) (lf 112711552868493)) (node (lf 123705863938201) (lf 3473693) (lf 123705863938201) (lf 123705863938201)) (lf 12819325099) (lf 6241820741)) (node (node (lf 114909770817677) (lf 136905775554745) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825541129) (lf 3408193) (lf 3825541129) (lf 3825541129)) (lf 9371810785588751548590) (lf 68725718491165))) (node (node (node (lf 7231862348606289805445) (lf 7986815079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7969714099905612644488) (lf 2105473) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7583670313) (lf 3506539) (lf 7583670313) (lf 7583670313)) (lf 12101532535098123517960)) (node (node (lf 5033287691) (lf 68726792429645) (lf 5033287691) (lf 5033287691)) (node (lf 86441664369572614550765582) (lf 3514795) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 66524816023607) (lf 1638472) (lf 66524816023607) (lf 66524816023607)) (lf 12322920488879339945998)) (node (node (lf 25839664226311) (lf 68727329300533) (lf 25839664226311) (lf 25839664226311)) (node (lf 55528894308389) (lf 3309863) (lf 55528894308389) (lf 55528894308389)) (lf 35738221912093) (lf 103367511432038939215052822)) (node (node (lf 46731190509573) (lf 1702429936633856058) (lf 46731190509573) (lf 46731190509573)) (node (lf 10994520702001000833034) (lf 3342663) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 8657575993) (lf 69825498701903))) (node (node (node (lf 10134610055) (lf 66528037642343) (lf 10134610055) (lf 10134610055)) (node (lf 10537361547) (lf 70926889394241) (lf 10537361547) (lf 10537361547)) (node (lf 168229171806260) (lf 3195253) (lf 168229171806260) (lf 168229171806260)) (lf 58829174300683)) (node (node (lf 1155085) (lf 62129856700463) (lf 1155085) (lf 1155085)) (node (lf 18144022470681) (lf 3375377) (lf 18144022470681) (lf 18144022470681)) (lf 94300641405253634983526424) (lf 8781587041621250719886)) (node (node (lf 96216999387275) (lf 66528440279127) (lf 96216999387275) (lf 96216999387275)) (node (lf 125906229502117) (lf 3260721) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 66526963769369)) (node (node (lf 30238247673863) (lf 68727731888189) (lf 30238247673863) (lf 30238247673863)) (node (lf 1417261) (lf 3359055) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 140202699514015))) (node (node (node (lf 40133315338245) (lf 108807751488355205487820840) (lf 40133315338245) (lf 40133315338245)) (node (lf 85835946946058649289785356) (lf 141304224751841) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12416622741) (lf 3506553) (lf 12416622741) (lf 12416622741)) (lf 51132458688525)) (node (node (lf 42334217805837) (lf 132507192058031) (lf 42334217805837) (lf 42334217805837)) (node (lf 35736342700049) (lf 3293463) (lf 35736342700049) (lf 35736342700049)) (lf 136901614182553) (lf 114912724066449)) (node (node (lf 7600770206283894702214) (lf 2039929) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 10847144912193109417990) (lf 3178809) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 106115691405471) (lf 2056415)) (node (node (lf 1253401) (lf 1153060609606975708) (lf 1253401) (lf 1253401)) (node (lf 7449468967) (lf 3359063) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 123709622460577))))) (node (node (node (node (node (lf 90119) (lf 9445746397716005126304) (lf 90119) (lf 90119)) (node (lf 31337759301641) (lf 69827243729007) (lf 31337759301641) (lf 31337759301641)) (node (lf 61026049777679) (lf 3211609) (lf 61026049777679) (lf 61026049777679)) (lf 56629748359175)) (node (node (lf 40133852274697) (lf 8255283307) (lf 40133852274697) (lf 40133852274697)) (node (lf 85837127663781805736230924) (lf 141303956250849) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1098979476296204436) (lf 3219847) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 12249052438445024641036)) (node (node (lf 86321394720907) (lf 140203773485231) (lf 86321394720907) (lf 86321394720907)) (node (lf 88521357631633) (lf 3473689) (lf 88521357631633) (lf 88521357631633)) (lf 9150449853405299277976) (lf 123709085524113)) (node (node (lf 1140973581) (lf 66528306077785) (lf 1140973581) (lf 1140973581)) (node (lf 127005875314855) (lf 3506491) (lf 127005875314855) (lf 127005875314855)) (lf 106115691307167) (lf 1126021967398912154))) (node (node (node (lf 78582687194285503361908741) (lf 7852630117) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 119307280507029) (lf 141304358756543) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362461229) (lf 3424613) (lf 4362461229) (lf 4362461229)) (lf 57730333745223)) (node (node (lf 92919001391241) (lf 62129722712141) (lf 92919001391241) (lf 92919001391241)) (node (lf 52228882915351) (lf 3260675) (lf 52228882915351) (lf 52228882915351)) (node (lf 16577405111) (lf 3473791) (lf 16577405111) (lf 16577405111)) (lf 43435743043599)) (node (node (lf 6346382602072256233604) (lf 140753663541456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 123705863905425) (lf 3440927) (lf 123705863905425) (lf 123705863905425)) (lf 16845856923) (lf 7852433429)) (node (node (lf 936836693155233932) (lf 1153058410315284696) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 92919941079177) (lf 3547567) (lf 92919941079177) (lf 92919941079177)) (lf 1581121) (lf 14832738461))) (node (node (node (lf 4764803079) (lf 7449927719) (lf 4764803079) (lf 4764803079)) (node (lf 1269787) (lf 70927023808625) (lf 1269787) (lf 1269787)) (node (lf 7583834153) (lf 3244399) (lf 7583834153) (lf 7583834153)) (lf 119311039013001)) (node (node (lf 9597722763) (lf 110016382146554406048989228) (lf 9597722763) (lf 9597722763)) (node (lf 105014032031887) (lf 3424519) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953542169) (lf 2031736) (lf 35737953542169) (lf 35737953542169)) (lf 131405666967751)) (node (node (lf 25840603750411) (lf 139104933028021) (lf 25840603750411) (lf 25840603750411)) (node (lf 10773348927599370633253) (lf 3260715) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 68723570810909) (lf 66526426882121)) (node (node (lf 10182981059645284720644) (lf 139105067163835) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 102816082665643) (lf 3539273) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695649) (lf 69825364418591))) (node (node (node (lf 13356032135) (lf 57731273269289) (lf 13356032135) (lf 13356032135)) (node (lf 12550627467) (lf 141304359002361) (lf 12550627467) (lf 12550627467)) (node (lf 1482805) (lf 3211639) (lf 1482805) (lf 1482805)) (lf 113813212455051)) (node (node (lf 42333143932939) (lf 69826438291503) (lf 42333143932939) (lf 42333143932939)) (node (lf 35736342749209) (lf 3522833) (lf 35736342749209) (lf 35736342749209)) (lf 136901614297257) (lf 123709085573325)) (node (node (lf 96217938927759) (lf 69826975031351) (lf 96217938927759) (lf 96217938927759)) (node (lf 1026919682631049348) (lf 3227955) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 34638576082975) (lf 136904298930329)) (node (node (lf 47832447049751) (lf 114852675792889672658419804) (lf 47832447049751) (lf 47832447049751)) (node (lf 7315234829) (lf 3539279) (lf 7315234829) (lf 7315234829)) (lf 55530505150469) (lf 106390194929471084095537184)))) (node (node (node (node (lf 1138823) (lf 876645) (lf 1138823) (lf 1138823)) (node (lf 31337759285257) (lf 69827243532351) (lf 31337759285257) (lf 31337759285257)) (node (lf 131403384971431) (lf 3440993) (lf 131403384971431) (lf 131403384971431)) (lf 12027736546106405347334)) (node (node (lf 84122371432583) (lf 7449960523) (lf 84122371432583) (lf 84122371432583)) (node (lf 121506840682645) (lf 9482770506747171700960) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825655831) (lf 3342715) (lf 3825655831) (lf 3825655831)) (lf 12249124504285601103884)) (node (node (lf 112710479093899) (lf 131407143362735) (lf 112710479093899) (lf 112710479093899)) (node (lf 106113677910169) (lf 3244315) (lf 106113677910169) (lf 106113677910169)) (lf 4094124059) (lf 8265082710607389065360)) (node (node (lf 88520417992845) (lf 113643749955258445950943320) (lf 88520417992845) (lf 88520417992845)) (node (lf 127005338427527) (lf 3309885) (lf 127005338427527) (lf 127005338427527)) (lf 140200551866543) (lf 53332555767837))) (node (node (node (lf 13221568645) (lf 107598678076773038304034852) (lf 13221568645) (lf 13221568645)) (node (lf 88520954912905) (lf 140204310388927) (lf 88520954912905) (lf 88520954912905)) (node (lf 3154452497) (lf 3539303) (lf 3154452497) (lf 3154452497)) (lf 48933166948361)) (node (node (lf 7379382255801213173892) (lf 59930564993069) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34636696838159) (lf 3326211) (lf 34636696838159) (lf 34636696838159)) (node (lf 12282290327) (lf 1245208) (lf 12282290327) (lf 12282290327)) (lf 61029271330887)) (node (node (lf 7527046286980775231620) (lf 68727597867109) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8264866511433774596240) (lf 3178789) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311931) (lf 7986683991)) (node (node (lf 15944596496389) (lf 1153058410180837560) (lf 15944596496389) (lf 15944596496389)) (node (lf 101166412513444) (lf 3260741) (lf 101166412513444) (lf 101166412513444)) (lf 4362592313) (lf 139103322218653))) (node (node (node (lf 4764917767) (lf 16577847527) (lf 4764917767) (lf 4764917767)) (node (lf 32437673615371) (lf 70927023743041) (lf 32437673615371) (lf 32437673615371)) (node (lf 11216124835161132335144) (lf 3408241) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 972888033719779464)) (node (node (lf 10403045515) (lf 62129856929871) (lf 10403045515) (lf 10403045515)) (node (lf 7010483411371519295630) (lf 3195149) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 66524279119897) (lf 113813078204559)) (node (node (lf 43432789794823) (lf 138555110105268) (lf 43432789794823) (lf 43432789794823)) (node (lf 99517413531813) (lf 3522861) (lf 99517413531813) (lf 99517413531813)) (lf 95509714830349899919622172) (lf 66526963769429)) (node (node (lf 99516071190661) (lf 16846250171) (lf 99516071190661) (lf 99516071190661)) (node (lf 129205167038635) (lf 3342667) (lf 129205167038635) (lf 129205167038635)) (lf 140750441922720) (lf 15101321375))) (node (node (node (lf 22541129293831) (lf 66527500738633) (lf 22541129293831) (lf 22541129293831)) (node (lf 51129237069845) (lf 141304358969585) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074917) (lf 3309943) (lf 4094074917) (lf 4094074917)) (lf 15772246155)) (node (node (lf 42332338626565) (lf 110620845065368920025317422) (lf 42332338626565) (lf 42332338626565)) (node (lf 53330676293663) (lf 3277077) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184565) (lf 132505178595529)) (node (node (lf 113810124955787) (lf 140204444672183) (lf 113810124955787) (lf 113810124955787)) (node (lf 56628540153895) (lf 3391797) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 136354476007576)) (node (node (lf 10256777044239291965446) (lf 114852565098911132447113276) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 95119232770189) (lf 3277139) (lf 95119232770189) (lf 95119232770189)) (lf 125907840344261) (lf 141302345490649)))) (node (node (node (node (lf 1409359877) (lf 1925349) (lf 1409359877) (lf 1409359877)) (node (lf 84626873552489231146975240) (lf 115457138711704186634747998) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 131404458746023) (lf 3539297) (lf 131404458746023) (lf 131404458746023)) (lf 113812943986823)) (node (node (lf 110511187370119) (lf 16846282987) (lf 110511187370119) (lf 110511187370119)) (node (lf 8117288054694580748428) (lf 9482770504547611443392) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7986470967) (lf 3441021) (lf 7986470967) (lf 7986470967)) (lf 990906280989769924)) (node (node (lf 112709673787525) (lf 1974385) (lf 112709673787525) (lf 112709673787525)) (node (lf 123708011454623) (lf 3375389) (lf 123708011454623) (lf 123708011454623)) (lf 3959775259) (lf 22683500628)) (node (node (lf 114909770817679) (lf 113643749955258445145505848) (lf 114909770817679) (lf 114909770817679)) (node (lf 2751782921) (lf 3326271) (lf 2751782921) (lf 2751782921)) (lf 140200551833759) (lf 68725718556749))) (node (node (node (lf 11074183301) (lf 134155788124324) (lf 11074183301) (lf 11074183301)) (node (lf 119307817394313) (lf 9445881521099197104318) (lf 119307817394313) (lf 119307817394313)) (node (lf 7583686673) (lf 3359083) (lf 7583686673) (lf 7583686673)) (lf 12101460469257547055112)) (node (node (lf 1812045835) (lf 68727060930637) (lf 1812045835) (lf 1812045835)) (node (lf 86441664234464075638292494) (lf 3449251) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515577) (lf 1409068) (lf 1515577) (lf 1515577)) (lf 12322920488879339946054)) (node (node (lf 25839664226315) (lf 66528306044981) (lf 25839664226315) (lf 25839664226315)) (node (lf 8265006124671490523280) (lf 3162407) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738221977645) (lf 7986667591)) (node (node (lf 46730922074117) (lf 68727732002875) (lf 46730922074117) (lf 46730922074117)) (node (lf 101166412497032) (lf 3227975) (lf 101166412497032) (lf 101166412497032)) (lf 4362575929) (lf 53332690001999))) (node (node (node (lf 10134560903) (lf 16577781927) (lf 10134560903) (lf 10134560903)) (node (lf 102815008792731) (lf 70926889590849) (lf 102815008792731) (lf 102815008792731)) (node (lf 450613) (lf 3506545) (lf 450613) (lf 450613)) (lf 58829174317131)) (node (node (lf 13624369291) (lf 62129856897071) (lf 13624369291) (lf 13624369291)) (node (lf 8191210140627843072142) (lf 3211535) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 66524279021593) (lf 131405532684431)) (node (node (lf 81605370723237347941498886) (lf 69827109511271) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 125906229469349) (lf 3178801) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 66526426865689)) (node (node (lf 17044108140551) (lf 68727732084797) (lf 17044108140551) (lf 17044108140551)) (node (lf 129204361715851) (lf 3457357) (lf 129204361715851) (lf 129204361715851)) (lf 46734412161093) (lf 17114587343))) (node (node (node (lf 40134925950983) (lf 66528037642281) (lf 40134925950983) (lf 40134925950983)) (node (lf 33537050976269) (lf 141304358904001) (lf 33537050976269) (lf 33537050976269)) (node (lf 7852171285) (lf 3424633) (lf 7852171285) (lf 7852171285)) (lf 59928551710789)) (node (node (lf 24740957888517) (lf 132507192090799) (lf 24740957888517) (lf 24740957888517)) (node (lf 35736342732817) (lf 3211543) (lf 35736342732817) (lf 35736342732817)) (lf 106115288604825) (lf 132505178595473)) (node (node (lf 113811198697607) (lf 139654621749430) (lf 113811198697607) (lf 113811198697607)) (node (lf 10847144912193109426215) (lf 3424567) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 96114251527134608856891438) (lf 2056413)) (node (node (lf 100066162573463) (lf 141304224719069) (lf 100066162573463) (lf 100066162573463)) (node (lf 11611226252) (lf 3424597) (lf 11611226252) (lf 11611226252)) (lf 112163609419908) (lf 123709890896033)))) (node (node (node (node (lf 2483134469) (lf 7315726437) (lf 2483134469) (lf 2483134469)) (node (lf 84628054252200188107210760) (lf 115457138711701987074490430) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1071952929991475342) (lf 3260771) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 126457663250566)) (node (node (lf 110510650499205) (lf 16846250155) (lf 110510650499205) (lf 110510650499205)) (node (lf 990879889489035404) (lf 3195139) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 93696104730989123407757334) (lf 3359103) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 990904631520952460)) (node (node (lf 95118293049477) (lf 13577380161132323242088) (lf 95118293049477) (lf 95118293049477)) (node (lf 106113677893777) (lf 3490077) (lf 106113677893777) (lf 106113677893777)) (lf 12819325083) (lf 7852499029)) (node (node (lf 114909770817673) (lf 136905775325369) (lf 114909770817673) (lf 114909770817673)) (node (lf 7046897705) (lf 3440961) (lf 7046897705) (lf 7046897705)) (lf 9371810785588751548574) (lf 15101305037))) (node (node (node (lf 1105927) (lf 7047274567) (lf 1105927) (lf 1105927)) (node (lf 7969822190145161576596) (lf 70927023841401) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362444817) (lf 3178861) (lf 4362444817) (lf 4362444817)) (lf 114912455614661)) (node (node (lf 2885902347) (lf 68726792429613) (lf 2885902347) (lf 2885902347)) (node (lf 86441664369572064459407374) (lf 3522821) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 1671244) (lf 31339772715033) (lf 31339772715033)) (lf 12322920488879339913230)) (node (node (lf 43431850270727) (lf 64328208916533) (lf 43431850270727) (lf 43431850270727)) (node (lf 29140078338053) (lf 3326247) (lf 29140078338053) (lf 29140078338053)) (lf 68723839311917) (lf 1777753)) (node (node (lf 46732801187861) (lf 140204713140459) (lf 46732801187861) (lf 46732801187861)) (node (lf 10994736881380318609451) (lf 3375433) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 96718788228421268288241696) (lf 53332689936415))) (node (node (node (lf 11208351879) (lf 62129454243913) (lf 11208351879) (lf 11208351879)) (node (lf 12550643867) (lf 70926621089889) (lf 12550643867) (lf 12550643867)) (node (lf 1499317) (lf 3228021) (lf 1499317) (lf 1499317)) (lf 1486246156249423882)) (node (node (lf 15944059559947) (lf 69826438324303) (lf 15944059559947) (lf 15944059559947)) (node (lf 18144022470673) (lf 3408145) (lf 18144022470673) (lf 18144022470673)) (lf 106115288719529) (lf 8781650092566125297806)) (node (node (lf 113809185431691) (lf 66528440279095) (lf 113809185431691) (lf 113809185431691)) (node (lf 125905692565637) (lf 3309873) (lf 125905692565637) (lf 125905692565637)) (lf 69823350956087) (lf 66526426767385)) (node (node (lf 47830433718279) (lf 68727329366109) (lf 47830433718279) (lf 47830433718279)) (node (lf 4094009387) (lf 3408207) (lf 4094009387) (lf 4094009387)) (lf 46734143692805) (lf 1144037465621381278))) (node (node (node (lf 22541666164741) (lf 108807456308923179341512744) (lf 22541666164741) (lf 22541666164741)) (node (lf 85837127537679366701088780) (lf 141304224751809) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16443187381) (lf 3539321) (lf 16443187381) (lf 16443187381)) (lf 59928551710733)) (node (node (lf 80999653353768227677749252) (lf 140203907735759) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 53328528744465) (lf 3326231) (lf 53328528744465) (lf 53328528744465)) (lf 7084382990303170461848) (lf 132506252353741)) (node (node (lf 7600842271574581174410) (lf 66528440393833) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 100617059377319) (lf 3211577) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117051) (lf 1826971)) (node (node (lf 13745439023113) (lf 140754468946140) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243471) (lf 3408215) (lf 4228243471) (lf 4228243471)) (lf 47834058006599) (lf 141302345441441))))) (node (node (node (node (node (lf 141837671120900) (lf 9445746397715736690848) (lf 141837671120900) (lf 141837671120900)) (node (lf 48929945346057) (lf 69827243728991) (lf 48929945346057) (lf 48929945346057)) (node (lf 91277957943849737030778894) (lf 3318163) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 56630687948871)) (node (node (lf 40134926016521) (lf 7315742795) (lf 40134926016521) (lf 40134926016521)) (node (lf 121506840682651) (lf 141303956250817) (lf 121506840682651) (lf 121506840682651)) (node (lf 1499191) (lf 3244411) (lf 1499191) (lf 1499191)) (lf 12249124496039062568972)) (node (node (lf 95117487743115) (lf 131407411798191) (lf 95117487743115) (lf 95117487743115)) (node (lf 106113677910173) (lf 3490073) (lf 106113677910173) (lf 106113677910173)) (lf 1531963) (lf 132505178546321)) (node (node (lf 1140973577) (lf 66528306077753) (lf 1140973577) (lf 1140973577)) (node (lf 127004935774343) (lf 3178813) (lf 127004935774343) (lf 127004935774343)) (lf 140200686117039) (lf 1810525))) (node (node (node (lf 9463472261) (lf 7315693637) (lf 9463472261) (lf 9463472261)) (node (lf 101715094462601) (lf 140204578889967) (lf 101715094462601) (lf 101715094462601)) (node (lf 3154485265) (lf 3359079) (lf 3154485265) (lf 3154485265)) (lf 48933166964745)) (node (node (lf 110511187435657) (lf 62129722712109) (lf 110511187435657) (lf 110511187435657)) (node (lf 34636696870927) (lf 3285391) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292327) (lf 3506559) (lf 12819292327) (lf 12819292327)) (lf 61029271330891)) (node (node (lf 7526974222789667537028) (lf 140753663541456) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 123708011454617) (lf 3473695) (lf 123708011454617) (lf 123708011454617)) (lf 1126004372998013082) (lf 102762974726248130400518164)) (node (node (lf 936836693155233928) (lf 1153058410315284664) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101716168335497) (lf 3178821) (lf 101716168335497) (lf 101716168335497)) (lf 35738356260921) (lf 16980353181))) (node (node (node (lf 1543626759) (lf 7986798663) (lf 1543626759) (lf 1543626759)) (node (lf 17044376608779) (lf 70927023808609) (lf 17044376608779) (lf 17044376608779)) (node (lf 7583637521) (lf 3285391) (lf 7583637521) (lf 7583637521)) (lf 972891882211819716)) (node (node (lf 10403029131) (lf 110016824868412175078228012) (lf 10403029131) (lf 10403029131)) (node (lf 105014031999119) (lf 3178761) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524816023605) (lf 2064508) (lf 66524816023605) (lf 66524816023605)) (lf 114912858267791)) (node (node (lf 43432789794827) (lf 136905641205941) (lf 43432789794827) (lf 43432789794827)) (node (lf 10773348923201055662084) (lf 3309867) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 68723570745373) (lf 48934106505241)) (node (node (lf 10182981059645553156100) (lf 16980598971) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 96218878664843) (lf 3244363) (lf 96218878664843) (lf 96218878664843)) (lf 106115624272032) (lf 69825364353055))) (node (node (node (lf 7305658333200028598407) (lf 66528037642341) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1286173) (lf 141304359002353) (lf 1286173) (lf 1286173)) (node (lf 4094107701) (lf 3228023) (lf 4094107701) (lf 4094107701)) (lf 15772262603)) (node (node (lf 42334217674763) (lf 61029808201775) (lf 42334217674763) (lf 42334217674763)) (node (lf 53328528793625) (lf 3178773) (lf 53328528793625) (lf 53328528793625)) (lf 136901614297241) (lf 132505178595533)) (node (node (lf 113810124972175) (lf 13798705064517816729654) (lf 113810124972175) (lf 113810124972175)) (node (lf 1368103) (lf 3277107) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 136903761928345)) (node (node (lf 47832446984199) (lf 114852675792889672658419772) (lf 47832446984199) (lf 47832446984199)) (node (lf 33538124849165) (lf 3162451) (lf 33538124849165) (lf 33538124849165)) (lf 55531042021381) (lf 12987084341976450695200)))) (node (node (node (node (lf 9262121092) (lf 876647) (lf 9262121092) (lf 9262121092)) (node (lf 48929945329673) (lf 69826975227999) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015105904783) (lf 3473761) (lf 105015105904783) (lf 105015105904783)) (lf 12027736550504451858438)) (node (node (lf 92918464454791) (lf 8255266891) (lf 92918464454791) (lf 92918464454791)) (node (lf 121506840682637) (lf 9482770506747171700928) (lf 121506840682637) (lf 121506840682637)) (node (lf 7986421815) (lf 3375485) (lf 7986421815) (lf 7986421815)) (lf 114912724033677)) (node (node (lf 112711552835723) (lf 140203773255855) (lf 112711552835723) (lf 112711552835723)) (node (lf 123705863954585) (lf 3277083) (lf 123705863954585) (lf 123705863954585)) (lf 8254890043) (lf 8855446076609906966672)) (node (node (lf 114908697059469) (lf 113643749955258445950943288) (lf 114908697059469) (lf 114908697059469)) (node (lf 1035927981128999046) (lf 3326269) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 140200551866527) (lf 68725987057741))) (node (node (node (lf 10000375941) (lf 16443547845) (lf 10000375941) (lf 10000375941)) (node (lf 101715631349909) (lf 9445881521099734106334) (lf 101715631349909) (lf 101715631349909)) (node (lf 7583686697) (lf 3178857) (lf 7583686697) (lf 7583686697)) (lf 57729259970569)) (node (node (lf 7379454317793297612932) (lf 68727060930661) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 52228882882575) (lf 3350935) (lf 52228882882575) (lf 52228882882575)) (node (lf 16577388711) (lf 1277980) (lf 16577388711) (lf 16577388711)) (lf 52232104501263)) (node (node (lf 7527046286980976582788) (lf 68727597867093) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8265006124671624773784) (lf 3260709) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 33539064438813) (lf 5973401623)) (node (node (lf 29139004497941) (lf 2056315) (lf 29139004497941) (lf 29139004497941)) (node (lf 92919873962120) (lf 3293509) (lf 92919873962120) (lf 92919873962120)) (lf 35738356228129) (lf 139103053652125))) (node (node (node (lf 4765048839) (lf 16040911047) (lf 4765048839) (lf 4765048839)) (node (lf 1270046982634954762) (lf 70927023611969) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 11216124825265393434640) (lf 3441009) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 972891882211819656)) (node (node (lf 11476787339) (lf 62129856929839) (lf 11476787339) (lf 11476787339)) (node (lf 8191075032088930599054) (lf 3244301) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35737953443865) (lf 131405532717199)) (node (node (lf 43433863536647) (lf 136355885383860) (lf 43433863536647) (lf 43433863536647)) (node (lf 95119098552453) (lf 3359023) (lf 95119098552453) (lf 95119098552453)) (lf 95509714816837451367415836) (lf 53332287332377)) (node (node (lf 98966248267908) (lf 2072701) (lf 98966248267908) (lf 98966248267908)) (node (lf 129204227498123) (lf 3375437) (lf 129204227498123) (lf 129204227498123)) (lf 1153027620231119008) (lf 140202833862863))) (node (node (node (lf 40133315338247) (lf 66527500738601) (lf 40133315338247) (lf 40133315338247)) (node (lf 33537051025421) (lf 141304358969569) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074901) (lf 3342711) (lf 4094074901) (lf 4094074901)) (lf 1053955576194228362)) (node (node (lf 24740957921293) (lf 110621361574202983892762670) (lf 24740957921293) (lf 24740957921293)) (node (lf 18143888220177) (lf 3293461) (lf 18143888220177) (lf 18143888220177)) (lf 101716973658265) (lf 114912858284177)) (node (node (lf 113811198697611) (lf 136905775440055) (lf 113811198697611) (lf 113811198697611)) (node (lf 56628540203047) (lf 3424565) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672799) (lf 136354006106264)) (node (node (lf 87421443301511) (lf 114852675792886373586534460) (lf 87421443301511) (lf 87421443301511)) (node (lf 95119165653132) (lf 3293523) (lf 95119165653132) (lf 95119165653132)) (lf 112713432342661) (lf 141302345490641)))) (node (node (node (node (lf 2483101701) (lf 1925351) (lf 2483101701) (lf 2483101701)) (node (lf 84628054144109948558278664) (lf 115457138711704186634747966) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 131403384938639) (lf 3162467) (lf 131403384938639) (lf 131403384938639)) (lf 127007083520135)) (node (node (lf 110512261111943) (lf 16040943819) (lf 110512261111943) (lf 110512261111943)) (node (lf 990879889489084564) (lf 9482761497348356702400) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 3691307031) (lf 3473789) (lf 3691307031) (lf 3691307031)) (lf 8117504253868195217548)) (node (node (lf 95118293082253) (lf 7584211053) (lf 95118293082253) (lf 95118293082253)) (node (lf 88521223381137) (lf 3391773) (lf 88521223381137) (lf 88521223381137)) (lf 8254873627) (lf 5973385285)) (node (node (lf 88520417976457) (lf 113643749955257345633878072) (lf 88520417976457) (lf 88520417976457)) (node (lf 57727112241161) (lf 3350935) (lf 57727112241161) (lf 57727112241161)) (lf 140200551768223) (lf 51132995575837))) (node (node (node (lf 13221666949) (lf 1892455) (lf 13221666949) (lf 13221666949)) (node (lf 119309428072601) (lf 9445881518900173848766) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362444841) (lf 3391851) (lf 4362444841) (lf 4362444841)) (lf 12101532526851584983048)) (node (node (lf 5033271307) (lf 68727060930605) (lf 5033271307) (lf 5033271307)) (node (lf 86441664369572614550798358) (lf 3457285) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953558569) (lf 1425454) (lf 35737953558569) (lf 35737953558569)) (lf 12322848423038629232654)) (node (node (lf 43431850270731) (lf 66528305913909) (lf 43431850270731) (lf 43431850270731)) (node (lf 1351717) (lf 3211559) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 5839052823)) (node (node (lf 46732801155093) (lf 69827243630651) (lf 46732801155093) (lf 46732801155093)) (node (lf 1400875) (lf 3260743) (lf 1400875) (lf 1400875)) (lf 4362575905) (lf 69825498701911))) (node (node (node (lf 11208302727) (lf 15503777959) (lf 11208302727) (lf 11208302727)) (node (lf 10671595675) (lf 70926889525345) (lf 10671595675) (lf 10671595675)) (node (lf 483381) (lf 3539313) (lf 483381) (lf 483381)) (lf 43435877294091)) (node (node (lf 13624500363) (lf 69826572574799) (lf 13624500363) (lf 13624500363)) (node (lf 8191210140077751713934) (lf 3244303) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 94298575369917379513745432) (lf 8781650092566125297862)) (node (node (lf 81605370723245044522893318) (lf 69827109511255) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 125905424130181) (lf 3211569) (lf 125905424130181) (lf 125905424130181)) (lf 69823350956091) (lf 66526963769417)) (node (node (lf 30238650343447) (lf 68727732019293) (lf 30238650343447) (lf 30238650343447)) (node (lf 1053944578930204810) (lf 3490125) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 55530505183301) (lf 14966972575))) (node (node (node (lf 13745036271621) (lf 62129453998121) (lf 13745036271621) (lf 13745036271621)) (node (lf 51129237020685) (lf 141304358772929) (lf 51129237020685) (lf 51129237020685)) (node (lf 93091568025198314593222676) (lf 3449251) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 42336231399437)) (node (node (lf 42333143932933) (lf 140203907735783) (lf 42333143932933) (lf 42333143932933)) (node (lf 53328528777233) (lf 3227927) (lf 53328528777233) (lf 53328528777233)) (lf 136902151184553) (lf 123709085556937)) (node (node (lf 113811198828687) (lf 136356019617974) (lf 113811198828687) (lf 113811198828687)) (node (lf 10847144907794660253702) (lf 3506487) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 96114251522628260181950494) (lf 1810587)) (node (node (lf 100065759912070) (lf 1153060609606975708) (lf 100065759912070) (lf 100065759912070)) (node (lf 11611177100) (lf 3473749) (lf 11611177100) (lf 11611177100)) (lf 125357748953220) (lf 141302345474209)))) (node (node (node (node (lf 4630618117) (lf 7852597349) (lf 4630618117) (lf 4630618117)) (node (lf 84628054252200188107194376) (lf 115457101795695841518534718) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1071961176664260750) (lf 3309923) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1646665)) (node (node (lf 92919001325701) (lf 15772246187) (lf 92919001325701) (lf 92919001325701)) (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (node (lf 12819308727) (lf 3383707) (lf 12819308727) (lf 12819308727)) (lf 990906280989720716)) (node (node (lf 112710479093893) (lf 141303419363537) (lf 112710479093893) (lf 112710479093893)) (node (lf 123705863938193) (lf 3522845) (lf 123705863938193) (lf 123705863938193)) (lf 16845889723) (lf 6241820693)) (node (node (lf 720655664502898824) (lf 141303956283609) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7046766601) (lf 3473729) (lf 7046766601) (lf 7046766601)) (lf 9371810785588751483038) (lf 16980386013))) (node (node (node (lf 1006706695) (lf 7047274535) (lf 1006706695) (lf 1006706695)) (node (lf 7969822186296669536392) (lf 70927023841393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7583834157) (lf 3244397) (lf 7583834157) (lf 7583834157)) (lf 119310502125765)) (node (node (lf 5033385995) (lf 59930162339885) (lf 5033385995) (lf 5033385995)) (node (lf 122608365609119) (lf 3547567) (lf 122608365609119) (lf 122608365609119)) (node (lf 66524279136297) (lf 1687630) (lf 66524279136297) (lf 66524279136297)) (lf 100949364644899552838074382)) (node (node (lf 25840603766799) (lf 13724918087123332661300) (lf 25840603766799) (lf 25840603766799)) (node (lf 55528357404677) (lf 3506473) (lf 55528357404677) (lf 55528357404677)) (lf 68723839311901) (lf 53332287348809)) (node (node (lf 10182836931263069331460) (lf 17114833147) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 10994736874783114616842) (lf 3408201) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 106115691389089) (lf 69825498701855))) (node (node (node (lf 13355835527) (lf 62129454243881) (lf 13355835527) (lf 13355835527)) (node (lf 102815008776331) (lf 70926621089857) (lf 102815008776331) (lf 102815008776331)) (node (lf 1532085) (lf 3277173) (lf 1532085) (lf 1532085)) (lf 1486246156383641610)) (node (node (lf 24740152582155) (lf 69826438324271) (lf 24740152582155) (lf 24740152582155)) (node (lf 35736342749213) (lf 3440913) (lf 35736342749213) (lf 35736342749213)) (lf 106115288719513) (lf 8781650092566125265038)) (node (node (lf 87420906365063) (lf 66528440148023) (lf 87420906365063) (lf 87420906365063)) (node (lf 810742502202318980) (lf 3326257) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356146207) (lf 103972048106303450790821912)) (node (node (lf 47832447000599) (lf 68727329366077) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538124898317) (lf 3440975) (lf 33538124898317) (lf 33538124898317)) (lf 55530236715013) (lf 1843297))) (node (node (node (lf 40133852209157) (lf 108807751456828358694338600) (lf 40133852209157) (lf 40133852209157)) (node (lf 85837127663781805736280084) (lf 141304224686305) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12148056213) (lf 3162491) (lf 12148056213) (lf 12148056213)) (lf 51132458639373)) (node (node (lf 81000833945388945089052676) (lf 140203907735727) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 53330676293657) (lf 3375385) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405433594008) (lf 123709085556881)) (node (node (lf 7600842271574514024582) (lf 66528440393785) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 96218610196615) (lf 3326265) (lf 96218610196615) (lf 96218610196615)) (lf 106115691372719) (lf 2056395)) (node (node (lf 31337759301653) (lf 139105000128732) (lf 31337759301653) (lf 31337759301653)) (node (lf 7449600047) (lf 3424599) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 9445746397716005191888))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aac5738c8b038e1c946f589e91b9322144dd4db39c3a36cc54d8ae71b9236c42348e29843a389e0ea8e25800e093c6fccdf91541388e550803d000d388647988f91031387e65782450356384a589caaf162538760eb82bb091208726e4c4571b9136ce54c8db3000e14440ea81390575386655d81811b8a036c2d28e1903f60ccc224843d0862110c6618cb5196e32cc1fa83f7078e0f141e4834d06a20d3c2318819001e16441be88fb02e2108270dcb870a9d386606d8abb195a10f42188443196a32dc65983f507ee0f1c1e2834d069e118c00784e306fa024c1d94e1798d22faa70ac1dd0439384e3c3829a9b5336a43f54e118a2e37944f44e0f91fe350c20d41c183821ee43f34abb84d232bc12281ab01b62aec14d4e0d97b6327c5de4e058e3e2a647028aa09c17198434d4dd99bb2071a702ca9b15462b9c5868e049c13350c47f84209c0f299c4944e05849e115c0e34abb9b8a09a46578cab063a32e46608abb1bdf296c6f74e0381120872700c8f71b7537fe6618cc9196e23fc4914dfd996a35746594df39be6115c6e8cdd1049e37ee5f58df998d22c326fbc8fd124d2aee6608dc504d232bc6558317195a0c7465c8305157632c26fac4d3198a29e44944c7f990231fa6f9c74f1be3071c5738a9b17ce37426cccd990fd52aee1348caf0f0e2aec6f7c7a7198d35c63838cba9adf2d8422d4d6d961a093a55dcd9104d202d400d8def1ae203fc07e88c11bd635bc66284d30eb61fac6058c1115662aec6488ba113d616f428b82ab1ad937be13480b5003614f429680fd159637b654d8db39616093a6b8cacb159e2a6c5518b0b16c22bac6d98459049d35be6c88269016a006c1f28d7108ae11a46b74d719bd625ec0e38ae715de2a6c5558be718fe31846e887eb18162acc64889ef13d635c449f8517101a26ea6f5c74f0e4a37a63f58de79a1227ba6e2c269195e09140d58dc49bcb11d43928de39bb6071a6f0c51713d1377e5768ddd9a22001a594cabb165107862ad81e1057507063f587190382376e38a8ae719022f9a6ecc45b15ce375e6408b609bab23ec47a88189ba702ac6594dd18e861d3c38a4dcf83a608726e6cc151b97370c2de4dc9838e145c39289e89b8f303c570cc5315c136566ca8ae09b8b036c1494dc3957e2e8a6e0c9ab198936fe54d8dbd97ce1c5268fcc111a3e27aa6ddc8f1103136e65618c9d14352d3e64f8b4e9b6f026c0074db58a22093a6d9ca5b1b0e116c0e385170e9e1c944f48d090fd535e65d187e7157e30526b7ca5b1ade156c1558d79156632444f784751b63093c22d8daf961a36b66348b649af3296c60587e69adf16f46bc8b9b156632446b789ee9adb1d6c3f28c0b156632444f789311ad936ae6298c509b5308746d3cd93181936964d888ec9b4732fc47e8cc29b430b44169815f03ed367e23a89ee9af311a423a85bd1af227ba6cec23d048601540fc4a6d94da33126cdc5bd0fca36665d08d97982630426cacc53173d364e63b8b029b2309a465782450356036c16c82929b1f2afc5a04d8d993e32726c5c9b3049e2c345518b6517d6116c0db87149b13324c6484d8788ae093a04ec09d197536166288c53181d360e5198cc89a1334246484d818f661eec1698167197d35fe04c800e9afb12d42688d77047135ee50c8a1b1082259a6bccc9119262e6a1ccc3990c7535de0528cb29aeb27a44f58825127d35ce30086b695a32a9c5684d7193d627bc4d984751adf1c946b6c24f038e2c2c6408ae69ad715442b18cb102ca0b526b4c5ef0ca1359e22f846109f935963cf8cc69ac717342e8857b0b0213b42314d618f9a357e3cf88049a8b002c1a7835307ae118c6a1896d1a8935761a783f69ab71f3c48781690de61b7a6acc53b1aaf0fbc65a4d3b9192235c69d841e9aab0c941204d5387920f1440c8cf712d6269a6a1c58d1a85354638287610c9d353e3e7890f146935364a1890b0f9628d26a5c1d3035607f46a4c2391959351e4a189a69a8b24144de8a309a87164c2314d419286280269fc1ad0362344a69ec5d90baa344e0038d130e2934ee0b48cbe9a7314dc295845a9a6f05840ad800e9a6b04c40b482b90f8e32fa485c90512162062699c8ff124d34c649689968c2f194432785ed0bde206430b800e9a5727bc4cb8d2b192134be3938b1918ee2fd2696cb171a57324c6394d29909e2062693c587196d34966058d2399262f42690c1690345347e6098c989a3b1bd43f187bd197d346e4928cc29a33307c4084cf38f2633cc38e8be71902316268bc00715562aa268ac7e90fd61ef43c88cbf0dd232f2689cbed1a23311c5524d0f945e3322686c4dd09d2118a685cd030fd534266498c0a9a0f23dc4934d0591ea32da681cc0b1a03324c58b4cff8fd233f65908c9f181133ee47f8cc899f326b44d5894512de118a67bc4f109ca118a67ac87314be265a679c78d0e2933c61898caa99df1e4c3f54ced8df21bb465e8657197d33ae3f587e90f1a335a674c557149e16f238ec71d1281339e08383c707e53396258897699c7120c4a74ce190e61d5c4c64cdf870a0d342314cdd888a10cc66dccb3070232da66cc665001d335e3da871487630ec46594cd590e61d5c3194cd3888a10fc668ccb3196a0d441fb4ccf8df617b434f4ccd932e26342478968999718ec31980450c21) (ReplayFast.packedGroup 6 0x2b0c0a88b2105712b366558cad1c9e32cc0528cb104e6099c3c38cc104d2036c6638e5f0f621dc43ba8acd090e156c2468ceb0fd630245618b211cdf0adc15987bd026232fc37481a299d732b425a81ab0e7a08fc0fc806107652b361348cc1096a32ac1398cb3195a029472e8cc30ce232d413a8469003606ac06d8ceb159a136c4bd8e470fd630246058c0d15862acc55a8b21192231d42198cb71cde1c944f7891b131a254c7388cc91c8234d40e981a3047e39ce37d87689ce328cc5178d4308220d341f94e6f84d2006c0e28ae715d62a6c5518be7159e1c540808e6d8f7202cc15c4e478e321d047344acd84d2006c5bd8b7d15362a7c5798acd15d204040e2800501661c4c38c81eb1c8d397e07d8cbd1cba10fc6614e4f996209cc655878708d23304134801b09a2393c6628a6314b6293c2d88cc3198e33243b887751c6e399c65d8e6b1252347437a8c09197e2b0c3de8b210572054465b88ff1a8628d2727c27319561e1c00d8e5f0f4632f40728469198211146618e67197639ac3f58c0d156a2f0472789289cd71c6439f8e699bb60712733c7071251397e1338cab1cbe1ec2675c273003615442aa85630abe116c6648cb716c22da451a8a9b155623244878acb15ce2fbc65f8101038a1ef405b80b30e3233ac732c6bb1cc73024730cc9f17b5397e2228cc31cbb1c044944e5b8166011c72cc1011caf001c5658e5599022a62728c5551ca21c52729c73303d539463dc81e3056d393e65e8cbb088a0e741cd8cc30c7618e437a8cbf1c7f18042fe8d3c9c771efc2b18e3f0fcd38de4a289f89c5b03ec65a819f02b238dc1da4229995a32ac18584b5197206ac06d8229014a08e40f7819f02ca056465b800f084a32d470cc34f076908a66568cab06160a1c25a8cb90356036c6598e190ee21dcc3bb87a3197a03ec65a8e2d085608a2716c30b047a090c0f78099001e056406c83c7085632da70cccb3195a32ac185828704ce32e406d87b11c3237a2714cd850fd538663808445198537be2a88a349bd3386404681a8850f330465c8caf1c5a38ec71482871bde32bc3d38de89c9b0f2465b4de984d233043c381ff0422390466484b909a633142678cb303f60bb46578cab08d212d400d80db198e1e943ba8cbd1bd21dac05487eb18122b0c5908e4d196a0ed41a6835112a2269c4b6896b08c6206428383cd08b6149c5b0855115360acc56580b301f9393629e88c11c970bb46048c0b15862acc5908c9113de1c940e38ae715362d845f3845b0e2a15543dc82b69bd3331c2678cb309a6331425a8de9196a26b46f9895110620fda724cc81182d37a62698cc504220bb425a853d118226b44958de89c5338a46574e47856633f43f54e458fd630246068ac3156a2c845e082b3009218d2721c6d9197d390617687bf0ac61f9471fccfd056d38f605982b29c7732ac6578cad062e38a26bfc08d1afd38b67168caa9c73057c0074db7811e36da71bc34f001d08a665b8165059e08a40cf4e2d995e32c41828e298356036c70fc777052533965198a35109a339270cc1a5035205646bf4269830609a465782450356036c3d0829a9c2711246e2c9291985364663d8b0798262c1a588cc0716212e1e3818cba9617327c590418384d232bc12281ab01b638b40c14587888e10d46598587196d2aee25a84d50b9232cc1a68582854b31944b3418384d232bc6e28e19060e32c418c8cad161628ec55d8cc11b2202d400d80db198e295c5298a411986331466482a503062e1c7098469036e387c71487b91bf7093c6fd87149c6b32cc1be8cb69c531f8c6068ab5160638a2709cabb030a2e1c1348caf161628ec70c8dc5063232b46608cc714ae330c5298cc51482332415280db035609140c183071962364405a8db105361e1c71a8e058fc630246068ac3156a2c845818e1c970f09a46578e191b8a0c646568cc1030602d46e842a580d2020c0428cb3197613dc49486f9076a32f40798cb5069a160c2e44183998e060c00d8269198232bc6e28e19063232b41838cb1170e145c2868b0b1482332452b8cc31476364405a8e1303aa0a940ec80071bca2a647028a9b0fc62b2c6048c0b15862acc5ed8c9113da0f94081867d124223f646488fd0d7632fa709c01b04d236446608b0b1c3232bc6e28319195a0c1c6588cc70a222e1c0c18a411992295c6618a3b048a036c7098e358f7a32fc47e89209c2732bc0d582bb16422b0c6048e130fc5060e00d8269198232bc6e28e19063232b41838cb1170e115c5858a57198628ec55d8d91016a04e40a081830552001c65f8a99153a381454d8a9f0fc62b9c5d98c0d038e2ad43898723178236cc65d86ed1251386670c8cb8896312c40fb4aa19542001a719c4311c6332dc717c8ff12412c2e1348caf048a06ac06d8b0b1c5b1e9c14d4e2b810a32ec54089290dda38aa2c3c58709ee1722715ccbf1242232435d4e118b06172427b8d0d129e27044fc45838afa160c2314df3869a0fda6f8ca81125137b654086ed120224926d9c63b0c6a20f43084b878e9e115c6f84b0b84d232bc6e28e1919720c1c6588319195a2aec6608d91016a006c06d8cc7030a062470f8b0b0a1a11bc1f085491bda2e1a585cdf30fd630246058c0d15862acc55a8b2119222c0c6d987bf054a1ee410e84691c22093c5858b111536)) (q (ReplayFast.packedGroup 6 0x10cc72d8cb71d26068a739ccad035612d405282431ce606a274fc0db1d3a10cc65b4e9d814a3a42518ca3119913a260d58e709cf72aa46038c1e9ce30a746574e1995d631a45674273998632ac0558cb91d12330c65584b5198209a400d80db04e632c473d827701ca03ec65a8e9d1c3232cc1d98921076a21441a88e709c3332ac66180e504ee0bb42348269003612dc7338cbb124238644944e9d85da32b423480a7014a32ec6598921125212dc70cc6f5197e1ef467d8e191cea001c5908a9915862a6c6048ae71a3a1c640e24cfb8ac6157c67d4e7b9cf632b274dcb271d2f314c5f04e518e4618d270cc6f5197e1ef40a682b916422b0c6048e6b1a3909ce6568469096a330400d81ab01b60c2c74a8caf04e609dc07280fb196a3a2c38386f5197632fc49085bb1d2e303455a8bc11ca208e4748819f03de32dc0ac800f08563862728ccad061611a425a81ab00d2029465984d1073a10ac6628e51196e1cf447f88fb047a26ac0f889789c3338646594e99949e332447888f71032250c4fb8a27134d3a5e73587ea9d2b0c2c14e4e5b995609a400d80db197a39bc3748e5b197e1ef415c4e93826205a465f87bd0fce33f415c4e9186163a3e0b2819e9d1b2a8c64389ba9d170c2c6f44e899cba32f26e4c9e91b9227ba743cc0d1d0b31dc5e04e7b8356036c6578317053939b6134801b0f161e3c07f8e6d0e291afe244855508b508a6210841f06fa0f1423140ab997208a405584490d7d39562f58dbd800e39545d346bf9b7a1afa517c35110311afe25a84d3198a330c10881fb19820c043c38cc714b61afc13387b1124224a446486f90dce1fac3b58cbf181226ac5618953193a10c42d68e7b196d1afe6608cc714b6330c25c8301195e10c40c285ad0b6a32dc70987a5198208443c387eb18162acc6488c09158632745ed8cc7030211a400d8cbd01c228bc3768cbf1d0a116c5b08b6516ce2a6c5518aa715ce321c5528c1d038e001c3928deb13d219f445488bb1376248440887bb1192182c35f4e85998e330449088c911fe33244d987bb143528be3868901124102ae65c8229145e36f40554cfb99f632da740c6e7197d36f63d380f10f4632f23d3c7a7195d02ae06d80ab01de36f465a4e7b91fe332473bc7bb1439394631d86390e4618041434dbd9ca20702394c7eb0fce1c640e28ae715361ca46de4e51896a391e4908431196e387e47d88f510320d4472383ac9baf136c22d8dd716f502ae65787a5015607062248cc2815711a400d81bf15ce2a6c54c8cbd01c2001c01e8cc117ce2d846578cc714b632b41808787096a09a40d580db0382331425d845b01561fac6048c0d15862ad45908bc11cee06140c48e131c3e32c41598e751ca201343de8723197e18d473cc6ed1975387e1818e1e9cef154c2ab8e2f996e38bc66440ab8e7a1d5c65d80ab048608fc1d983031c9f12b40fc41c1998211a40df8ae9153e2df46578393195a1e1c0d5897b09b61234244877705260c0c6588139038233f41594a2f845228bc65c4ddf9b1a2e62517c44319650a1e6ef81c4845312d465c82690036036c655828704ce09cc13a822903f6134c0ff84cf042208340d88cc5196639ec5178cb1065e3a043d18cc10f0e12d473d8e411992036c65e80fb196a39dc66187eb18122b0c59087710eea393c1598433026232dc0cf8e7901521daa727c5510abe393c51a8cb70ed6242c0548e8386a20ed2740ccc10f0e390466482670f62397466187710ee61dd43bb843f196a3a0421987eb196e30245618b211cde0acc6db8131078e0362740c5510abe28d465b890b06a20ed46738db69cff1ef415a4e7b9982036c5318a5b1986331c72e8cbd1cee03ec65a4a2f997228bc3d18e7a9cfb118c2c884189cf7036c65e80fb196a39dc66187750eee39ea566c16506fa0dfc5664e4f8aa226b44d58e79128632dc1fa8561199228d44b58e4e9cf710cc65b8e790ed602a41da83b3069a0d4466e837d1032118c1e4858b0a4d39e64d6894307ea0f241e28cf9103139de73389210ed626b44d58943109a39c61fa8e4f91322062517c2670f0e330406d8cc70f6239746618773145e32ec3b589ad0fd624ac6058c0d15662ad46488bc113de22bc48d8e4e9cbf116c5578b6a9c9f19c431d86390ba617ac34c8ba70dd22a6c65f8be70bfa1c52566c1f705ad28be37d80a90766068c0ac816702be003c2f7864b10ae18721d5c9ef12561dac4d64229850e32ac25a8cc1197232b41148e4f196602941d58a63149e330c6648e5d197a0ed407d8cb506a2380449043ab995632b47278cb3014a32c43c384b501b62b343b887730eea1e8c65e80fb196a28bc2a885630abe332465b8a3512160d441d58e47881a0fca517ccb301f632d40728cad014a32c41398469198209a400d8e5f198639c44bd84bb1c8e1fac2198c09196e2b0c5908e750f7e1ef46648cbf02d2243c5178a350dc2164c42989769ceb0adc15c8047000e2a6454e8a9b153e2b9c57a81c50e2607aa738ccb3196211a425a8ceb0fd630245618b21086632dc73887bf0f7a332465f890f146a350c1a683b49ce30adc15c848d008e136c0038e5516f533ae65684b503561cf4675823f095a0eca72fccc1195a029423484b51cce24a41da8921076632ec37a835110a239ac65f88191a2a1ef447a8c09196e) (ReplayFast.packedGroup 6 0x2c8415b82b50d7e05346884cff995e32ac67f8db6921324246644e6d953e2eca67fc1ab01b6096c14d43ef94c6133c6598db7041a084425c820b08d2006c0d580db04e632bc13b81b101f61fac65a83ef19fe32fa1f7cdb702b202c40548cbb01b610cc65b83c707de2324244845b0a0e39b46734e6f90a22062736c3a5069a39f2724c59108c533fe6db815919fe10cc65b8907121a20641a88ce69c7f116c4088b671aa7311c60e4cff886632dc66bc3c707df10741d283ee84c3133c65980a9197636dc106821103fe082c2348cc104d2397465e8261196224a437a819d197e1ef466b82771a3a30245618921164233ec15b4cd78f7a09a400d81ab01b632bc7398b2115862ef460487e313ef1c7c33f81c70c6a2b9c2fe8dbe84c3133c65984d3198a397465e8db70152023c10682110972082c0fd8469096a330400d81ab01b609cc0ac8caf04ee06c407d8cb51252248437a819d124e32dc74c8cbf124223240588cbb19821fac244826108b5249e67388f511f628ba130c507198a0fe4493894508c61dac4d58261096212ac1664927934e27dc4268e3f112a244a244cc0d156a2f046048ac317b62d9c5b48aa715562a945f7800719ae180435a86770c690eae0b387d70db903fe2448cbd124e330c6608cb9198e296c05284cf1966083410881ff09a6082c0fd8cab015609a406d80ff0756099c13b81b10fd630245618b2119fe32c419781a9033e1ba40988e7f197d33fe65c8cc714b609dc3f58c0b1566324413a8cbd195612d406d8cff116e32d41d983b5069e10cc65b816506fe068c00786fb0162392465d4cff93de331449589a707660ed4257885512f210fc2198cb5196e0d440b285971aa6242c20f43ab9972331c52d8211041611a400d8e4b19620eac3c581c715ce2bac54d8aa316c22f9c56786bf0e2a33fc73643ab94b608440ff820b0fd630245618b21197a32ac13480db0755392e6578cab0356036c7274cff8f7233fa1d5c5ad1cdd03fe24489271986330465c8cc714b602942678cb309a6083410884b9041607ec6558469096a02a46db8cbb016203fc13b827503621fac1d58e49981a2ad45e0801b116e22bc0808acf1546246c5d58deb8bd618ea1d5ccab1982296c3f58c0b1566324405483ab198903fe52d801b01fe2b2c5678a9b15462d84575845b038e14b438f87231bd61fac48d8c0f0c762ae655c8bc28913249c6618cc11972331c52d80a5099e32cc10884b909a6082c65580ab01b61e3c45a87eb18162acc64884891d12392c7248cb09d13331423484b504ea03ec4f789eb196a24ac4d383b3076a12bc42a834d06a225e423188191406141c440845b1d1a2d92725c1ab1c5b393c6574489998232e46638a5b014a0844105892719861e3c3f58c0d156a2f046058ab319222f446048ac3164222d42678cb309a6331410681ff097232ac0558469096a09a400d808f015236dc65d80b11c5a32c47208cc91c9209d40d889ef091224ac65f89a702ba25ac30d85ad08660adc65b87b30f72243c38a86e117ce194c54d868318b2175c49f4e4984d2006c2da8a5b0422082c3f581ff097211a47254e2d9b6e02c40548cbb011e3304108820b19861e3c3f58c0d156a2f046058ab319222f4445a8cc5041a07ec23484b5003606ac06d815904e632bc13a81b101f627bc4f58cb51256269c25884891d1206747494489916a27ac4f7848908b638b44da886910ba24fc4088e4918b13a260588cc5197e3a24664896b0fb6186c36c86df01aa28b416b4e93998622d4660878f0ce233140d2870b0d423a2466487db14560b542c78e3e9d1326cc4d8845b16c22d9454d8aa318b22f1c49f865f10521a0a515c5970fb60b52139c30504e5249e6558e5d197a32e40528cab1982331c52d821103fe082c234826900361e3c3f58c0915862c845158cb11c82332449386f5197e1ef415a82b7029a1afc0598d11800e34445b34927924e37dc67d8cbf0f7a0ada739c295019a034c0d286f5197e1ef415a82b702a2154467d8e5b883e32da515ccc11972331c52d80a50422082c3c787eb181a2ad45e08c0b156632442678cb31956134c662820d097202ac23484b5003606ac06d8a2b07660ed449487070dea32ec65f8e4f195e09d40d880e501f6122465a845b069a0d442838463095e25444d34e4f860a0a72515ca2b033a24a2515c4cf196636dc0ac80b1015232ec0478cc114b60844105878f0fd6303455a8bc118162acc64884d3198a083425c81fb08d212d400d81ab01b6069437a8cbf04e632bc13a81b10912116c3b58a2a87e720641a883f29c7f25ac4b6839108c60d341d64e2d8c7638fc31c4a2b935626b449589e9136624846648a2b145a25b40fb82d489132d845b38a9b154e316455280070c0218d42eb8681127e27ba139c253052902960558cb904e632ac6568cc1088a32cc05284691c5a393c6588489062e32bc13b85ad1cb512266558cc1088a32cc7168cbd1c9e32c465680a508d2036c74482771cb6122435f8e7316c225ec54d8b7b09b5393e6568e9f196538b665680a5096a036c7168317195e03ec65a83b3076a0d442198cdd196e20641e483f49c5b06ac25a8cad1c5a029406d8239033e0ecc02d8e4e9c5b029406d830b1d2a08e465781ef1c59396e00d82ed14c61ca46048ac3164232ac13480db087e))) (q (q (ReplayFast.packedGroup 6 0x28f4664858915361e0c51a8a3311ee25dc26f85ce95371d946628a3d199216243e68315153608ac2e5420b8f9a1c7c66383150eea1ddc54d81f115d613e456a820b08c52bae6628a3d199216246724ad589d632cc18a8cab0b9e16142168cb6955717f435e4a9b862a0b442c0857b0b12118c66484eb147a33143b2823d090626b251bc4eb08c524962bd825505a11ca632b8d3c8e3f1e7c38f84eb09be118c4e389fc8e3f0c542e846e78b02173a105c57b0b9503fe0d281a902b236da055c7bf0ac60ae2050c0950142003a052ccc1197202941058cbd01fe02ac5e041c195562bba055ccb9014a02ac0e04273800e2ecc6428a9c815732e407f84cf1966029425a80db146e02ac13940ff9972029407f81c08d7f118c1f9cad5198d08e63718e0a81ff330465c80ab01fe296c52781bf998e33244df89fc81ff32e466080ab014a082c65e83f301fe32c46568301030211a425a8269003606ac57581bf04ce09dc1988729047230240e98ac3164216b415941bf997a32c421e8aeb060211a4134801b037e24945738aed000a2a6c5538af316c22f9c5d686bf19ae2c845618bbd18121ca438f81891c261be43738cbb197e1c5473585fd1cfd335e15982b9091a394a54fc1431c6103fe06d81ab096a32b407f8caf01de32d42188443196e32cc70f892087e7082c65e8cc1197202941f98a9f178332c45e081c096d72dac38a8aaf17e12f062dd8cd7197e1b9c7094aeb827e050465b8cbf042324041084a9f997202ac05283f3153e0702574cb6708b52b564a28a009547001c0ab8a9d190a2b5254fc4cf196612d406d8273146f03bc7238cb487e732e40e080db087a32d422183f31965249600d81031c3206fa26dc4db197d0fce6568093013e0fcc00744db8dce0a721f9c921070210c465b4381878e23d447d83f2853b1a7c34d802d19b1084637389248417330465c80a5030202ac134801b0356036c07880e101e632bc108829d04150cce51b8cc8841732d423481bf15ce2a6c54c8007038206ac25a8caf195a03fc6588469037e2b9c54d8b610d7e2ba454f8b7d17ce0c042218cb304160ccc52d8a61149e331c66284db1992351424389fd1382118a199ccb108d233ac575420b82720c046048ac316420ae415987bd008232fc1058e791c2509ce65781ab01b609ca108c0a501e632d40788caf01c206040558cb9003606ac06d8211053b07ec1398333053909ce12b829a84c3344422d4211995e11a40d58cad037e2b9c54d8a99000e00f42218cb3013e003c14d80d307e9082e6048c0d15862ad45908bc105720acc3dc804d0e2a39ac72840ff86060a72052c26101fe32e405284cf196632ac0558cc101b609cc6618a63070232f41058cb119ae32fc374843f196a068c0b1815d1aba003a105ccbd14c6133c65984d3198a0834108820b195612d400d81ab01b6392c13b81b10fd630246068ac3156a2f6c5e0843f196a107c65f8433196e05940d186fb19762a8c05b80b31a8a36ec35d87bb1992165c1148e83121536ee46488d70452165c6644d45928a2b2e1a68484954704045658acf15362a8c54c8bab000e180431c863510d217aa2d8c0b701661aea20fc6e902ce068a1c0ccb9198202ac65580a501fe09841398cc314c6133c65984d3198a083410881ff041607ec06d83811962335c65f843f083e099c197819f086605a465b441f9956298c23484b5003606ac06d8caf053610cc65b816903461bbc65d8aeb18122b0c59085b10ac633241d983b5121e0dfc20f45b184d238f42d84aeb8fd61fa438f87b91bc516c6134801b01fa2b2c5678a9b15462a6457581c7000e1c7c3918e44883f15442b1841f1992034c2908d45001d0e0666184b50356036c7278caf01f632d41d983b5069e0d341a889f7086632dc1bf838106fa16c4007881908c62254206841519ff097c29349f782b238e2383c907196d16c61be82290b16118a139c4cf1966083410881ff041611a425a8cc104d2006c72e8cbd07660ed449487070dea32ec65f827319621ef466b8a4f0b62332415b8489164232d456180fb177a30244fb8d1c99af1ef410881ff041611a4134801b1ce61fa40598c15155b0ad44d5cabf165509ce2678cb3096a0ed41d98e5d197a33040d580db04e6293c6648489196a03ec716448986a224844288dba84e7133c65984b512521bd465f870719760ed41d98e5d197a083410884b9041611a4660801b0356036c1398e4f195e09dc0d880e501f61fac65a834f069a248400788c907061224231850708b509ce2678cb309a6331472e8cbd03f612d40d580db001a09cc65780fb196a24844938851072212bc3b589aa87df001c5578aac84c332ac65c80a5099e32cc6db80b101fe08440ff820b015611a466082690036036c1308cc314c60fbc65e8cff196239cc66b8cbe99ff32f45318cab099e32cc6db80b1015232ec10682110416006c0d580db04e632bc13b81b10fd6303455a8bc119fe32fc21f810115962b3c54d8aa315322eac0038e898c0239fe31a8639104217aa73ec1f70599390655586011552001a67fcdb719af1ba4332869a87df32e466080ab1956029407f82611986298c2678cb31b6e02c410881ff041611a4134801b01b60fbc6588e73197e057467f827701f6390465a8cc9086632dc4878cd69ce71ef43f48c091586) (ReplayFast.packedGroup 6 0x1a8414f817e834b069465541a3834632aa0d4c1a91955358e6628cb11ac632e208fccbd023e32ba374ccbd19561ba465f46e5997a33043728cbe821f32f40878cb4821332f40848caa822b32f408a8caa8df732ec65586fb19791bfe65e8cc10dfe32aa37cccc319761be465e46fd997a330c37e8cc08e03330c655870119791ebe3d78cae8d271a4c65e47ad995e331c3d68cc08f3f331c3cf8cc08f4732f43d18cc68f3b32f43ce8cc08fe71fcc66046918d2232f2147c28f195d1ea665e8cc10f52331a3d3c7a7198d1e9665e87a5195d1eae65e8caf0f5633023d8c9cf04ce1f7c33887b08fef1fdc66047cb99921f2c66046c18d8232fa3eec6a10fbe280c14f87dc8faf32c43eb8cbe8fb732fc66487db19611f6666487d9196128965128cc8857f0afc65847d3998233243e98cb08e3f330438f8cb08f9b32c43e68cc0901320246604801900233023ffc7ff1981201e4038cc099cf32dc6558ce71969248e4918cc2924324846614a93939e1f7c2d2891514062a4a547c9cf12f616945018915151d2a464e78a030b4a1f7c4bd8a909ac332c46638d6119810c5665c8cb1062a3302538ccc5199229c465c4a89997233145448cc0865332ac66083291971241e483890d10310b3616a877d05993ce62218437022f32ac08b8cb4935b29944a289ac9e6f27bc4f589311e6b26cc22d4f338eb6134c17f87eb1e632654797cc0d1e5b31dc63a4f2b916e22e43d7ccc70f5e32f2794c2eb1e493c9e16c8307064232c46608f258f7e1fa23b1c763195928d64de890314693c8e3cf88089e4313b427084629e3f05040a18cb1196e16142e34f1d92ae255471ec60f0e2a38f45d9437d83e20df427184b29e3713bc0e582429e3324bc4968d649abf29fc6af4f15925e06c43aa8f149e2f2c5c6498b009e2b087c6c889969e27151c1fb46d98cca1b6255fcabf16a53c460d882849e1f158c786c1410f8e0aea11dc23b19593c2e62a8ae398262b8a784c28104fe03a406e8f07835e0982782ceff131e2634266875516d53c0e4f589ef1e0326cc77fc92f12622daa66bc0c519ad3bf637b879d10093bee73e806105993be60d4811513ee069a77bc28104fa151477ac1b116d72dac22d4ef38eb61fa2590c78f14821f9a561c4630a360f2c1d685c907660d3c6db800f00b221646558ac3198a2a1c5904ac392f632ac5618b21886a330a561ca7512e92ad61e285790835060e6048c0d15862ad45908b03056a060c10b4ef186fa1174114841b1ddf014c776c0cf001d3bae03483b29dd30ecc1d6802b06c928de26f8a369dcf15442af8ee5859a32c2771c3f50a420a4a770c027024d3b7e0b5825f0b160b4a704ccb71c123322688cd11196d17362e88d0d0afa1732282c50508ba140a76ecabf16113b6e124824704c13b660ec8eb49daf2fb438a4ed59d8227aa769c47906c50b3e1678cb085a30b446584ed195160c544034ecf8ae236ee51e8dba9d9b1074765c251037237e2559cab3048a2c5c1404dd39ba632b2189c31302b20692729c1d90e92087247ac8bb1ca50f2647a83c89d173a2c6584ec99bf20942763c9e9140a2642762c4ab10b13ade0058eb69d872f546298c969d8326c45794daf930e262431d441d88b636bc12843c987921072494c6f11251082e52a820a9d7f158450d46e789ba1b9a6f7cdef19913af62ff88610c713aee45d8eb98bae1a3275bc00d01593ad638a8bed188e075455280069c1b1af470686389d6717fc2fe869f17822f74758cd230d113abe1238d3c9d5b175c70c868d1aa7348c5df469f8d76354c35e442182361a7a165cab3192227ba164c2c905961082755c5d109d6160c2e649fb93f6331a754cb6b1a713a9e029817a9d4b17f439786389d471a7c65e4ea18196003a74fc421196d3a6654c80069d2b175c70c40af801600340574e49996e162c72444f38b9a32e2273c4e709e6118a6cac5bd1b2a062a749cabf15c928be20e88f511f628bc1f845918b2232da746cbbd0c693a0e0518097001d39ee22e8461093e08a41ec4e79883a32da739c4b509a639ae4d68cc49c63045c7184e278576389c15c4df99bf2001a729c92d13dd394644b89229c631c247184e4f90b22062519c7d314e628ca725c8dd11c62042553caa71535391e0f68e458e2a2bd471ecc8517d138e64088e7b000d19fe56d8bbd191e062c31a86810cfe27ba718c31f0349377e52485bd1bbe36ea716c1410f8e357270cc75d10da18ea59ec48106c52abe5578b3c9c17116c0f68de396c6321457a4dbb943628746c5c9b11acb255c4aa8af29abb062c56d8ac317b61af435d85ff1aa717f45e04d45817e362a688c3c5083133ae55c8c7899cb2f6c64f8c7099b30dec22d8b37190a2d8a11ec23d0486015466bc027001d027e049809f001d2f9e11e8cac97831954579c7151022354c5f645cf862a173a577ca3519912bae06d80f307ef0fdc65a483f996a22741f84703909220fc31c420b9962330c65c831504162bac5778d63198632c465c83150f9a1dbc381880495df32c465c83151ac632c418a8aef19892bae6588cb9062a2bac4018af31ac63312579c31515df17342c48cc9147a3592575c7cd19612b562e885cd0af6343254dcc1d10211f4660d88108e3f1f4465f420b84160c5427a85d084170c5438f8cc70f9a082c4018765198a)) (q (ReplayFast.packedGroup 6 0x3a0465e46f1998633043788cbe8e13330c660870919551bce6608cbf0de632aa48accc31ae232aa37accc319561bd465f470f8fbe060433886a1122a1c3a183ccb919620c1c6574311996232ac1888cb8861b32e4658830d19590c3e6588cad061e3302185ccb119560c2c6564309996232bc1848cc0860b32bc658830519550c0e6578cb1060632b2146c28d195d0c866578cb90642330218cccaf195a0c6465c431d995e32ac18e8cb8864732ac656832319710c9e6568cb9064e3302671ccc119e232c23fdc7fb198108be1178cac845b08b46564197832e32aa0c6c18d19550c6e6578cad0636330218bccaf195a0c5c6554325998232b41928caa863f3304657831f195506560ca8caa8337066c65547f58fea33020cec19d19551fb63f68cc08fdf1fbc66047f98ff2330248fc91f198527c64f88cc693eb27d466347f18fe23302510ca211991288e5118cc894db330c5368cc894df33146608a6f199129ee6628cc714f63302534ccc9198229a46634a87998a330c5438cb8950b330c6628a85198129e66618cc514f2331a532ccc9198a29946634a7d998a331c53e8cb894d732e46648a6b198d299e6618cc914ce331a540ccc3198e2a0465c4a759986332453a8cb894e7330c6648a73198129fe6618cc114fe331a3fec7fd19812a0e65c8cc7150633022e2c5c519712a2e65c8cc11516330a53bccb9198229dc66449cf92f6338a4b9c97b140625ca4a5c9cf12f6252a3b7c97b0c3e07ec3b74a9792f6273c48a85a50fbe2a5a1afc39307b60d7a1b2c3db06c904be1ed8267030219c4097412784ce19c40c0812692f332dc69b8caa8257099c1ed8671030204aa198c2670fbe0a7c0c085a506610cb613387df03f60a7c0c0832c866b099c3ef818103f6169419a49118d422454501891092a3280c4bc461b8c3e186a30ec6a10c39242e664890b196d253e4e78950922725ec4a746db8db632fa20dc41b196d185e65d861719790fe61fc86a11406244a51cca391991353e6648cb7197e353c660432f8fbe099c0fd85a5053e0cba14dc29b195d0a5e14b8cae85270a4c6574295852a32ba14cc299195d0f4e1e98cb687af0f6c1eb43cd879a32d2726ce4d1969104e2098cb68823104465b43cf879e32d21e3ccb5078e32da1e8c3d1196d0f561ea8cb687970f2c65a43d987f20f624ffc9ff198d27e64fc8cc6882f105c65b4415882a32da205c40b196d10362068cb68813102465b43a3874632ca1d2c3a519650e9e1d38cb286ff32dc1bf8cb2871f0e4c1c7438d871a32da66fccb319be32d21c3c38719650e461fc839087170e2c65b4385870a32ca1c1c38319650e261c48cb68b470fe414f8a030b4525de4bd897683f30a7c0fc41f583f60a7c0fa41f783f607da6a1ccc91a8632da27ec1fb0b4a0e4c27e494d939e25ec4a644ff92f607ec2d284fe8a0325ec1c981fb0a010f1665b83c51969272e4e58cc8938f271c663425d84ba32ba131c26319611636664858d196d16762d28a03053e1672207c40f196d15f665c857d199115e665b8579197115fe65c857f196d167e1fc829f140616942cf42c7858e32c2162c2c51961170e2e18cb88b83170465c45bf8b7e32e22d0c3f9053e280c2d285a08b370fe42d28a030b3516661fc85a5053e16622cbccc91962165c65b45918b2232c22c7ccc90b1e32c22c5ccb10b1632da2c4ccb9196216246644d279972349c6644585997232c42c28cb68b0332e42c08cb08af732e42bd8cb08657099c2d281fb03020a7c195450392f607ec1c985a50a051b5e36b8cbe8dbf1b7c65f46e18dc232fa6adccc1199232ac65b8d5b197d17ce2f98cbc8bdb32f42f68cba8c7b18f465d468f8d1e32f22f7ccbd0bde32ea2f8c5f1197517d6338861f0be9190e3218cba951b273c4bd87df140624545464a9592f624543ef8a030b4a2a5269accab1a6a32da69dccab1a7632da1dac3b51965090e1218cac847f08fc6564241848232b26aaccad1982355465545c78b8e32e24d4c9a91989269e4d38cc4934b2694662464d8c9a32ea67cccc519f2331a325c64b197519463288cba8c9f193c65d4d51998a32ec6558d511981191e3238cba87e30fc465a4a019402331a4fec9fd198d0fd61fa8cb49a8333146a08cc68ba3174465c45cb8b9632e22e4c5c919711c2e3ef86a10ce2245430f870a8e1b1f7c0c086710c3e1a8438647118fbe245430f867103021c42320c6411975025e65d8097196502a665d8cab015232ca0ccc1991955064e0c98caa87530ea46594231846232b211ac2351959029e65d8cab014e32b204ec09d1955026665580991959028e65d80a3196506460c88caa9ba7374c65d409b9966026c655408f9956023c65940ad830207ec30f80ac86c70e4c1b1436187260f6c1b04505872616944bd81fb0a0919be35086710cdd199e3338cbc8cd719ac65f4665997a199465f412d87b6099c338812c824b099c1ed8181024904a61ed8671030204a20bdc6a103020a7c0bd417987f20a7c0c0817882fb0fe414f81810d4205f20cfc19f19550b4e1698cb085af0b5c65842d585aa32c20d0c1a11955069e0d38caa8dbb1b7465f45f98ce217e20e8c26703a1073e0fd81ce8bef187c2fb411d996a04746574117822e32ba08dccbd1956046c65a4121996a048465e41139956044c65a417f87f2) (q (ReplayFast.packedGroup 6 0x330c65f89291981108665e8cab084232d273dccb51cf632ca561ccb3196a2b0c65c43c9998632d41e48cb6859332c41648cb69d1732dc76f8cb086273304658831319551b9e65c8cb10dce32ca56accb919622b5465940a19976028465643db87b63ba465945cf997233042e78cb09d0332c465e8ef9195528de6568a371971027e656809f19651a8665c8cc91d5632b2057c3930c3e07ec057429f83020a7c3508ea69ca339446614e1f997a330477e8cba9be732d46f98cb2870332d465b8cc3070232ca493ccab1966330c65a8927196d37a665a8cb71986387c6594229996a32dc1148cb2953f330c54f8cc887e70fcc6624cfb99f6330a515ccbf199232dc5158cb0853b32fc14e8cbc89b732f426d8cc29b6f32ac6db8cb29aff32ac6bf8cac847332f465d8239197d16966568cab1bd232c207fccab196603fc65840a58fbe169405246bf8d7e331220fccbf196232f420f8caa8423330c65b8cbf042232f21d5ccab19620eac65f4e67995a3a2c6554489996a33246618489196512c60fd84b09a4332fc6558d21196d39766568cb7196632ac74e8cb09c5f38bc6614e37998632ac7338cba9c6732dc6558e8f196138ae6568cab196e3a446584acd995632dc6588cb303f62b32708ccc51c6e331a707ccc3197a397465549f7995627dc6584e09998e330c7158cb89b3b32b414f8d9c9beb330c6fa8cc69c0f330c6648e07198d37de6618e3319912aee65c8cc9157632d22c3ccb91992161c6624d69997a35a465d45839972160c66448fd999223f46614d33999232dc6998cc29be3331c65c8cc91c2232ca6f6ccc3199237dc65f4da3997632e46638cbf196e37b46614da19986331c6f88cb89b0332ac0fd8da11961359e1c981fb0b4a359a6b5ccb71ad632aa6beccab1b0232c26bbccc3196e383c6644d719c12330a6a6ccad1afa32aa484c909197d243665f890d196d23de66188f7199123ee66188fb196d1c1e3838cbe920732fc4818cc8920b32dc4828cc89a0b341466148f3997e23cc66148f1999223c466149c9939233224e1c9c3198d27164e28cc6945328a466449bd998e26f46644289851232ba513ca27199128b65168cc892e325c4664496f92de33124b5ccc912d6331212accaf04aa32c212bccaf04ae32c24ccc9991989266e4cd8cc4928f251c66249499292331a4a1ccc51286331a4f9c9f3198d0b061608cb085870b0c6584419883232da4b6ccc512da33220f9c1f3196125166628945198d072665681c9195d072e65781cb195907360e68cac83df32b40f78cb08443088465641f1995a07c465844e39966138c65646d58daa32fa368c6d1197d1b163628cbe8c2732ec3098cbe9a8f33246638cc51982353465b49bf999226fc663490f997e32dc4878cc8938333244e08cc68b2b33242ca8cb08b2733242c98cb693432684662499d933a331226fccb909be32b227accad197213d465944e5998a139465944f1998a13c465944eb995a13ac65c44ef995a13bc65944fb998a32cc27d8cac844f089c65644ed998a13b465c44e1998a138465c4223844632b2115c22b195913e66628cad09f232e2676ccbb19da330a3b3ccbb198a1d9c656435d86ba32d21a8ccb506a232ca1abc35719650d6e1ad8cb486ab0d54659435986b232d2324c649197534366638d4719890eb61d68cb2875f0ebc659434d99660d3465a434f996a0d3c65943b3876632ca1a9c353196513a665984e91971137665c84dd1965341e6598d0d197133de6628cf71965280e6568d77195513de6628cb309ee32e24bdccc31a0e332234cc69919791a7634e8cbc8c33186465f4091997602446554095997602546564093995a024c659408d995a0234655425984b232ba12fc25f1961094e657825319611b363668cbe8da71b4c65f415b996e056c6554161996e05846554163997e058c655415d997e05746554175997e05d465b416f996e05bc65f415999560564658416b996e05ac6584171996e05c4658415f9956057c6584173997e05cc658416d996205b465f4165996232dc0b28caa92eb25ec50189748f9f330466487cf197d19a63348cbe8cc732fc3318cbc8d971b2c65f46cf8d9e32fa361c6c3197d185665d8615197d05a665f8cb702d232aa47cccbf11f2330a69bcda31991240665f8cc3120232da0bbccbf196e05dc6584167997e32ac0b38cb091ff332465b88ff19851e8666087a1195d198665e8661197d1f5666487d5197d1f2665f87c91981096e12d8cae8d371a6c65e46958d2a32f234bc6971979333e65d8cab199e32f2401c803198120164028cc0846708cc656476399761d8c6604225844a32b211bc237195919163228cba8ecb33146608765195918fe31f8cba8ec332ec660876119891dae3ef81fb0c3e1daa3b6c1fb0fbe25ec3b647698fbe187c4bd8768933f267c66249a393463312091ccaf197a048c65a4119995e32f408c8caa831f063c65543ed87da32d2085ccb5021632ba083ccb5020e32aa148c291195d0a2e1458cae822332bc0888caa820b32bc0828caa821b32f40868cae8d8f1b1c65f46ef997632ac3778cbe8dd7330465f86eb19751b263648cbe8dc732f465d86e3197d34766618d1d19551bde65e8cc10dee32ea382ccc119761c146554b8799822e1c6614d159a2a32aa376ccc319761bb465f4cf19986) (ReplayFast.packedGroup 6 0x3c9e2ea8f23928236fc62c4aa987aa11e41fb859b195e111423e842b1df63b4453f82f914f21d5c43c8a3b088612d45548efd0f761f9c6088c1318f6265c4ca882512aa3c864618c1b902230fc6348c1a9c1716a42ab8e0a9e3f292478dc95514393bf64808c1f8dea248a554cefb07aa11e41f883f70192166c2218113001e00f421589790236393422280db08fa117422f868d0d12194c55489010dea1b6c36e806500b23a7c0d3859d057d2aa62ec85d70ba6195c0038aa9180e307c4088837106a2062615cc531856212a77dc59b085611146634ef98bfa1ad22cdc3d508f20fc41fb80c90b3611242198dd498a3302c6078c9318a62f446288bd49d071a342ea8e8297ab229448e888d0d112d4e58d89f198a62f52349cc7518ee328a2cdc4ef09e20f5423c83f1076e0fdc064847d08ba117c4f88a490d2615842cd843107b2044c08b8899113a003c17889f913fe29fc3c3875b1b6e11741d7892306ce017403086f503361fac4748c15174a2d4c20381511c9f3a743be82d48d27117c23e847907e20fdc06489f109de13c422e8e4d1baa3ba41d78069004e2494007805900aa014c72789ff1df220d42fa86929df332d440c897510b1393e524845d0ef61dd43c1877f12ea280453f875b1df220d465a8e4e9df30bfc06d85f502461a3c19a8e43059e0504778cf291b8f371c0c54ee999b60dfc40c800f006620d26eac1131b6e2c0e007837f075d27c653389f9137a0f6471743d5884a10fc6638437160613c4524847b09de11f425a843f087a10946ea8921124629fc38086f5122a0bfc3ad87bb0fd2302c60a8c0f1812324c5d28c53193e2f445d18bc3193a27c44ff83d50b7a14ec3d34e4b90c226521eac78709e2292423c84ef08fa119422f85510aae15742b1845b02ca2d945b38e9f1cb631a462383a719b60dfc6438eeb1c9622044dc83d49c970f5c40c800b0bea20d21eacc1d11020f5400780111dd2175c725881112aa2852775c0db01f60c140cf4ee9954a3074342868d0cae22fc003881100e63af24f8c43f14fe292421e86f50f760bfc3ad87e9182a2e945d18437084a27c43bd87831dd216f429d829b03360a5a774c5510ac605945668e9e9bab2c0c23c843709de11f427884b508ca3754768c9f91c631dd45004dd5884a10fc65a88351202292421b843d14fe247c17f875b0f76375405485ed0be20ebc4bc837f0fd2068c0d3800f1816305406d80b1020a324c5d2853b0f220cbc58b8ba30b7a33a4705c2810aba10726eac425087e240453f87bb0eb60bfc48f8cb5106a174c40d88c9149210dc21e87e9181630546078c091822324c5d28c53193e304c5e88ba316122f0c64e8c7b1baa155c2ae845b16c2320462c8e0b1c62180403986349c6315742ab845b16ce311c552856302ca331410e806900fe068c1d7800700660dfc058800e9c171c4c4ab8941132137562de8a1b07c214ec1f189af13fe1e1c34687ae998b155c6ea4b03886e10fc21e8425198a331c5248e3114fe2c0c65a890112920d543dd83b500d202a4501875705fe134c7798c15174a2c2410f81ab090937562ae85631c152c0e21f8425087a10dc6628cc71c6229fc5248b031baa27d44a48481076a248c1d680a91b6e280c37a8199033a064c66d875705fe134c3dd8e7110321fa429d83d5182a396c5d28551174616f25b1cc8516c6116a6eac425087a10fc21b8cc5198e38c453f8b031baa25e41a984849bc707ac6f1845a9bab109421e843f086e331c7688dd5076a0ecc771c3531dc30dfc0074edf8f223b4e6cc85bc9bab3b446628e3114fe248c581845d08be1bd448a83b507660d5466d881907aa396c2a8859d1da60be429d87570f760034524845d0fd230545d28ba30b7a134c3b48dd49da70c140828e329da333147188a7f160629240548db714061d5c0ad82ff09a6248c37a8199033a1eec3f48c15174a2e8c24283a51cf23a7c0698551052614ec2de4eb7850209147724b03949206ac75b80690152280c3ab82ff09a6087c5818c77181a248c37a87bb1de53ade23f83b49c6338c44908dc5122a1c0465a8eb706aa20d404d85f49d6f32d4755c35507693a0e34686890bae2f02718c9491c4332d44904dd5848608fc0fc830a9abf0bfc2698ef319933cbc4cb4cc794ce38ba662c45d128a29e44d389211c5e330e4268950997f120c0e74cb7886a111c658c4f30ba215e46834907997e241c65b42cd859a32c2657cf39195d26b66628cc7135a3322660cf2b195d32e66578f27197128d665f8cc7146a332265eccc71e463302659ccc51e4232e2656cf1f19710df66568cb3196e0df46584cbb995e32b478d8cb2967b330c6608d5f198d1b6665e86d9197d0e4e1c98b3c8fbf0e4c76941838fbe060a65accc31baa32da273ccad09ce3312655ccc3197232c47688cc0924b32ec7418cb28ce332bc65c89251961187e6608caf196a32ac7188cc284cf32fc7108cc28303099c0c086711dc1082e0c0820b198107ee0fd81810c3e3ada700ccc91c02330a11ec23d19593a9e65a8ee3195d28ce6648cc1198628cc6584e7d83f639f46584e9d83f63bec6584e499c9232c2565ccb3159632d267fccff19612ad665b8cb9156a32d2688cd1119693a466598cb71de232d2517ccc3196e32cc5178cb49d1f3bac65945cd997233242e68cb29253))))) (q (q (q (ReplayFast.packedGroup 6 0x36c7058b61001e10dc0834b61807a14fc3c98a5b0fd6302c60a8c93174a2c5c5e88c9117460a1414081ad0362296c2678ce90b7a157422d8b6116ce2da46408c47180e2e9c62c8c1d154a2fbc6ba80071362283405f87150fca303c6298bc30d0a3ecc40885e90c06219404486389f6722ec41489ee9c1714fc3c98a5b099e036c39e87590ca2193c2e98437020e003c30a87bb0fce302c60a8c93174a2c5c5e88ba30d0a16f432b8e0a9f6310ac6ff4faf886e046a7d6ca6d1b893eae52d84cf0a0a1d6c24287e512563ea64c88a0713d13e9e51d8dc49bab338c0cd83111baa3e8651d8a631b8937561888fa1182a2e945d18dd50a7e0f527d2c5f90c953e860cb8ce306160d8418882d91f413e8e3ad8f9a9f43117c1ea87931f361d6c3f54f9d9a6e1b7a7cdccf7076937561b0830b19c6065c18882d913ee3e6c1ea879301b6119463f83b5096a13c42de875b0aa23754212837f001e02c40648e5b11fe1fac6058c93162e382a6eac55113ee036c0838dd5001e0ffc1fe85590ac2154c01e806108b62d9c6238aa51f393e7e3ed86de9f3b1fac6058c0f1926314c58b8be1050a0a040d68245000e0b5c05f87b30d761f6a7cdc43f08663e660838dd486c30c2c671819703360c4416c8f9506c20d3421f82d90622066c0cb8ce306163e541b08355069a109461e4f979c02248a6ccc7db0db90d8629f879314b6120423c89f708ba133c22283611b323e5a711cc691c453e5e2de842b086e15441ad83ed196a396a1b0c73d0eb61d6473589a906c229b442989509f2b0f5418843618c9620cc1b085f902353e4e30a864a8c33186440c4b4b99262d2a7c8ca651da13e3e53c8dc49f1b07dc16b4f8b8f060a6a7c4c73d0eae19427a8c2d906020be41768f510351169616c830105f20bfc176808d0b493e1e3b28e6a8b4b3d342d24f858c2a3e0e3b6864e9f03331410e4f7f8bda20d27bec6f912453dee12282b89ef3047c0074f77808a3c727b8c45f1ee13dd60798aca9ee70d341d64f71869a37cc1f880c907b13dbe3ab875b1ba53db673880c7052d3dae0d5821e9ed326fc4fc4f6780c20e427b2c02d0be93d8e12b82969ec30f1c7904f5f91f624827a5c34d1e953d761da8f5b80ae0e427acc6ed1b893d5e46489209eab11f424083ac9ea715442b0856302ca3a7a7a8c1a7022227da7a7c73d0eae193a7a6c1050222003a7a5ce4d07e13afe4748ebe9e9311f424083b09e8f0d341f84f4589de3d060e58d489e7f0a4c3bb8e709e7b1da41214f3b88fa3b42793ce0112413b4e2698a611da53b7e51d8a7914fe134c3ab8ede98ff0ebc23c83b2953711ec23f83ac8b37044c4bc450399b60eb21eac3d50a06166c224844508660d341fb8ce7022636dc007837f0761166e2cd850307aa2a6c1a683f707e2032479383b5075a31fc6ea4f2787aa140c54d834d07ee0fc406484311b6e0ed263fc027013e0dfc0564a9b88862a6c3848b4194fe371254dc4430856166c1ea8a9b168231fc3c387911402046c664c48107ed31fe17c8e2f149e3b44495894510f21d5c2688cc90fd52d0654d83d5195e0fdc2408ed09537110c215859b0a060f5422e845f147629e45338879153632bc1fb83f508fe0d6c1ac83c71c9a32d44bc800f10320e3474f859d060a067c738808d00b21e1c799895310b12a6e54d87870f22046c38083f71d460d6c1ac85f695372a6c08d870118fd2a6e17c8a7909a21d5c43c8a67147611943f58c0b182a303c6088c93174a314c6098b1717a22d045e18c7b132e26544a9895912aa255c54d8cb512461bd479d83f707e2339c06d81131c9a003c7418819104a0e3479388590bf618ca79dc33708fe0d644bc8f3b020e0fb40cc819b001e39e41b38061074202246a44f3b92f2117422f83f5078e39340078819071a216474f85fb00b2167431c80891c5534e618581a6953724ac232881b06b60fdc24280db03560a1469c8f2716ce1a343428c47110e2a6a2cdc50307aa3cec79e8f411e7e3d0c53f87910b353d0e2218e369e830d3479083f701920fc279fc42b088632bc48a8c7e9e7b3cec37c8f3d0856110c08d8c7e9e7b0d34790810f07ed3cee224844501523ce61a683b48b37140c1ea859b129212041fb83f101923c842158443196a3cae48a89229e4324941da459b8a060f5479084430b3638da790c34d15960fdc1f8802f076a032409380a88b370f542158443122a166c63fc3f706b630f665a892295532404491459b94ce10ac221891507aa044c4bc8107001e2aa451d82f90fce302c6498b1717a2166a554c7b30f76240430a86de8b37110c48a842b01b6302464f8c9d14ce28ec17c850307aa248c4648cb51202206c1ad88350f7612142e981ab0d1a1a1414286550b5214ac4618a1b137231fc61e450387aa117423e847907ee0fc406d80c90b3611142158443195e044c08d8979001e3bec55489150122381c0d389231b8a0b644648cb5120228ec53c8a7f103620d43dd85030ba61f9c1858c0b1812158c6498c9f17a2327434686851e3e19547904efb8f0e1e4453f8a0095530f5423c83f70b3632bc222847d1da228ec53c8a7f0eae0be43f58d2507aa11e41fb859b195e111423e8efb1da229fc17c8a790eae21e451d84430236036c25a846515521fac4068c11182631ec4cb899512ae3c9c34688870d09) (ReplayFast.packedGroup 6 0x2e9457285231fa3062c06d83f49f9f17242e883b30a3e024c231832d0b013dc644a8920907f3dc41a6883e9d2302b43c987870f1a3eec500822f06fe3a4423e83d51e9217242e88093065a1612748c787015a1e4c3c68fbb13fa08bc56189731d22118c7e684491c413f366838fc58afe1722748c37f001a1e343c98787078a270428f84190836014c65a844914960ecc74884f69f7708bc56189731f8a2a0453c843107aa32d46b8800f06fe3f3423183c50836147c7dd4fcd801e0dfc65a8ec507923934029841b1f97127c1d94fc983a23522762c37f196a206473d805300be0ecc25288589cf739e473d8ec51f8f0fb41d64fc5947608bc5618973089210d453e8a6b1ae2003c1bf8e9109d23dca7e1c77b0efe1b82748c00f06fe00f417b8e910af20f1455a8d1107ea2324483813100a6036c3dd8fbb135e0ecc27a8ef3182a303c6048ba518a6327c5728be1193a062c35e8a15010a3c727ddc91313fd3a460078d0708c638d42bf83b300a63a4420c8fb71ef7393440c4d71821e2fb61e383f4958704846fe4973845e0d441fb83f101b60484087800f12e62b0c2248435078a0dfc5edcd0707592b0e51d800f06a20bdc5408a7914ce10c41ea83c506fe118c1d683af09c6128c24f806900a63dbc19a8e9112021eec3f48c15174a2b940c58141059925ce117835107ee043c090800f01b60fc440a82f7140227f46a089490a46118c1ec8e35075a0ebc26e84e30946127c03480531ede112419a8a611ae208443dd877b0fd20b54347cc1502823efa117c443087210b42238a81140227f4117812107260fc41e28e2112922484231841308221dec2e484f30f06137c251832d05ad0e4e4188392845f0fdc418839300721dfc34e40ad8f0e3ee40568443087210b409183f707ea0f141178901196a23fc20887bb06b620c441984631d461a3c48f8bdb140217242798c9f1482137c65982d918123bca117c12307ea0f1c1e283f71246248437c8a8714ea2fb40078ac310260d6c41984630d3a15fc1c48e9f0f02016c4b9829b053212cc0e7822e97db048c01c80350d3a1e0414d4ac386c611fc14d87811f7502b6056843d0862048c5618bed1d89391672281ea9d8b0fdc1fa834d069e0d441e28e4d078e118c00788191c6a0ecc77780591d892fb609183f707ea0d341a7835107460f1472683c708c6003c40c8e7b094a017c42c4ac3815a10f409184311f7217ce6688cb4823f28544e98990815b3ee43c38ac3015a341c27484f5023e109c09183f707ea0d3c29081cf0535047e27b84f505fa13a46838901196a23fc2bc87bb148e3bcc60a8c0f174a314c5728be1023e1a3c2f981cf04ba0a6a347c8c91d461a7448f865309e63ec4183411f9a0e15e465a890109ea036c086811f001e1a3c5f683070b8a05046e2818b010a1be25f6c901119213cc48f86950ca63ec412b877902e20b4a347c11f021a003c1bf8d070af213d4274868f106637141d781cf0b8a014c14b8521083102b64648fb9015a2fb42138901196a23fc2bc87bb0b92171c51d8a87123e0b6418383191de6050460a8c0f174a314c5728be10d76194c34d869501b617b47b5c08503152fb622f812307ee0fd41a7851b0a422fb42e340ad9f7202b409183f707ea37a41a6834f11320f64069829917db0a6c0e78318815b3ee42138cb51a0a2fb405683ad1ed620cc1eb80d70d3902b665a8e35082a0dfc23185c90b8e0d5448f8319076a3a8c2f980ad0bd93dae65a8901075a0ecc1aa883308c63a8c34e857f123e172c20c830701a20a7a5f6c10d023e003c1eb837f075a0ecc1aa805308c615fc20c4ac39f721e1c5f6842702460fdc1fa834d069e0d447b58ac308c63f044918f7b0df13f061c18385001e0f3c40c4f7b87663dec1ec889f1f7717dc34e4f7b81a607ec18c8298958711841e583cd001e20641c38ac29ed7341c29089210b8a0a625f6cf7b09ee13d43ad82fd1a0e12d47dc87871246248467886f9147629d454085c5010a1eec3c58ef317da305412a8ba5052e2c247b54f7b9ef615e47e04f7b9f721e1c7dd8e3508c63f042a88d270b0a1efc1758923124233c437c8a3b150e2a042e181410eae1e2c7948bed182a072c5d2829716563dea7e0cfb90b8e172416c8307063228ec5438a7515021d6c3c5892317db1efc67886f91e5205040428c15174a2b940c5818303b2075438a8be917da32146238b57154a113407580df000d3eee7dd83b3075a00ac7774fbf974a2b940c54fbb9f721e1c693857f0b0a3eec2314fbd83a63d027ddc2eb124624841d98a9b19e21be451d8a870b8601a473881410eae036c7784eef88363bbc74f4fb9888e1124220843502460fd41fb83c5078e39341a7834d06a2341c231800f103215fc71a8fb71d220eca7dbc84d076601542594fb588b626e45b28c69190d3ec60a086ba9f5f1d9c3274fab869a13bc1d84f9590a20e3a705c79f13f53756276894514fa39aa1b0c3111baa11141b04c7598ea350269dc6150c9d31d63ba89f89747236469d4b6186ce019a1b0c31106163754267836119c6065c0cd80db05b211947ca8a5b0f2614fc7d78fb116c21d6c5488ba30b7a10dc7a18107011221e400787eb1e6600f460a8957174a3314584821c974714fc3c98b9b173a2e846498c7718262c5c6488c7518220a140d58faa96c3)) (q (ReplayFast.packedGroup 6 0x253c4d35061860e358a82fc3210ba13cd62bc84f2954b075c0ea81d9000e2a745528c85188e31945b38f351af53dce66d8f72a0bb25444d3505b848e11d414350598b0a0c342e550579a022b7282acb910ae9414e18e9048a0a30c1c827c58509e5413637889011a352d365d28b4ca0970c84824c4f3208f15e465985d0a08b014c0bf50438f4241063e68804a07f1e8481ec7c9100940ee279858309da174281cc1510d3d40de32b8dfaa06b15b450d50338ec21942818c7230046071a5b4cb6908b540be323865100b21872816c3ef179940ae12b82d0a053160c2e550278a3a168c12b50258f4a0974811c299052e00bc0e75021835e06c449f4eb39d661af280fc02702592f466058c0f1926314c5e88bc30c7217fc2fe8e82a03b058c30d4d6f990235ba6a5c0691a953a666408e98a037194c3c24e178cbe1c5470b8bc6a03305b436e50118af640426d6c45b1b5a2e2280bc31d0ba140561228784a0271dac6e050118b02118a807c30704ae4012806c6470c9e00b42fc500b8f7e15c409f82b8a01326843cf89c713f5401e237821ea00b0a6414b802f197d400e4a28582a0031be46e24fff896a0eca7fec64f0ca2213c41988189ff720cc1fb4ff994da269a44fc69b1d46227c06b83d90a420a6c1fb80351fd13dfe1a88f7e9fef099c4914ff594da3c9a331c66311413fce4e384629fe3299c7934fef94f224827f6c39307ed3fae00580d70d361a7437c8fe9906617da7f3c035039d3f0e3c78793024505f609183f482532a0449040ad8f0e02b43c7879102fa04a42188427086a10b45408a0113fa335c7f3892107e20d445408fd9112a36847378fc29fcf3f5c069810b05360a6465f83189f870fc41fa835102163f3c40c8267109e1c3449283b300ce13740fa84f4825305f405687910252111c22484411f86335c007837f1fca0f146838fe71d3e15fc7b984629fcf0dfc7f289759c9a25d27f2c3f108323bc61a6868e92eb0dfc1e284111a0e0eb41a6835108c63edc40c41298f0e02b43c787910f1205f40948a3b150229e4533843d08860c041ea8e9119ae003c01e837f079228bc1e28463090e39ec76288c91202206c1a887bb15d60ebc1d68069124a024c7b784b51c5a3bcc60a8c0f174a314c5848be11786087472387370d6a19ce3398634825304a44ba843d1d2125d60948fc300163a4421c8fd905d603cc50089fd135e3f8c4908cb511fe24044a1814112ea291c7b780691de13f8e240883106c93f0e2208e908d1f15e47f241298252111c2248441196e0b6434783189ee31b7c3bc86da8d1f3f6450089fd1ee20dfc7f383c51fc6341c7e68e9f1d1e118c35f8d27069a3d2452e87bf15d60164779868f1f853f9e1f88419069a147c7f2c57f08c53f8e1e284111eef341c2e44129825210f42218e1319ae003c1bf8921196a24041a8870d15cb24941d74129825228044fe8f7100122b941c98aeb1eee24827f0cd271d3d3dde4fe8f71001228041c983f1078a32d447f8901082235044a48a470f761724279846309be0b6418380830d1e3bca572c97306fe28ba094c43902510a7e73c8e9f0a360f5a094cfd901e627f44d7829f025200c401389759b8a0bac4908e2f076a232448087bf09ee13d43868141148e3bcc60a8c0f18122e946298c9f15ca2f8464e818b0d7a3ddc50a429f93fa26bc6e28a011fb20bac4908e2f119232d448087bf1062250c3868141148e3c8425a8d0709ea14943ad8ef3053630546078c0903562e946298c9f16122f8464e821f04321af450a80411e3905f605687910f1e1e1c0be8441087a10e42138a811fb225d45008921196a240420b8831053e0eba7efc9c313f925d6540800b018a033414d8299063232fc500417d815a1e443c7878712ea10c421a8a8113fa05f47eec10b1fb7033c1fa417d886210b421a8a811fb23f5c1f8835102fa099c4904fd9860e2b527ebc89d0a460f624bac0ad0f1e1e443c389750886111c5408a0113fa3dc4004839307e2104c4904f719d223f3c00783f7006a3e2a4bac0ad0f2225d42248f709fab39341fa4f719ee23f4e7e9834f1d22003a7e9c3f71f9f042c08e800e9ee305d438781710f7a0bac02f805306fe00240988f7101b63f2c1f88351172a2ad44858a4b076613dc27a8ef3182a2e94572818b010a3e925cac37f17293f2e1e283ed1f77341c1d84f7180a60dfc1fa83c5172b341c1d94975815a1e3c3c88b9519ae3a444ba800e9d23042c5f64cd7823a37f24bac00d06fe014c02f83af06a232d440c8ec51242216453c897514cd2e56056878f0f221e1c6828e4d1e960fd4085811d07b6003c1bf841b172a27147e58462972b20544ff89fd122629e241fc95716d515ce20d8419196a0d446ab83af07b7014c66b422f87b620c41d64211818a1062056c787015a1e4c117878d107e110421e8427150228044fe8dc5042226bc37c8a8105ee248471788c9196a1eec4a18a470eae1fa46048c9f193a286c50a855112b2255c2e484f30e2a341c27a832d17e2141c2b98b97172925ce2918d07124210442e4483f8f0e02b43c9822f12e62b0c41f800f021e35c41fa843501ae1a6c34e85f70df120fe3c380ad0f261e347dd89fd12e608bc17b8e91086210d441f8f7110320e1c4908dc504ce380437c81430f763f3c68384f709ea291c7798085182a) (ReplayFast.packedGroup 6 0x31a45da4bab98d22eaa5f8cc8517e12dc66428b70800f32140034bff990a320a5f5cc8518b52ea66428ba8974b32045f54b3599022cd224ecba5093911de5d2847681872e940614025974a009258fcba5163d1cee609873a96f3304c5bc4bd798262f5a5f1cc1317c52c766098b1c97f7314c5fd4a9d98a62a725fbcc7717ed2fce63b8bf2970b31dc5c24b7598ee2dd2564cc7715912af663b8abc80a331dc02848939926224a416cc9310591c9e64987268a33324c28c4ac199262b02558cc9315612fe664f8bf897eb327c5fa4b83993e2e0a5b6cc9f16d92ade64f8ab6912730dc4494bfd9876224a5fdcc3911252fe661a8892909730b44254bf79852212a5facc27109520b6611882c97e730944164811984220425f8cc1910212fae60b88108e77300439d4be998061cea5c2cbff0e752e0e5fd873a97032ff439d472797e61c9a5bccbf90e4d2dde5fb872696eb2fd4393471597e21c525b9cbeb0e292dc65f487148a332e0c28c4b6f970a14625b6cb810a3112765bc849c96cb2ddc24e4ac996ea1272562cb73093911de5b8847695832db423b4abd96de11da22dcb6508b5030e56480c280a32b140284ab795820142012cabd00492ac65588024953b2adc0124007953a001a89bcdf3069a0fc4064845f07b2205c22e83d5150237147eb89fd0d22341c2e8819b051e049c0048181226b0e441d851339cce041c1858d7f215d2f0e5e18a029cf738d473d50b7947a42da08fca3d023d3b160068ec4a1e322ec8784edf85e23b7a6f8ca6b1be1060e17381829e130bbc7844e0585ce38127f5c0c91fd52aee2698aba9da71d6c7694d5f94c2357a812c45f2049161e22485869f6f29944fe4385870a3eda799ca611e65351e5328d469a3b3474384420b9476082a68ac2e11a2934d669a8164a21b0b9c88650b9817642e2859d0b3215d402e175900aa01329ec8044df7889237da6f6ca6d1bd93bae0798eea9afb1efc6be4f0f85d23c3a6fac9151be931d64a18c74845f3d541174fcd88c23f3277dc79b1df535ae2b08d6a81570bb40554d4d89a63532670ca5d19c144c6375903ea25f29ac350512d94d61732895c3191e69412e544904aa0870c248214f5194e240ea2c8ca7b1ac10df62c8837c945705dc5154f43888a3d0a65bc449196d19c6183867088431c042104e0f94f2383a2d2c5a51ea144a62c28e5aa24f186c36d51259cce04246bf512382e2003a7bcc10d1ef144862928298a23f3bfc4cb511d8b0a05dc74f511b9ce20a640e48253001d44660e58e70a22f05b40075115800a1842889c931132144465e3865ca21f27044fd4eb59ca63ad410e510d83b21ee415d510b8aa213ca884c365075d441e0e982baa20b127c14c8e710a3a11ec23151038eb6430a880c3b321ff01a40c550fd89ea174287dc24721c543e61228280a1ef18743244b2b89ea3c8258bc5f90c912c2616d90f30fca09241238c0b182a324c5d28b1716562c2487ac285057607f487150f385020ae45858b14a1e3175c47a8ec30d1943be2b88a3d05b61f945b38c0912aa239464ecc9f193943b60d68284a1d7180431c50e98d1a354c31d50e785ce294c3de8ef2a1cb073c14950e385b6087410f81d703aa06bc0d682608e531a24394868ca1c3175431d50df947a27ac4f789b11e32265463e8ba51612394c10e81d71e0728f478150a58ba2429427950dd92b2265264ecc9d14393cde60e8115021225e4648cd7f034d30760d481a502b635fa608c76f10112d9e51e82db0eb61efc3c987e5181630546048c1119262e9464f8c1319222c245bc8bfb18f627bc4f5892d125e26c47608d651022076460b8c1d0e7632046238c2f16ce3cdc260856f1ca6265424e83970c5221f286dce6d0bc23c7257bcc6915ed436615c82450525435e27a8dd319b60eca86ac7a11009434e3ab87eaa1a305bc00750cf812643361bf83b2a19717bc32550c992aa2652736c8110c1e39b460c436b907a204443e8c17190230ba1b4c36b06d238fa863c5fb0c954316529878f0fd5430e5238f28a18304c42fd86daa17f349c20d4bad988e2eb285ec6610dad42ee6de85e8a173050409c902da05a197a85bc9e5216b25fc50c50af834e42bc0d450b3812202744fb800f020e0692858c0ff212e42be08989f6a13b42ac6bf81a7213a06a2856c113001d42ae083815d03492fbe5f78714a15324c44f750a78b061722852c49f0a02117c2d150a39ca6428610f8be183aa34fa5e1c069013235fc05387e7020e1d5c43c8c0f034a314c098897902ba2f845e188e917a21aec33b863aa13f041c84ec11302c6003a84dc6890cae195471c5099935e286a84bc1a7034a041c6db50958982424e0eb821ca1233bfc4f7508f861a174451b857b09e5423684085c6a1170d34844d0110b8d421e18685850b8e28dc842c3c507e9420e0e48292a1030f1451b507f8fce1fac3de87570dd93cd62e88f35146d41f649785e8a0f70c642e884f309ea28dc83cc42d0af141de27a83b2a0eb1ddc1495073860e13ca79bcf370a66151422d50718f6e34f2837c387075d21be4378d30a0db37140428b86a0d726bc4a98a3095330874729821f03ae07540038a99153a32046428ae718ca25a44c88931125e071a747c0831d1d41a66838cdb1569419e1888d62a0cb1a2434686550cae175c2ec8e38a0c7))) (q (q (ReplayFast.packedGroup 6 0x21e426a8699132a194c50886ba87d33b744d58757148e1efc15c82bb221a07540eb8de50f2609248b383e91e05379618e81a91bca46c28f6c8e90ae21af435d8a1b057217fc3008653017e223c34c865d23362f1c00887d1103617da8f3d1e31f2e1c048f38f8f0b4a293c2b181310f7e1d5c3f48c15181e370c4d58e97015609142128979002247b42de843709a6131c25d91b1062e091c12491ef9cbe2da45e68d170c021af435b88dd0cb947b629d91c1053600dc75151e78e0216947cb8a4f0ac61efc29e842523ce2e846cb87e90fce1d643c983171839479e4bc85bd086e12d404d83b3082e248a8f1c70123c6368438091e323d605748f482e722c200440b4816302623e5c26d91e6a3d72a1c6e251e9864635fc0d451e78ae21efc52087570fca30544d58c0d1e5a3b7488691e5063a06a489d8de580d221e426a821f1bca265a8f2c5710f7e29043f28c1513560aec0eb81d5221a0ae42a390ef0492459c1f4ceff099a06bc23b83e91611136e38087870f26136c18e81a8a3c710940b451df9192248a8ebc7011f2e46e65488dc4a35b35fc8d5c317035146a63b686169f2f46a43808f972356046a7cbc701235a475c6678f96a21331fc88451ada3ae46a43808fad235a108408d85d31b8a28ec5398a672372470c89991df23ca478c4fb51e58eae16940d181a500d20c1429f879321a6305c60a8c0f1dba2ae410e821f0c6a18ec24981ad0bfa180443c81ed1b6e2bd48eec0b1000d46e63808fad23ae46b408d8dc514e646a42d2869b0ca647748dc51e380720fda8f0c7d31009477e8eb87011a6e059c3ed841f0dbe016414e51dd94c21ef43ab87e9181e3a5c49188ff02a223f28edcbb918d947662f791baa3af1c048d6811b124638047fd91baa3ab00b48dd51d38346069403483050c72087c10e863b0bfa18040d6849b0bd647460f68afd1761473e19780a6a39b29cc6e251cb8bfa15542ad8e5f18de25a28e4c02b07ed471e0b38d98a38b018c32551c389a613441858a031d01470629e853b0f5d46fe3808922a37b17b48ddc7730d3146e638091b79a6e248a8dac88b13d546ce4968ccca36306a40d2815b1b6d46be0478161034546b68d487012357248c21288fea3531c048d3ca751b89469611d84eb03a1468e18884f2a34329dc19085cca14f0d34853519f97962d1a8cec5791a21466e1f78bcd0cb946665b48d1912b215bc4d88a1ea32f1f443058aa0a32b1fa43f387590f2644aa8c9c73d0eb213e473551919a4e242c72d518f92da37028c6c0850eba460a8c5ce9f231325d420c518780ba016c25946678cce185a8c2ccdb075d460e439863aa28b014c8a251818832396c4288910a2ff0dfc7f283c5082230928bec8d5119e34624deca6b140227f42e489bd0b06252440c515794d6455a8bdc9c113f945e65359154a2ef1a4c50a483f932e2634260883ea2eb1b8c2f68694a2e713d4867517180120034092516f8012003409286e902c6023c0d3516d822a0424007490982ea0dfc74f49039212240c40c516b97de31b44b34339835a0ce4012516994fa13cc4fe85d10a3e32ca8b3c2e70fca30544d5916585720aec123824922c7075c130512f864644ba801ca7d200627f44e08cb2a2c3058c0ae800e988b23bc3e88c44a00729f42e490031401457e52587bf0fcd457639085eaa2b70fd47eb89fca2b329ac3d785c922af27f44e08d06a17b1b8c85e51559a4e17228a9c86910ba2a9a8a8c4f714fa37046ea8e6b2296250c257885507223d6c00483650769453e5d286051d31453653885cc84b30c64738829903960964231514b845e39aa8a4c7c90cc2390a8a3cdbf0c062e92367c1a503521b3c0b1815d0d324516016800ea28702740488191001e199434c864122831dc4721513f834a06a40b1815d227b02740074e298eb238a448e513b834a06a40ae8db69bd713543ae8f151bd544e67378ea2a0af1b2c34a80330bda415a697c799036224bc697827ca0af213c30a8819001e225406387849fd3415c1424edf8a8e0fd2769c1b10eaa24bc3938b01042d39be1da83b3106639ba6fbc87310ee357e27b83b4993f1f2464f86610f3a1a6c34a80c50066003a64fc05f21792dbe2b48b6e99271984648c7c90db92dbe1248b6e990b24b44f24b6f8a6626cc5b74c838e9232064ab899498ef1e7434d4c698bde3a8a633c5ef18bb198434c4c5b821e04840074c5380723fa2331c6610d321a6c2f785ed0ee21dd436b805f0c26003c40c80cf0cc5311e2f6864a98831a6c3b886dc98770c8c6484c398cc21b6a61bc323213930d653885c8985b05d474f80650dbd30a66f98228984f396c1e28c259a0e171a4a3c355128e1212611c7a50d350e2e18c83f7146e1f7c0e48ea686b30e341c5800f06b2118a610ccdb1dde0eca5e1ca471785306676f8a80953f29b454f4c1785fe3b4a603c75b1abd082e528820a972f29946fb4b8f972e2e3a5bfcb9716fd2d7e5cb8b5e95e32e5c5784b33972e2cca5a4cb9716912bf65cb8afc97df301c5f74bcb980e2f2a5dccc0717712ebe6038bae95b3301c56c4ad3980e2b4a57dcc0715f5304e6238c409793311c5e44bb7988e2eda5adcc4716b52cbe6238b2e968b311c5a24b39988e2ce23e8cc690fa12dce6348b7288b731a422d4aa198d22a82601cc6918cd30066348c5c976b) (ReplayFast.packedGroup 6 0x323287ac32f03522de621580a88e730cfc3808739014e46aa39cc70123ae1ebc34d833f1d4617bc21283f501ae003c048876d0ccd1086127860f176e2c3a19fc701067e2c2419f8701113e108419f8f970e022de406d8119022a046c8b68979240e48245a087c70a76292416f856309a616f45ce875d0e723cb45cd8d01240a46fa5bccf971492158c210833f0e0243d416f920b0f8e4844269875d168214fc2de8b99173a2e845858d931e5a1ce426d921505720aec9098b78a42b04c40a6814703463774034821f03623b5a5bcc2b90576091c12481d503ae0fbc8718eff0e2a07f45bc5213848e09240eb90e31dfe18bc4cb4b798f322de2908c325183946fe3e382df1492158c269875d0b7a2e6c5cc8b9d1b122c2c6c9873907d21c548df920f828e483612382b8a4170cfc3808c778cc231da904c70108422aa287ac701063e1eac8d88f370352069405791451d45108619f84210e022c265428dc488430cfc3808421113f2a2c6e246cfa1e609241238b9b17322e746808b0b1b2643d2210c33f0e02108416c82df05ca04643d581a9034a35fc068869a88432d9c367833f1f2e1c0421284211682227c19281a9034a35fc06880cf24121a6244fca4909a605443e385710a7e16f45cc8b0b1cc22c22210c7010f56108444f920998a6355a7fdce530c522fa2367c33f084a046c3808dc512461b3c13387f71ff63a8a903c325011a069a902c8ab117a392c0d887990509392e5f78d651c963462901c9971e3226528dfc4d309b60fbc0398eb489b706b403f821e87d324bc3cc89ee867f1c0426d91eb09b61c041f4810922da0cfc0b08c3b0eb246fc01e811905c2046c06d8f970f7e291c7798c0b181a340439c91f11b4148064a085eb23ff2ebc63051f185c21e4c2a391ed85020a141238d3e8e7307642fe895717090cfe8df84db07d245b401e811902363e5c38091eb11d205442b882e10f7e291c3ab87e9182a303c6048c0d13563a5c6c682b905761af435d8a1d1436092412387390bfe223c4ac919b0cba2f1c57b87d116e6116c0f5833f036224cc2668541157946fe26d83e922da00f408c811b0212045406d870122c247ac61d8757155243be7cb870123d636842b88a4705c21efc3c9854721de1f9445588bd181630246808d8d050a0a040d681b1048e0fbc6dd88e51021136e1f4811905c245b408d8f970f7e1c042b18a4f0a76136c8df8f8f0eae1fa460a8dc30b7a10dc25a84d3219d46fe1f48b67884a046a26dc3e90232046c29d8f97149e158c8b682e102121efc3c984250fce30546e185bd086e12d46db90cc87d31c0426d8da10e02136c8f591f107d247b426d8701034a0c8c3ac82d91f2e1efc52087e9181e2ae48df8cb5103623246048d8d182a3b7418e81a300d23af48fe91f30ad215bc5b18ae916ae2a9c228854711562d9a8f9ca1b23e626c455351fd899a47e60d7821ea3e7287450d8dbb12b226cc0d891f315d1136e8f8870107d206940d18f970f7e293c8fc8f8f05b21d5c3f48c15181e3b7455c84db0eae0b6403484d3065e087c3d781ab1d461a6c14d85d301aa18ec43c8db6a3f347c438083e9034647e43ac84daa3f710dc6b851f98e020fa40d191f123f2136e6bf84db1ae147e68f68f97149e1c041f481a505b21efc3f48c091b1a303c55c8c151dba370c0d1806923e2158c8eb832f23ee16f410f821d0a7a14e429681d903ae3a445b18d6f1b6e31945739031124618ec464886512ce28728fbcc091b1a303c74b8f970e0212e426284cf1b6e248c05888c9196a286c40d89b11366116c5748bc7154e19742ff86b4a3e347b438083e9034a0b647cb815123ee0c8c3ac8fa723e147de8f681510e020fa40d282d91f2e1efc5278f0723e21f9c3ab8759062e47d66e2879314f147b63808aa90e0247b46d08f970ae21c048f691eb0eae291c1f481a5063a0c8c16c81a300d21efc3c987e5182a302476e8d8d237e23241338a1d1436206c4ac8955136226cc6dd88110362397c8f9c4cd043d47b63808aa9084a479e380892304ce10ac66844db886e280a1f4cf970e0204c41f484db23ce47ac523875723e647c48f651f385ce3f6c8f451f18f7e3c1c3f451e789b60fa40988f970f7e1c0452785a523ce3c1c8f6d1ed12f147be71a83b0a3db1c041fb80390d321dcc21051e78e0216947cb8a4f0fce1fa43c387570eb21a6c6e280d114f235fc3c991aa9e0f30546078c0913563a5c584cd8d23d9136e1f481311f2e1c048b0816302d200442b891c903520b647838c37063a1d6426d8a811a362b3e1fb835d04cd136e7cb870123d6291c61b87bf09b61f9460a89ab05720aec12381d522ce2a842668545159e040458451e389f60ed286cc34f07693c1e1f4916102d210ac56143e99f2e1c048f191e723d60fa416c82e7035230748f4809901a21a642fb881510260fe44914de58012002c0bf43e9a3ce478c7cb87011b421efc0988a470eae1fa460a89ab181e3a5c6048d8d23da056c8f48979181a3cb41f48547063a06a46f2802921b10fa63df8131148e1d5c3f48c151356303c74b8c091b1a47b44bc801102b647a46068f2d1dba302c6c48d0107d215a42b78de5063a1e4c78382b504fe0a040ea81af01c60982783c56f0ad20a8c1238f07099a47ba783d0e3043201cc7834de582b604c40d491b1228a)) (q (ReplayFast.packedGroup 6 0xc4c542879d20810c4e38082bf0626227a3fbc79d10090c4e38081f5057e0c4c671842502ca1fdc0d2475f83da0dec19fcb3915f10c4e38081f519c63a0408d8313034a27dc8a291d51d450afe380833f23d60cfc3808f8f0e0207d43c6875f02ca0afc08d81a5060a068c03485a5067e383c26787591f2e293c8fa87eb182a3b7410f81b1035e087426d8c0f1572370c29f8c670b7a33a4002855d198a2ba439b8bad1cfd383e6db892712450afe21b82be883f1eec3f442bf857e45b401e81190a76042408a80db0e0216947cb8a4f03ea1d7c0b2833f0f1a1d64707837f1b6e1e4c63f83af07661fac724833706ca12d467b8c0b182a303c74f84191036141c6808b4b1b863a5c4648901076e03d4140828507d616f43dd81af115615745748aa71bba17fc05c86bc857f10dc0fa87010ebe05940d283050a76068c03485a51f2e293c19f878d0eb246bc707841f1b6e026c3c98c0b182a303c0588d011b863b7455c8c67096a12e426282bf0f7647dc2ab8b69175e03d468b86011cfe30860d8841d04fd03d607a90ec857f07d40b287011202199480c9127057e3082633ca4f0eb216f4674821f043a136c2ae81af16cf06c45b48d1703ba2fba3afc33f03ea1d7c54390668ebf10ac0fa87011f2e2d9c08d8a4f0ebe0c142b085a5067e1e34707841f0f2614fc6058c15181234046e18d8d0b7a12d425c84c518ce1eec75f89b316d22b4c7448db701621074140827f00360402744c1a31c830ed41a789f698cf1c04491811b180b33441334b67867e1c0421291ea8db30c140d2441f867e383c38085a51f2e293c0fa878d0eb203fc18287930fca1ecc3dd8167083e36dc047866520321b6447c861a867f07d4380833f06223a045b381650b0a0694084811b22da015c02a8e9f08323b946828c038a420f5a5b3c33f0e0207d41888f97148e1d7c08d870103ea0cfc1888e811f2e291c3af8109084636da3afce810f1a1d6407f81a5015e04c40b391450f7623a434c8ea30ca61e1c35d8e630fc10cfe19f875f02361fde21b81f502ca45b408d8109022a0464380878d1b6e0dfc74083611c923a7c20c8d0507ae118427f83b28f1b0c2c8928e808ebf2d9c19f471983621e34142433f8e0216940fa91c30eae3e5c5238e67067e05940d181a500d20c143af87190f761fa460a8c0f181a3b7455c8f2d043e06c48eb87f710f218ec60389951052474a3fbc16507aa36dc724892704511d7e0fa8701067e05940d28305034601a473385a523861d5c7cb8a470a761c643dd87e9182a303c6e18edd157216f467484db23fa087c2ae843716d206c46db8baf1cfe02c472047198e022aa419fc7011f2e07d421291e70eae470c19f83050ac2399c2d28a470f7623a43f4842b182a303c6048dc31dba2ae46c685bd09b62874295853712b2255c5618b6913ee2bec5d781a300d2087410f81ed03623a2219fc42b01fd07d67cb8701067e07d460185630fee036c08c811b22da0b7c29d803d012240044918a3b150a29e44648719084a16f421b84b521991c663c987bf17362e645d08d011b1a365c1428a1d0fca1c643968b7123e230143af47f7867e07d460187f7150a38da601ca8720011fde19f87010fee43bc6338c03014d44e64d98a1898cf07d4380833f0fee43bc5b0876718070cbc3d28c668fef1c0419f81f52002248c5bc81a30fee10947ed817f00ba017c32789a308560eca3fbd1610daa432a1cac24f12ce300c58641f58e0207d444f81f5067e1c041ca8dc50fee0454084916d12f202440d387fd228543d64718f1e8fef07d4380833f072a371487787f718cd2d860d186679ad225e21cacb67067e2de4380833f03ea068c0d48dc50fee1ff434d80d10ccd07d619f8f970e021efc52383951b8a43d4540913901b6046408a8109023645b4170879312f2151c01e809118761d6c3f28c0b181a3404142828123e206b40d78249048e07644ab8d1716d22e1424384c10ade2b242fd81f516c144e687a8701067e0e546e28a811f2e291c3df8c6721de1e1c16c8323063a1d6c3f28c1518123b746c6913900d20244054809d001e135449180b121c623248ecc569237f26cc50d5139834647644bc50f58e020cfc1ca90f502320454084811b22da25e404881a7065e44e28d2c3671cf1450e4918d050c2d44e604887011246341430b8237086e433a87acf970e020cfc1ca8dc515221e8c63350ef83520694728c09d12f1319e3808ccf18790e5619f8f970e020e5406d8119022a042408d916d0122319c72883231876016c87a873d1b420b8452387bf0f2643bc3f250f5a34a0902877c2e10a8e1e4c6058d01050a06ac6a4842309e93946633839522da00f408c811b01b61d6c8774c6796ce0e5239ccc4704cd0e5619f87010e720e5419180a703510e567288f97067e1ce463388e902a21c046d0875b05c215c452387bf0f261f9460a8abf13563b7415c8249048e43d46e28395035201a405484d521c50e562e283f5076e101c1b3839501520eca1cac4d5072a438a87ac57105c21efc523875b0f261f9460a89ab057607548868c0b1a02479407a91f09ca30cfc39c8c670e020c740d481a5012205fc0688c2298cf1c0489f82392286068c63391608e733e5c19f87010e7243d405381a9034646e421587a312461a6c0688e510c2e08dc89c51ab95fa) (q (ReplayFast.packedGroup 6 0x29d41e284790f76118c3f48487182a303c6068d8f1dba2ae479683a1043a18e475e8c83009e1d7a921d1c3112e485c72a8701210e10b40fa52418aa2171a72ad217238607d444b808710f21c043ab80db0246316c17b803d085a48f491f84d52482346c47f8cb5148e1eec40d87e9182a303c76e8e931572087c26d818b0c761c8c09b8e54a483135417b808710f21d5c51d8a7515021eec3f48c15181e303476e8e9315723cb426d818b10de37ac09b8dbca47f05c42c2830d03de0b3291ec1f5112e10b4554523b8f4a0a6291cc1ef001d48de0b88ee5246b0954919ca370b8d48c60e982d6a4332a048475217912e10e40fa520b94ea45fe2c485ca912f470c38081f5242e225c16c82fd05ee13d4091921c912f470c8bf8dc50b8a225a7e3c6530d31225e90c81f5010a470c90b91a7148e1d5c3808fc71e0e02b43f58c151dba45fc18391fd181236344918897119207ec56183f5001e226401e923124420f6407480dd0f76141c68b8b6912b215b450e517f83ea470c90b91a7148e1d5c38092191f8e02b43f58c0f1d2e305476e8df3202202148bf84b51a0e087456183f507ee0f2c29081d3001e0b4477289230f6604c40b988c90d76194c905517f8e02470c90b91a7148e1d5c90c921d1f8f07d404280db18b645fc91885851b8a0dfc0b885c51f8e1062918c1f5015a1fac60a8e930316050c6e285c5244145fe62d80db03ea02148fd8fc30fd6305476e8e93031604c491881430b0a45fc613523195aa07d404289232442099c25a85c11a0e0d4410e83f10a4248be0e98ee4a443248c820826700ae0d441d6520789ea0c349038c5aa4331c048e1830d09ea485c90c921d9be6422244bc923112e410290cc4f5061a043c62d809f240d485e0fa842723861c0490c82d905fa485a90cd1c303ea109c3809219010a0c3490b5219a43207d48e191a7148e02b43ab87eb181236346078ab9182a3a4c76e8c0b1a02109c6e28a810e0248bc077854705020a140c59221035a4872917c1f5084e16141839217245b489c2e3522b926248a64d989b11c7d489e18384b51a0e087c12a922583560a4a90cc1f52386469c52380ad0eae1fac6058d011b8a2a0438080db243201a4042830d09ea48242a3828503563cf2911cd17050e34644988473117a2fca90cc0db03ea470c8d38a47015a1d5c3f58c091b1a303c55c8c151d263b746058d01084e37145408701031604c490c854705020a1491080f5243b248c05c8a470eae23244808cb50f763af409e881b23e62a8490e5221848a04c48e181f5084e371454091a70e02161418682d312461ecc05c8547181236346078ab91816362452387571192240465a8ebd027a206c3b887790d2a174c31a85fd243f487c0dd83e91a2e22ac68c521f96e636ec90ecb0d2437144412852198e02470c0fa84270b0a1d5c18392091ef204348ea837f1a0a10641eb82550b8e373e77284b51b9d485e27a91f6a42b240488e5213902a204c1fc4897876a0ecc42883f9112e482e6298698a41313d47bc81ef01263a22903c1ef1d11481610f84c103da085a8fdca8115a947de2c285c6a3eb29d42e651e7905245728e1c1f50886470a8f2cab90c71475e5d68ed6a38707d438091c323a6048c0878c5b086237141bf8171124623fc65a8a9106a20f541d78e49013e015419a82cca3ab0dfc0b88e9ea3a710f40fa51c383ea10f449181f5086217ca44dc89b139e27fa61cce630d6d30165748b2f06911c063ab81f505d61c048d390c3182a303c7498ab9180a21e4043842d0c7217ec8e180db031604c40a089011871470e602887903ea1d5c38091a72186303c55c80870c76174c8d7d1bb1d4544960038b369ed734645d7915c980b44943ab81f50e02469c8618c151d260bac6028f0701b6316c491890102823dac8b94f078be6248a602d12503ea1d5c38091a7218630246c68c151d2626ac3df8a4705d604fc2b8900b0576301406d812318b6062c123803d010a01ec6ee8af91246232450e895912ae07aa602c7570e02469c0fa813f224a430c3df8a4705d63c1c6028922a24b07d405687570e02469c8618c091b1a303c74b8c151d26302c6c48d010f7e291c1759124a33317f45795127917a0fa2892c1f50872109c6e28a81124623244808cb51a0a050435e86bb103617f430085ff0ca6449c0c58069010a01ec89284f522e61a641da83b31ef200c41aa8e350a8e049423182850162141c6ee8d17233206f476b512781be03ac1f083e52336223c4f5512580d2021427a8e6e98bb174c62e504192460ed4800c35104cd3a263b482408e0307d43ab8a610e023ca460a8c0f181226ac74b8d8d1d1210c449185630f7e29844648901196a3c7c50d81410d76206c055888f0fa2145c64389b89f2f433c0074e8983ea1c045488e128e0307d42188dfe86bf199436e42bf8e6a25a20fac70103ea0afc7c78ce303ea1c0415f8f8f06220c147448f97022a042408d916d032e0d848008923084a450c65a899f134617b441a864b06be01941d94e8983ea1c0415f8f8f06221e347448f970212065c4918d0523513e5e0fa8701057e3e3c1888e8902ca068c04880a9013a47ec0074f8f9d02024404e916d13ee0692744c2bf03ea1c04212811b0856383e56180a913ee068a39cc6150e710c4e3c38ea2857f07d438082bf19c6) (ReplayFast.packedGroup 6 0x21e426a863910de18046f54c298b0a33c475e844d18522d5c5af817102d62ea4003800f0c020d3c31c8e7f1e2621b449783e913d222144085255896a171a929c9b313d14936007809f21b132b692381f514a61d5c05687eb181a3cb46078ab9182a3a4c76e80df0e0233c40c58131027a04dc656875f249621e426a886f09b637ae6de8deaa49716146148c5b06fe46248ea475fa48e16140fa8a530eae02b43f58c151dba037c3808cf102461d7c9164cad831604c42c2908f061a247c72d83c5146e32b2923c1f514a61d5c05687eb181e3a5c60a8e931dba037c3808cf1028610b40c580db1be64044923924b245a03a406e924d0c021af446488e914ea2482926cdf3202248b40fa8143249a29d41fb925186a23c9a927c4b50b91493647486bd0bfa4812916c3072459492e186923ca48f07d421680df14a61d5c05687eb182a3a4c3808cf10286062c06d8df32022303c55c8edd0f761ed453a908f20e603a406e92050c0218d42e989211c020d444a68834a40b0fbc6ee871515f206c49024c298be630a28e1c0db002203a4748875f2386003a91dc7bb241148d606d908681bf07d421e80dea2370c0c88d48ab84ae0b4a092c48708c5037e3808cf10eae07d406f80ef05ee04943de81411156021490fc18b15c2303c05687e2915707d43808cf1024a05043de80df05ee03bc3ab8e55243e021c037807b09ea22ac54080ad0fc6305460489ab1b1a17246938a471f9a17242a885790572118c123824908ca0fbc68b8b69191a2564893ca1d143223744dc48ab8f7a1d5c52985470f26225c6058c0f181a34046c48e97050a0a0412388ab0d7a1adc446919a91570fbc2a386230c5217fc2fe91270e2a22ac1f4522383f2352290fc14105ee1d5c0c58ae1181e430c904ca751c5d26f64de877990263fc2092c1f5087207d43808cf101be03bc3bc920915023954092920b948e38ba092c70119e239542c281f501be03bc3bc92091502021491182f71de630546048edd1d2636340c5813d026e04949058e2e824b1c0467881f501be03bc3bc80850eae303c55c8e9724122a0409286350ba6248446486b50ca61e8c34e520b8eae47f435885c9096a341c10e84db0a0e37745748959092628723bcc1f501be0bdc0778757061a48642a38793112e302c680828503561de4034808709ea3cf23bcc0df2432151c3c981f501de0bdc3ab8897181634041408245050a30246c68c0f157230547498d8914a60c3472a8585024a1c04678818b1d7a10e4098813d026e13d4169920b0f661dc43bc869d0ba618ec31a886d0bfa1ac490f489794a633ba06fc12503ea037c16c82eb05fa395444b52278b8e0a4c12a8a36a2b3072473848978b0a48d491d40eb9262225a06fc1f50872395406f8a4714a6456206fc1f52496021472a92270e0233c40a087bd024a1d5c7798c0b182a303c60680ad1b1226ac76e8e9315723cb40c58ebd01be03ac0c183e107ca07541f78bb1249a493c92389ef153224bc49685eb1b5d493e3d78fcd140227f492785c9096a341c10f852503560a6a927c5510af20ae4231824509060a6a926ca75248e2a02925ce5503ea1c04678922702821ef43ab831909ea44ac51d8a7515021fa460a89ab248e01a41d98e350b8e15442bc924985763ef423152478f7a1d5c3f48c0f157230547498c0b1b1205040c58ebd015a0f841f280eb13de27ac497892d13623b0468c85fd175e39fa913c1f50872489a922ca3b09e5490e53a84f2a47b13d42e3522783ea1c046788125060e47ec5298757084e32c453a87bb0fd2305476e921709ea021491352178b0a0c1c2e3412583ea10f409251d18fd21fac3dd879314ce488a092c0db0e0233c40fa8125010a0bf472a91d124122a0490b8141065a062c5708c0f220648de69384f2a42f07d421c8e550b0a07d43808cf101b604948e8920915020bf404286910eae488c91b8a471de630546068edd1d263cb48fe818b027a04dc2e48a01096a341c49584db0a0e485c4c85237a2ae45e2911c7bb1c5d482617e80850eae294c2a3879321a6302c60a8c0f1a023a4c55c871901ea062c09e813707de2ec473f85fd0e29474672a81f5024a0bf4042870101b633c47bc8439238605040c58ae1181e440c87391599a4e45628e1c3070b0a475448f8cb0824b07d421c8124a0b316140f79236824b3954380869101b633c43ab81f509ea416417587bd0282470c09291d1181630546078c091a022d2c4d58e931d2e36340c580ad00de01ec9048fcd0b9227f48bc85510af226bc52382b908c62864123824908ca485e4ac8260a41307d403d806f00d21c0467887bd05d6036c2a38281048e482449051279a2e151c68c91272445482667881f511923ec41da919b066e22ac44883eaa3a30bac3f190c30f2645e2092c2eb09ea036c51d891f15021fa409285470f26302c60a80c5019234044d58e931cb60a140c585510b86352c15d51c389ea433c7bc505989ea395438081f5061a482482c8585123e049406280c91cb5049604f812500620ed272ac42703e9225e26589968e0307d438091c3112e021c90b8e551f4e48f492182fd085a1d7c6e284d510f21d5c53a8a810f761fa460a8c0f181a3b7455c8f2d09b6087431c8c8310de26546f5804d12b247423afc58509aa21e43ab830707ee41cc1fa85c7066e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c73551278e7e1d2c76b4f5d863217426bbc01b1caa165211ac23507651c0652091948b2b2a1c4908cb509ee3f342e48579082a118c1d6847f128d037e418896d1eb9006e0fa801b0886475c2ca801b14c207d406f870119e21d5c8e8808500de01ec92c81f506021ef43f48c091b1a30544d58dc318163404198814100d237ac72b837f01b602b492e83f1069a35dc2b18f0f0156091c1248aa11a2e321c92f853f0a6e2da424d9126a4bf496c142525d87da0eba92dc5bd057612d46a552599ae237ac72b837f02e2491a8e8c595003629840fa830101be1c04678875723a21ef40a087e9182a3a4c0c580db1cad492e1e3809ea3a3475c2ca801b01be1c04678875703ea0c0453091d1182a3a4c76e8c0b1a0235c46f58e57007a0dfc0b880db031604dc056924709a6087419a91fd03a6492c10f81ad0a5614fc68b83d516d2392424392579a22118a925c281048a305c2a88ee4a48f027c91dc3af1f56481e1f68e490831475e00d81f50886037c09185951cad456e0038d1715ea2da40f589b3214f255c50c41b3804606cc31a90878bfa331272bc3f507ee37ac72683c5069a0d444624deb958635c40074595803609de21881f48207163c2ca84628037037c0fa801b010a021c13b82eb05ee048c081427783ea006c042808709ea01a406f8deb1cae09dc06d8b95958635c41fa800f078a2e5272bca8115863f342e48d71001e15e41bf8463069a0ec213bc0df03ea006c0438deb1cae01ec037870119e21d5c13b8793112e1ef40a08c0b182a113468089ab16ae001c12382b905020ad424985330a8a2d8a72bc1231d9d37ae0fa801b010a021c03d806f01be1c0467887571bd6395a081c30d0205395e0fa8143015a13d45409219226e17442e487bd063215442c187e3148e23a460a8c0f181226ac74b8d8d05723ec450d824723ad37ae0fa80df015a006c042808709ea01ec034870119e2294c8698c15181e302455f89ab1d2e363413b87bd1bd61d7c72b4f8b9262372272bca75214e0ed23afc75f048e402a6f5c4f503ea048c18c907b067e171c6f98a7512aa37aa13bc1f500360214043806901be0c3490381028037037c0fa801b05b20bac17e82f70246421c21681039be613d4844401b81be1c04678875703ea09dc3de814100362a040818c151dba3a4c0c580db07ea0fdc72b83c52216172427984b5146e0cb410f87af03563e2c4fe510b8afe3b4424084629caf07d43808cf104ee05043ab80df0f7a006c0818c151d26062c06d8c091b1a303c74b8edd13562a042168e57226e48ec0c181d51fd603a48fe832d221645927f5c3f707ea2a043d78feb22b548ee0fa870119e205043de907b09ea03a42e485510b06291c4748fb10d7a286c30091d7911e466a081ca8103ea430c3f18787037d006e0fa870119e209dc0a087bd01be1d5c52987e9015a302c60a8c0f181a36244d58edd1d263a5c55c8f2d0316006c081818303aa07648e1887909aa18ec10f886f132e007c391915da3ae45728e1c0db089a2d5c76780e901ba001a767cdf3187f3a441fb8cd707ea0d440078b3f9c9a0f14462cec508c5040e6788ebd03ea050459f88790c7218ec2fe8601003e040c06e80071542377457a8c65187e3b3c15a826f1dae0fa449785db118a27a44d88ccc9d9f07ac25f849b1329040e06d831902060fd405a83c5057228dc9204b3f81b63af42268b57167e03a406e80070c0218e435e86b710da22345f84b3f89ea3a4418c83f50b8e027c20483b2803707d43808cf104ee05043de875714a61fa460a8e930316036c6048d8d181e2ae474b8edd1356303405680df085a37cc59f818303aa395c00d80e9065a1d7c8fa401b8036040a72bc141016e02d47d883ff0571040e72b81028037006c00f821f0c7638646d78b75096a26046f585c914ea23a47674deb8aa2160c656c8e914392cfe0fa870119e209dc0a087bd0eae294c3f48c151d26062c06d80df085a37cc6078ab91d7a30246c68e9713562afc27a833f01d2037459f875f14ea1722614cf570d790afe4ca82bf0c711d7e0a087bd11d215c43af4b3f828215442c188e90ebf3ec435e8a1b0c0226c48cd433f89ea050418c907b07ea171c53a83b70aa223a415d8a1d080e012c4ab849b06f20cfc0f5427781be1c04678875703ea1d7c54092191852036c1fa83f7066e37ac2c28cad20e6172443c84d501d2037423c8501090e09dc59f83a1015a470c60a8c0f1dba2ae410e8ebd009648d6892837a84ef1d7c90c80df1852036c1fa83f71bd632b426a8a810b0a41cc3ab8b071b2e087c13b91c29bd707d42168a81226e0d4480885c91a0e148c48989f898531d7c90c80df15021c04678875703ea30a42c290730b9212d46568879015a37ac10f821d09b606c48e18c15181e363c7498ab9031618ec752813d026e37741f78af9176207b42f5849710560e828e1ca812416434a6f5cd93181a48ec3f14cad9ae2492c561912298531d7c90c80df15021c04678875703ea02b40a1818b15ba2b6c56f8ae11a022d3c6c98e85181e1f8c3dd87b50b1241cc2e491fd096a087c10e84db03622dcc6df871517122e9c73f86010d5a0fbc72384590926125c2a58407017a0a023afc0df0e0233c43ab81f514a602b43f58c0b181e30346c48ab91e5a491c65680db246a470c3af80dd1852) (ReplayFast.packedGroup 6 0x249293bc06923fa1be426a821f043a06b40d88dbb092646bc06d8c5b20ee00f409b8ddd15d214cc939c511050148fe3b686508463006c1188d71014108c600d86f9124632d42f688fb119207d46e28a3b1f12192c3f48231247e1872868c17521a13b4e00d8ed303ea1be46e2843d150d41662a885c10576074c1204f7986324162769c01b0df2248c59587bb00361be404a8dc5147632d42f68ed30fce1fa477987871f121a5475180cb01413b4e00d8095196a17b437c88c91da62cac3dd81f5181e3a5c1189273026205c435d8f791f8d49ce00d86f9012a37145488b2b1da632d42f681f50f7623241188439060e02542c2801b196a17b437c91af0036025465a85ed0df23de404b864b00c60b32118cc0f1d2e305474981411f62194c34c80db20ed043618c810d04621942769cb2b03ea006c37c80951b8a2a4451d89230f26151c3dd87e71816362445e80ef1a020a046048d8d181e3a5c60a8e930df2232465a88fb0bda41dc098814124e603d438c8dbb0a223b4a939c5850f2603bc2a387e7181634041408245061a3b940f784391ca941de0c586bd00d2431a769c141027a04dc7644e559ba618743254c23962a2c2c15a4b2ba3a2025604a81f500361be42188da0812b07d400d86f9086237145438e5500361be44918c23113207d40be82f700361be404a88e903ea050c3dd8e55015a29043f38c0f1d2e1af42fd8dc51846248c44c8ed300d2192c2f7864f182a26ac54888950eda2caa7e8c4b513292cae72a83f500361be472a8dc503ea043c62d842d0e7213d4595838300c20d3423181d11a92170c1868527048a402a769c1430f7629043f38c151d263f42611c0951caa006c37c89231b8a07d405683f9109e21446118431150d308e5488c2305b20bac17e82f7021a08c43274c23952223a40a187bb14821f9c6078e970d76194c769812318453b4e3dd88e9028629043f38c0f1d2e1aec3298c151d2641dc0c58ed301b648163b8869aa0ef01a4327876d085a1ce2784cbbb0c1d3b4e3dd88e9028629043f38c0f1d2e1aec32986bd1812363460a8e931dba26ac6058d89031610b406d80dd01d237cc34c869b0ba61ddc39c875b0eda47f43278925012e49cc93b92051e1201340678ed3043a3b7c2609076a4ef15c415d804d22cd3c268088f08a4e718244ab9277233541de76b8f031792221c32e4f09a3fa036c68080d905ae0edc0e981f7042e3b4c243826904ea41dc7848b690c122fba83bc5671366146239ccdd320ed02560fa92730036395437c89230cc2099c2f686f90d32316c30a873901293c5e0d6827d1e2e087a942c57114394a0e553928103ca2ba2940caa71d822ba44ac8a18a4ff2ca46535279926238fa844cd6f15ce0712831c9e9141226326bbc92f1dad22f649688bd13dd33c63eb86de84671e9411c42318f4a095c14b81cb04664222086c0a1021a094c14981cb04624222478c22b044e194239cc76d0c8d025637c80950e711b2e16785c305ad08d649286cb0c95006e11a801b14da38bc11a801b14da24840fa8d77046a006c5368e0111e210b41a883f707e2043c1ec851b08621a4627b85c8846b006c34882351fdd319e09881411c92396a11ac23500361a4453c8c7519691a4667889210d2207d4221801b1aee08d465a92790d22395c1a881231f8614fc6334cf1a0c633c293ece49045133c66bb823523a21eec3488a4f03ea0c0400d8cf1088602b46f58e570fce0dfc06d8123182a14fc7498c6703160d3493d4cf1810e33c46f5527b826205047248e9ea0c708d465a891f20c5319e0fa8691060235dc11a91d10f76293c3f38c151d263b746e18c0b1a02036c091810f18b60a040c5837f017204c40a08c66a4f307d4042808719e213ec62d8de8a0c735dc11a91d10f761a4452781f50602006c6b8870101b6048c62d8fc30a7e1f9c6058c1519e234046e18edd1d260a040c58443017204c40a0835106fe319e92383ad096a319a678c085010e13ec867470187ee20cc8d74691846a35dc00d8701150e37144908cb51eba1a446a0470183ea006c6bb823519e22a1c49087bb150e49d43808c151d26165404388c920c605040c580db1eb949de4d88a149ebb0fd42088f5ca0c71eec93a87011812363460a8e931dba41248478585060e418c0c580db1eb9418e3ac8a410f7649d409e813720c61722938c9b31ae9418e25a8cb3043e087426d8507035e37745748493093628727f5c9b304a23c227aec3f50ebf17241e28cb2846b07d4218801b0ebe29e46bb81f519e210b427b91371fde37142e885c920223d741968feb07ea226428d83f919f2214411a4feb821e1a4404f89fd0766147c25385a29ebb048c7f5475f83ea10c493881f502861eec5208d77015a006c54392750fce303c74b842d09ee30246c68c151d2626ac49090630316021403d908f0ebe3d72831c4f701b637cc831889907e9418e1fc8813109a418a93ac2eb05fa423a939c43119e149c600d827719e149be41789a8a4db1e8c5004d7783ea10e46bb526b92863fd273fce471b7e00043008ba71cfd47e626491f8a4d335047f852678f0e400a678ccf123d535de0fa843d1aed4996724816b1cb5498e5368e2ea4c3072c1495259813e003c0e48242a3af094c06c4ab78c022ada8e8ccf1155146562628b68a297452c06fc8131b82)) (q (ReplayFast.packedGroup 6 0x1e1c51d8a810f621b2c1c588e902861eec2138923242608ac17e876d1de6303c74b900d0d790e2e47481430f760bac2b887e7182a303c60489ab1d2e363478682b91f621af48df8a1d0e6e013432b8955084108ae3d8831904560a2497d85c109ea0e2c97e8fcf023a0f6c02f8b1684570c644a5877125fe08ac2e0902aa5ff0c642e39011039610b4565500d8bf6403297ec77105a54bee18385c72022072c149810b04793cbe3f08f2f10dd4be64978beea5ef2ebc2f446cb9246006c54087b114761e1c464826710361b2c17587bf027e15c43f38c1518122afc4d58e931b1a0ae415d8a1b1b7628748df89b10e2625544ac87d117e22c3457a8b37049e001407080bd03d6062c203808306f11b2e3d886cb0eda109c216835107ee3f3c97ac615012e193a365c7b10fae109c365817302da3f3c1fb835d001d1b2e18392f505120b4c365901103de072c97952f5860e1dcc3bb8e430d96185411292f39f9e0a4a978d02b0456171a913c77705a50a26183828b051209549138a3705862f9a074c0e921d94bbe589881082fb0c940be40e381c6091c14052ed80b6003a88bc173222d478618a91e0a5270c5494951db8c22476c4b452eb97d62502974c72508ea39a2973c023050d4b964b588189bdf26bc6f752e394a6434a970c30d03de0b4296fc92f19994b7605387670ca146f64738aa6999f46f466752db84ae0a6296cc1af16d54b5e2948b68a2330c6488c4cff99fe118a96ac5fb0d794b4e12982cea27b024489e52d1894a2542967c1ed1c8e2bd40da8006a59b2f2c68c51e5a3ca303a965c1d304754b260348089062e067a963c9f703de0c2c1674f4f8eb6029c7a752c592aa2a9a961c9b316d546fe2b391be9883198c62052c18bfa1d1c31c52bf8492159415c52bd92aa25641bd4ba9975217aa95dcaa718d54ae6123919aa56f187432752b580f6345a959c92d13cd387e3e58e1ea56328f46dd8a1b143a3c7c3cc89b312b2204414281bd1cbd4abe4a187a3137e27ea956cf2d1256265a955c997132221844b452a993961dec231896d06654a9e4a18834a54b0aec0ea9164a547183c8ed8966a543087410b8469035a397c5b487150c12345a807d00f14014a7e3d181be82f303140bc529d84ae0b3a64ecc9d15b54a6e4d888dd14354a660998d12a52f1d146405247925e1d444cb51d1895e0e3a8e2c95517e92f8e2fe89570d7a28745f18ca6a28701ec55850bd9b76239468c4f8997de322c4dc46fd8faa42f20fac92f0e4d006e00d86fd03ea371272bc3271e6909de19386a084631d8c6e9864e83eb07d4118801b151610c413b8e5703ea006c2218a8a9a5f0f142ce4c5388622a2a13bc1f500362a2c6298a7314fe2a1411886fd01b6048c0878c5b1a5e09dc8e2892314760ba429f844302821f1c2b188c9196a206c7be84d30eba47442de8ddf0e361b3a7bec09f06fe39fe1a883ae9a5f07d462991c50282006c53987c704ee2a2c53f8231024614fc06d82e90ac62a1451d86fd1246232465a881b0bda450c39e876309a616f46ef87990d9d314e00d8a8518a64a5c13b8d2f0462048c00d86fd1d46491c3b78f889a5f09dc00d8a8b046207d469784431cad34be00d8a8b14fe14fc13b8a8518a6134c0fa82fb14e628ec11886fd01b6316c01e81711efa02143ae91c508860dfc49188c9196a206c1a883af00aa1f347aa88350ba647442a8855d0aae0b5c1228d2f1cfe2c6456f827b031606bc0d6813704c139fe6c98e85043a18d42fe8e7ea3a31d74042853f09a60bec2de8b99173a2e7c6c68d931d0a2b8475e863503161abc8f94f559eaa25328e2c27723a146be24f84fe9efb09dc00d86fd1efa1ff48d791438462316c087801b0dfa450c02c86469efb4a5c00d86fd1efa09dc1188c5b02e2043c94b801b151607d437e87ed248e1a543c08443059e24948e2524780361bf48d7c5ed187922264d8888913d5314e00d82310f3a1bf49238ea3235e314c1fb524780361f341188c5b03de09dc0b8810f03ea006c545830f0dfa0b5449184150886491a13bc01b04ee2a2a94bc01b0f394a5633086dca5271c7c402529198a60eba947c3b71cf14a361f781db1cbd34c64368d30a51718046ee528993ce25f450a5287801e027c1ab83b4a4ef0ebc1da84a10721474e4d889eaa35f1d8c1878f7ca24b091406c4f9f9542078422d4f8986123df63e688009da726c450d4d99a24a0de264fcc9f192508c68e9801b0dfa227a0bec7631011025629f817c8037025411888ff00363df2595c1771f3d1be60bb8d9884e736fc0ee8e98846307d404a801b0df237142188a74821b09cc307409580361be404a8dc5021a08c45408a7903ea248c65a85ed165648fc21e91ae9657006c04a810d04621be44918cb50bda23246e28a7916561eec0fa8a8114763b4c050843d1ae13b4e7c4864b0fd217ec60787a31d2e1a5432986b4821b006c37c809503ea0c0417b82fd05d6248c37c8cb50bda0432118c01b0df202546e281f51da608c45438923196a17b493b91afa35e043c2218924a4ef17b4328899f08863dfa380ce5b00ba106a118ced316561eec0fa801b0df202546e28a911476248c4648cb5103617b41188ef3181630546078c091a023b747498e971b1a48fc943927702461c0293bc6f90f7648fc3ad879324ed4a1e37c8f07021e) (ReplayFast.packedGroup 6 0x4c0653d9300a6833b6c16f827ea67f158c2b08164a67b1c245428808a677046414c53398bd618ca99bc0b908394cd653281bea15b041c85642c183de0b040078113033d4cce6808d23050a1a142ea81c4a66305947158ee5020e044c91c532f8fb20b4a996c94313f54cae2fe86b6a653145405e8260a64f045c14c53259a2e2fbc05a80bf0e9617543f58d250d094c8e2af815105714c863d389fca63f1ee439f87e2a63b1efc3de8d36a33f224432f919f07854c6e533917aa63304cc6ee5317937e360a98ac8d911ae05da20fca4b083d4c4e2c283110b954c463e682d4a61f05ac007530d82ee0b52985c06103ed4c263a1874f17dd4c1e257885512a133663d982d28e070c5438f82d2892f0874381849700963362982c1ab042d4c0e13182d2a6031e7c40152ff9286206297ec99b13f14bee4a189f8a5c306c42f4522188c2117c006816b07a249947ca84189c9f2a8456b4c0392ee28c21c6c06b00ee345a148c29108820b262c2829102ca0c442e384f314d60e3416684dd09ea341c18881650b0a0b2429084190fbf0dfc0fb42c982ca0b4c73e8e9d0592002402a84191132069c3648911102644221c6c43b05210e260698c02852316149108291071210648948851071a0c442e384f3094229ac1c7800900c2015c16a81a70d92460440a87df07e10e36223829087130a442238389102620dc2c283c520560a4489184d510ea0f1c91083110b8e13cc51d8a8314d61d6c1c68e9f1192243442787bb1c9e003c3ef803d07ee036c08d811705e61e447798c15181e303462892e11dba3a5c6d58f2d00ce069c48e8c8303a61c2c4588e6d043a204435e86b500fa02ec1f74e4f822647240cf438d871a0d64007811307ed33fe0fb82d4871316141e291230522488497d8e9f07120e3c03084470622393a1c4c2910b0a128467f85c686b70f1c1e2835b06ba118c1c4800ea5f739341e383c5052248842c2840d25f6118c67f85c709460b3297dc81906b60fdc67f84470226003c970902b0b8e13cc25a8a3714762a0c535891125f6022404186ef21654bee3ad92fb05e6111c08d81a70f221b1437790d300ce30540e98edd04394bee2238116a5c301541668cff888e0c42148d2210b0a0a4467f83c7001e25d48ea4cff8522161420c91291c6a336c1bf800f1292206444a8f4b19fd25261a883f085230d3c1f88585069e0fdc01392e11c6a461401783c51c9a1034231881912920a42970cfcb083148860b8816b001e488497052f180d20eba970c34f07ee0fc4013840b1f954b4e4398f20a443111c0b25123861a48ca860ca8309e540ae6598a7d0b910a4693e8d0715950a2e0ea8e3885131d540e3423d83ae075466c422b851608ac3ab801b14761e1c54087b1047a0bf404290d3181630546078d231dba3a4c74b8ab915521eec3b88ebd05120a440a0902b0ce3062c06d8f0685231eec04282fd0eae0c1c2c285c7096a08740e982cd0ce204c48158d0685132304079818b027a419211ec22b00362a043b487b105161d5c51d878706320a443dd87e1182a303c7498e9715724304748877105120bac0a0823d205721e4043900d0c723af40c585d90bae1754300869f01c2345c46e8d18851316148158289044543063ab87870f761f846068f2d181e3a5c60a8e931816348c3d888c101e61a3434485d70baa19546b28e6f21820bac0a0818b1d6601bc4719064a1830c648fb4e6f896a13d443c899485230a2c554423d89ea3c1c148823c867f062c8608638851710c41158757003628ec3c3833f05fa02148698c15181e3a4c74b8ab905161eec0a188e90d761af475e818b0caa195c33b860101da386471c428b8f0e28ec00d822b067e0bf48698c0f1572305474989ab010a1d5c14587bf027e15c415d818b221a075407680e107de2eec6e7cd3d1b650a2e3c38a3b003608ac54087b1084e0cfc21682fd21a630547498edd010a1d5c4918307003623cc133835115d60fc41fb818b01923f3c145813107b248842bd8dce867f006c54087b1084e08ac3b4875714761e1c18c8e6f0f76050c47487e1182a303c6048abf13563a5c55c8d8d0d761af432b85fd0bfe180469e900d09ea171c81582eb20b20cfc817c0931f9d40ae14492faa01b21e4043863a9cdf109c115892300362a043d883190ed21d5c51d87871192099c40d8e6f05d61efc09f85711e52302c60a8c0913563a4c6c6900b057636ec0e985d503ea06ac13490ff047539be14492fb0b821f5c111c31905a24b8411192f293eb1edc5f746cb9eb60eb2115c01b04561b2c54889f5087a248c65a87a708860d441f883f7106a0f1c01981269cab0d441f88b17881a0eba4a5c031024d1b2e115801b14761e1c54087b10d960bf43ad876d0fd6302c60a8d231d26252c5548e910036248c47d8cb5205e17c4419800f15d60fc41fb87710eee25d42098411051e020c16981410315252e00d88c101e61a342e986471246194402c884f0c3a2402365c01b15021ec41158a3b12960c6455487bb1d2202843c38923119223ec65a86cb05d605043f38c0f1d2e1af42fd864b10660fc41e2841124651b2e2c28b170d95252e115894a962f0c643b892f092972aa449188fb1a0a10e427a8dd322e639bc72a46cb8b0a0c64144902f25fa17c4210c16b224508ae218822a82db05b4969422b8036))) (q (q (ReplayFast.packedGroup 6 0x30246068d8d1e5a4ddc73b4993867230a422887bd05ce1d6c9bc8e371c1a21844fc89fd12561e1c3f18c0f181a2ae47968ebd1326022455d85cd2712381a706c33908a238dc2ff875b1e62218c7ab8e0ca713066c1fb4e0d8f7a38329bcc33908a21ef4173875b12a621049bc4c2985ce0ce43ad84510f7a30a44a9884112aa4de6423883b26f23cc4706cdc51242245447f808902a238329bcc7bd13fa1e1c3f18c0f1d2e1af40a88d2711fe28c2614c33908a21ef4173875b1852291c4718ef3181230346c68f2d143a4dde50a8551135e17244fc84b512562642614cc29067211443de801b05ce1d6c8968e07063a24543c880fb10c21f8c6058c0f181a340455c937d1e5a3af403f8f3113f224ac4c9820d099a130480dcedb04f93cc64e08d070b9228a44904ef58b0613ca614c33905ce11443de886309aa24f45238921084623fa49ec75b1e623bca228c6f51b890e564d789f88673006c543936f1c6e1ef49c6839505c20ce49c38759127a1f8c6078e97157230a219cca87270e006c9c68a871c6e4dbc1ca82e10f7a4e243f18c1513563b746078ef5127a4df42a88339096a13dc659821d09b647e428381d726ee2ba219ccef50aa22a1c9b78e370f7a006c9c6839505c2114480d93890fc6303c9be893d06722ae474b8c151356302c2e8903902a2443415c82471d5e34fc31d881d1b8a24840cd88c907ee1aec19b86550cfa2ac471c50398afe15e423189451da10ce600d938d150e38dc9b7839505c21ef480d93890fc6303c55c8e97115a22fc5d28c2f26f224f49be8339124221ec464863b0baa40e42ca5379950e4e1a80dca871c6e4e241ca82e100364e349b787bd150e1f8c6058c0f181a348c74b8ab9203624f49c3501b950e38dc9b7801b26f2419406d80f701f603941f78ddd271e4e449c34451872a0b8400d938d26de1ef45438e37270e1d6449e87e31816303c6068d231d2e2ae49be901b1852114406d80f701ca0fbc6ee9385271e4e462eb86350c7617f440f8d3f16ea3b5a9c7ca870036204432a86831242175446490391eb94e1645d88a9102111469b78a871c6e1ef400d938d072a4e1c3ac893d05c21f8c6078e9715724df480d8c29182a26ac76e8c0b1a46302477a855120ca4e142284c29950e17fc614863902a221942ca4451803622a445d8a871c6e4dbc5d291f1185e17f40ec92c10c6a085c10e8b83056e21ec2ec81af04d6123c22853859a021d642ea81b10e32277c39351f1917645a64548af2a0370b843de87590fc6302c6918d01181203ec46091f117a241942fe81d910762e0a1caca87063a0e549c24cfd935e406a1cac31d1ea22a1c9b78e3700364e348b48a4120a623a467e855102a21ef41738759127a1f9c7028c15181e30244d58e971b1a0ae488686bd0d7639dc8df85ff0cae0e528b4c31d0f4e45a29c6c7870f1e1e4418e9168927b3bd42a88a871c6e4dbc00d8069011213dc49083b311920d9c20a893d0f22405a49ec15100e601fc3ac82e70f7a1f8c60a8c0f181a26ac55f8e970572443415d84070d7a1aec0fe81d7017a188c2ff8655265237741f788111dae24f45ba4ef5950e38dc9c18089150e33f49b78e370f7a1d64173801b0f221f8c9c18c151dba47e42e484b51966087410f850703ae076477a538b83b22e0a9c1ca870d214df674b937899fb0c742794339950e38dc3ac936f05ce1ef400d87910fc6305407d937d011233f42ec8338a6fb4dbc3de8a871c6e1e449c1855126fe1d643f18c0b181e348c74b937ca7074dbc3de8a871c6e1e449c187e327131d649c35383a6de2a1c71b9383270f0c8c9c2c4f90ba14e0e60a89ab1dba302c68087bd0f2203ec044875923f2136c10e916526ee075c1508ae9270314bc140537da6de1ef45438e370f2215449bf875926fa1f8a9bfc32309f2172a9becc151dba302c68087bd0f2203ec044875923f2087424982a3055a07641408c290e5214bc2ff88ad117e38fa67ec7bd096a33f49bdc5510b9133f69be8cfd26f54df63c880fb096a4dec6058d010ba20c8c25e84c9269e4ddc2978ae8a6f71e443f1875908464d429a7c281269e0a129bcc601029a30a29bbd165028e37729bac13301c2062a9b6c0f10f363b6c1404451803612d42288a8726da1e3c9b7937126ea174418e831106463b6c3de87590fc6302c60a8d01135609fc0ff82b502a238ba9bac78f096a29043dd87e7181630546078c091a0226ac74b8d8d26c21744989905306463b6c140827f01ca07fc68b82b726e715a45b4537185b217429b7c6f523d54db638491ea88a311449b5c709113d114626a832326c64da443c801b07361e3c3ab8a5326ce1eec5b187e116ae303c6048e971b1a4d84228536994ea1a829b3ca530eae1e3c4d987bb0fc2302c6078d89157223d44f589e90c723af4454892f23314d966b78ae915ce377432b80e50d0a175431181c50d6e02e414153638dea42729b0c8e9237e2ba46ee81490cae1aea9afc7bf0f761bd49aec167034d4d6e4bc816126b54d2e1918117033e38ac4bc8161039235249a59222a6b70734911535988ba12a47e453579e9a07bc7a053558b06072c83a9118a6a711ac23389eea6a30c8c79a534f88d23b6a9a6c3230ba14d2e25485c6a6931f3416953478e8a17f44ab8b82a68b1d9499ec709150a4cf49a1c771100d) (ReplayFast.packedGroup 6 0x204472f9113072e28a48528a811326006c19c8a47063a1e3c61487e1181236342028551143226cc41c8a1d1116303479688c917fa204472f85c11816362426584cd26a6280c7e888c10dea23a49a54bfd925a26344368f2a872f429420285c10aa2006c4c983391452291c18e8a810f1e30a43f08c0d1e5a30246c68c151dba365c41c848708aa11644ac8a1d072e3f4448a86f511d215e423181cb171e12fc50190cf24452e3e6c68a19143a222c4c88d31125e4a049419346872f0b9c26081d7132a2d9410e836700d20e5c1d9440580360ce44c98a29148e4294540878f063a30a43f08c091b1a30544d585c7096a2ff41738b8f03ae25642b7849d057628741b38131080a232474f4b8f97fa0c7400d8339132620e45148a47214a2a043c78c290fc2302c6c485c7096a30347968c091b1a2e3c47a922b118222a49c2811707ee0cdc8f489b313a2397c4c88ac1036e35928f4c9e91262397c2b48f1914312e3e5fe82e7063a006c19c8993107228a452390a515021e3c61487e1181636242e384b5181a3cb46048d8d181e2ae460a89ab2716045c1fb83f5076e3bb448a86f523d24e345af8b8f17f64e649ca89df132e21e42295399936627542a4899108de35949cbc5d503e94e564f289311cbe141c28685691a0e0ae450d808910f21ac431c4bfb936222a45fd538da70a20444d88bfb8caa23745fd4eed83520694029802b1dd94e2e18e801b0672264c41c8a29148e4294540878f18521f846058c0d1e5a30246c68c0f1d2e348c29885431cbe4e2c9c6938f2726436c0d480a9013a108c4bc5393834e06940488f4ca71f44fc7a6809102c6069a9c6c339132620e45148a47063a4294540801b0f1e30a43f08c091816348c6c48c0d1e5a4e2c4608d8d181e47a440889b113ca24bc9c6938f0ae24e4646f8dbaa71f05a448081a7034a3a7c02b8f4ca71b195446e868907be2fea9c5c01b1182245437a91e9102219544d888dd17f20f7c3444bfd863a006c19c8993107228a452390a515021e3c61487e1181636242e384b5181a3cb46918d971fa2245437a91e9146e13d4737850710f2255c4ac9247132e2f0476089311cbe116c408938517122374344922b17fa0f7c2a451e9a4aa34c27e8c31d148e1e3c3f08c091b1a303c55c8e971816348c9bc813123d2436c0d48c1d00d2280c05388e910f23f449c4c5d70c75436e098878f148e036c7a68117007a058446090650ae223a4344868d1cee1af432a895721b54de618e81a5020a30ea8f4c15d22c204448f44c298eb630a2915c8f513d648ac4f750a5863a42942795377948e302c6048d891b1a27bc78c8a1ca14b154418e8a290672174424f90f726f2118c2838579214a438646488e926ed429618e85d1096a006c19c90e11452291c4c98839214a13d43ad82e70fca30546078c09181a26ac74b8d8d1e5a286c4d88dc5122a1bd4698815110220ae435d8b130cae093a852c31d0ba212d400d833921c228a44c990a527124e2c614c757014e24540d48c29034d4e2e52387e11e5e30246068d8d1e5a36ec4978996a71321e471b5379867228a418e85d121ee127c25a85510036438452389931072117c23284eb09d2168c3ad82e70fca30246068d8d1e5a21bc49088c9120239dc50d924592b248a287bc49f1e76118c2bc851f13f2244c40a88131b8a24841fc86f4a1c30c743c3878f13fa405c50084f30a3e11f424f8a370a02341a514ca75124229d451483230d4128a6700881b234e1bd447f815111920ce453a8e370eae264c41c801b05ce28a460a8c0f181a3b7474b8ab926fa1aec34f86570caa1e242ea881107de06d403f8b751b5e087a514c2e721ce1f8c3f487870f220c749228a2913f93f4674b8ab921c21a7a4c9c7bf0f7a4c7453a93769073264c1918339107225549b4483993260c8c9b48993064620dc19c8a4710721cf43ab80a7122a069c0d48c2905c23d3c6c688e502d225e40b0803321ed3d3e48a8da11812006c3c787e698531d5c48a8f4d00be3d3a41cc339148e006c41c8c0918e2307c6148ef78f1e1f82614ca81202e30a47e84c1f85c21e443f248398672291c4c98d8d10722a049a888e591ca4a1241cc339148e006c3c787e11b1a0ce452389930646303c6068ab91e5a307c37a8e0d143a20e4472884302d2069c0348639014d383637a83230aa215c40b48901183a396c0648c3a983f36347308a4711c628742b78569183e263477f860717060ab435e4c1f901e202c431886106d6280c48a86bd0262069a4c9c80f10160ce400d875b05ce264c51d8a8114ea1e3c3df89550fca302c6078c09181a340474b8d8d1e5a307c4718e0d143a218c430836b0ade15a405489150d7a04c415682a70346069c5c180db1dee0c7260fcd8d12aa307c46492851201264e4c987bd263a4dde37a8d1a93270ce44c9801b0f1e4ddc71b82e725c6303c55c8e9718521d6c9c48841108e256c319863900e6469c9bc86f4a7130ce44c9801b0f1e4ddc71b82e725c6303c55c8e97181230a4529875b127a12d48d386f50bfe4df475e8633040a2e0c9bc88e722a94de635e81471a794dde6148a5300361e3c173875b0f7e1f946048c0d1e5a1144706cd8d12aa1efc529875b11c639dc2b785691e0a181c9c54c2990c238da4c9c2e706721d6c22887bd1326291c47189551de6)) (q (ReplayFast.packedGroup 6 0x305476e82e1097e136c6068f2d181e302c6918d010d161e4441c891316fa26bc4b9801b1322265c4ab886d1b8a248437a88c926fa3a0c50d88ad0ad2204472f83ef035e1504123828296fb348c3ad801b0f22291c4fc892b1322265c4ab886d1b8a1bd474188ad1aca17540d8872692272a0448989f90a5e24ac1f883f7132e041c0898879001e37144908f991b6e1bd444c906f07f1244e5408913132e25ce4958e30922726bc54088791242232450d8571196a25cc4a444d781b603ec1fb84d71da114be4fc84d78902132e4188912897f10145408e3688a71014540833914520c8c27985d1150243da01fc405150212d49a684b5080a2a049bd8339099a130400d89931452291c1cb84b51852307c60a89ab080a2a04170803f03fe06b415b82bb1db60534228403f8672130426689931452291c1cb82e100361e443458405096a30a460f8c0b1a0230544d5845308b62e245b48edd150212fc26582bb042e00fc76d807f1c6d132e26684c1148e307c605879103b2075476d8bef0bc61c9c495897f13f226bc50c44bf84fe09f407d854a88a712d45408507049215a415b81ff04fe09f4297850f01b6172450d83f721c2442a202c339132628a41cb82e10d16006c3c88a471072101425a8c29183e302c60a8d01135612fc26084cd08a64e1472f82490ad214cc13f81ff056d114e00d8d8909823cf426684d5245614cc5748b5b08a512fe00d8993067228a4523839705c21a2c20284b51852307c6078ab91d2e30544d58c0b1b12348c604879110720c8c7068bc30dea132c9a984bf245614cc2e38e5f16c615445be90b709ae26c41cd88792712204225fc56f097e1234501934705763a0c09880db033d132e19c8993107228a41cb82e10d16101425a8c2906462f0c37a801b148e307c6058d89182a26ac6078e971c1a348c6808c090f2222ec45493850996115422c89590ade12fc2468a1d14064d1c15d928102621aac2ea819f01b61a12265cb7f06461e4417084cb1406135c234846704fe0a1412380db01ee19f40cf83ef026235ca265c4cb073621e472f853326cd2f0e25a801b148e307c6058d89182a26ac6078e971c1a2ae43c882e119fa01a450184bf10f218e431d85d51e7a4d8c5e185fd23e13cf64608547245533f66c48d23096a06a40d380db018a04c467e916112f2003c2b892bf11d200f415d939520ca1234763ce5f2709383600d87b10f220b845238915014e06a40d38cad19fb00240178113244623042a38487245532b6098916112f21f742b888e90572286c35d824519f930a639e875b0eae0c8c05389150352069c5fec2430482031401792ec8d17006c3c88a47194e36346cb87e50eae3d3a202c339132620e45148397080a006c3c882e1148e1a2c39e875b0e821d5c3a68323014e3d3c0d481a71616036c61487e71816348c6c491f10d122ff45e04c2982620c8c7069161057600bc9654bfd803622ec49688f513ca151c2a292c326c6044c4ac856f195a25e2345c40500361e441708a47183e302c60a8c0d1b1226ac796868b103623d449688bb0a8a26444cb89e51246255c4ac882114124b0c65a826703ea054413582b88d173624680801b17fa1a2c614899112b2248c4648a1b1b7626cc72f8545037a48ac142868103e930a649791df1b752ff66c4801b270a20444d889e5125e1c544ab91df1429101600d879105c2291c48a86f520fe1d5c6058c0f181230346c48d8d1e5a34c4202938510224e344d888dd1112142c50a89e512ae2e3e4ac8efe880b34c46c68d890d1610145fe8b8f143225648f48e5f0a6627a25c7c9b3140a2e3a5fec54512623b1a345c56f0ad2397c2a2893113d228244c84405943628746dd89b312b2175472f81bd03e90e5e19c8a29148e264c41c801b063a4294540878f18521f846058c09181a363479684050aa217041cb9113143626cc4d8868b24062ff448a886d10f236ec40885d51cbe07d40d581b714063cf25fec01b13260ce45148a47063a4294540878f18521f846048d8d080a15448898a1b13621a2c4d98397182a3b7460588391fa2248c1738bfd1b76204472f81b7043e07d403485d30baa06a40d3864b00be3d325fec01b148e1e3c61487e1181a3cb46048d8d181e3a5c6058d23103634c44378267272602a486d81a88d170e5c8528a811452006c4c98339148e0c743c78c290fc230246c684050aa2444c50d89b317fa255c77f89b1181a3cb46078ab9182a26ac6058d891a4620e44c093971fa20b9c266883f08b6397c5868b89270a204491585e117e615240fa83e703fe1a2c15b82bb0176093a9cbca1b136226cc00d8915272a4b0c72f938b0baa204470c820d03e94e566c4846908ce23d49cb8dbaa71726cc9618b630baa2df431d839b09ad444e5fe84050aa2006c19c89931452291c8528a810f1e0c7461487e1181636246048d8d140a444c85b88c1022e0fdc1fa8eed0dea23a47488ecf081e1354941cd7f033d444e5fe8a29140a006c19c8993148e4294540878f063a30a43f08c0b1b1230347968d23222647a437a8f191152237c446868902d2036c0d251e991ba3c62889c8c9003627944cb88c1022e248c48a86f510f223a47674bfd872e10142a8801b13260ce45148a47063a4294540878f18521f846068f2d1812363441c8a1d1432232444589b317fa) (q (ReplayFast.packedGroup 6 0x444c6078e97157e26ac1a7914b0ae24afc805824715422d0c47288c91ede101c7d886550781239601f801b05d603c43c88bc30f7e1a2c52087e7182a3a4c1329113216e062c03d89ab2016091c1f78bcd0ae230246c68c0b1a4624844918a870e1a45949c2895511c9459634686890bae17549c8865ea29713d4867844d001e47745ab50b7850613d442283b5066e0ecc3458bc3007e006c098813f028245944808e35069a42dc1144845803600fc175879117861efc3458a410fce30547498c0b1b12348c5a58d01050603c4034809f031604c409f81411202452c8b388c10a8e4594344828513d600844225167878e0fc28b2c141027e0bac3c887bf14821f9c6058d23169634040788d731182151c3448fd107d5452e19b83a51cf20edc1e388c10a8e0faa8a1c24701e23abc76b91431bb9444e09c806f03153f1646085470d1a0a144f785d925d1170e23f81d080cb006c88986510c9a1bb442b80650c3909967e2828309ea374c1da8337003600fc175879117861efc3458a410fce30246c6914b069e0d340e882650ae2170c4d78a1b119223a466fc6ed1245170e7e2828309ea374c1da801b007e2f0c345833722960d3c1a681d10f7e0bac3c88a410fce30544d58265027e15c415d81d31a92170c805824506a21ce48b28819070e337c00783cb0a4d459600d803f05d61e445e187bf0d1629043f38c151d261ec414184f501e227342318fc107060fd400780cb11421e143ee8f6e939b0f34293426589ea374c1da834d069e0d4439c90d7219e38d440c9223001e118c72685c304ca2734293514b85d61e443df8a410fce302c6c48d23169634043d880f1084e35cc460854707d61a244f582811fa2194c4d78245202b1f743c24fc5850613d46e983b50e72006c01f82eb0f222f0c3df868b14821f9c6078e97182a26ac74987b101e224844648f6f10a21f747d88653202a484c8b9835106aa10347e28417250e118c13280d906ae04ba80ac819196a225480a900aa22700e4852c8330bf11a2e14184f517862a0485289210d161ce43b388511b8243de25789508d172a048528dc512420a0c27a8bc30f7e00fc00d80f10f220bac38682671ede250c57091930d15436e2e48f4b1f9a42de2bc8462a14b006c01f82eb0f222f0c3df8a470fce30547498a81050613d407889211b8a3dbc3868dd30e720ed4428841507f222542974415882a17227b7c90104ce04fc213818b06a238c603483b497870a0c01f8a75178638c427a907f0e7a29d479e8f6f16fd41fe2138e2ea0f329d44908ff5229623fa837c1bf0ee22bba516ca75145a24827e8c0c1233d3d3e39e8f3d94ea24846e08a2d0b9138c601f842d241138363de87e69ae709249c04bc394ea2f0c67ecd371241307e23a828497872f0c01f801b0e1a469a5e1ca75050600fc00d80f10f220bac6e286ed0f7a05043f18c151d26062c0348a75124223fc213842d09ea2dfe49083b506a23802141c28316fb1efc25fca75263a2482141c283007e0cb400d80f10f2212fc5be813f096a0bac2e388390aa21f9c60a8e931356062c10282ba96fb12fc141803f003603c43c882eb16fa084c035820d00ee1f8c6058d01050a09f42338edb098216525bec4bf050612d401f832d003603c43c882eb0ba220e42ca8a810fce13042668c0b182a3404749818b02722df42a38533089a2d6c5744b7d81d24db2422c88f217112fe14184b5007e0cb426a8a870ba10a0e01f832d050628ec4228a47097d21161418a3b007e0cb48fa84f3085a349a345cc0f0fc50a0e141868b108928a63768d1a908b2114141803f003603c43c882eb0fce3054749818b132704fc489c14111db1bb45544845850600fc196801b01e21e4417580830d1620e48fa87e7182a26ac58f8845201609f41408cb103fa2a0415a82b70a8e04c40a085511202309a422c01b007e0bac3c8828301061a2c19688390fce305458f8c091b1a303c74b91f500ee01ac078824704923774644884503ae07f415082a31db60a1400d8545150238244908f59119219544dc8a1a908b091c1f7801b05d61e443f38c151dba211469f87150e9e0862422c2471a2e312400d82eb0f221f9c6048d8d182a3b743a18219035e3b6c4d5856f12ca4594786849d143a286409f8845111623b241cca3b0ba2173452384f68d171efc26bc7bd0dda469a229ce4d1cb50a0e01f801b05061d6404280f10f220bac5808b051b2634045708c0d26ea062c3f1931f02720aa469f827c85071d6401f8085003603c43c882eb043e087426d81af03ae075476d828314762a0454390d3181630546808e9308a60a02141c03f065a0a0c25fc4f30ba213dc83c8cb285071d6401f808505d608740ea81d7043e06bc26d801b0f220a0c9718c0b182a3404749936d08a74dd429990e285071d6404282eb043a075410f81af0362136c196879109e617442a8828308a6291c3df8f2922ce303c606813f02662ae47968cb11bba403443c8c5f0bae25044cb44538b06349c202c47908fa0e5e1f883f713f203247eb4283893e0a0c21c84e88507118c2138578807f006c19c8993107228a4523839705c21a2c2028a81007e114c3ad8c1f1816303479684bf09ae0a0c4ac856f1432244c4d78b7c92e701cc871428380360ce45148397080a2a0426b803f08a6264c523875b183e) (ReplayFast.packedGroup 6 0x13cc2e8849f20b512fe036803f003628ec540838b150d0a3e036831926d21efc01f80ad05d61bb47ac91eb045628ec14c87e7048a30544d5900a850700fc00d806501e601b418c93690ae21efc06d83f507ee02b417587e3182a26ac83d900b057628ec5408a87048a074c14c822b123e0a0c1c586ec8507036c18c80f305d61efc3f18c151356402c12282990ee61dc46048d8d181e2ae46058d890ae2038421687690e1a13d41a885c70482146c034809f0b460f3c067848710321b8441b85fb0c6a18e42ea8681104248ac6dd850d11be093c58890bc80cb01b401f801b00ca0a0c25f8789051e1d2c2ea84d7010e021418c91f489af0bac0c58add15be2b846918e85181e1a1434686350c761f8c443881d107a1ef468c8bcb1772445432f428f80360a0c25f878900ca29d4036803f05d6287c3a784d70fc630546078e931d2e109c0c58f5900d2020c03591f516fe248425a84f71a0e232470088fd0d7a206c1a8865506d639b41f883f7108e148c147893d14a627f226bc06509ad0a0e0328a7500da00fc17587b90506264c3f1873d0e861d0418c84f91b8228b42e549938f72019453a806d007e0bac00d8c15181e3a4c4d58e97031641ec6e2808500d601dc0ec910d0dda0ad41ff89211f621af470080bf0caa181c40d8e38897f019453a803f0036320425f8993010a01ac03b91a70dda2484700881b1dae2eb46ee85e90cae23f45ee8d23015a1a124c9c4bf132600fc175921e897f019425f4d4b897a424a640c065143f01b450f4bc3885a1a424c9c06500da264c3ad8a1f86324da24c9c03f00ca3d3c489c42d09ed0a0e53a801b0f0e1e3c0df4065807e10b4032407995f207aa032c0790ae21efc01f82eb00ca2b6c5708b0b1cc23634607900b05760a0c27b910309e91cbe3d38a00850715c43df806d007e0bac00d80ad0fc61f9c39e872f1476291c41c8921063223246e0875912a63d6450f8fb10a2e40da032c0790f7e01b401f82eb084e062c056806900ca0c6427a907b1072171c5408a870fce30544d590590ed200fc056806d0506006a032c06d00d200fc05687bf05d6006c0428913076a0ecc132836713261f8c39e8064932723a42b887bf182a303c4d58abf1d2e402c88684071f62145481b49138ae21efc036801b007e13dc68391030a0e30546078c0913563a5c6c6900b221a244c47490371f61244e37689231b422324133881b1b7501e62b887bf00da00fc175801b0f1201e43a787e3181630546078d231d2626ac55f8e97084e062c8058069010a020c03b8cd7122613dc6838a470a0e389c05880bf001e1a142e98e0907161bb47c949138316020c042807700d2109c2b8801b076a0ecc1a883670bf2099447490771f62101c67685151c4d01e601f842d00da0c6400d87890ae21efc01f82eb09ea01e4213818b20f601a441c8a81150e1f9c3a68c0b182a26ac15d8d4b03ea1754141c38b04cb1bb4820407995b62b845858c0f05761f8c0e9873d0e96374c120406d807e09942168993122601e41328bc30f7e0a0c01f801b01e21e441759165181630546068d011d263cb40c5806d073e0e6c7b78a470e9a265c4ca89370e4a256480d49939b4a264c01f49139b4a00fc4c9891300f209945e187bf050600fc00d80f10f220bac2169165181630546068d011d263cb413e818b048e01b41cd839f1bba3dbc76b8a470e8232028b2c7e30fce1cf451d8a47148213e47e2514b92863882489c07904ca2f0c3df8283007e0bac4899165085a452a8b2c1c5038242dc576903905760ae4123828703c639a28a5cbc30f7e00fc00d879105d62c2c60487e7148e3dba85bc56f26e540e609c93189227369403c826517861efc01f801b01e21e44175846f08ea11a42168f6f148e1f9c6058c15181a34047498f2d0502091c489818b00da0e7c6ee898f132e1cb476b4f6f9b4a2f0c3df8283007e006c078879105d62a1c27c87671eb239ac4908e21028223244a1882f14821f9c60a8c0f1d263a5c0c586bd00d217ec3264da584ca00fc21c8265007e021c03c8bc30f7e0a0c00d80f10f220bac2168f6f181630546078c09181a34047498ab91b1a3cb40c5911326ea05046ee800712022e2c5d98c43216e449c81c8249054e0a8476b9165050a452c76d854b12ca29045c18a1d1432180c6d2514b88ce452a8b2c28708d2452e4728a4710f24a5a893c7130baa36ca85bcddd224d40e6140827d08de0a1a7b7c01b0f221f8c3f387571476290427c90390b9101e61328bc30f7e0a0c01f801b0f220bac7b78a8100f2176442284f90b9210b481cca812071211652388451d0e1f9a7e2c5c90af215fc6ea846280f33dbc5408265007e01e40088bc30f7e0a0c00d80f10f220bac7e28ae1181e1f8c3f3873d148e13e46e08e6b0726250c21c8a81124217241f88cb50956416e28d85a29f8b062c0a08f589edf099401f807917861efc00d80f10f220bac52087e7182a303c7498ab9031610b40a0890119be240400d85d9108a23965438920908b1d5c806468b8bb218ea132c01b007e0bac3c88bc30f7e1a2c52087e7182a3a4c6058d891a46340414180f104ca444c85b818b00f6211446085471f8a0a1414089ef0e26416a422c03f04ca006c07882eb0f222f0c3df868b14821f9c60a8e93216e062c03d828309ea21141d98367076a))))) (q (q (q (ReplayFast.packedGroup 6 0x175431d8089010201d40f58edb1c752cd643c8a670036045c96483f70c7218ec19b86010baa175c1d08941257a2cd462c4a2d902a39347ea83f102260d8a50fc2610e5e10ac77e4993878a118a489c6151ee123f61248bef191626ea446d1df143521366378d7a908b3a446bf472f888609821c5c53916d10a3e0708d16850709140508fbd056d098601f8261027e05044808129007e098409f81411202006c14188a91176337c490838b007e021c00d878f04c204cc09c82eb147629d454387bf0fce303c6048c0d1572363479688790eae211431c80eb0baa176468b8d19216e210c6dd4283807e098409f814112020e2c00d8283147629d45438cdf05d61e3c3df87e7181a3cb46048d8d1816348c099813910f21d5c42285d91a2e03ac85b8185051d1afe4988996871700fc130813f02822404099813900da0bac00d828d24121efc1418a3b15022a1c3c78b21181630246918d891b1a248c376838b12121afc460868d051e17642b785691a2e2da42a190a88d7f3f3c767438b828204fc48089230dda2a1c5409209051a006c2a885c10d1e0a3c4608ecf069a3f3c1bf83ac851f3aec34686890baa17646dd888d21710a0e130803f027e0504480892084c301941418261150216547e6828f1a4e23fc3bc8f3118050a3e032828300da09842ca8a811b8a44ac01f828d05d6006c3df9103148e30546078c091d263a5c6c6818b010a01ac03b86ed1c42248440d88c91f621af46768655232e0fbc4088c8712aa285450e851313710986036806505060984347828f063248f2147c06524120194130868f00361e3c01f806d05060a3417587bf1642302c60a8c0f1a463a4c74b818b00d2021414788c10d1a174c35f838b0b291b8671a83b28d7f192c49185fb11921af4480438b8eb6006c3c782eb0f7e2c846058d230d123054749818b00ee01ac0428c0d1e5a303c74b89ab14821bb467686551a2e0e2c9018205099a42dc15d438b80361a2432a868d1042426c1b588e30d790a3e7678fcf06fe3f2c2b9428d8036036c0798ece84c3006c1418065007e0bac2748595051a1d6c8628c151d260e2c2e48a750f7e0984034818b051e12fe0ea818284c30a0c27480650716172453a87bf003600fc1758595051a1d6c8628c1513563a4c2328261057642dc25f8183031512fe03580771a2e0ecc1da80b11dc5098614184e900ca0e2c2e48a75003600fc1758595051a1d6c8628c151d26302c6c484650f1e075c0ea81d9051e01dc1d983b506fe0d341a988c1001e3c0c058853104c10e2e00d803f05d60194141806d0b2a0a343ad90c5182a26ac7498c0b169613a423285511a4e1efc15c82bb03ae0754147806900ee4ca41d983b506fe0cdc1a6835301e6230400783eb01621434713428f8036062c07991c2851b0194141806d0b2a13a401f82eb00360c640e591f50b8e1efc5908551182a26ac15d81d31e8a2f9c3b48dd285070194036803f05d6006c25f828300d2020c1c58319225613ac2a88d2715023d043df8b2103a630544d582ba850700fc00d8065051e01b425f8aeb08ba117c1758283031644ac5708c0f0dc217242e88d270f7e440c59089450d7e0a3424246e1807e006c032828f00da12fc57582eb03162b846078283225613b48818e2e897f0a3c032806d007e0bac347838b050612fc3df8e2e897f38bc25f8a471482452c39744bfa256006c25f8aeb03162b846078ef30fce1e1c8a58a00897f2c8460a8e9315d6062a141c06500da00fc00d8a8114ea2a1c3df828287170a3c032806d007e020c18c8439211a0fc2147c06500da00fc175801b16fa0a3c5408a75150e2c8460a8c0f1d2626ac74b828300d2021c0418319071610e425f85510b8e28dc27583c507ea3f3c08e86e0897f006c1c5831905720aec12281d3097e3f3c08e83ed0dc213ac7a046e186c620cc34787011192240448f9076897f0c641fa8293078a072c51b84630afe171a1c5c31901b603cc1fa83c5146e171c2a8857f24910a0e1758b21182a26ac749818b26ea10e406d80ed07ea0f141418319146e171c2a8857f0572118c1229260850730544d58edd0eb613540c18283043d0a6e0db8eb4851f00fc032806d2256020c5be82eb00363884490883111fe0a3c14d818b15c2303c5908ed08537036c0798f5c851f020c17591030eb6135460a8e931dba26ac0c59375043a087c076828383aa09a468b82b91d6a06dc85b422b92421c344804065807e10b4141822b0eb2019406d803f003603cc1fb80ad05d60d4414787bf0fc6305401f801b00ca03cc05682eb050608ac3ac80db07ee0d4414787bf0fc630246c68c0f15723a5c0428e050ae203840768edd1356402c15d910d04d2075410f800717660a6c51d8a81150e13349b08dce8537006c6e289210e1a099a147ca751e4d08ae01f801b00ca03cc06d83f7045629d4216925084570a0c01f801b00ca03cc03680db07ea0edc1fb80ad01c203b417587bf0ae208ac47484bf051e24849098899103220dc426829b182a1f8c39e89131b810a6e4d58abf0576101c0eb81d5085a3662147c8e90ae21efc8818a47071630242978d8d213108ae03683f7007e1bb47ac91eb0456440c60a89ab2016091414d847f1fcd0a0e01f801b00ca03cc03680db07ea02b418c93690506135c51d8a81150e1d5c1c5828e89af) (ReplayFast.packedGroup 6 0xea566cacf12451b4636886d5159934e629a92d6959b0b3c25482d286af1e9c7b140a18dda19a4050835715992e865408fd8959b002404e83051e9a059c0d0435788720d5a4d1ced7175a17a21abcecf0c26002c004892519be2404133835724ed0cae18280fe814319a40508ecf001600243768081124a0cac7a68da1034519a60508ecf0c261bb4195809d1dc619a4130832f1a7119a637686691a6e369468d46698dda3714376832b013a059c76786131e4e194477180a114761cf43b68a79150e268c33489f5884a2402334c01b1182151c3eb816705e6027407d879100161bb436e86690f02206440d89f5084a0a7c0d18acd0062133c7904acd8a8e10942de84370aa22b324fac2f317362e846808d891b2e1c6414289ef0fca27d463090209e4f1bb42f8826710321f5c33486dc9b4b0284771832b013a3b3c30986ed1a6e29b48e3876d1b4a1942771c0a10dda0cac04e8ecf0c26002c6298d391b42068c01980310ca208dc0408f209b431b544914d398012069c0d486d502d200c468d807524ed314e0b38d38967b00fc191935c86571bb42138aa88143314c7958f270dda002c66f82670be2028476786d11dc62cf41958da09dc7337c4808f2b1dc6314e66f89011e56002c629842d1249314e66f8f2b0dda099c2f8865118a61ff4709832098a7337c7958c5312013cae66f82670be21bb404e86511d9e1b540d387fd1eb13c9e3768cdf1d9e1b54793809d19c6069a165c92b05953c9e66f89011e4e0c24629cc532261028605087630ca13c9e3768ecf19be24043688f271dc710b466f82670be2002c376801b124a0d5c8198f2b02563b8a795c265106a11f44a64f27967a29fc709831495672acc5cd429584ae0a5277ecbab16193b8e01d883509062532767c6ed0016337c48082670be2192c492842d013938263c78a410fd5373e53c932c9b4b17c43348818990329fc68d429586120a52323ca3b1a3500b6327802d0c8d2fae1308b7f885638ba445c88b13711d2e0048f4d03920c5c14a44b7839200247a683171e7d020613080750856110c21b811307ee0d74710407584c20bb400d8a3b0e5e10ac21b808114f229b42b187bf16fe2c8460a8c0f18123b744d58dc3157236345f58075096e002c008874b0b7a14e42968c81078a373c09892c91b4a1d646a5821d043e2d8c6b78047154a2ecc5738147224e071a6e7c0110016006c3df826105da2c8460a89ab0ac60aec0e98dcf062e35fc0e484e71a91373e130856305da1efc00d8b21182a26ac15d80ab0f1e44340eb81d5264a2da2640c01b010229b43df826105da29e45908c151b8628ec2b1872f13562fac03a84b70e9616f421b84988e97002c25a84cf062e35fc0e48da51a9204c488344b797d6098421b842b17da373a03ac01b010229b43df826105da29e45bf8b21181236346078ab9182a370c4d58c0b1b12158c3c78a3b0a7e32042de8075073a12dc261874b0c72012402682ba9b9f1cbc130842b12f22fac00d808114da1efc1768a7916fe2c846048d8d181e2ae460a8dc31dba158c21b8a3b001e00f464092c91b4a133c3ac85bd1a96087410f85390a5a07645b1845b1ade397c5d98c6516862b9c6bd9031136218ec6d983bd10e221949c64da5862e4a0a640c01b010229b43df826105da29e45bf8b21181236346078ab9182a370c6058d891a02158c3c78a3b0a7e16f41ce839b096e130c267874b0c7617542ec934f268203941434beb8036020453687bf04c20bb453c8b7f164230246c68c0f157230546e18c0b1b1234042b1878f086e1cbc51d80db195e041c089853f001e16f401e839d073612dc261934f0e961a2a5bfc08114da1efc130856314f210dc215872f14760bb45bf4be78346473c0d242a583ae07645b182a496ff245400d8923119232d45908c151812370c6c68a1d12a62dfc2de853f09323a4408b83f70826068c1ae8be696ff12d4267876724de4b723a5c74b0e7e4b0c6bd8d7517d6319250fc5d50bae2bca24cc53f081f045c1fa4081943e1ef400d826109a210dc215872f14760bb4207878f15221f9c47f8c0b182a303c6068f2b1a4626ac6c78dc31d2e2ae479688790eae03ac4ca899716fe16f429f852d13be045c1fb83370102126c24c82bb074204c4964408190f2141451d801b16c62da46328b3501024b2468b81310cae0ae405a868896ff21e428284d1132a156c2aa8b6316d2319459a80811a2e195c0a386bb0d6e21048e54b359d7a0afa282c07521d5103e50f87bd00360984268843708561cbc51d82ed14ce158c20785bd1742365c77987e90fce1d5c3c88915022e3a448d6440f84c2299c2b183d5143e1ef4268843708561cbc51d82ed166a04c44bc811307ee0fd419b840f08260f142058463090e3cac43c87570fd2305460689ab1b1e3cb469a82bb252e26544cb850d03a6254c2388b6309662bd428281eb00ea012c1d04b3584c2299c2b18a1f0f7a10dc215872f14760bb400d8b35122a248c4648cb510362dfc08b8e91227a068a5f3c091001d2dfe3c885370a561f9c6078c091d2e363487a8a1d12ae25645b18e5f1766204432a8b7d8d6a1aec024860e966b299c50f87bd00360984268843708561cbc51d82ed10f21d5c3f48c15181e30346c78ab91e5a4a5c4cb899508e2256459a87910a562d8c5b48af517de)) (q (ReplayFast.packedGroup 6 0x26fc837422da6d20c9c130844104590b8e52b8cee845b4da41938261045a10d417147078012003409342e394e213d48aa422da6d20c9c130831909ea0b741a087bf21b64efc60a8e930e0e08b4867868f121a20641a8928727820ed41d683c70efe1dec0348dd320ee355c0c5861b0e220314171490d85ba2432383c34126d244043478e4d064e0c6486d84f51faa0fc40188f971c9a043c33680c5018e1ec472d8895202a1c1a880c3411e95436e27a8a7d0b921a3c86d822c9f8b29f47e2490d921a336c88053c189ea433c1a89287075a0f1c71a84631aae031c293422d89ea0d347b983b5103208b44a353bf94ae1e4c3f353bd8f3e06fa9b4d3bd068210d49b453bda77a13d4175519389ea464c1da53bd89ea17dc2e3809f078e3d1c34753bb90e62ee468b85d90c6e460c3a28610a773098454545f7888209842fb42eb8766433c71a82eb22554ede69385c68d43433c175c3b508fe488a174cdd307690b7617482eb0d420d0416c93b719622a2c22082dca767446489542e38282390a16ec2dd05d61e841714cbb89ea464c2e3868f1976459c04f42e385d20bac350834105c6395c16c82dd275e042c7e793b30b821a3c0e593b7013e0dfc7a48acaa76f0b8c17486a106820bac72b93b5888e2a2a9d9ce5715164ec666485c6a75f0a6488c868f0b8e28dc29083f48d430ba416c82eb14ee0b8c350472b800e345c5d98d190c1e24b44ab872b13194eb627a8cbb22554eae06d82988e371a1c344871b0bd14ea64d88a169adb3e7c6b653a7a59a197a57bc1eb15ee2c329cbc1b1042d208e3788822a2871e5c0d8827c9c7f30c45b44d5d97962fbc3cb85d50d1a1a14443865e9a8b175c45f86868bef2a2c2fb4c3197722fbc3a9912690470c6c81f481d8bb218d21a0c435272e15c409f8427086210b41308a8b12521f1c474834120be0c842fb84d709e612d427b8d0705c602143ae83f507e2147c06d852f031628f456d8adf17c62c2c7308d8d1b260ae470e8fb11436351410f434181de0b7421a843104c210b4545892911d21f1c9cb8571027e4e9c0c58adb16163c3415c92bf0bee006c07782dd03162b6c73086bd0bfa18041238d3d0bfe3ec432a8adf1d0a364c56e81d71a7e38fc40e863b0ea635748a18ed917de0d045b4481d9a4603bc00d887b104620748a1879720c921ee5f88c3110f538fe3ae8e1923fa38fa9d3c0850bed4e965c3889ea74734fc9d0c01501154e7e3cd88c113d54e763cd8284a7370b7403b92a48e2f1c8438b898ca72f10d49cb9399886209829cbc435170e10c444f539592ae1f1450e448b92b2122c4ca53898f3207d29c0c755042d4df63aa8beea6eb1c9410c53738f522a0c500536d90d634629b3c1d912cd4b660d892d8a6bb2fc4618887ea69b093c15951dd92ae47729a0c1bb0f2e09f2996c0db0d114ca66c68c4a9f8342141fa83b31f82118a992c1411e9d4c7e0778fb8a63325dc51c52ed9062273a67cc9531471226e40a889a938733e44e1881899f3271c67c52358c0217fc91a52dd8ba61a728c7d18f08c54b5e668890aa5970f1420d526f91ae49ba964c35124973f5440c490d8262050409f890d19b639e492583b2958f4b3432e408b9d322b1c04549c99392228295ec35110314abe0ea8214a50715542ad8ae8a4df1f1c7d851879be642142318e3509c60ec24b8cd43121608a43808e4d078a2064231897109c6461a930c8730e7149463cc8beea49313042668b68a43f075415d521395722c9a1dfc81116920efa8aec92f22b947c655a8d0722a947a627b9077075a0d343478690a3bb1f140ec8a1d24fe0aea76ac3e91da943f626082148bef0c9c87e44cb8f522a0c2fb84caa3a706bc10a51cf83b23b5a8e5cbef18da25a28e3ca15142e1f148da51c39942286a8dacbef216d467e7298beea3330f146ab482f90ea3bfc4c744cb899620bc1fa519792aa212a8c9c4f5069a44aa664c44709e920be3d48a83140227f42918cc908c517de50089fd07ea3f5c00580d70d361a7437b882f0bed462e299854516d1132e22e868f08c21ea4541902b07ee132c50051658a5614dc5b440ef81e2006c21a80eea01710d400d40ef81e203bc80580db22ca440c07891738892006a8b2c0db01de402c078801b08922e566f99077172a2b0c8a5c68f1ddd44c641e80451c7144ae34785c6a22b12d468384f509ee141c3ad90e2a207440c8428d06a20737cc347907722060fd2888c8a323a5441e8cb9110a207104c1e383ad069e462c0075093865a41ee5468cb0a0ef0dfc6f5505b8572124c15a5059910646d280dc34f076240662058d56a01703c47f3c44700353f2e53891549f7b25b45184f9394ca4aba7b7c141027e243a7b1c943134908d62f686990cca08d27aec7bd0f661984331c6e30cc61b727a7c8d70f8e1af27a2c723004639a279fc5ff233131a608a86fb18d1369e3ac808909aa297410f8da70fd13cae3df87bd121d3b8e18188aa99e349dc03083ae959b3b8c0508075222e1bb44808cf101421854007890100ea1bb456680750fad3c9e3c788c10d193b8e2118da49d9f3d3436c4da58dda37142158a8b00ea10b418890b2959b19ac80c422184420a4a399c9570e662872050cecf0c2602843768aa91b4a2b3421681129b4b002c00489251b430d3c93b425784ae0a4a567c5f106ba) (q (ReplayFast.packedGroup 6 0x1ba43309204a04f1d640448c93a3ca1fa263bc7530362087a34bc6e9192631da332d1610dd247240d4435f91a2232c579429f8dd21a5c1af829f0652501c89d916f22d90d7e34b86e902320c7489d429f8daa1ba41af8665278e05a46909027022a042414f881522111c866358ccb199a1c8476b53c7803610a433250278dd234841bf916c90a710a46904665a04e0d7e34b86d50d9a1ba400d8069140636dc04782f302ba19941af86db0f6617ec30d881310ae214ca0493c727ed50263ac887314ba4794779469780361a5c21f94078dd2046c89d540582d2069aa01c1d504394fee0b3855f02d1324e37486d5022a4584649469780364fec34b54018eba480a34bc6970daa1ba4649538790d24e1a9ffc61b27fb215c1d7435f8daa1ba40ae835ea7f310fc00d50278dd2409a34bc01b0dd21a5c501843f023610cc69046978daa1ba400d869727fa1b743328db727f14ff69fd801a8d2f006c34b93fb886605a234bc6cd0eb21ba400d869727f310fc94846978d9a006c16c8a630f661fa46078ab90daa1ba403481971b6e199436d85fb0c6a174c3b88696a7ef13dc1d6834d0ed64fd64d48dc1129e29f29e3c76b278d4fce27b83b2a78f13dc11789a8a523046c0d150ed8f3a3a8a00fc01f21d9432e19481a490031c94142437b86f62abc40847f785e61e4c714405380a6016472146d58daa1984374801b0fee023c02980591c861dc434d843b02351fde36a86610d9a1ba400d916d278e1a6c3b88e4322c205a4217809a8dab1b543fb811522c2046c08486e9003610fc61d47f78daa046c00d90cb087e1e743e486cd0dd20ca4400876f15121fda865c6d5022a458408c811b22da00f433088c90d9a1ba400d843b085210fc0d3890f120e0dfc188881b21964a4434a50cb8036292c3ac82f30f7e1fa46058d891a021e1c3d188b70a8e38a407180f52222217471c46d580361b548b08169085e10a46fe46d58dd2068a366c6e90d9a198486586150c261b548b6869b22821a629efc391094e12b416b51418eee17bc2f6800f1032226406c50cb8dd2432c8b09140a197027486551418d9a1ba48a080a90c9617b448380a903464f7c08d5141a2824fc608d843b00354fbe76e8ca88da70f2c6ab46cd8cc21b4c36686e90db618548b6869a8da71dc436686e925291b363749161013a04542f7864b0da61b3433153eda57625a29f5c2b727d309ac10c478b8f1627bc9f3c9e527cb143c4dd53e39cbe318a9f0ce5f19194f7e214801a8d271a4c50e52c5a58a2ba296fcd19154e2fbc63592dea2831ba4330914104714f766a49223095a0ec29dfc169033d4e1e42e8d18a20f280c0cf4f97820e044c7cb50278236068c6fe91609f13091c88345df88b225947c4406380c613e419185df0b8d25be4d78784896712cc74f841912de226448845dfa70e4ee427c83230d1e177c3b380a7048212a42179026a31f22dc45a811b07e9409e81387388bbf4e1c9dc868f085e177a771c2e1277d177e9c3868f0bbe13e41918a03048212a4771502780c207e2771c1f900c20eca2efca8914e24ee446c85510f7e29f451d84f906461cf477187e1181630546078c09157e3a5c6c68a1b237e26bc4d8842f14060ecc1da8367094e177c2148a03069e45840cf8107022e003c2e180611a91177e46c85510f7e1f740a893cf1e9e1aec2ff86010ca6101c21480c107822d0c55087d116e6409c0dd89390bbe1c9a813d0270f0a045c3d2870b03513b8e54493b914fa13e419187870f261e3c12d84b7023235fc007819f00ba10bc1d946a182a21aea031c4f90646174422e845f09f20c8c53885c70b461a8422e8a7108be0c8c27c93b90b8e168c21d8063038b35fc0838bec80c71174538845f0b462a243df93b914763b8c23284f906464d6c0cf934b01b63f0c08d810702260b849df88b5001e302c01e8d230d1a174c0e287670482018c32641c5916a302c69186890d1a303c6d58d0110ee3aec2ea85d918a224744688d190382345c0e280bf04f91a8650186a09dc713e41918a7d0ba130160e581031dc526b626989a8905726b48c74473804611cc4158c04a7b713dc8aa48e18caa238435d425b84b6041414c53d98baa3cfa9ebc86510214f56142828104a2107458681bd16e54f4e53289f8a7a309245b5410f878e043c6ab53cf91b617f43da86bca79b27042be8a30a4db299493653cb84be118a9e4c3ef27094f1e427861aa78b090c12081cd24714f0e3a68beea4f326544c8886724f14f0613093a4a6d34ae415a5319942a25544ab860e8cb7377432d8aa6a59b0b7409c806b03154646380800f018a0fd286bc34d06a21a3c9e049c594e21a42116d369064e098421a8441045a13d49e1822d22cd243685c865f0bca4b322fbc7d5263108b69b48319064e17dc3c98261045a297427a82dd138a435c8698c151d2624324e2c35126d20c9c2fb822d04c220641a784f5219e003c726834d0d1e0d442e48a8d232203147ea45f7a6d20c9c13084f50bee10d49e2834f069a0d4434793c719b638d41bf83a51032118c0078fc1138a031c4e653c7869a0d441a784f5278e0f1c1f6809f1f814f1e27a83f51fca0f6c1d953c5a6d20c9c13085f7086a13d48b393c3813e0ed29e0c907045144062208260a1b72044837c9591cbd40561e18b49102133be44c85268eff) (ReplayFast.packedGroup 6 0x1e447c88c091b1a089401f8cfb149e39da112c0890eb20bcc3dd87911f22305476e91f9181236346078ab91d2e363c6058d232626133c52784db18ee087473b8a150926155c24b8b691cbe35bc56c8b2d06960e84432869f1022011c442906501ca054a0fcc9530e1223fc3dd88c9122a1d64044905305fe133c52787e9182a302476e8d8d043a39dc0e98551267e33ec18282cc833b07e41128d7f09ce067497e93f100c64b244b78dc50e121ef46aa87b11d2125be0fc896f27e306740fc92e508564fc2110c25304423b929f8c1c504490676273822503f24d140ce842f088a018c8fb53d99192236c9e3c3c71cb52b1646c8ac4a3cb36248f289eea78b232446b93c4a68b07e42229344a78b350c72d43138f220c4a415ca6510554d160319132a47317fc2fe881124a24442273c2251afe48e4273533d93ee3b9291cc3cb020e0fd2890cd11070f3e5472d422583f2089427384f9070e0c2c215858b24712dfe1f8839313f119ae20d870112d60e3a1c3c22509ce13e41c3933d03f201d49e3934525fa1ef4176801b16fe158c04093c50cd61e1c3c889fd022e4482335c7e7181210ac6c683c507e20e4c49089f9119219aa5bfc22509f20e1c99e81f900ea2dfa9e2c2ed00361e3c3f38c151b8612d49e285bd0a7e045a9e3ca4f278d4d160fc9345044a13e4273819b27894f1e52d89c124d627e29e2c42b21094d161c3933d03f244cc03a8dc4a67b0e1c3b2832526794bf60fc86f508a244cc964c07515090e1e112838709f148e61319330a1f30c94908859b8b36069a6bec0e50cae1ae49ec8684995b4bf46c1466b935e149428f8d7d143508960fc822500c61114335822500c607e403a84510f7a32b46aaca4f14b631d47fa4cad8cd6089465687b180c607e403a89210f6210ac47f47b183f2018c03a892119f6020446482df00361e443f38c091b1a302c68084510fba286c50e89af12a6269c1c9842b00361e4465a8d0519ce250c33787b10a7e0fdc3c280db21f1342e47f88fb12a128ae2af8151057519ae1929345044a018c1c3c44503f1089618582250eca35540f790ad070e120e38481a8870f08943b28d5503de42b491c4225995a0c2c96489f7070e4b244fb830b145619ac96489f70616120c1128d0b0ece4fdc08d93c50e1644ca9e2ca791da108960d5866b044a1eec96489f7061632b40fc879314824f1c9e2873d0ece4fdc3f080db0236302c6078d011b563fe497282f9279714fc1424ff991ae21dc7e4c8b51239089696489f706160894685d3c72789089696489f7061607e41128a2b9f923522112c7d9044a0b542c4842b0b2d19ae96489f7061632b414e87910cd61f6c68593cb0482352451582d5059e1cf43c187770356120c2c4824505f23fe406d827d1a02302c3f58a3b14b627ea7fcc30b03423fe437a53cb86164b244fb8fc983de4f1c0074d0b82063f2416981ef03e24f2c007466b995a4b244fb830b1a163f240f781f1001e118c083825f079619ac06c4d0b995a0a743c892c913ee0c2c9f8800f278a07bc39e8d490fae06ac96382d5048a4fdc06d940b05f2293c685827ca81707e49b79407885e16129fbc30b033d4fc696489f706164f1e083819ea593044c71581f9259210ac972ca87211d07360e68d48a593044c91ccff91c554496142827f016a09427fcc42f03f132b618b811703f2067c25b89f712f225be21580628cdb003c067840e8913254c4d441f9940613ec1d983b5069e07e408b8317033e01747ed800e83f3280c27d8cdd07060ed41a6834f03f20c2c4fb8387833e3f24083923887072a1411fc7091b8907e650184fb19ba0ecc1da834f069a32b496492950f7a006c3c8806305be0d440e881f91a9208fc0cd873d0fc630546078c0913563a5c6c6848907060e1c2318819079a0fd2244c7bd05be0d341a8834f0036003c3368ff9091228ec53c87b112dd12261a68351134e253c2448fef196a21441fc9323079e44927fcc4af10aa20641c88fd492df1ef448f8a6d0fba25bc71a8229078e4b94231496fa6463afc122896e8cdb194c336881910aa336c42881511fde1aec4a788e91ff107e603081f8a593065402e81f91f9132b650184fb19ba4a543de801b0f22018c16f83b5069e0ecc7d68dc50ac6293c53c87e70a7e1ec46058c15181e302468089ab1d2e363444689af259232b40d152c985be0d341a780db020e0a040078923048a0dfc1c1838707f2118c2d089cca52b1bd4820520593ee067a8f2c92b1cd507e625681f89f2f0d344b84cdd89f647947cb84fb14060ecc8f2920519ba4b2494a52e58a3a036294ac4fb14060ed2902c4fb00c60c8c8fb51e589f6280c21980630646171c79c9010a2df0a1414080bf1a7d434619485d09f230bcc3f14eb9908e1cd45794c5d91623ae25bbc5d50ea606c45bb4ac59192235c8688e78946b29f476846e982d2241c74f46d58faa10fc7c889451286160c4818a65066628d497246cd83ae2b1234bc541053f06bc142429d853a4fc414f46658bf61ecc36f429d80360a7c22286d50012006c14f86e90cca10bc0b4829d0345199634b86cd0f260c7433247a38eae1d6403146cd8d9a199600d829f08761ba433281a48d9b0a7c366801b10ee1a5c52b82d906461d6404487eb181e2ae431d86e918b90a763d1829c8dab458436a86e9252a)))) (q (q (ReplayFast.packedGroup 6 0x1b1e32886c70c9923063b88298916f230445b801aa0db04841c9494b80360fd44a583f09fd32a2c2e54efd9dfa09427adcd731deb4b641424ee782820b740428e2d031606c47f44ee18f060a5a745c219043e01040f64d9f83de1e9c7a6911a9b33250c7354d798eee149a67dc9771b05327645686550d11289e34f87c317dd170e031901126fd0ce60a886bc804f170c11f85c308a2021c01384650672131417f8a270f7a157c67d8759193a1fa429b8dcc99f7170c71b4c9d822e157c3de815105fe131400d84550eb233ec2158c15181e3b744d58abf1b863a5c51585bd03aa11bc29c821f1fde01fc1fa88c9076e1af435d84070bfe195c6cc4a27810e11942e1833905fe13142288027144e0c1408b88ab193a1d642a88cfb0856305476e8dc30b7a11bc10f80691b3d289e17f84c500361e4429b8a27122a3eb42b087bb1af216f264ec08708ca170c19c82ff098a006c228802711561d64513811719f6305476e8c9d08de087c03480891b3f335c9024cfb80361fac3f487870f1e1eec9344c9d822e3b746e185bd085615841958c9d00d236dc0c9821d04a6074c7734c9d833e27dc0af834f075e49dc7cd885510a228c42918d56944f1d6417f84c508ae06bc3c885370fd6302c60a8d011dba0a1413f821f09b603940398ec8915724548594339867240448d145c3804e119445585c320222f0a455c08711560bbc0d7801b01e2009c232813f0682289c2e1906d0b063eb4279818b0fea2b7468090030a8a4e72455c02708ca22ac1a08a270b860c8477a4a27a732009a455c027086241822e1c431004d021e0ce8027085a021a1aec9431ec6289c9e9422b91d239da06fc3ad076a12bc7ad4087804e00fc0ce83410862423a01fc4fb033a006c7d689211fea34dc1a883ad05d2037c3868764804f08ac01f8087124237143848b87196a0d441ae802719ee0f141f84027996a0d446f483b5075a07ec0138ee086bb37143848cb506a20d7449488ff0f8e232416e81410eca395c27d8cfb1bd2370406d8953193a062a043c22b007e37143848921196a0d44043835d80d241b48f14087807e11944908cb506a208ac04387cd09f63df418783ad250e3a2c17dce3508c5021e1158d9f098a00fc6e2870905f611947248b8708aa006c65a87cd010e14dc0d7835d0b86105c20985728b870d4441a801b1b8a1c240788d9f05f639244559231160234042e18284a46308540e982d70f0627e2455c0f105f639243cd83f7050a00cc58c81271b26031c918821486bb03c44a1879b050a2c6458d8d9315c231dc10f821503161d1c0238e46810f0d7418488aa807f08ac00d803f209a37145c38921119232d447f881b010e110c6cf435d882605c40b58fcf001e0d746ab4d9f862a4122043c08702820b742218e5720961324078818b1c5a2b7c6c98c768457248465a8c7504563d6400d92b11b3e248447f87bb0f1e2c846058d01268e151429c93c120c14d1e9a392b11b3e006c221904927820c1c84780f1053d08ae6e292b10456006a9a3d2b1003637144908cb512020d443869341266210441f85341881a0fc2998c573075e0f1c492531f881a0dfc6ab80db053e3f3a174c4fb05d14c4e1a8801b13de24ac41a85d315d61a3297ec53908ca15446a18e490f7e2c846058c151b12370c9a985bca56300fc4908cb506a2249c7cc8db724bf355c1e28f9aa3e70b7c92f45a1947a47ca097c27d03620a042378b6a825704ac005812e8b3f167c23085a0a50314fc9584d7d828e35f22fbc4610bed456e51e915aa4f328f49405141a2821b72395ca3d0e551b3e16d86cea457294493c482f94a220ba76aca3d1da9418e51e90629c5b0b747164cbb863232ea486c14112193cbe51e922a97c7294c79743038f822f8a110c3030441448623091209ff328fc7fc52f186324eb23fbca570fed0b0618582c0a40728f49014e3b85da38ea798ca671e61442e1859330a0af15e488546c58d8a415a952c2db25491dfe532877ea2bb20a48ae507989ee41e27bec00d1ef949a653692689833306400d52d391b64f125bbc79716ed26b625a89aca5a3151c9cf52c786324eba94fca7d253d4a3607b9340a22328fc88844998a7a1262930c87524c1438646c90e0a4f71f049a3527581064bc2910c49f26b103a617780e8a3c321d49694c9f828649ea633c14318cd025629e80948e330bcc38c46e58dca327a786c2dd1e19452653593cca27f098444f4bfd87b62ff27dcc6ef271d3e3e98f801a8b17162c910417d8e0a05f277dca7723c13ade00492c684ef29dc13b4d9f860249d237cc90f0df12cae4878b2a928f13c44a34d558dca45224b7c6ef227d1ec637d8f8e86c30d8418245c39df6006a105ca53041513f67dc801a89cf00d42e14225a51a20420fcc5391b3d01b62eb88710c7500fe6e28709124223fc0fc806d149e00fa036c06d0622412201fc19d1b8a24540448225096a1c240fc82f30eb2006c3c88451124223fc3dd8f91182a3b7410e81d31b86302c68088fb196a1dac96889a508fa20c44a184fd07ee00fc29f849f01b6063c0cd8eb683f311446e28921033a07e427389a5122a1dac38444e7822e32d441883f6844b24846e28709122a06741129012807f0bcc01f8cfb099e14fc2de4225996a206c228870911fe1eec464819d122a1d6400d895303f2) (ReplayFast.packedGroup 6 0x13d412e8a83085e395a12ec4f5001608b4031887504b229147b6825d146e141c25a832305c21efc275829d186e1e4437787e70f46302c606842f1a02348c79693bf1cde265c06d895512b2314462e8aa715d211c460f44eb84b213d41168f6d146e13ac2178f758af20f141f883f5145a00c44bc91809e6f1bec79b4f6d89ea10ec6cec00b045a33269dc8261047d222e4aa895916d22ee4741860e84bb1e9c51b84f5001608b419189c704ba4c9c4fe84f988764ee2141c9591432222c50e4259a25e08b6005825904c20a0c077844704590c66485877e861b092413d4139827204cc68b429792a64522141c31904b2002c13082dd061a297427c83410f7e33242a8868f0afe13ac0e58d9d0e7a1da47948c1513563cd454687a71eda0a0c14b4cc9863248cc005825909f20d04186831904c233245468f34999309741a089c70a4e11041e244f989f2002c12c8cc904c113e618c800b09f208b406d93550b8d267e2b2824f05690c3618c830d14e2173427cc2590016111c130430d861a13e418c85c704b2002c130834109f20c642bf868f039636742e8899f088e3dd41164cbb94fa32da186c00b04b20984223830c8f4b0ad42b4824e864f3a7c067841a861b002c3d284f9063208b406d9119061a0d04895430d8f4a446427c831914e240a212cc00b064e0c3412c83410b8729dc2e6425980160c3411680ef01b613d41938cb104b21fc49d9425980160c3411680ef01b64bc404f85c30afe09643d580f31975170e19385c2861b111c186508f8f3227749288d650e8a2632186c00b061a0d049dc8e56a05f29dc0df430d885a29dc72b42c384fa14cc12841cd9be64042005c2c3039a0c340058a37080530a60b583c708312fde17b8896880710d48fb42c3839a002c51b830d08062fdc2e390110b0a072c21682c31a9240bc6f94bf78036002c51b830d080607342e38585085a40442c285811be60d3438383f101920f640c09134858707bc16192f28807002c51b830d080647da5c7cd011a463624142868d07d227bc23a92e688ff4e4485e4403884e07321b7cd231b121a2475d89e5111e4e9a0e6cb8f039a06742c2842925ca07361868c2922420c340058a372022073423285850806162446c855108fe2944854819f01b64d5c90c88b50f36423c38286f310e624746268c4b189e348c6c686890d1a317432a85d51aca36ec79f8a170f823b04961836f17ed4866214811aa247345c8c5508f8b1211fc2018a8d211d4486186800b146e40440e681a72153100ca038a02839b05646bf81cc88072e3c2c485850806002c51b8a8b21a130a600592328807002c51b830d2482100a59eca03076a139c6a44403861a11fc20188b726c61eec52088e9001628dc614801b0f1e1f846048d8d237e39dc4aa8959270a397c5c784652021100e0058a371852006c23f8403167a2e3c2a8901108ca42a40b386f526f142a63c78a410f7623a43f08c0b1812348c6c48d8d237e39dc50d90a912ae25544ac89b10d1a2ba496185e1154d42a6474878f148239dc4ab895907c23c0a201c47f00361e3c0058a371852290418688ab26c61eec47487e11816303c6048c0d1a462ae46c68f2d0806036c9208e771436255c4ac89b10b8e0fdc808834d08ca21e49c5920288073a5c47487bb0f1e1a243468ebb0caa17542ec8f3f1b763594759814f0806426c4308c2a967b11fc00d854701f611fc00d878f001628dc6148a41061a108c5018b3d26be23a43f08c0b181e348c6c48e97193a4ddc1fe856d0d7a3c0c3038f2e88ff423c5408291085211fa841c88f13712e3e005912288ff2e3c8478a810522002c51b830d0b8e404473381cd033e42b40f78d4908fe10bc1da4e67885e280a61dc94113192e3e8478a8111e310d414846958bde1a52460c87510e6374a163c7d91b05073616381cd13ed0b263cd88b50d12195c6ee8d1715d2462c8544121878a4482005c00b0f9a0b249814035824200d46ab42c9801615ec18682c90b87171c27993b509e90b26005857b061a05942e384f309ea089e2178a8a801715ec186800b044e095416489f7267a0b4c0f78f4d11810b260889082844f002c2bd850708be0c34164801b0b861e4490c85c709e6294c25a84f514ea23c411387bb0fc230347968c3b115621e47379297171e265a61dc2c90016486422f85c314a60c342bd85c711e2006c3c884f314ea089c3dd87e1181a3cb46058d2309ea12d407d8c9d2406108c43c81650b16245461d42278af60c3400582c90b8e1bd459e822704be059c61d48f18e7a1d5c0538915034e399c4fb802f006623c411d53038af60c34981535993722852164c2c90af60c342e3842f09e90b262bd800b061a059416485c709e613d427c8a8d26b210ec1e253598af6118418691290832288c7ca81ef05a92cf637a8b3c844f0264113933ca68f181c35e45c3950e170a96cc441003544d640b9134a563218c9015269a4621ada8f1cd231b121a344f2892d0bd13de63a093c2844705dc4809128801715ec186923d0872098c2bd830d0b8e13d48f1801b0446002c7bc926907e93de63838f788017002c4a59269885a0f127bcc00f07960314293877b05a5088e2bd830d0b8e13d4131822311823f3c2168f78a46339845e752058cae344a8f1c57b061a4ec28d1cbb313724c6288dcfcf2105)) (q (ReplayFast.packedGroup 6 0x416c2ba853309d50d96060822d04ee0714005806314a20c8c14e8f370f7a21cc3d1836509be30546078c0d13563a5c79684a705c20f4446988cd0a2612d451b84f510de141c0758aa709f2416c5744513845a030419193b689f334645e582470cba4cac96f44eb93de27ac498892d154e2ba4124851305710f4626f8c0f1b56002c116806306463cdc43981c514a20f4448e44df845a030413b800b06463cdc3d1829d0f7a046c0e2806314a23b8c3f08787258d0f461b2800b018208b413b829d0f7a07142538ee307a212a66078e970d79129e1168323276e420420743d1838a228c457822d06463cdc14e85ff0bfa030413b800b0f46018c43987bd14a23b8c6068f2d25bd0d9611680c10646046c6938131220e067c0468121146e4eda12ec91d0483228c96f40c1838a002c1168063064609040608f35151a096c37f800b045a018c0e283230482030479a8a8d04b61c1443987f304ba235c3e38a51116a24746268c4b189e348c7308d8d1d0a0d941e880db215a045c01e879b20ca1ca42ff939524f60ab47a743d19b12348c11681c50016018c19192c7033e1e6c09889790d7a1aec00886010bfa195c9028d3d0e5224bc3a883e904ea1c9a1b2cd2300161f1c0e2822d00c601a46bf819901624b1c3cd82eb029a0d9431c86370e8a34f21b2c14d0f36348c35285fd1a7a1a0a175c6bd0d7618042fe8d3d0e5218ec07b87512409096e60e90f9020e35fa060c24104ba235c00587c7038a08b40318a510ae205442178a030182286c6528e971b561af42fd82eb04b622d448e88730e0a08c212dc22d0dfe096a175c1c5001608b4031842f09ea0c8c54685d0818308b40058063038a0974120842f140613d40a8857111ae1f1c1b28ca9194a26ac74b86bb0182195c05f825b05720bac37f40c1801608b403181c504ba235c1b28ca51b560e1c3e381511d2e1aec35e8ca9157e26c44d98571048229441e880c1080e0d9c42492611a3224745e584a687a32d0c5a387d1179620f47e4865c86cb07144d889b3001608b4031825d048210bc0a8857111ae1f1c5289285272a25544ac836517ca39844d58abf18960e1c553881115f22abc5a483d103d60de415e8407017a0f021e8c1c51362002c116806304ba235c3e38a51250a25541b28e6118960e1c4088b49154e2c3c6048be5157e26ac4d98241085e280c0a88571064600f400290ad078206a420383670096498415e891d049e22d477186fe86cb002c116806304ba235c3e381c514a24a144ac89550ae24e544d889b3048210bc0a886bd0d760f4457e804f16a22d3c5948c4b06ca0e1c73681eb1a3221cc15e8bcb123a02fc253c8b50cb90f460e2800b045a018c4d8825d11ae1f1c52892851e3225542b89395085e280c27a8bbb10221c544578867070e313462b89ab06ca183c2ed882d066e0ed2027caaf16920304203804f06f1030606083c0870f2944457886712390d96116800b00c6071412e8241085e280c27a81510ae21f1c191803d0c02013485682bb03521c14175ca8d26e10906214800b045a0c8c1208c1d087613d450181a702c225e4018802f27b9090621d822d064632c41168a0309ea071445b825d11ae002c0318a5106462a343fc87050dfe4bc4120887301f61e6c2a381d3123a31346258d231b1249ec74187291e0617fc4aa837117e909760e2800b045a018c19182eb14060974a02907b0de5097621482eb038a08b414e88b50016018c5288323186e1bbc379825d10e62a346078cb11b56236448e42eb838a002c1168063064610ec61b86f3151a10bc79a425d845a0a740e2800b0dde1bcc3d187bf1ded096e116832304b3046c0d441c584b2071412e800b045a0c8c2e8842f2771096612e822d0646171c1c382eb045a280c0e2825d04b2002c031832307a23ee43ee83651a92096c2d184a70e71096e3d3825b0a3a147c14c87850232226c337436587a20974116800b096e0e1c1758a03038a096425485a3076a117c28d840f06ca1ce44098f6687a3002c1c382eb045a280c12e8323167a12a41da84e72446018439c4387845a097454190d085d708b412c800b038a0974031832304c229743df87a311b221cc17585070b8e147428d8387123a31546cb87e90fc20b843c38429264d0e1e46c87bf14ba15c41c382e10fd210a460483f51b1a046c9428a1b114a22c44aa8aa7191226e21c3c40f1172330499d42eb838a0964005822d1406097419185c70b46129c1d941c5845a0714501825d06460bac00541c580160964116935115064ee451d825d00c60c8c43a85c70aa21a3c2bf8465038a029c79b935b033e069c06d86ef070e10ec08b438791ae1efc17087910fce31446058c0f181234046d58d8d123a39dc50d88b112aa25644088e5f0492143c14041c584ba08b419185c70afe1a3c2a8800b26a24ee4031887504b22a0c3df8a3b0f460e1c26f82e10fd2302c60a8c091a4626ac6c681c526b6067c0d380db02361e443858c5118ba0f444688f1a87a3346456c83d089bf0974116884526950f4617093bf215a00f40aa81d31d11055615b82bb048e05521c3c22d26a213e4005425d845a28dc27a84df04ba02646bf808d09d615e44bc83d1070e1062275c4f5085e367212eca3709ea0964116832300163db412e93b904c2120c9a884f309ae044c28f8b7e84bb) (q (ReplayFast.packedGroup 6 0x20641318cef0efd252e3ac875b0e7a2a1c71b82fd1296371460f86ec995b45447e24c378f2222dc2a38a411bce2d3a60fca87124223246e0895304c2006c79e8c1f14822d3c6048d8d26f639da60fcdd5155740442e4494b8eb21d6c5438f590eb62a1c130906100361d643ad8a871c6e0bf45558c1f169e305474984f7010632cc13080f10872062c0a1858b8b160f144a54c1f8eb21d6c5438e3709ee2dfe490842d11fd2d465439060969f1eec5904aab8eb62aac5a6ca8718e92aae3ad8759150e38dc27b842d1c4128de4d1868c933f0bbc8fe48c19c924b2c231489b80de01ec902485380de4ad241cc74524f63a323fcc6570d091f761a88ff48f471924016843b0dde44fa3c5c0f901ce345a3c2c58103ed1b56173915e8cdf143c50d402d805a018e18e8fb8805b02a4377802d22c20a7432481a7062244fc19482d900c619bc27b93f31abe336c71a83371fc6429414e864911721e4407d86ef0ca21cf436a854705c6302c60a8b4d1a020fac6b98fd11d611b5636a8a7d20b919be89f88b90f2203ec005875b14ba1fac6058d230d1a174c91f40638c921bbc054802d22c2069c0318310872312bc42a8390805b02a432486ef0cd200b40188852805b002405486ef005a0ca44b79405006649dc309864a805b002c0548d5f0dde00b46908033001648fc6af402d801200b2324c6ef001615fc1888329227e192433787850f16068c8b081630f460d3c016d2770c261db401647a38dde15fc188913f085e19ba3c5c42f01511e162bf83290dde192400581970f0919be2bf832905b20a7418e87910dde0c4489f864914ba002c3ad87eb182a3b743378d210f0b3e14856466f8eb60b6403480a9227a13540588e5321420872324c57f0c9219bc0cb873997da44f2337c64902d21bbc2bf8311227e0ca414e831d0f220b6469080db022642b430a864b1f4a174c7b8890f22be302c691868d116a29f463a46498dde0a743248739015219b41da834f22c23e9433781a28e731bbc2bf8311085e44fa337c615215919b6054835107691926377857f062244fc21784f68bcf408413f457d94e2400c2f3857d138217243b88cac8bcf400c535902b0b061dd470845a392ce076415b457f92de1bbc8558113227a45840d345758c2a07da28ec85f10d6204227ac255200a443a0d0c6fb013a17bc0d0864902624b52101c20304c210bc15ec20304c210a415e44df82321bec0d442bd857a02a4101826111b60c740058117107206a40cf86fb1bca137c27a84f70766017433644f58ae20b9c3de81510eb63bcc8ee8c0b182a303c60489ab1d2e363415d82b90d7a1aec4708a1b250a075428b80bf12aa3c747138e6d0f1224cc2f381b50e4d137e13088db00160b9c3de81511ea244b477988b5181630546078d8913563a5c6d586bb11c20e1c48e865710b620443e88aa71626321c1cd8ed703b2267c88644a783b2305476e8c0b1a461d6c1738e530306085c26690310d190e6e497878a857b080c13088db00160b9c3de8151063a1d6411f88390fd2303c6068e971b563cb49e786bd0d7617fc15e8f51225a21cc12ec38704b90af617387590fd230246c68c0f1572305455f89ab0ae2286c94282bb0572223c0eb8517017e013c7138bcd18de204403f865d1d2a259a11fc42904c1080e101822da77208fa101c8db045a054418e800b085e023c8d0809b1b6e02a47a687c70ae210a41cd832314762a0c3ae8873019e425c37f87f3116a0a6448e824518ae312c62789ab1cc23cb415e82b911c2080c90140cf819a033c1498d57069a073a1e8ca890ec22022170ca771c3d08b61168709085208b438488db0e0a1bfc0a8831d0016045c0cf8de505c246843e38571064621cc522839b15061fcc45a8299123a091462b8c4b189e26ac7308f2d05720af4470820328010e6e005905f09e6341c274851d21c90c8e27b8a8921a10b862178708845b0c740d4811700c710a489f400b801608b40318cc881833cb4901406380c610ec06082e11a4e0c8a1b2ca5113ca33844d78cf8864708b4191923c85c310a403142779dfe265c075839b1cbe18ec2ea8714838b1f0c5554099911e2bca031c099018208b40318323085e13d41da834d0b06171a04cc22d1cce018e060822d04ee0c8c693857500c602640538d7f12f2041c9ec8c1d0e160f42031c4a7018208b413b81c50016018c528832306ca42b408b811b1f86058445a81a709be24746c282e08aeb349c487857486cb08b419181a906ca067a253c00b045a018c19188751182464a170c2e114a23b8c86987bd0ddd0d961b284a709be071445a80c1045a09dc005806314a20c8c0c981690f7a3b8c8c98c0f10ea36ac48e44a78182129a26fc0c1094e08b4060827706ca349c46485750e16029c00587bd038a1e3c45a832309be3b8c09886ab1816067c691932c8aeb08b41918169211a396a26fc00b018208b413b81c51dc630347968c0b1b1223241b2878f116a349c0318a5106461c2c46988cd014e464c43a84df125a27944d785c7096a28dc4c783c50a4e254c3be8a3889bf002c060822d04ee07147718c0d1e5a30544d58c0b1b12348c170878f116a349c0318a5106462a9c6448b9309be09244dd89eb13ca09bc2a2892f0b8e1a245748bc1096a1d04289c95f1329137e06081c5001608b40318a510572) (ReplayFast.packedGroup 6 0x370c4d58c0b1b1244d400d878f0e9e1d0c46089eb13de319c4d98715106e44ac76085bd12763bda460c53f0a5a14e42d48fd316d20dfc04b8487075e0d4465a88c103ae3c32633c75b019a0bfc1d58a5b095e45446058d891a4644d400d878f26263dec633519386fe025c1d94c67a3220eac3ad84af24c61eec06682ff14b645446078e97182a370c6058d891a4644d400d878f0e9e1d0c98989eb196a20644d789b30e2a319c450912b0ca616f450586baa3231d6c3ac917f89e20d348b38f20a2a3006c5a79262a26b1d6448a90f8895f03343ac84af0f1e11242228433087e1bec87c512b898a12e472f51198c1e1ada6e8cb63172215da257c0cd0eb21d6c2248445086610fc0548f6d225612bc669ce4924fa443c1fa83c5081a33dc1d944af819a44ac3ac8449088a10cc21f80a91eda12bc29f852d0a7216a408b8dd11a8608a4669890a9ba3033452d82ff07561ef43f38c091b1a30544d591190e9e1d0c46b8e772586126c71d82bb01723742257c0cd08921114219843f0e7a1d643ad8667116a296c89582ff07561ef43f38c0b1b1234040548f6d13de24ac25783c5081e033417f8743065e067c897c0db215a00f48f6512b8eb203342248445086610fc87c80a92255080613f82010569446606683ab05fe1d643ad873d08921114219843f01523db487c9119225725e40c790bca23311242228433087e199c45a80a914b644643de87e7181636244f289eb125614fc25783c5081d44866a18228a233199c0548a5b1c9249f4887819f060a14fc4f58c991b2e2d3c96b510fa15a3e641bf83ed083143e63ac80a91eda033487c81a3212e045c8568f99065e0dfc90350f98eb202a44bc8113217b0d3c854d019075d199e05486fb0cce4a42852d1d51bd542860b88fd2a11b14b429c8e5ea10337cc1fb927d06a2242a83dc34f261d3a5646988cd154d0eae06683ab08923a521c5c52d071541b67b9905d9e962062801c9251ed93f2666889069c3735bc70d445d88ba0e3c7a54fb9896a133c49290d89f470d449534f85845239344508e790a3e0bea7bac3c723ad3db622f834d1f453d9e3c387e6879f0fd41fb83cf25793cde1e38e79074a0fc24a7c38f129e12844d444af99ee118c1d984af13513cd632786510c263d9c4914e958eb21bb41d580cd08622aa269dc17506fe0ecc1d78cf706a20f144fac9071cf120ae67b882a87571cf43ac86ef13ea0eac3ac873d1a763a54758cacd1eb13a560668759075642b46d04e67a15a2fb269dd0ad0dde34ea6d0c6ef088a10cc74a4d3b8152348432781a30c2636848b043ab819a10fc1d549f5812234ea1d5c9f50e7a1d640668eb101423cdc30a800f018a032c30986ed159a3cd43288e671e9a069c19783ab1ecf099c480883324ed3cd63ac8acd1e6a033279bc6ed0c9e3d645668f35887a02a278dc0a90ca13ac67378eb09def15745b44eb18eb21bb406689f5159a10f42128e95815234824fac759019a1bb44fa8d1a9cdf10fc0664e67887a033272bc29d003610d4483470f87ea41b41f840cd8eb6033427b894b088e15f6387875b019a32cc27684f712961d643a787430e7a395c73387bd0afa295c3c98ee31816303c6918e971b5639bc1e688b5085e3a5434788d71d1a29c42794e95923a217c4358bc10d121a0c35d80f701ca17a40a68dbc9d1b0f14969818d07e90f3665986fb02360fd41e683cb227a185a2bece6f0eb603347338cb309da13dc4a5842f1eea15f2737c75b019a13dc21d894a9ccf1d6c06684f712961d647334e578eb6033427b894b0eb2395c733c43b0c91395e188875b1cae29c46b14e578eb603342768cb309ee387c4a54d85801a056473e470f8eb2252c3ad80cd09ee13b46598d8514e21c3c0318e1f885e10ec7ba4d858eb603342768d85060e40442794d9d94ae0a426c2c7590eb61c3c031820320a51c3e3ad80cd1b0a13da32ec6b50d7a02ec32e4191860e0642066c70f129610ec0664cc991a6233468c4c1f90262542066c70f129610bc066448990be4db20d0cd99183d0646538917e819b332439e875b1f96252c3ac8d9d0c92235c3dd8fc50e1e1d3c3a18de709121bec08d80cd0daa303c74b81a1032235a60d18d712279064637d8979032235a20d0c6fb034a06844bc40cd82361bec3c38793063a06a414c81a5019a44f2244c8d70f76295c3c788b5169e302c6078c091b1236ac6c6891d10be21ac76089e5142a24ac2444de78b0a0c442e34d9d8e1e3616223894a998322bc4518af2986b241c88e494f80ae4742387cc35129e1d6439e894b19821c3c49283c71b0a0eb41a6868f08320f6c1fa4d85874a459a387ccef076641dc66d837f0e1e4ada677c66d01520ecc66d837f103242b47ea4c358e7a1d6c3ac894f01be30d467780a9260e0eca677c435129530d64a78c3506a20d3439e875b27e930d63ad87591296357c21a80a881bf29c461a8dc11a4e160c4b5834d01bd33064a7875919820ed4324894b076610d4670c351069e0d34347890721ae102c8c84cc192961d644a78649124a10d40b790d722cd32b608583c702de435c6ab494f8eb21d6c4a5873d195a330422080a9076a0ecc66d8e3519c212062408831129d33864d48e6b12a229c2664c2d905ce47da660c429129532b63ad873d1959307e6ea901114fa270c6e0896b1056))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fc4c08a17143a26cc3db8e3e88ff30246c68c0f15720eac345863b1a2e1754838847e8b0312d49cc84310b9215ee21690110af616046f9834d07e203241ec88170b771b2c1da44c3896a036c07883070ba2171c543901109aa37ca132c06901060214132446b8fba119c6e083ad01260e42233c7dd0769021e218800a80cb01942dd843108ce019423585bb087a00fc1768a5b0f1e130c26384c508d212d48678ded078e319c0438a6d0f7e1f9c6058d011a120fd26f6d0cf249937a686c800e8b77019401f846b05da296c3c784c7098a067445b93531932365c21f87e70b731ef43df86f51bd911ae03284c7098a11ac2dd85b88d431f1c3504d6992f2441a2ddc065089211ae03284c7070610f426284c7150a16ec043403f80ca130c26384c508d6319c5428383087a021c521803f1c5d359e3cd82f50509319e03284c518ce131c2dc4c6788920192235c065098e131423584490b7310fc0ce446b80ca296c3c784c3098e1314235846708d212d4633819d116e27bc64d8c99163e365c6b38d69084a16e472e82851e9935a60ce8a03061603ec7758159250e49647fa873d26be1f826b3c425219d319e032843100ca131c52d84c508ce10f40438a6d09860c043c7846908ca12d486785cf169e302c6808d091bd2319a684c0db050a3f3a633c5cf1c92248c114870d02d60ba44f6c34f001d173e0bb890124f90196235846708d2119425a800b099a132403290110b9e1e3c1d589ed150e23947ec85cb05e60c440788285163634045708c0b1c1223fc69b81430316109c03487dd1abd27b600583ab0f1e22d452b89ef1932365c3f582d90b8d173e808813f9512173a032c00b09921334235846708d2115c23284b518ce04fc54480650d1e172c82582d9065203c41428b1b163a2b844f88c991a1222d49a989ed259a1a343448a3f135e223c6a789bb0282195c644818b00323772684d04b01e22a2400588e52782413471788c91d763b9a032c00b099a04fc2648065064504fe25a8465001613342648c67075609841738d0880cb12d4232800b099a132463382dd027e359c1d580651a13295c45a87eb1a124d4a6b3c34114e2173421a913f19a71fec79e4c678f0e1e3c3cd8a89064232c463383412051319e544832119620af4379903c9387336c87b49a58bae20b24b1c3151ac52306680877f84a20a023adca1b10822862345c07f0d1512be84286e0875703341d58449095d16662b08e76895f0eac25780cd0eb61cf453c85991b3219aa3acccb51fdd19ae2188e208b33166406683ab095e1d6c39e866b09ca10c47f78a79196a23ec4a88f628cd7033422183aa8b3312bc4df84af0eb629e439e866b134a25147b18e011b8203345188d0f1a86040c24f85990ee24c6a335c4af0eb629e439e896b12da19ac4a1894513362064700846313864c6c3bf87730a362282335c4af137e1d6c2578a7913f10eae3ad80cd095e0eac3ac843f10a10eae3ad84af0756033439e88c112c619ac4df8a6525f6242c6338d431f7a118a633ca651c2119ae53284611ace0f142c68d991b82242c335496391821d6c25783ab0eb21cf40548f6d1056350c1e2894906312306257875b0eb2214421980cc8e8700241a793fd24ed0eae06683ab003610cc1d5874300361d6437d80cd088a43e23a7c11b0df635a23a1c3ab1cde006a1d5c4af0eb21d6c42880cd095e0f543ac875b088a10cc21f80a91182158c3a1874f0eb2033417f83ab095e1114219843f0eb60f5405486e112c60f1446b87bb149e421420780db215a1e448c987e7096a302c60a8c0f1812348c6e18dab1b1a1a3434485bd123a28749848655104224ea4b1c3c511ae1eec52788a51162421420790ad0f22464c3f384b5182a30246e18d8d0b7a28744a7cbef127734644b191648dc3118c67b86e091830594669485194f238da305c91527250a3e076828e895f12bc00d878f07561d6c3ac80cd14b60bfc3a1873d0c16133c21b844308563d0c48a8a6d25922d3c0b288ab181630541828d011b8614fc67485bd0aa21574460913d01220f1c20c8e5b10a2253c65a883119cd23060d180db1de9182e3ad8759095e006c1d580cd05fe1d3c3a1873d0c1610f421280a9122a19442e988c114da34ca460c53d116e1e3c52d8b4f181630546918d8913563c9c34189eb01b603ec4d981a3206e4cfc69a460b895e006c3c783ab0eb61d6406682ff0e9e1d0c39e860b086202a448a864f1f5a17ec3dd8b4f11d2302c6078d011d2e1af435a813102a2053c0d381a3240a0c1406d81ad2795182e257801b0f1e0eac3ad8759019a296c17f874f0e8645446058c15181234046e18d8d24c61eec5f78c610c16230449188c9196a206c1a8893b1152346463385510aae1574998931f16d124ee2578cb506a2206c1d5875b0eb2033417f8a5b22a2302c6c4801b0f1e1d3c4f7893f25fa4d0499848c1819a14fc3ad87430e9e1d6417f83ab095e44d48a88c151356498c5f788c11d22400a305c3ab0eb61d6425792630f76033417f8a5b22a230246c68c0f1d2e30546e189ab226a006c3a78743127622a445d8d1922fe238c00d88c118ce15442b185570aba2da4013891f04524754098816b0d761af4007860b00224812633ca1b143a16f44d98963232924ee8c8875b0eb212bc93180cd05fe0eac52d9151182a) (ReplayFast.packedGroup 6 0x265a963d1c1048208f487c83110a8e4af608d921d89ee48728e0c24121f208f400d811923824ad2162c29904a609546db8d07033e0b142e351c188523616188800b0b0a47dc7198d0709ba36dc12a8d84a1f3090411e801b21f210cc8e052b78616441a8e0c53b158627dc08d8df319a237ac8428fd524fa023c1bf84631032213c0f98066a1f3090411e92b523820c1487c52b5860a046495a819f013636dc129829307ee0d340e78a02a56b2b0c4fb5261811e3f4a120c01b22e6090418a9261150632da930d1730036090418a9259047a151c21a90a4a313345c92450a5a3ee41dc683919d02e205ac62d800f069e4662120d173003623c400d918910e645cc00580cd24b20bbc042823d05c6151c3c98c0f1812303421a90771b562ae46c68f2d24c24a9c75e92c1047a006c52e88730016033485288c9070e090471450a58b0a4292953c90f223949862c2854714ba21cc00580cd151a49842e481771a22341a943ca710b0d462600d843522e608f427b800b24b2006c14885850a8e41dc1d983ad03f60d3c0078eef02e24622930c7bb11ae14cc2a287f70c7222bc45189d90bfe204450d8a15092a397a92cc01b22e610d4005801b060e08f48fb8d0709d209542208123078a0a4c01a81cea49b13dc201523f8ed63752919c17106fe48cc867523d9a224802919c4ef240248667248d10a40f11c44cb520189c613bc23151d182ee47428ebc8cf11aa20428e8cfc9055d46566f99120847b006c222823ca28b24ac4ff50f982324b6a110c1651c5608846bf4c1b835206940148978918f306c4634da7888a006a608c5fd0bfe259a3d5c3090f564b6a4f9ca651f2649b42cb87d912162bbc4f99334847b002c11e90f91fce369c3d48a830dfe0ca46084da79fce0a748a2800b21f213543ae823d0112006c43b82e714ba1ef47798da7181e303455c8f2d2306265c0118723105211d49005191885e0a428a2c23d00364514148517f8b1213ca8a2c42f003543e600d842f21f144d62ff8aa6a1f308f400d8fe70876415a242c5790d1e32cc4a28484a0af29f408d9056a1db09242b482b88e1f29f450083f30e1e1a3c1e2902a8633006c5258d271f260c62802c7832009415e1fb908520ae40aa11ec23d00363f9c21d83290dfe002c08d81a9034a02bc8a290eca1ef2bb40e350718652400a25ec71f261908f6005801b019a12f4838842f047941c6173801b14ae022443b84d51fce0a7487387bd181e30348138da715723cb42fe863b132e008c8ae423d801612f4173801b14ae033404488771fce0a743de87e9204e305460785fd0bfe3b746c78ab91a9618ec8388a711a4e414c8fc843b0236172400584b5196608742839199047a0cdc1d0507194ae1fa46048d8d181e36ac60a8edd11ae247445188af19822a9c3918c6b043e259c2648a15208326cc57444bd803610bc25e82fd00160bcc08c82d9003605948209051151a10ec2c2800b0b8e41c428090d988f20fda838c5850946128416a8a231fc1410621d84e18b0a002c2e38cb309c22ea612a8e9d1a2112f600d8a57001603340448877088e10bc14e83110b0a059425e84d517522c146c98b071b562ae46068c7b0c721fac779899713ba1ab448e4ba989aa006c52b808910ee087c10e81d305aa1ecc779893d204e303c60687350936180455c8f2d03da18ec437924715ea008c5d444bd94ae002c066808910ee412453887bb11ae107c8138c15181e17f42ff86011dba36ac55c891d0c76228c4578cc110221c8c57e821f042e12f40f6503d89aa03ac814cddb043d319e27b8c66a03b06940d4802b12f1400e54490489e17062c785891c9f7b1c948924f9ba27a17bc4bc81a286031b8c34d42fd85fa0c040054f7b919623445534f6d80ae0e3a6fcc34d08be3e6a681c3a51cf12fde142827f016a144420e42f794fa1a42157cdf324f9088e3c982f704460abc0058a5b0a7e1fac6058d01030a0a1254fcdf92249088e3c982f71602364c6808c0d05c61fac5fb801b1476296c52080f104c2162414285470d22172454f842d19660f1411142af8f260bdc10b8f6d055e3d8c6818f909edb061417b8217043e12343c98f6d1a02302c17187eb003628ec52082651c5d3db613e8285017214cc2a2841c9ec703bc150827c9def002c17e80cd0fd6305474980ef031536765318d9c9bb740c43918dda9deb47e46a58e5e9dcf184c4bb4edf8f3e4cd2737c7cf06521bcc403880500161e8c3ba87730ede343c36e86d712d6407271fc5331ac309241404d0986a2319e1da83ad07ee015c62d48178652172a365c7c30d75160653f8d608af71f34980447f96d210740e08657266502f628a80bd083908ae52785610455099621380d3896a4e6421880d3147629042c485c881a7021c9cc843105fa0eac3c784b50fd6303c6048e971b1a034c034808300ee01ac13283b5069a40442e48065150e29d426087bb26c1034e3c7808705fa0eac3f58c091b1a305476e8e931816362468093990862130c03284b503160ff421684010262050c09a813b0af616045438a75098211fc37689232082099c47c8097124a206c1a883ad0d9625544bf80d30b423f3c91640d38f66281c9ef89e904a6034c0638ede8d97285c50e89b30f661edc20e93df025e094a23fc4c1181236346078ab91816348c3c780651d76)) (q (ReplayFast.packedGroup 6 0x16f49238d310ab615545748bad1d2a24744518aa70bfe3af466a80190bd5002625a84d314060c5c6b48009069e07249ee48c7803602543ab9173053a02cc3de8a5f05da1fa46068f2d1c72303c55c8dab182a26ac439852d0b6a16a467a8995248e34c44ef891d119a234c6648aa7175e2ba424d82bb028e1ac44638cd50032324a80dca5f0ac6235c50e8a1b21ea0e1c9224095803610fc04a4fc18232496204ad173047a006c08d8433012a0f547e04c11a72e4a8228cc01b10ba02cc3e39153270e31ac5e589670bfa197204ac01b086645cc11e80950a32046c96b84f1228d146611e91730236006c21992d7232a046c4bc809b2035025604a801b14b210cc0599173033a0b9414e823d182244748f343bf90d2454c1df8ae9049226cc28c91c2a3cf046c37f91e7011e37aa608d173053a02cc3e3801b11ae158c52c82e5182a303c6048dc31d2e36342de8a1b097213144d98b6916c62f2c6328c10812b006c2199173033a046c11e829d016614fc2d492592472025292cc6ff063e46c291cc7c711ae14e4296853f14b20b9488e8c15181e30244d58dab1b1a287450d89b113b2276c48e885d22a60a945878e3b0576051c1274fc1a10a33dc2318d091c6a0eb41a7908519ee2fb46db8fc0a28f451c89051e7a522451e6fe8978a23b1ef41d587e8982345cc14e80b30036158c46b87c7143a286c4d88c110cb927d61bf8175219e48041e2894913e93a0684688109bcf28ec4fe430d9dae2ba40d8830c812b14fc04a8ac31bd6048c66e83c506fe4b5c6a18eef0dc127264858d4312e205ec1e380d1064e336c71a88191392118a1aac4f118fe0ed466d8355103133760918df2848334ec7e940dd99b639e2059c23d00360374059831125aa006c11e80dd01663a0488e8a5d10e6002c0668311053a090446d842902362b5495a8a8d112e1fdc6078c0d115e228c55c8f2d19ba01a49608ebd25bd090600d823d01ba02cc740911d14ba21cc00580cd06220a741208585228e22dc6f382f30f26225c3fb8c0b181e23244698d011b122ae48ea80f522da30d471980692305451e0b285850622046c83b8e3308320f1c6db511d847a037405983110036447421492bca23b08f406e80b3096539fe5878e4198be4b926f3c1191b09225e1798896896713dc6f340b381ba08f474080b301ba0a7411e801b1c8212cc4398433087e0f540b2811b210a392411484631c6a10641e38db7223a39fc485511d952a1eec875cc0713e724ac76844b38166037414e823d003610cc21f83d502ca27cc08d90851c9233dc2318e35096607cc6f5499993324c5a059c0dd047a02cc74048c79a2e17ac30086328167006c463887314b2037414e8241047a2a5c3ab8e4105fe10cc269843f256a1e4c1718c171e66302c60a8c0f181a15444a98d011b123b7474b8dab15723cb426d8e391a62491c84080b3123a27ac46488d7135e28c2059c7930036245c4518f6b016649ca840c07321d502ce14e8e59016602dc75c86b89ed712545748b63154e2e444aa85769c83037411e801b140610cc21f811b1c5538e649884c719e933760cf8dfd13ed231e00d8433118d3306720819e918f006c52c80dd053a090411e8e81087e337408d88c707560bfc20f8c0b1a02362471c8e33060a1e4c8888cc1123621a48a98df30dc227bc5878c5f0a0e4b92660c23d01ba3a0400d843f0236296466e82ff1c7238cc1828793053a0eac463841f181e2ae46d58e971816340446b87bb048224747b58c93258218ec2ff8601003e33042d887189ed7006c06e829d07560bfc20f8c0f1b56235c52c891d115e1e4c55c8e97182a370c6058d891a021eec120807f00e616c438c8285041a06bc2de8ce90aba35bc72f8b69174e48e499c45b1853a16c472c4e39847a0374740829d003633741d588c7083e303c55c8dab1816362468088d70f7609040348db701624ad43c9911125ce1e4c1d5891d192618ec45785ff0c02007c71c4e818dfe338c74080ff011e45b2463c1650236420206ec01b086a45cc11e80dd00360c5422090a4827f161427b813e904f209c4634a078bfa18ca2d0c8af256509767bd8ae881bb006c21a91730016021406682fd24b2090411e801b052236743c982e30882302c60a8c0f1812303483b8d011b123b746d58ab91b1a3cb407480dd10e6463431c8a071d7a4b042d0825d186b006c48b88cd13de24b47b545a18036444446b83871ed61682503c01b0016033414882e3181e2ae44398639181a3cb46048d8d182a3b746058d890f26367412092a7223a30d488888c91036168449791e7228e2e9a2d0c98d13d2418c4238a070b41037611e917324b2006c0058291088241dc6ce8585019a090427b8d09186a271417e82e318163624680879322220374973c91b10d24e1c8a989ef13d62c4462f89b325cb408489240dd91ae0bf41718c0b1b121e4c8888d0101d2303c55c8dab010a247431c92c1115e17fc3008cc11a321c6406e8d16a5b7243c0bb9120a383344490083b2a0f749f483d83f6832313dc0c850f9a2562042120c23d0036090487c831123824b561488429023637cc56183f725a74044963c9f70b8e0ea40cf51c1a38208f412090f906222b5451d800b053a006c2a390a52162236c37f80cd05e60b8c6068f2d258e21cc54687f70b12277c965c5c7096a) (ReplayFast.packedGroup 6 0x180432e4519812a08f440941b5803613f445b80b30bba0a7404a800b05ce295c88e8c0f1b56235c48e885d10d230246c68c1513563b743de80cd0aa2146450d8e7703ae26c44b2848f05764e1c7608219028e05340da8d1690270c74302c4f70b8d180e74f88151026244228cc01b09fa22dc05985dd053a025400582e714ae44746078dab11ae24746048d8d1d2e1ef42a88a1b1cee26c428c45dda5b213f604a800b016608f400d84fd053a046c3018151057a236c16d85dd099633443028df30f7a30546078c0913562afc74b8d8d0d7a1aec2ff8df1107f0b6c95f85711496286c15d9083111e075c0278c8c8bbb13f414e801b0c06236c0598095047a0af40a8811b00161774413883f14ee0ca42e6483f8eba294443987bd1dc61fdc6078c0d115e228c74b8f2d038a1af42ff92de904f236c15e815109ee0c8c4e287bd1dc615442c18c15069a2afc6ab83b7075a0d9c20345dd89fa0a7400d86030166046c04a823d104e177437f8329219606a47ed90448bbb0254005875d003621cc27e829d01661f1c3018571047a0af416d88db02a23b8c3fb8c0b182a303c60488af114626ac74b8ab91b1a36ec15c86a1210206c49c485dd2571209e3e38a3f0ae2002c15e82db11b605441918ee3182a303c60489ab157e3a5c6c682bb257e44343508f4f143628740eb85ff1362259c0278c6e8c0713f408d8095047a440c5ca44fd803610d404a800b010a02cc16e823d003613f47c786030282062c5708c0f0c0a1ea4541882722ae4552413c01b012a002c05984fd1f1e0b7404286030282062c56f8e8515c2303c3028a83107e46344398ae318aa2b6c73088d724de3d3c2ff8a45123a221c413483f812a08f48f44605801603343de911d0fc6107c52e92668c0708f404a8deb20ee05d45ed44fd98ce20fc30284fd01660b74077801b02820254005808503162b7c7968e851b2608f43018d2714ee27148aa887314a21d748c684b52582136c8ae89968c07050416e800b010a03bc0c58adf1b262b6c6c68e61161628fc46b87c71e9e17fc61a875d1c3a180a61ac7c702820b740058a890d2215443478f0d05722874232824905492b0e25a92408c0b02cc41f8141012a002c04282dd0036295c88e8c151d263e3c0c546038eba294443980ef010a0b740c58add15b62b7c5718d011616364c7428f2d18aa267c31c8387123a228ca008d0915d22da4553908f0c0a180c8f6483f907e08f404a90771d7202cc27e80ef047a025483b800b010a0b74561818b02622f6e86b8bda958730d400d883f1586294443980b309fa03bc633823d012a41dc16e800b15ba2b7c5718d011e5a31541c3891d114637aca00803d02ea13047f283b716de492484780e9269d30d600d883f158602cc27e8c67047a025483b800b11922ad46838c3520ab232c3ae8a5110e603bc04282dd03162b7456d8adf1a022c2c6c98f2d133e50042ed8d098ad2092415981ff04f520fe05984fd01de319c11e809520ee002c04282dd003603341718793181630546808e931dba0a040c582470262445441f4c67847a025483b800b010a02cc16e801b09fa03bc2a285331442319c0a0818b15b62b7c5718b0b1cc236347968c5520aa21cc528875d1a1229dc8aa84b51a0e265c55a89df11922472684c8d71a1141560a0800b09ee3f2c5448a3f11ae1f1c7a786910bfe154478682a51439319e00d823d01660254005808509fa288483b8c671d7329dc48791f098cf08f404a801b016613f407782dd001602142a2853314422b0c439875d18ce34240c5813121ae41dc5edd19d17b5395e0ec939527de085a684ca5115be2b8c7968c55123a0e1c45189df132e263426092c498cf006c11e80b3012a002c04284fd14422b0c299854520ee232455a8d070bb630d6098883fa1ae0eb22edc8cb0eba294443980ef010a0b740c58adf1d0a3cb48c6940109822ba47bd892d0bb620fa561c23d012a41dc27b8d091512395c7e68ab508c60d346334a218a6603bc16e800b019a0b8c1968c151d263b744d5818b0266088c88a90e304d6171c0ff85511a4e1efc15b49ff92123f4a463c00b098213345b19054812b006c21f801b086645cc11e809523cd17ae6f5808f02c24a4227cc6bb0d7a221c75c44eb9be642142318e35096a134c50183b2812b08f48b9811b210a02540598deb011e05840cf832f2402433a04ac01b086645cc11e84eb15861ebc08d8df300360254439829d01663f045f689790f7a36dc0cf8317180e24ac50089ff152a288489044eb803610fc00d843322e613ac11e91e689d745cc08d8095016608f400d85eb09d610cc00444eb812a17ac25d88c700361d5c8b9829d01661ef452f82ed0fd230347968e39181e2ae46d58c0b1a022a5c439879309d624741c388a309f2051c0a68c35228e2a9c57482491c7e029413f51478eae17fc75e801919a930d672c934e89f3006c8b9829d01661ef404a8a5f05da1d5c3f48c0f1b5621cc275891d11460e1c2f585ad181236346068f2d1c72406c74b8c1513561af415c85ff09f113ae3c980950bd612ec00d80b305da45cc14e88c70f7a297c3ab87e9181e2ae460a89ab181636244398917119a234c27586b119aa324c00c8c348bd7231c00d80950eae45cc14e80b30f7a297c17687e9181a3cb471c8c0f157236ac60a8dc310e6))) (q (q (ReplayFast.packedGroup 6 0x43c00d84351be6448402f8dea87a3006c21a800d801a37aa180c61300350abe1e89120821f17ec11a801b006a297404a87bb11ae0c0408782af01524a440d4813105b21af47318ef2855f043c11a801b11ae1eec2fd803514ba0bf4157410f860208d400d88d70f7617ec01a8a5d012a002c6e9810f25221e342d281a902624cfc18b8f4f17ca398474b89ab1b86302465280ab083e1f9c73b8271130616f2087c301046a1eec2fd801b006a297417e810f0bda398434d8c091ecd043e18085fb05fa08d400d88d70f7600d452e810f0d350c0611a801b11ae1eec2fd803514ba025437d82fd06020abe7798c0f1d2e4c9435e813102860aba180c0950df60bf431e823500361eec2fd803514ba0c042f68e6118121f9c3c3869c8bdb235c99286bd0262050c93e83d189de37b2180c0950df618f42fd82fd046a006c46b87bb006a297434e810f8f0e1f9c6078e97264a1af4098814324fa0d34087423580360a7422380950dc60c0411a8c5b012e18541e88c4712050f4604a86150df908d618080950dc60f4411a890287a30c0433083d086030a7400d80350602316c2f6876d0c27112400545ed812a1b8c97a417382ea0d040b943018cc6198404a86e3053a0c0434c85ef0bda241c1a087d7222e390c30986152281198e33080950dc631021e8c0950faa198a01ac70f07a24a7c01a801b08521b1401a801b085e046c387823d053a0f4401a8827003522be03b806b23351e4e532899887a30f443c9879c914f02a46a843d1812a1b1437d87930e1e0ca41e847af8866006a3c9c6c5053a00d400d88d9012a292c3dd870f00161e4c2b8815105ce447460a8c0f181226ac74b8d8d057644347a7928503ae075442392a28f271b1411e870f803610cc01a46c5a01600d21f9c6dd0d8a390a11cc09504710c6627b80de806b1e4c00d8319088200d204ec65b079a4a9201ac0350f520274544870f07e61a3c17b4793813a025401a86f706521e741e843198036110418c44fd9b1a2c2c16d8c6b15d209244d982b703b235ea1e6c56f15d10c667f3809d006a2a2404a876109ee41dc7358481075902769fc91731b4e02720dac11b012a2d8204ec095006a1d843334035803600d418c8035013a29f40da8d271f2649b42e4902b1216266c8a441b5806a13f404e9057003606d4005829d05ce44746078e97087600d427e81b5012a0f3204ec01b013a10ec01a84fd012a1bec14e84f70152464c1d9916d19b618740d1864b0bde25e21e6c4f70152464c8b68720813b13f404a86fb023602741e68ccf12150f3601a809d14e2349c27e85c914e202541e684ed133a4aa4518409d812a00d427e86ff023619743c9801b036a002c14e82e7223a303c6d58e97182a3b743de86fb019a235c3a7809d0262051c0d1913d078e1ebc453891d07ca0e744d990e2914f025408d86fb034644f41e3918f00351ebe299918f21c60e7448e409d89fa0a7400d88d7012a046c6078e97036a1ef437d86bb0ca61ebc04e913d12f20f1c06c87770d351ebe27e811b0e4206d23a7c0950df60a7403481a30262056c35d8f9b1f8d1c8604a86fb053a006c0d1813102b63d3c7cd90c68dff13dc677465d812a1bec18e93931ca2137a27ec01b088213f22eec5430a622da218cca57063113f600d8447006a13dc27e4035803610fc01a809522e61bec0da801b02364d141978be7007739440d44035803610fc8b9801b088a046404a86fb01524a4466e86e102b625e41e28f9b069e00d401d44fd812a464c6f54233812a08ca0dac1b5047a006c22081b50036111c2c2809520ee4fcc6148924836b006c21f81b487cb347c3f5423d812a0c443d841b5803606d42248164836b006c04a84490e9d03568ba8906812b006c27e8429012902ce5dc8720812b025411e85dd0dfe177414e823d012a06d427e800b0166006c06682e70f7a22bc4398a5d223a302c6078c0d1a023a5c6d58ab91e5a420406a912d063a0a64464890b123a206c1f188a707ca1c6479f8cd50d7a1ad46498019028e466a14cc87322f20a5e25a82971a0d035600d80b3012a002c17385dd053a22bc52e911d181236346078dab1d2e302c68088730f7a13f446b891d07c622cc45383e501aa1c646b28f3f1cee24f432e85691796492206ac01b0166025400582e70bba0a744578a5d223a303c4398ab9019a08f40da81190f5e0c7414c8bdb0262067c0348db70c76035496e4bdb836a1ebc04a85dd063a046414c82451ce2006c059800b05ce0a744578a5d223a303c74b8c1513561ef411e86bb0572194c2a8869d0b8e00dc27481ce95e70c846584297852e2652457c1b5012a002c11e82f7247e1a3a0dac4fd003610a404a823d0bba06d437fc6ff065246c48b6808f102b05840d341b5812a002c0da875d0036294443985dd053a13f445b80b3047a0b9c88e8c0b181e34046c48dab1572247484088d71a4e205445785470f2603d407188bd1a2e3322457c0951025205646988cd10e6002c3ae82e714a244746068f2d0f7a12d4683893d248e265c698850712623a54574895f15e5204e18e85c6836b025411e85dd0646025411e84f7036a3f2a28cc6bb038a02620dac01b0166177414e809500160b9c52b911d181e36ac74b8c0b1b1234043de84fd116e235c48e81b50a32151c3c980f501c644449c38bcb1a2e) (ReplayFast.packedGroup 6 0x24c40d786610b62263c69682848cc3035408a8035012a006c4aa89571a3239b492891ed1e9e3a5c58d465d81aa1f1c31e801b1146235c01a8a45022a190476d865d0b620a0458a8b1916163cb415a8207132916c64ee89d70b61197606a87c7022a00d44aa89570c2e34642b4925121e5190606a87c70036235c01a8a45022a15bc4ac92a524fe287231ec115006a1334260820d040a3b6c611827a8427006c45180d511ae00d452281150a8a14cc4ef89d90c2e28542d88ca919463a4c796818b0426263230bc95521b516c68bb898e853b006c8b98447001a0c548524239812a41dc119cab51a0e0ecc1d680a3069a452a0bcce531b22320a06ac5b1053a045406a800d0f921e7411c823322e205e2301c98721c517be4ac86cc8b63025400686f70f3a1f2411c86610b621a5488b40d5801a19843ce80d48bdb085410b84dfa4921d245f743f392fa471a154c2a7055236ea180c20f041a480a176c2b514260aca173c52b0a6e2d8a119c661001a1e7414e80950dee316c30a8d550dae05cc31e40d5812a035400686e482f305e4119423d82664832119c00d012a1e7411c86610dee0fca08cc9911b16279a08ac01b022a08cc22381188467006c08a800d012a08cc11e832105c20b9c18084470cb9086e76e821a847b006c2228114824700540e341158036045408c844102450456176800d012a0c841708233047a0454180c34104050456006801b1f82110400682ed064204546f990250d1e3092176c01b0866003400d84491f8108f600d82ed0602110411e4301803610fc176c12305cf00343d54115812a374c006831b0602137a006c01b001a10ec30b811502ff0b9c176800a822b05fc08a44a989521af20bfc01b0852003208ac5ed012a02a437d803502fe19043018663022a04248b6897906fe17bc7f04663812a17b437d861702fe02a40d1815b1f3604c414e87bd003600d452e911d181e3a5c34c8653218e1ada301c6170bda0a740bf8641003600d452e911d181e3a5c0068663022a45b404a80a90df625e40d3837f053a006c8c991090b7e180a331c617012a02a43904641a7f2003231fce9b0d7518f68ba89028c2f17b4006801b087e08f22f7c905235117b696c800c8b63025437183f2882729ac4fe438f86fe336c30e4235806249da0bfc00d003610fc005410f8aae397a006c01b001a046c223800d18b600f408d82fd0246036c11a801b006a297404a80970826002c066838f0f7a050488e832d015a10d46058c15181e3024658837f1a023a4c76e89ab1d2e36340c58077021e3ec40bf85b110b6219c8c983af0cb612d468383511912141c4858a8d013a06bc13e82190546420c50d45b1803600d452e82350826002c006811b05fa0e3c88e8c0f1d2e1ef40878fb102821af406d8c151d26062c03b8c0d1e5a36ac4d58c0b1a0202b40668c5b007a048c48e888726d208140fe899704fa20947c4417f8036003408d8235071e050417e80db006a2974209800b223a3054749818b18b610d41bf817e821f006c006811b046a104c1c784351192235c087438f801a046c00d8435071d104e006917302350e3e62d8095012e0dfc0b88c7f036b392492e8418801b006c0da842f082606d41c7823500161ef40a8800d1192006c01a8a5d019a0b9c3f48c0f1d2e1af4805809501521bec254c5fb1f050e3e20981b5201608f20dac01b012a06d422386fb071e25e439c81a28827006c2228412871f02542f7838e882745cc006801b0866025437d80a92522105c4bc8313869e0eba0dac00d012a0fdc1fa8d711faa37ac1a68351081a104c1e2892523262064231884f0946019a006c235003600d452e81b506261ef42f6800b019a0b9c88e8c0b182a303c6068d011dba3a5c6d58f2d095221d426a842f132e1974006874f123a352c729821d043e47f441281d5036206b467985b11db60a044ef8f22801b17b40da801b095210bc04a86fb001a08d446b8d270c2e056c89e8f9b0c950e3e04a86fb071d185e04a86fb0036068c9ec913c895317b400584a9006917b60da801b088a10cc1e845eb9a96185a254c1b5012a1bec00680a91f050f4604a86fb0bd50e3e8dd8c68862706d400d823d088a025437d8e0e836b006c223801b22e610d45ca410fa0ee2ad46838235012a3f84087919302f505fe55a8d071d1d03464e49120801b08d400d803514ba02542fd800d0ca603440bf86fb036a1ef425482e71de6303c74b86b50d6e236c46b8131034644f404880d727b239e42c98857071d06d6068817f0036111411e417f8036111c068c00d012a05fc37d80a92522017c068800f012a1dcc634417f803610d40bf8313001a02540da892502d63cda189c2fd001a194c2fd8235003600d452e80951eba050461c911c836b37cc93e805f01a242f4007417f801a194c2fd8235003600d452e80950016374c18086fb252244cc0d485a50262017c06887bd062e1adc0bf8f9b0626398460487e6801b00341e885ed0369185e7298968836b006c04a86990c7e190421781b48bdb3f9c00644a98036111400543d18036003404a84470df5043e00d83c7089242fa006c10f0bf6006c04a86990d3617bc31f8641001a003c30b805f25221dd445084351c9900363c38235003600d452e800d11b60f4494881a90262056416c87bd09521f9a087c0950df6)) (q (ReplayFast.packedGroup 6 0x2e745cf8d011a463a1457080e91d7a062c09e81372792419234ec4310cce1a7421e87ad14fe0c247e78a0113fa4014919469d88621a723a7c751125e34c44f289911362185a37ec00d11361bf239cc00d0f2a276c38a906f142d1c866158ca48e1f00342fe8afb1a2e07a42ec88388ce719cc35b411f97be3a5c7968ca5023d1bf679f86b88df7031c9a446f791c6237493d85f28d3b10f434e46e5801a3c0c76187288d3b0c24333811d1f9e10841bf869d1c9231fc02a87cd25391b8e00681370d561ac41f785d90d0a354c31a469d86fe475420c8cb524ba02747aa81008ccf07cc21a800d0cba002c34e866714761b8c47284f71b8a1c3469b826714821dac6cc46e3801a199c34e8a3b0416291c703870d19f91b164a28a348d3b07cc21a865d03e6109c6f99011270619740f9800b010a199c0e684271be640440788a810b920fdc1fa8d070a5e0f2c7eb40f1801a03c400580cd05fa1e443f58c151d2602140c5813b026a0ff40a184011812363476e82650446087434c869b94ea33f234cc7331a7d0736006800b019a0bf41838ba123ea382460a8edd084e073400546959b5a1522333c1f3086a1974331c31515162b520e6c1cd245919865458fd88cbb10c40f9465b85fa02141d5821e8c830eac10f821d0c8240c40f6804d0c69190610f821d20621cdc31a463d99a23fc2304c77919a20fd41fb8819113a14ba2f9ca1f001916c60068f030f2a4b0c50b897f13cd0b86006867b0cfa3c0a0f9c1f305c2110408ac4cb022a13e65408ad5062a0dbe006836f1241132e006813f11ca2a1c1b7c9010e1a371208ac00d116e002c04280f30eba082c08a82fd0f1e43147568c0b182a303c6918e931dba2ae479386890316176405d8157027a01240238639043a21844c3836e82af003434480bb15422b5c0ab8ebd2135102e18a8ad487a73a7420c43d19cb63a7c1e982fa870b1c7c0bb82d286a7094c9a442e1887a07ca14ec41b1cf239241a9842080cf0d341a780671c92108492b41f3803637cc842846307ee019e71a8e4906a20d3c210927d0832242c48383c71c9a019c48841099be6042493e83f507ee0f1c4ba89ec821310841a791991aae341c20583ac80cf003c42781f3070a0ea4033401d9be6007200dc00d1be6173c00d870d1e0d006e00d8a7f021109668cc8d068037006c7834239801a19544d88bf8842700343ae85d71a6233ac70c411b9b962f6208cc00d15ba2b7c6918d931d063854832411595160c54658401b801a37cc2e7870d00362a14084c5f31241006e01d8df3013a25340808cb500362482080c3511069006e6f98e49123e006a04ecf65001900ee6f9801d006b32d41a88b171aad0076724801ba3aa41ea006c01b003a10bc006801b08520072006c035001a0274194803a813b402c00e40958eaa480a01dc0950152003437b8258806b1ebc00ec00d012a007401a803b06520b8201dc01b088a006c21f83d1006b003401a87a9003a45cc81740358036110400d8035003a45cc04a8447047241dc4858f551efd007604a800d0dee00ec04e93f90076003400e87a9012a1bdc08d869b1d463e6c06b83f48077007400d9173088e11040068a830f5202549b984cb20ee316c7e689fd012e3d247f9401d812a003437b801d00764fe404ec329013a04248b680d5a27a205204ec095001a1bdc877403ba5b2007606a801b11ae00d45228115012a003437b809d0236484408c82db0f8e00ec2b1853f09a616f45cd8b99173a34045858d8d1b263cb49ca8a1d143625644d8801d2502219c9018da70e7a199a00ec0351e0226cc08a80d502321f1c16d920f0426438c3aa8ed725862b440d78ac1003a0402109c11501aa046416d920f0236025400686f700d2004c0d18e590262487a01dc11b012a003437b83290076432a08cc00d012a338c3d8409d81aa006c01a8a45022a025400686f7053a0b740a080ef0f8e45cc005844720ee084c6268c571896313c6808d891d2626ac7308d8d1e5a4b340c5932524de01a403b85fb09f218f42d8885b10ce246c1d9864f07d2341c39e8507023224c404e45b1822a03543e3801b11ae00d45228095190647b43cc8f1d142a274c4c744f981aa1f1c08a85450a66190476d84f92315084e8b9800b01aa1f1c08a80ef02820b7400d88d7006a29141c3821310b6246c2d8818b15ba2b6c56f8d89161639846c68d93264a49bc30483e91b7615a42b79289022a00d44d88ec1154e1d244cf8ae88c13035408a80350a8a14cc32d8001000a0754304864118224df48c5465b822a14cc2a280d50f8e006c46b8035148a025404e8003158e26c498c8a1b177242da2d8c01b0426246c01a80d5022a03bc52282dd22e6002c223806900ee01ac1d983af096a341c19b85070b6224c42a281af158211dc55e8bdd19362c6493789e704f6223c12388ae8b6300d400d821310b6035446b838722e6002c3e3811501de050416e864116d22ba476d865b1f622f745f28d01135613e615a81d924a204ba109c01b01aa235c01a838722e6002c3e3811501de050416e8a45123a228c10985b103162b7456d8adf1a0236247308d8d1e5a19744aa895709f234649288f108cbb285450e89b313ae27442b790630e923c122d8c2dd01aa050408a80ef0f8e45cc00582130036228c46b8035148a01dc035863d0cba) (q (ReplayFast.packedGroup 6 0x2434006499fa28600324cdcc31001926666a2800c91c32384006498b9f4a00324bacd5d00191c6e38d800c92d34b44006494da7760032488cbfb0019240e9c6800c91eb449c00648bfa18a003245dce09001922e675d800c916b4a3400648b39e5e0032458cb21001922be9b0800c915b4e1400648a9a6ca0032452cbd10019228e80f800c8e531ca4006489da06e0032427d09b001920e6759800c904f41940064825a1d2003240ed0f100192056775800c824f049c006412d825a00323fccfb300191f5e5ea800c8fab3144006418183020032388c71100191c2e385800c8e1b1c3400647c99d0600323d8ceaf00191ebe5e0800c8d3f1a7c00647a995d6003233fc67f00191e6e47a800c8f333ab400647979c5a003233bc67700191a06340800c81e703cc006467b8cf600323cac79700191e463ca800c8bab175400647898f12003233cc679001919d633a800c8cfb19f400640e781ce0032072c0e50019195e32b800c81c3038400645e18bc200322ebc5d70019196632c800c8cab195400640f981f2003207bc0f7001917962f2800c81db03b400645d98bb200322f1c5e3001903ee07d800c8f1f1e3c006478d8f2200323bfc8bf00191c86458800c8e1f22a400646fd915a003237dc8a500191bde45c800c8d071a0c00646858d0a0032343c68700191a36346800c8dcb1e6c00646898d12003236fcd3d001917d62fa800c8bf317e400646b39176003234ec8b5001919ce2188a7f1c5d046621886670d3a046453f863192420f6e006812b196a25241e3840d030249721b9c30f1c6a07c41d983db2621092e00687450bfa1f043394119886204620ddc34d09de0ed208cc1bb023207a65398e2e8377003434e866702561c1c0bb89010b9e1c7c37886df069a1b74065818127fd0466006869d0a7e1e6c33382f501b606ec2d685570aba0464042806f00f6061c1258b691cbe2d8c57d81c110a62cdc0f4865706e64ccc63986312112359c58a8b1f24f61ea49c286e48c63003438992470dca21849c2424b801a14fc3cd893104962c6458e8f2d193227a450489910c62263a125c00d126215742ab853f0f360bd46b38281037a092c35988610bfe25544c78c7318f2362474b89e9141a1af2359c00d00de14fc3cd90f10d66195c37b874512ae17f44c88ce50d711bde00691690dc91ace03d806f1d91092e006806f010a1e6c87888e311ba282c5f88d1913d22bd44298c97191e07a432b86b2823300342ae85570a7e199c06d879b21e204ac17a8119027a04dc1258b691cbe2d8c22d8b3716860dcc1dd86f716362c7c3d4938c8def0034588879b0efd092e006853f0cce036c3cd90f11262092c58c8b1d1e5a32644f48a091322263c3a8874510c23b02125c00d0cce04dc09e85570a7e1e6c17a80db1ace3b2c1404119801a15742ab853f0cce036c3cd90f105ea062c56e8adb15be3a4c6808d891cc23cb46b381190dee092c5b48b6315f62cdc0f4837324f61ea43ce424b801a15742ab853f0f3643c423a824b13d2195c5058a0d0d751bde006879b0a7e34041408d890002001423f824b801a14fc3cd81f9037a11d445493d51aca1d144c84119801a2b7c7428d930f361d748fe8ebd1d8e04620ddc00d0d3a199c06d812b037601a40c386af096a092c79c8e4884970034333869d037601a406d86af096a0ecc1b3878d097600fc03d806f061e14fc3cd90f105ea092c18186e511521bdc58d8b1f13e21ea440883ef0be61fe237bc00d00f6199c06d878d0a7e1e6c17a8d6705021bdc7348ca1125e3624929847e8def003433380db0a7e01bc3cd86e511521e34878812b05ea0a0494082450f661e62125c00d01b6238c46e881115fa0fbc72f81e90cae092c1408b1516361ace37b89f10d091abe006807b00de1e3429f879b21e20bd42de8b9b17322e746808d231b1239846c68f2d1ace1abc181872911524a0437e92e90ea23ea2357c00d0f36238c46e881107de195c342862d0c5e480a0ddc00d0cce036c34e878d0a7e1e6c878812b05ea1bec724846509de0d343d7818b027a04dc1d68367037616f425d86b3162a2ef46478d670e1e1abc38987450bfa207414346af897614fc357879d10c217fc4aa87211e3d1c3e47188dd1a321c3c3ce46b3801a12ec09b813d0a7e1e6c87882f51b1a1acc37186e511521ec45df86af143628744d986168d5f00343578d3d0c6a262c31b47b18dc6363429f8d011b124a043ce86af10c24712371cd8d0e6649ea359c13d11c6237435988111cbe1b8c4d98983143106ee006853f0f3643c417a8b9b1b8634046918b8f0f52359c45493851a322c4c1f785d90376230434284590e1e2f023d7c00d0cce04ac724834d01b61e3427784650a7e1e6c87882f515ba2b6c5708e931b1236345cf85bd09760eb41b387a91e5e4e143ce8e5f12ae1f0489c47a990c2238c2ff91968f3b00343cd8f0311524e1468c8e5f13664be44f446fb801a199c06d869d0f1a0c3c29f879b21e204ac17a879d031604c409e81370f5623243d485bd096a1bec6f647aba4fa396c27783c71bd91ea6006853f0f362e6c5cc8d01171e363414088a9048a3364940479d801a199c06d869d0f1a14fc3cd812b05ea2b745708d01173e0a042de8245096a1f34187879985a603146f6478d801a14fc3cd82f5010a1d7426985bd1736) (ReplayFast.packedGroup 6 0x3a5457445098e0e0fda193c129085a04a42218129064e111c523878d05fa03bc00593c11502033426a80830fd610e460a8c091b463a4c76e8d8d0f76062c10f91f9043a04f409b81ad0362345c6ee8b8d15f2142409e813707de2ec452382fd0f1a002c06687eb181236346058d23278203bc7108921103623242f48bdf0caa1a12284c54b08b2142428790a703d92256791898e864f18c42238129864e10c40944541970e3202094c89527822a0456a83150a82291c2c4812911ee1f6437eca810b923cc426e8cfa8a830c9c44a85410286002c9e08a8115aa0c54066878d05de03bc3f58c15181e30247498e971b1a062c2138069226e248480885c91a0e141c46486fd1e6212ac3bc852f0e0e49da37ec07700d6050c3dd88e10d761af432b838d000e322c8d1454195023d62193c8950a8218c453088950a820f5437e88ed064e392421e8bfa864f299c318878d05ea1eec3f38c151b8626ac7498c0b1a46340407783310282158c787818b087a483c020806923e614dc9cd808b002200643428653118a32d419348c599a225241e38126864f299c1ea83272442167428d851f210a22840938819018a336c517432784522e542b983271c9a0f14462817a97f73044724927d172a10841a7933094531e3407782f50f761f9c6058d230d12195c3468c151b8626ac7498d01066205042b18f0f031601048f98019011614dc95246fd912a38bc44a8a290c621e342a083d505ea03bc3dd87e7182a303c6048e9313563a5c6c686fd1242232465a881b110e392421e8bfa910f05042b18f0f1f62062c35e90f5272a01044438e6c8dfb2254318878d0a820bd451487bb0fce30246c68c1513563a4c6058d2307aa1bf4724843d1242304665a8bfb97b60d4499846fd81de1e3434687bb05ea05042b18f0f031643d4020866b0032206c4274631970e2d022a0c89527822a0456a8315241622545408a2900164f0456a831512961e3417787eb181630546078c09181a3a4c74b8d8d1e5a18c471089211c5e206c464854117ce1bf41ed8cd097cf1e3468080e905de03bc14287bb17be062c35e86bb00d608341b58c8322dd2f7e077878d1a020a0409e81371a2e2a8468c8b0d12aa39dc28888c08a832a0456a83151c5e1eec49088c91c42206c005894b05de1e343f58c0d1e5a30246c68c0b1a46161407785c907b612d468381090a0e27742a086171322285449583948c6322545408e2f112a2a0451493c115aa0c543c680ef0016252c17787eb1816348c34486570d1a30347968c091b1a30547498d010c621c6414280e917be062c035820d27463a646418ba7104217a25efc78d01d203bc17782810cae04f4355916f1542255c586921b1ced18c60058a8115aa0c544a585850b9212d468385070c622f7c2a0908497bf1eec3c680ef05de1fac6058d230d12195c6068f2d1a0230545d5807700d60e345508c6116d22c344ac8251127a26444cf8bc1903e25025d5cedd1d260bbc077818b043e087409e81ad1a7e345c0ef8b68945324045144b4f801647f42a58b4f1712000c12386571756267c2f48684969f002c2a590e31712130422d4895912a291452e8a3b2779225621a88949643216c4338d18912b112444a49cd88ba019c1d74895912a1e3417e80ef0016033414887eb065a30546078c09225a3a4c74b8d8d08821efc9668b610b8e12d46838507139a235c992926f1642195c03b83ef191a2eec8419318939b2d842e38d07078a252448385c71212341c5e08ab4912b11245a7445d9c6a0dfc66d840d17b620641f8889508ba0d3c231800f04be27325e0cb9517820d348b389249783336c5ca8bc108ba0d346f9847d07e20f1c7744bdb881a25225eac34d075e2f4620483f09783336c5ca8eab20b92e5671a8463210a2e3e2318229078a03141f8834f024d2d3e5418b4f062a32da572c32715c92d3e220843515062d842e48d07078a25245a78b43120e4664670841a969f10d45418b610b92341c5a7908496ef1f1c46b8e611b1a4c9478e8a1496c31a3c1a683f1081210441194b4f8a4632c400582ef01de05045a185510d1e16fc232834d169e38c40c54b4f8f8e050446b82ef15ba2b6c5858e611b1a4a9415c932524de287400081ad0492195478e86170f2a178c3aa89330e4d2d0e2e48b379a0e0f14108c3f1069e0e8c108812696431f1c0a088d705de03bc0c58adb15be39846c68d93264a49bc729865721c61d545f78ed719162edc8419319143607548e990b68a473f3469391551a0e0f144e08949121641a460144ab9be60fdc1fa85830a5e148c7bb43738b0616fc79c430f950a0c3c27d87651b822ff41b984ab1c923dcc4a8437386e6342c3d541fb83f6060258ccaa11d322c3462c927104a1019608e8fcf08420dfc4908cb506a20eb4278921919ed0036032800c807f00fc0064b179ace0032069c0d300190996132800c8987130c006428f851e00323c5c78b001911fe23f800c95d73c9c006488b911600324d2c9a500192b5e61b800c894f129c006427784ee0032568cb4f0019226e44d800c946f28dc006468b8d160032175c2eb001901b6036800c958f31740064ac19ff2003255ecb77001928d68f1800c944f48140064a1f944e0032509cb8f0019277664e800c8e0f1c1c00642c985920032095c12b001927266be800c921b))))) (q (q (q (ReplayFast.packedGroup 6 0x278e1a98e4903691d063a08887837210c43a6cb8715511d060dc82af05120d04221874d068218c426981410ac60b7409485390a5a2e1c1a989e30fe2193c44385fb01c203b40c4874115fe08523f8c3530c622e1c6e287c70e7a1ff43f89023048a0ae45938b251d2e3cb46348922910f04a429c852d0c9e19442fd85d30e822f3c56d888693c7134c2b1848703ae256427f8f0f07662c941b38ac8842b2ba46b78ddd15ce075410a488789a605043e3856306820b7429c852d259a062c03b88590cae389c6ee8d17164a2ca45748b3b194e075c4ac90f506ee2b2242cc68513c61a1a3a0c1410f8e158c16e8b0b1cc23c3c15c86b703ae195c6d84631970e1d8c6e986511fa6335c7be85f8851306e4221843105122164724435398fe37cc184c37f1f9d0a2618481b5014624942108352836b3f4c748837f18fe06d210ac215051208720dcc43d055e04a4548878f05fa3d645688c0b182a303c6048d891b86363422186310a7e1e6c4438a330aae15747ab87410372222448841b9826e04a43c782fd15a2302c6c4879b01de340414082851812363420e81b917bd1d0607782fd0e8204a2519c78f0a7e1e6c3dd8a9121ea16f401f84bb0f3a3d5c4ab8e768e8314fc5688c0d1e5a303c74b8c0b1a021eec548878f0b5a155c2ae8f5717221aec3a0865727a918c63188a33110f0abc0948a911eb21eec17e8ad1181236342b190f5181e3a5c60a8dc313563a4c6058d890f1e1e6c2de84bb1eae22cc7d8867d110d28ce157812915223d643dd82fd15a218c42b18141182a26ac0558f0f0a5a14e451980e101da35b2519c2fd02520abc5688c091b1a303c74b8c151d26302c691818b008228ca318c2af025210c4221863118822cfc0c281290756134c1578a9108623d6422182fd15a230347968c0f1d2e1eec4908c69919232d440d8b9098832a443c78c170aa2248465a835126622fee1bf8fd297231aec35e865506d6480a59fc2af02522a442188f5908860bf45688c091b1a305476e85b50b522cfc0c38137027a18c41d58c47043e3d5c73b873312b24b3a318cdd30c612cfe1578129152210c47ac82fd15a230246c685a90a7214b42218c0f1d2e30547498c0b1a46062c034863100d628ce7ab87bb0f1e39dc50d86bd12ae276444546319fa60dfc0b88f7d1f5632d493e42af855e18c49e08b8700160c5477d85890fa61ddc3ba82d305a228cc4b8c05b096118c631882af00160bbc09486e501de033413088bf181630546808d231b123a4c2a78547116e03d45758969117a0a0438c8c35113b17a428b80bf1df9153e00582ef14ea38bc7ac80ef028610b40c58069124238040ba83510a110abe157889c88fb2e1c8e642af887a18c4094853f0dca11f421888ff0886337c07782f508620cc40a087bd0fce302c60a8d011d2626ac6e182850502062c92d8069002a15442ad80d1259a06bc76d40d191fe153c0688e5b078e0aba068c8ff02f60f1c0628df31aae0d44068447d886223fc2cb844323aa25c40988e5b1d3e49f41e38e4d19b60d34790800f103211f42f8883492e304a431884310b2e23fc22191d50a7e0bd437280ef167e134c19a83ab182e22fc6058c15181a34046c48e931e5a0a040c582450a2225c40348487092a39f44c8842102d624ac1a78f2107ee0ebc27f8f4b1dd12cfe31884310b2e23fc22187ab003a05ac6f684ef09c62e3a4b8c5771ba22e444988bff1b9118c63188a7511ee2e1c9e0904291ef29d4450c2610b1241ca44eca73170e384a318c43d0862110c3188d4310b30d347488fd307e20fdc492837f24b91d3674889248c6323fc3a686311be63f4c1bf91930e024cc427f8e4d06a23b123a6cfcf012e0dfc92e87008c63374c7e9854f86fe3df47d58970853b24840bace0111ee0d4493b412982ea10c46208175025229845248bfa825331040ba81290c6202b4221843d07aa3a447e98925007a0dfc8c983af096a0d4465a8ff112461bb464f8c67167e28bc20d83f500be127c06d846309fe147c14e817505fa1eec3f38c151b8616f46048d8d21ea30347968c0f1d2e26ac6058d2302523c3c055850d0a9e1cf43a0874d0c9a22742e986848a9f1eec42c845512b2153c73b8991132a2e2446e881f0fa1216670d84711322254c4ab885903d6206457c88a1176e194c88c4c678aa2158c8ea4c5d8caa1ad262dc2fd0756020c10f41b5924a3f4c1bf817123aa06d401a4c518e4a3c8a623c3ab04392f06631871512ae26545e089908c6318c4620c44902e930e623a8990986f3de43f487eb0f6a1e245f749cd939a49f261ac7eb1a4a1a22618c03d1fa530ae4838bdb076530a677089fc9847377457c44bf8e421bec68c417582ea10b40948175097e10d45d044bf82ea04a421a93c10cc105d60ba8129097e111c5ddc2611502414225fc12915060c8465b863082eb04a419382fd02520c9c5d0829114ba002c06680ad08821fac60a8c0f18123a4c4d58e971b1a05d43de81410a46308c0768189097e2eea611c141259a062c03b8bbb8282235c992926f0caa195c6ee83ef19122eec98c89b90ad2145c15c4175995a2d844928fcf02ea0dfc86b919d1f752e861308ba08a4729ac2914b619f922d844ff432795062bca094c129088604a421683270252111c47f8a6b124130460d88755043d2fee47f8540918b) (ReplayFast.packedGroup 6 0x110428482af036a04a434e82c3123a313462b8d011a463a4c34686890cae1fb41e98b11071a007c0c5813d1a2d0f4e00e81290d3a235c48e8c4d1a461a2432b86550d1a313c7968c571d2636241578491031601dc03583d28923195c32a801d11ae04a434e891d189e3cb46258d8d189a362468082af027a1a9435483d30bca03a42f18d19231635946dd849117e90f4e1f78ddd176218c42f087f90d323b5a161c01d0e82235c21a84410a120abc0da81290d3a216c433877316420b0c3f687f1062a221c5ec8bcf163e39841e9818b00d60e3432b86b90d761f0473643d3886a16142208131026e04f468b8403035a341c26e827d078a09141e9488796221a343448657071a062c09e8d170806178c25a8d070f5e141c3a482511e2d1fc658883ab15a230d460586571a02348c1c6868d0316007c09e884e8fdb0c1c3f642c3803a1dcc5908b11175e219c21a84410a120abc0da81290d3a2b7456f8ae11a02348c6c48d93181e1a3434483d90cae0c541c687ed003e17a43aa8c1107d2267c8fe84c10a66107200fc0230586007a3f6d0a10da11dce00e885b0e82235c28484350b0a04a434e8881136219543448bd9179e27c47498e611b1a08e464b83b713ca4604497897d026228540e6818b0f82011471e47418a12007421a8585055e06d409485c305fa0eac1ec8c151dba1d0406d80ef031248b23a0c129003a0abc0da85090b860bf41ec8c0f1b5630547498c0b1b12348c1d5878f0d3a30d432a86570d1a1d0448e88d30d56062c03b806b071a213c645892d27ce1fe23a0c01d02521a740da85090b861e3c15782fd07b2302c691868d075630d432b8655182a3b747498d89086a216c4338b210fa22ebc1c68c8703160e6c2f48023043e088c25a92168b870c542e1471793663c142b78a1c8da3161490b8d0709ba2ea2367cb8d0c3a2c8234cd18b0982320a318cd190bd2255438b461d91ae1a744d88655222208e44f286890a1624c407980ef0a91148653b8cb08a13112400e43d9875622fa157c613003908c64dd8c84839b233432a86b883771e3c70641b5888e007204bcbb120f9007600e800b278206d437680a1222e025c54583150e3e4a4c3b987770461025e0da86ed1552109c00e93c1036a06ec05091170dda248c48088f904ce23cc1a8809701de06ec00e81b50dda0abc9e080a1222e248c48088f911e6099c1a88097039a249405882fd0252002c06688bf182a3b741328069043e08744648c091b1a3a4c0c583fd02761a620e6c92304ce0d4447c89010a1249da04bc30707ee0fc47e7810b07b2148428d809719e23b920dac01d274a04a40da88b701e606ec157801d2782002c17e80cd0f1e2b4461a8c0b182a303c6048c0d0caa36247498e971b1a3cb40e68547117a0a245f341cd803a4f040e68585060e495400e82af27820c1c0da812901e60bf45688c0b1a462bac6068f2d181e3a5c60a8edd1d2622dc00580cd0f1e30d432a81cd0b0a1eec0dd920310420a245c88131030e15d610e841783a60b32144c6570caa238c3558d1904e70e340c541b5837600749e08663003a06ec15793c1001604a417e878f15a21eec6058c091a0236246c681cd0212036c0da8273007e13042268b5716c626cc29989e9050225fc2888a1884e7007415793c1037607340da810901b60bf40948ad1181a3cb46048d8d181e3a5c60a8edd1d26302c3c7800b019a11345aa8b5d16be0a2417e8c350cae0e3410e821f182206b413942898d661c3c45688e312aa2f9c4ef8990836b16140848fcf012e06d20e6c2fd02520abc5688c0d1e5a303c74b8c0b1a461eec3c7801d001603340dd93c104ca23a40a18b910d6624b44cb88210d1a036c0778189039908c636e82cf1c861b442ba41bb803a06ec7ac8acd151506ee00e93a5003a002c04184d5055e04a417e80cd0f1e2b443dd8be3181630546068d231d263b747968c5b037603bc60881ad031604dc09e83ef176217a4346870f256222b20ddc01d04c20abc0058083025210b417e84d515a2305476e8c4718b606ac18381bb01b6095a0ddc01d04c20c1c2c281d305fa04a41578ad1182a3a4c0c58131059906e64928b02803b10f400e888680774bd479a401d82520a2429f82f50dca03bc0dc8b87055e110c00e85630f8e050401d84d30b7a2e6c5cf86cf1a022b843a492cd23d900ee2b182f50862374c118803b0b7a12d4093c38f076500ee07787c702820bd42b190f3048e2e6c5cc8b9f1a022c2c57082851e1e062c02093a0803b0abc14480ef05ea04a429f84310372110c372801d09a6049c2de8b9b17322e7c6808d231b123634570828501d21e6c0d8803b00d224940c580b1027a0fbc5d885e90d0a1a3435490f5115900ee01d8bd51c91049e00e85510076028c492809708420f1c3e684191cb638d41c080c71f1900ee5c38dc5124632d4093835100761ff43f683af0e0e38d420b8cfe824f2e1c3278d051ffa0e3c1d7401d9ba600740dd8e48803b2e1c3b18dd30ca2187400e87ab018a00cc093461d970e08c465a88fb1efa1872144c8870e8206e4157812905120b741a085630f8e0504221863109a616f45cd8b99173e36245858e611b1a2b8478790f503aa07640eb87f100d224940c580b101da0b841f78f090d6d1fc61a081410f8e0b745c381290fe2193c2fd91df0d79)) (q (ReplayFast.packedGroup 6 0x1a7468b83ef18922c845e6865f0d122f645e98d23163e3cb46058c4d1c7e0f6448e92490dd629dc3e788ef15de21044ca873d0eea1ffa365c129003a06d408f8449088210d433b86e507a60abc34e82dd0c3a4b344878d27046638d466d86a907560f641968c35182a171c76e911500ee0fbc5d8888f0c621ae660583d90d5329dc3e7869992ee0cca318cd890c6119de48784bc8c3b243c6938add15c2348c60783d90dd629dc8d087cf0dca0ccc34486530dae3f34773450981de2d8225ecbfb046511b600e886707a6047c15781290d3a2ee45e5846d0002183425e87911aca3b5c0ec87490f8a2e1225ec65f0d1105ce0b78173001d11b65d78bcb0cbe1c6a1e9c2af036a00741e980ef08920b0a1e9c11f055e06d4094801d0d3a0f4c1778449088210d40bb858508da142425e818b0452232430e8315070a47dc1318d068c3b0abc17781290dca007434e83ab07b22a341118c35181606c40d680bb1a46187434642298b0a3a7c8948cdb078e2494114461d87b2303c6d58c151dba0e1c2f48ba70b923a6425a850b808e311a25ec1b5023e00742248441086a11b40bb90d70b0a0f4c1578069230a08a4464850b24ea0c5425e86039c6a1f7a114c585225208a472684e91d562062285c01d02521a7437282af05de0f646058d230d1a303c6d58d891a020eac61a806b00ee24741c3809716422ebc1c685e9017e267a04bc9b10cb227941f780968a1316140bb86e515ba2b846918c0f0d120f6432986eb0e3e0c5425e8e430c2a07dc26e91f688db05dc86b92db121e13a47b0912887a7007422482af036a0074161c43508821fb208fc2af036a0074094850905860b740a0811f01c203b407782310f0e02b43c8867b0642468476c926f27561f1c5f28245155908c60c480ef01c2050416e84410d3a08c41e98b11051e075423691a111ae1f1c48e8c5713561aa2236c3ab21ce1ef40c143d381de03b40a0869d16622e341e988d7123a31346258c4f1a4636247308d8d1e5a1874992926f0cee142c68c892d105a1e6c23683428a171f1c4aa86070e2e28521e9cc6d0d3a46841d590e70f7a303c60681831b563cb40ec891d11a646cc6644231888203bc0708435123208c4618828e8463050434e8b471642195410791a1136249bc5ee8d891126444428583ba841f439c3de8e64823f0b0c0a082dd055e04a400e869d023e1b9410788d70d9e195c11883d3123a0e347df8c5684630074094869d0586047c372820f0d9e195c157849102820b7442d886716422ebc1c6818b15ba2b6c56f8d231cc2364c34693250d3200040ea85e90eaa4e5a107c01d02521a7415782c3023e1b94248814105ba10d4220860304621ae40c5838d048e195c3448bd917a62c7c4d580c31e5a38fc13e83bd035e07f4107820d168a2ba4159849513291ae61188baf0c060074094869d055e0b0c08f86e509220b7421a850915ba2b7c5708ae31a46364c6078c550d1a1a24873891d0cae29dc1c686b91d2a17845f79155096a394a35cc6e51a461a346808e3f19121ae40d685e3239e17b2118c6030a12007421a8d2702521a7415782c3023e1b94248814105ba08c4966818b00ee1b2c3448bd917a6348c4f88b1f1e5a302c6268c971c7e439c48e924914ee2324664892d13ca41ac4c746cb98da322c34e865707de2ec435c8c4d18e6247446986a30d4e332449686cb0e261d5466646cb98e62c8c1f787151db21d245c082b5132e257c0068eda8d731b946808d891c7e26ec318c9e5125e28d2248c80f119a1242118cc8b0dca1a7456e8ae31a02348c6c48c551c7e24743eb82311991180e094811f0dca0b0c0a082dd003a10d422082af0d3a246442d886709222c844088aa716923224301818b071a091c32b868917b22c7c0618e3f0779180e37282dd15ba2b7c6808d231b12364c71f86891376195c4f2838d130a180a248c14105ba19543448bd9179e3a4c58f8e61259a062c0e686cb00ee183c5d9800716e209ce123899e823f0b0c0a082dd0a120abc0da8129003a1a7424880ad0f22468446b811f123a315c6258c4f1d26398479692cd03164c949378b771e3a195c4d989d3071a49244c7411f858606d42848491015a46843e3801d11ae0c84094879102820b74157885b10ce18c45908d6517de47743a485510ade15a42e384b5023e48ac9378c7d0cae3a4c1394631858606d42848491015a46843e3801d11ae04a43c8814105ba0abc34e89b10caa49bc5ee8be51d2e348c7498ca50d0e062c50a807712ae268a248c2c302820b741578129003a1a7424888d70d9e195432b86b9123a313462b8c4b189e348c7498e611e5a1a34966818b264a01dc1c6872b07de202c5d886308d730074094869d0586124436786570caa050416e82af0d72062c1c68b208d9f49bc91886888d730074433885b058612443e3814105ba142415781290d3a2b7456d8adf1a4636245858e611b261a3434486cf264a195432b8b11071a1a640ea86a98f4a3c3234ccd171cda008c0ec8749042d1246161814105ba142415781b50252007434e91a10756439c61a8c0b182a195432b8d231b123a4c34692cd031601dc1c683ef19162ec41cd85e9146a4f943fc42c3803a10d42208509055e06d409484910d320b0c07787ec8d330bbc3f64491886a110437287ec858700743a088d7086a) (q (ReplayFast.packedGroup 6 0x1a343448d8905ba007421a8449088e01dc061915f101e203488886590faa21fc510838d1865030e16e801d086a112422384f700ee457c3df832d181e30246d58d8d123a20849ae883b2482287204bc0c3003a1b9460586d50ec22b7416e81410892111c0c584f7151201a404b40c38dca302c36a843500ed025e6af84811cd501de00e87610892111c22084f71512370403b8907138608ca03bc351183e38d41d6401d8252007452a820b14a24f0200ec01d036a047c2248441086a01dc06d850880ef007421a8441089206d415484bd003a17dc03b88cb12322344094869d0186348c372868d0d120f4c16e8d011c7e047c15780970cbe2f1c5e587d1249217942f0902d1c2e01ac0bc409785ba1b9471f8133048e025c56d8b0b05da07640eb812e812f1b9416e824704fa04cc180818b18fa07f44d582ec80ef0074094869d0186348c372868d0d120f4c16e8d011c7e36242fb82af040e20344d8911113ca15144978699259a025c03b81ad03161aa413e4207803a04a434e80c31a461b9434686891a020f4c16e811f055e081c48e8c57189e3a4c76e8f2d07a6007415792cd023e0b740618d0102521a7469186e50d121a341038e3f0bee0c0432f902d178e01dc0d685e316e607642f643018dca0b74099824703160c0413e420790ce2c845e58baf0cbe000c35c40c38552007421a8441089206d406184bc8373003c1bf8ac48187328462685f707a604a400e869d0dca030c46589b1123a0fcc00e8c4d02521a742fb80c311962474406811f055e0f4c16e8c0b07b21bac56e92cd055210d40da8653077a0dda061c1290dca17dc00e843508820f4c157869d03721a245ec89f1163e325c06188d112320b743728e3f18e6081c236892d13ca28144c6898f0eaa137a236c2dd0dca38fc56e92cd160234644088d17071a06b4074818b0a8a3d8c87e8e5e81870b74372869d0d122f6458f8e3f15ba4b346508c4d16020e1c48e885b164220445a480c2879b23447bd83cd24f106e63298129023e007415783d305ba302c1ec86eb15ba4b3415485f7086a110422481b503722464103865f178e2a841dec01102e63242103cc7316462b7416e8133048e062c1768207040a480a0dcc6e518160f643758c73189a1a741c3891d10b62c841198bcb1772336c670865f0c1a02c412385f1124a06e48f08819096a341c27483f70a0e15e41e880330c621b1a154c5f7003a10d4220844907a60b7408f82af036a04a434e88c9120e206c1a886770dca424c375846d15ba2c046268ca1259a247442d85ef164220445dc8b490c1a1b2c3448bd9163e38fc061c3bd018601dc0d6818b04fa3d8c9c082a88187345c09c824701851b2e5908bcb0cbe17c6590885b18e61b9440d869d0162091c49281b923c217c425a8d070ca2141c318c73d0c6224bc4cf8991163a256430b8c990a8a22ca318cd6517de07643e28b808bdf007446481290d3a11b4626891d194206d408f8449088210d448386770dca17dc1e989b10bde0fce3448bcf13e22fe464b888913ca151449783f28bdf04a42fb89b1003a232434e846d189a24741e982af15ba4b3465081b5023e11242208435120e19dc372881b05ba0ddc03b81ad031617bc49787550bc627945ba8c948bdf26c4372869d055209f458e8c99222227942a283f286ef196444889b110b61b9434e8d1716760ddc2f7868d13e22f5c64b8b6f222227949248545231625f485b86cc8bdf19641f78bb11a2e1b9404b85e919361c4c58f916f1c7e15148c59249216e17ba236c129003a06d408f8449088210d448386770dca23242fb83d305ba0abc34e8d011a461a24346863108da000c03b81ad01d2178c2a28e170cbe1d2472b8bcb216d11b6318801d02521a7469181b5023e11242208435120e19dc372868d0ba61a241e982dd1a0238fc15785f721261bac1a8881b119211b4966902d016204cc1238925031609f44cf83af0c9606bc0fe820d1aca17a41b385fb174e2ebc5d28d6f164242dc24e884a88db18c400e81290d3a348c0da811f0892110421a89070cee1b943468d01103623242fb83d305ba0abc56f8ae318aa247442d8b21154e2ebc23686b984e617a2318c01d02521a7469181b5023e11242208435120e19dc37283d305ba340471f8d89103623242fb82af136244444f28545125e18c403b81ad04fa1a640c586a99ec60aa49f785ec8d332b6c5718d8d18aa471c4be87d68c6304a400e869d036a047c2248441086a19dc3728d890bee26c44f2892f1a461a2434683d305ba340471f881b055e025c318806b259a2e9c5d78adf1b7e49246c98e528cef0d446568b61023a06e22fbc01d086a110422483d305ba047c15781b50252349c48789090dae2494007834f230a187435483d90bee302a30ec4dd23dd17de00e81b5023e11242208435121e349c48486d7001e24941a791850bee29dc3e78fcd0d3117de1e982dd025200740da811f0892110421a86770dca0abc34e861d259a243c69389090dae003c00886b90d9e091c6808133031609f40fe899f124a0d3c8c283d9065a30542e389ab1a0e0ad43dc85f71dae26bc5d686308d73007421a8441089206d408f8d27121e1b5c4928909001e0d3c8c281290cee1b941e982dd055e1a74365865904661a2471a8d230d711b5e0b793c68d9f19dc372890f1a4e) (ReplayFast.packedGroup 6 0x7403b80d714f201ac045842d12421ea465a88311da1035e223808b80ee022c21a801d00d603cc03b80db19a21d6400e8077089208ca04bc3c701b901de03b842d012e01ac00e80d900ef007403b9263012f10d42238077003a112404b407780d603bc08680d7068208a421580768453035c086806b003a036607784310451035e086806b01de0364221806b01e6007406d80d709f6374c6f683b319b60f3a06bc01d021a01ac0b582fd11da2b446048d8d182a370c4d587bb01de036407680e1077a03cc07780d6877b158c7878aa5001a14e42de410d889210d4223806b01de0074079904b05fa002c1d588bb181e36ac74b869d01da038406d8b610fda235c3dd8141264a24740c4883d030607540ec810c86bb29943b0854106ba38021c6c7a708250c06005832d2259099609b86570d6d01ae1808265003a01ac53c842d18ea38821bbcd990eb10c0603582650117007453c808b086219ac21e8e1312423e8c4198bdb0c860eba045c01d2782022c21382f5a26e404417b408b94f2371427b88e50116105432283b285db19e435a42e99a7637a2157ce4924fa11746884211878a084484242a99c922732144c3150ec215ea132c449003a10d4035844704670bdc103c6c50d1d06d6223808b89ee3f12035c08b085a01aa03bc01d16a101ae045807700d6110c06cc01d150e4f04828408b80ee01ac00e82290862022c00e807724c5022e00e806b00ee08a4218807700d6022c0da88b701af08cc06c892501ae032c1c08df324c906d6045820705fa06d45688c0b1a4601ac03b878f0d12194c06cc01d045210f411980a3124a1084129810b078e0362119c01d045210f44f1408b80ee081c17e81b515a230246c68c151b8626ac7498c0b1a461eec00e806b04521e3c0a085631e1e062c21e804100d20d4c370850701163f4c8c984b509f616f488681d713b24234426408b8d1a1a2400c86571c4e022a114ca8727823f62103c01d00ee01ac5c38a8520864f0403b80c2836b01dc00e86ed23d610c447680778892111c03b801d086a025a03bc01d00d601dc544843515e501de03b88d700161a74035801d05fa1e3c0668ad1186a302c60782c30caa348c74b8dab264a06d43464077886a007427b806b232611047e78b6080d701ac22180768107002c4a587ea80ef01ac005808305de01dc00e8a87040e1b94216892102d64f0471088c911fe252c56887bb1036302c60a8c091a02348c7498d8d031604dc09e8223036206b41f78ddd17622c3c2f4868d0d0a08cc3528a2712c228545c18e7713b2124c7f5420780d601dc221801d150e3d6201dc6ed007505ae5c38b08825f317c810406b803a01dc09788b7040e08a4218926300d613ec6e982e91bda0ecc1a8834d02d6336c65a88191c920f42035c0770452030c29f82f50dca0eac3f58c0b1a021c640748c151d26348c097843111da1c3c359806b11c60a2468c92f70d0901ae03b812f045210c447680c30f7614fc17a86e507561fac6058d010e3203a46078e971a461acc03586850d7617a409b813d1b7901ae03b812f045210c447680c30f7614fc17a86e507561fac6058d01162e06bc38c828101d2303c74b8c151d263624103801d0cae08cc035818b027a2c62035c18700d64d1c9d142338e1e1acc4568d1907de0e3409e818a845304bc45b870f0d66007403b86e50016239454382ef119237147ac8b8712961fac6058c15181e30246808e931d2e36342a787bb045203a42ca814303161af435d806b19da345c8b786071a3108a64ec86910aa2286a103c12f116e007403b93c101860cc40fe876709f6374c1748243069a0d3c0e841fd8a7e0b7437283ab0fd6302c60a8d011d26370c0748b1705024b340d78edb0ab612e42de412f803a01dc097800b09f60ba421e84310186498c1a8834d1bda23b465a83c714524992097c0770dca0bbc09781fd0a7e030c1d58c350fd60f946058d011a46362407482810e321a343fc889c83fb0bbc00e80770dca2a1c6e28b870dda252c61a87eb19da302c60a8d011a46362434681fd01d20a1438c87f913de17a48ff902083fb252c27b8a870a8e14cc2a285950d2209948088bab069a38c2097c2ef00ee1b949e0853f01860eac3f58c0b182a34046918d891d2603a414087190d1a1fe496682472175030e00e8b87150a384a03bc077003a1124943409794e24f6a03bc61300ee112446b82ef012e1a74372801d088e10d409f83ab15a21eec61a8c0b182a303c60486550cae348c74b8dab1b1a1a3448e8129107620f450a86bd136604f40c38223035e34fc5d581ff170501de17780970d3a1b9400e8449088e110421a807709ee05dc2c283ab05c608a486b8c0b182a241c6af83ad1a463624749881b00d2249471a840d0d1a062c6ab8223018e06ac0d781b1035a251c2f48463175a149c62f89af127e279204bc61305ba1a74372801d012e348c34680c30282124446b87c70892111c220812f223a303c74b8dab264a06d648e883d025104be00e84f705ba10d43b08a891b82254c34885510d1e28741a68ca91abe047e74990fe81871a7437280971a461a3434480c311922344465811e825320849ae411f85ba007421a86e50892111c220807709ee08cc8af87bf065a338460a85c71abe3a4c4d5855100d208f4486818a81871a7437280971a46)))) (q (q (ReplayFast.packedGroup 6 0x3cc07680e110e60c9c2918a5d21861efc6078dab1572460c2eb8681123a061446888cb0516060a099c66f1c35009622480a3004a23c2061ca830815009616e801d00161d7404280a310e6111c22084350a4629140618721004a0c9c7e98f29007a30546078c0d1d262ae4796818b231a1a2c09985d51a2e318425f8955132a26342668940804b030c37d87210146111c21a84410a46291416e801d00161d74042887302f62a0c3df8f29015a502460a8c0f181a3bdc0248edd15723cb40a0813323fa4634345914f004a175462c8955187505ee2208435088e32dc06e85c90422341a06ec00b003a1a3c2df834d1be62f440fd83b08187028c22384350882148c522801d00161d7443980dd01860c9a06ec01d010a05ec16e87111e5202b461a8c15181e037471440c3803a21cc00580850146111c21a84410a462914061817b85ba05ea061c0a3150632dc22384350882030c34785bf03430d3408ecbd1075900960998441088e00740428d19102204e44a68b330bb206b45e283450049030e5a185c91f92341c2748b951569028e22480c3003a028c06d84470ccd028e00e800b0eba021406180a30d3a29444398447088210d433385c31f860bf438883d9186a229432986f88187184c00e844901860b7408e80f301461a745288873088e10d48d08d270f1e38a411888c913fd047600e875d010a028c34e8a5110e6111c8d0871107b21e3c7148c35182a303c45280dd9192194c7498ab9067d030e00e84490eba021416e80a30d3a294443980ef0dca1e642238441086a030c0c58add15be2b8c6918e8518aa1a243eb8639123a1a8c4218c448187349c0988f6f2242309c274832d14ee4552051c0dd151e028c54683150186100a051c44101ba2a3c546800b01460c84223801d086a0b7404280c30d3a294443985c70d1e0d343d4811d02f7235c0a08f0a823b030c06e8a8f0016111c21a80a3151a0c842e3868f069a1ea42328551023a0374547800b01460b7400e875d010a1a74528887315be2b8c6c98e8518aa46343458639123a175c2ea88cb11a23dec5f88aed1766071c10b81d503b2184208ec2dd003a0374547800b0eba021434e8a5110e6444c0c58133023a232c468817b0bae24b43cc8e190f222efc55c8d2318f21a1c4c689571c2d05ee099801d010a1a743e88d19178e04e44a685d9177e348c32f8686823b0374547800b0d3a294400e8873123a312c6278d8d1d0a4e5436f918c821b00743ae80851b263a14796821f0d16491c0e340dd8c26111c06e80c3089210d42c285c881bb028c00e8449086a0b743ae808501861a74528887319622bcc65c878f1c521efc60a8c0f11ae232c468940913562ae42e4918d0d1615442eb8f7b17e234645768bb30272129c90f861081470b7400e875d010a1a74528887301de1b9441285d90146037448e8c4d18ae34046918e931c7e1a24889818b249202ec68b40dd81461304006801d0d3a21cc042875d01de1b9441285d90f32232c4688f7b1a322ba409c853320a9028e00e869d10e602143ae80ef0dca209416e8a5102f2028c48e88cb11a217ca061c0c301ba0434547800b088e0b0a086c449088e03740618fd881bb030c00e8449001603742238441086a170459b81f281bb1b94061869d14a2007443982ef0892111c22084351a0e0f1456a83151c52232498a9128818712d434e8a51003a21cc21a80c30892002c06e8a8d0b821714086891d1192235c22384411a0e242408e410d8f42043208ecab51f9e33848cc410d803a1d7404282dd18ae313c7498edd1d0a3cb410f868b248e265c0d589311ce2071c06d8aed2072062a06ec449018610d406e88c911ae111c2208cb11a0e32b41e28ab50b7e06e472d8ce1023a406206ec01d00160b7434e8a5110e6247462a8d9707b2111c57940c3896a294400e88730186028c3ae86128187007421a869d14a221cc48e88c90892111c220800b1a0e0f1428385791cb604c42ed854520a9028e37280ef05ba00746268c4f1a023cb471f9297248e265c4ca8931011725645b5406b85a625c4168401d803a028c0618b97003a028c04580c306ba01ac51d826102f616240d087d9137e0432061c08b00d6037452d80c2836b348c46086570d09037600e80a30116037479e817b803a13dc04580a300d628ec5bf40dd81460074045876100d6296c13087d90b1228ec06e89cb1966172206ec2610b12360c4ce85c8818b002c3d3900e814701ac0518a4f1482022c00e8b4d0116028c0358a4f04c2007452080c51baa404451d8bc31c41031604580a300d6293c130801d148228ec06e8775018a27e206ec0a300d6293c0458261003a290451d8a01018b25144d08aaa814701ac0518a430116007451d80c50f3e2e1c3b0877b0ffd031603580a314861e7c03580a31486379a051c08b170e00743b093c10f9a32aa045c06b003a022c06280dd0146298c4df838c814726fc3d68fb6806f073c05180370c99037621a80dc821b1e4c4fc40dd888e0314045806b01ba298c1808d9c81bb0074062808b00d628ec3b0882b138216346a38e0a81b30a14239868c81af0ad46da82ba818b110400e806b0116296452b8761088e0c6203bc0771965022e045801d00d628fc5258a4d06820a22045c06b149a007451f8a4b0ec206d203bd0850e0e0484062817a80d7) (ReplayFast.packedGroup 6 0x79450c89d913b61ca2118c025021a04e4005853d05121f1c2b181410a7214b452a801d00d201bc03d8fd306fe0ecc25a8283047a2ba45b18ddd15ea195c150823103d63c3c5918b271a463a5c42c86230d6d08c63e3801d04624a5a150c657003a18a431782a104c90a0e00e87510e8a18b4313889b05050a869188858847b256416887c70282007411e89951322218431482a113aa079439d8ca714310b463e382308543007443686290c5e1ebc141d26910b108f649789910463007403d806f02820b746398c7d18f2348c4d58e970572389432b82650c462162108cf7d196904e6086800b08860b7409c801d021a002c530878d21a630246c68c151b8626ac7498c0b1a020cc40128211047a1c340a087bd1c0e062c2b1823123e508f60128211198e084416e801d027204340058a610f1a434c60a8e93222630246c68c0f1572370c4d58c0b1a4634043ab80250ac61efc11e8283050216f421e82490976131c9a78ae916d201ec2ec8c1312ea18ec346939510da220c461428382721efc012890104220b7400e810d001629843c690d31812363460a89ab1d260cc414181310462062a141c025021a002c29d82831c6a0f2473c83c71cf50a0e012810d001614ec1ea8463078a42141f88a2f0e0e139c1d283a3244508c629582dd0ac608f400e885319160a0c8b2421185ba007409c810d001629843c690d3182a3a4c8898c0f1572370c6058d891a4634043ab853f117238fc140824714261c3c10882310b7a003425d934f15d201ec2ec8bc9154e1a1475e865e8463091c29f82dd003a444c2ad82a7031601ec4298edb19163e2a108c10d001604e400e802503d32a441b74139821a002c2218025027204340058a7f087a0094086800b07aa07a427189211bda0f6c1c041e9804a118c1e2908507e20f6c297851f171d04e601281e9021a0a2c0058563003a1b9452a853f103a0b740a087c721e60924108800d097604e40c58add15b6348c6c690f502f5084629f8a55003a1abc6ca4139801612ec00685630dca14fc52a82dd003a01bc03d934f1db62c5458e8b0b1932061c87982b30f8a07ac7228af5125e494c5b1410d804a04e406d80f301de08c4130810d08860852086c02504c2134c53080ef01da038400e875d010a0b741ec8211182a303476e8dc31e5a0b0c54c8861021908c61188139088603bc01293b906421ea482f84f308f2127c2804231827203bc07980db004a08a410a821114e6009409c80db01e603bc10a82111c5d08561ea8c3e8423158c52484d301da038400e875d010a0b7410982151b263a14108821f043a050475e87c704d2075415c828f07de2c9c68c8e971206224446e8fb0842b158c52484d301de03b4070801d0eba021416e8b9d164a16f416181850a7208545838c7b0462116c5b48b0d051e07549a6423183ae256415982bb13221f144978dfa842b08740eb82148423134c07680e1003a1d7404282dd1b263a14729821d03aa001c5d986df1b6504e601281390e5e04e422182110272135400e88790eba021416e802527720c84826814103162b7c6c98e851e5a087c80681ab246e08c43d68c28846313547298a3d2079084609c84430272135400e808505ba00949dc904d0282062c56d8adf1616364c71782dd003a1d7426d808523fa05043e382d10ad24a9209cc025003a0844130813904620f5415088ff1c0e350c3868909087a3f4a150c211046204e4012826109a6298400e875d010a0b742b18f29087a02b460a8e91182e3a4c76e8fd30316311c32d837f026205040eb846f079224044848e1b1cf6141c2ce42318272009413084d314c2007404282dd07b21e3c1098c0b182a30347498edd1b86062c62382c303ae0ab4118810d182e1c3c4308e808273009413084d314c200743ae808505ba1e348698c0b182a34047498edd0316311c26d82a10272075c8b28280842300941088a7f05de0c9c71784d3004a29fc00e875d010a0b745248563087a24a40a087c703162b6c56f8ae11616364c5cf82b9043e38742de850d08de386a177c025042229fc1778e2f09a600743ae808505ba00942b1892902821f1c0c58adb15be2c2c6c98f0f047a428a177c025042229fc717801d05ba0214012821114fe24a40a0818b15b62c2c3e390ed05ba00740428025042229fc494814103162b7c6c9875d15b62c2c3e38e1d23fa3a145708b6905a20bbc2a88f0d047a07540ec8bef0dbe36bc55e42ef804a084453f8929003a0b74042814103162b6c5858adf1b26493c168c2dd003a1d740a080850f8e38748fe8b6918ee467a161c5550a5a16f2108c02503d200740428025042208a452a84d304261d7416e8563051605043e3818b15ba2b6c56f8ae11a462c2c6c68d93173e0ae487a8e531c3a16f4286908d0a7220440bd88dd0e710a2e012828992021bc4491410d803a1d7404282dd1b263cb410e899703ae24c46b78ae7021908c626982dd003a1d740428e53043e29546918d890d1a07e46ed4229a7722bca108c01d0eba021416e80250dca07cc378913f14aa134c29f892914e6158c2de8b9b173a34046c98e3f21f60a020f9c6e5003a1d7404282dd0282062c56e8adf1a02348c6c98e851c7e22e48fe8ebd212a05ee5748e5f154e22b4051c6550d1100962248435088e028c148801d00161d74042802501de)) (q (ReplayFast.packedGroup 6 0x1d5c45f8c151d26062c0988051004a482408c83070da10466005801d021a1d5c04282fd117e3054749818b044606b40d58edd23fa014433381fb041600942268b5f16ae302c6c4878f023212d426083b316c638d428389b30a66118c4f4892b1595046600e810d05fa02143ab88bf182a3a4c0c5878f1816348c45c8c0d1e5a303c55c8edd00a2082c623804702ae22b443090c8821b0434221810d085a009402883151516413a086c051021a0074012811914922954339410d80a200943314051821a10b4028410d80a200949cc805108620094028834114e624a400591a10b9a469c07781f30fea455c4de40f394ce1822049c779138214bc93b4051821a002c2218093021a014407780f30f523f4c1a88f9680a304340058025012603cc06d80ef042a295407082dd003a158c02887570f1e3ca43df8c0b182a30246c489ab1b8636340b985bd030a003425d828b015626cc6d8417381260614086800b0a7214b452a801d0eae3ca460a89ab0f7e024c07780ed01c20b746b680aa80a3024c0c48025012603cc06d80ef021a002c10a82dd0ac629540c38289039616f400680e101da05043e38173003a08f45918b271652362474b8ab9194e014457489b305161e441258ed680a304340058563004a024c07780f305121f1c06d8215030e08f45948ca721ea2c9c74b8b231b122c9416e80e101da05040b9801d167237741ba86010386014211ec10d00160b742b18a55039616f404980e101da03bc0a087c702e63c3c15c823d136609341508a19194232946c48e9703850a8600e860102820b744c0897f130618e433f8bbf1cc236240e1424d801a002c52a801d1bba456c57c8ca1194632940f58d891d0a3a5c1258ea5130e27a211ec00d01de03846d841cb85ba0434005809301c203b407781410f8e05cc2b18b9b173236245858e611b1a3c3c15c81c31bba456c5878d8683871f1c0a0801d0c02078c17086b682e7158c52a8459097616f45cc8b0b02e5061e012810d012603bc079828901b6002c10a81c30976061a0e1c10d0016009404980f301b603bc10a85390a5a03b40708ae9186237720c3c7c702820434005856314aa024c07780ed01c20b7400e8959030e2c945948f2d194e43d41188a190ea21d144ea8ec110da263a0c3c00b0a5a1f1c2b181738572078471240d181e632d41a887a8812704340058443004a024c0688cc6827316f425a8dec81a3043400580930272009406881310282240421e800b1d2208547e9809f06fe497473c40d185ba0074086800b149203443ab8f29182a3a4c04980250272062c034843d042a3f4c66b837f24ba252465a8e7902e61c3449140d1821a002c0498139004a10f43d68a7f0636002c74882151fa628044fe809f06fe3b8492e8949139d024e09c810d00160b74012801d03961d5c45f8c151d26061c47f843d01a204c489080930385034616e818b00d2070c6a180d0838737cc1848faa81a3034447f89090dae3f3c0078df3069e42a4890418785ba00740e58757117e305474991130f1e302c69188b9181a3cb46048d8d1b8626ac6c48c0f021a002c52a81390ac61efc548823d0b7a10f4709800d097609340c3828b0e1a26cc0e1428ba16a27a20e1cab9003a2ba46b78b2f176e40e4573834511ea17640e18a9c849b043400582dd0ac6295400e81cb0eae22fc60a8dc30f1e302c6918e93135630246c68c0d1e5a1efc11e85bd0976003425a843d2226062c15d807b0542456a11ec00b0ac6007445c8a550a5a14e411e85b50462256430b8ae90e1e40e42ec868c847b002c29c852d0ac60b7400e911314aa0aec2da823112ae25646f14231943227544c841cb821a002c0128139063608c45398823087a072a118c231021a002c52a813905ba00742b1828b02821f1c11e818b15ba2b6c56f8ae11b122c2c7308d8d1d0a2e7c78782b921ea16f400684bb049a26cc50c8a1b1302255c4c188dd050717cc31d424d803a116c72f8b0d115a22cc127879104960014722423d821a002c118828b087a08f43e3800b0ac6295416e89b305060b445cc8c8f0b7a09345948ca71432286c4bf88dd13d2279c3c886b31ac9093622c801d00f601bc3e381410016158c16e8f0f057207ac1268c2285a3115c22c801d00f601bc3e381410016158c16e8b0b1b1a3c3c15c824d22b50a0e4d98457003a01ec03787c702820b742fe830312ae238c50c8ca9194632944d58e970572099428a885307de240c59888ad0bae21b4496834317e508f600e807b00de04340058a5504620a2c21e856302720b7411e82830b7a12d40068ae91bba0a860588dec8507007403d806f0f8e0504005856305ba2e6c5cc8d23161639846c68f0f057243d414181eb15ea2bf400388ad0cae099431186868507007403d806f0bfa0994712423d803a01ec03787c70282158c52a82dd097625642de8b9b1732348c5858d8d1e1e0ae487a8a1903ca26c42f98e250cae1a1c4eb8684846304e4086831b004a002c29e82890462072e0e5809381263f4a0e5c0d11a86164c0e584ef1e823eac030922284630094086800b0512050429c852d14aa0b7400e85630f8e08c40c58add15b62b7c6918b0b1cc236347428f0f21ea08f484682830bae21b445c863710b23a94351873885070074408817b11ba092c39c423d8f8e158c52a895903c2) (q (ReplayFast.packedGroup 6 0x3f12037c01b00de01dc53880511142006c03b806f010501ee23481c680ef01bc012801b00a22a1c03b826108723f6203bc05100de009421c801b150e2bcc1a0866080df01bc028801b14e241fc012406f80360144543802508720144012812b0036007433388e50682021c48040518882009600d802500de29f4830807700f601bc00d8a7d004a0bd4028407780de0094478406f804a006c0498a7100ee01bc1838191085e48da03bc01b14e201dc00e8fad0e1a33f2037c00b00ee0eac17e82e3088e01ba049c0250036024c5a8844701260094183801b2499024e005807707560bf445d806f088e01ee21680250b0a006c54385c90b1632ca037c0ef182a3a4c005801d00ee0bf4042818b004a006c27b866703f601bc26588e5076a050c800406f803a002c012866703f601dc1d5808505fa305474980ef0316088c0d68131181e2ae46058d230f1e1a7421a8689017601bc09e804921ae37dc31c406f9816348c551882710ba2292012c077003609840128a7d0b0e009403b8261003610d403780db088e13dc17b8cd120da1a3a037c07704c2292c00583ab003a3ca460a8e930036009421a82fd010a062c223813102820bdc86b868f090a2f4454d4025804a01dc069807b030a03b40708093001a1efc17e8261003a002c04284470f1e0eac52b87eb1812363400d81831c0a2a942b4806e80f7024c006878f00160eac00e82fd04c2295c3f58c151dba3a4c6058d230d3a0214346818b00f617642ea903921ee085a069c07704c2006c94340938016007404282fd0f1e0eac1308a570fd6305476e821d03b2075432d8c091b1a006c3df807b01c203b41478ddd012642dc5524093836e3b5a03dc00b03b207543c783ab003a0bf41308a570fd630547498c0b1a461a74042868d031617642ea9298804b01dc130800b00360cb465d800b00ee0cb4077826107560bf400e808500360b8c223843518163054510914d1d2600940c54077803601ec03b8315085a400a041c3211ea101de03d842d05ba01ec00d8a89003a002c042904b01de01dc25a84c90106413404981410f8e062c56e8adb15be2c2c74285c90aa23c3415c92a503aa07640ff82090f620e645584087803a0b74005808501de05040c58add1a46340457086e5010e17540d88abd0d1a277c142409f84fa07fc15940778036412c0778a8920920b7403d801d00160214041904d0282062c56d8adf1616364c63b80930f8e01dc2e485510d1e3c3415c846503ae07649e84077803616fc03b4093951238ba043c01d01de0b7400580850282062c56e8d230dca22e47ab87968107111c03dc01b1512102c03d801b151213dc1a085cd086a334c7d6407b80362a2427b805120bd01be6b78b7b09b1014600d904901ba1a42012c69d0dca03bc6808d231b1203a434491112171006e00d8427003610c4012842d00350096012810d00a200740378a53148e469c2c487790e1a1f6c37e406f80a2007433380db004a006c08680ad001601bc3ab82fd0fd630546068e931dba3cb40c58135027601ec5408ba1226e1c1c0fd91fd2022172425a8d0709b6304404983ef178101ee012801b021a02b4005806f003a0bf43ab87eb182a3a4c0c583fd080204ec09a8c0d1e5a30246c68edd1816348c02880d3188e196c03d88f70e664b3c36f89590d1a26444e88a1680f70074086801b004a03c2037c01b003a0214043401b810610f4041801d00a2009403780db0886006a037c08308860094086808314c200743ab82fd00a2199c03783d50b9e39243868e070f761fa460a8c0f18123a4c76e8e971572363403d818b1d7a04c409e8137015a49f415788c9196a1174231881b06a2106424383af075a0f1c04f84b50302311c32d8115182e06cc00e8d171bba346457c86551df207b208ac5a908de04ca03dc051004a020c1ea8e49003a199c034807b1fa60f6c5ca925d083501be028801d0cce0094086808300de3f3c08a8a9111fe165c8ea407b804a01441bf801d0cce01a40428fab24ba39242b9406f821a0bf400e8757117e30547498c0b1a021e3c0418051004a14fc140824500de062c098807b022a2a4447f85970f550456012801d06de043203dc53f021a0bf400e8757117e305476e878f00a2134c19a8c17188e1544917406f821a1e3c17e801d0eae22fc6058d01010614fc1428281181e3a5c6c48a6100a20094042806f00f6046401f84bb02ee165c08a81871cd224bc6f0847e830f007438985fd0f6a09941434177804a007404181e90219046600e8085021a0bf43ab88bf182a370c0418a6100a200942de8551022a1c347098a911bfd045648081770f55020e00e8051004a020c21c8114810700740058085004a04343ab82fd00a2020c06d80e101da03bc261828d07ee2eec90b8879066e11e445f8501182a303c24384a11b1e2ae490a83a1246a18e2041c02500a21614086801d02322eec54085c9096a13e404188ff1a661c343ed92150666128442a89768107007443c810d0f1a002c042875705fa00945238083182a303c6068edd15723cb48fe8c1100da320c0abcf23132d046600e800b010a04343ab82fd00a21e3c45f820b181630546078c0d1a463a4c76e8ab91e5a22e40c5811910f2135431c868b132a311c02487370936211c0ab81ed02e72bf44564119803a043417e800b010a) (ReplayFast.packedGroup 6 0x9402887c711ae1d74439891d1896313c6c68f2d00de286c50e89b113662564a0084cd0d2901be00d8061063a15442b4856f0b8e1a5425a86be80c3006c037831102ca16142e384f3010a03c42768cb3150e0f148ce81212252015c03090af05aa387c36440f1803601bc18885850b8e021425a84f30a661514372800b01e20bcc2be8a8d1156434c0448879182a303478a8edd1e5a311c641899509362daa078c01b0b0a0594188800b15161a7443a80c511ae24746258c4f1e5a02b43ae8d31132a185c4408239076e4602056c01b0e0a42ca042c01b02ca0c44683919d06fe0e9c8568e3280df006c29985450dca002c16d806f015a021406882610afa457c3df869d182a303c76e89ab1b5603b43d188d7241e2474077c39d073e438a076c6e505b6457c6078ab9182a3b7460487bf011203846a584fc810b006c00582db0dca135404282610afa457c3df8875181e24f404a8ab912b219240708ae8810b006c02c93b90e12021468d90d10d1e104423c83f080b3006c194800b09aa0b6c34e8875012a19240b486f30eba02240d281a702f23c54856805901da24744648f7081db0b6c62b8edd1a962daa04ac69d0f8e235c48e8c4b189e36347968a1d14364e544ac89b1012a4b0a062c01b10ea0ca400584d50c9205a4379875d011206940d380db215a209402b85d31d3e106437488c907da247441a92ad189d02b600d806f00160b6c37280c504c2457c3df869d181e30246d58d8d015a1bfc07488d70896247450d8b5710d221744d88bf081d3006c27b816921ae339c6db82e8815b006c0628261151a32c4056868f0b7e0d346738db707620dfc20490ad1aad02b600d80c504c22a34372800b05b6457c6068f2d181236343df857d00de14cc2a285c9096a08c44ac80ac818b006c037800b05b603441948cb1004a014454587c711ae1d74439869d123a315c6258c4f13563634742920f143a42043458959224501be00d800b05b614cc2a286e50aa215bc57480850d3a031403780d10afa457c6058c15181e348c76e8dab157203843d188d7123a0e74435885f073e438c072817a81c31a74044887700da3dec3fb40d1803641c2062c01b0ade02b66b78b550895021600d826127720ca4279406f8036002c26a856f0a661b9434e887500de1e8c46b891d189a313c6c48f2d190620bc5048eff13c901be43a84d50a8a42dc16d80891e2a05e45f74051803602a4382859b0351009600d81690de6425a00dc025087a006a00ec5d90369006e0128443004a10c4012801d0036021402882fd0892034452d80e10e1a45447d68c090f76363403785ad23be02aa037c0250892038400e806f0cba036c00d808509f6014438680c500d20bf40688a5b22a23054749818b027a37b408580ad0a7e302c6808281162e370c7d680b10b7a33a42ae8ecc81c3009400e806f0cba021400d84fb1bda03247a385ce810b00942188085004a006c2249262810b0094218808501a30144012801b003a1124068408580a200941d582fd1176302c60a8d011d2610f4042844300de009400d801d0cba3f3c1bf8171089228bc1e283ed19ee0eb2042c01d004a10f4028878f010a0bf4037801b01de0cd429f82810316091409884430cba1c1c0fd8df91c921b842308e7c8157003450d8a1d1366123c6eb40518156014206ec6571a2d02ee43288710176222440840d38f5e1ad205dc86510e2240a032c7910e2901460128443004a10c4037806500360144012801d0cba0c3c05d4065804a0144069843100c9034e0288025003a01bc32e81fb0862006c54289211caa32d2032c025003a01bc32e801b150a0192037c025087a01ba068ca7906dd02ae21e8024810f27744dd406f804a110c02882dd003600740378141010e13ec055870d1f5a0d046e28a7915a2305474980c500d219c2062c3b506a230f2055c01b010e13ec0288a850eca02ac23580ba8157014400d8a85010e13ec3b28dc112a63e1c037814105ba00942b183410f8e37b41e383770156036c2408d568157006c5428025148624844648cb5143a0d44654811f0769021e037814100a20b74012801b003a021405587bd0e1a0eac7d68fa10fd2021c6e340ab80a202ac05d8431004902ee00d8a851c5d02ae00d8051150a0d0405580d1124102ae1a0801d00a2006c0558921196a2f6c1a88fa3013a0eba055c2dd004a01bc0a0801d010a062c56d80510036290c0138f57004a290c16e85630f8e050458582bb1b1a398400d801d14361af450e89b3012717fc15240778dca14fc8f6406f80a2006c041801b00de13ec0288025068224046f683c702de1b5c73c8e3519b6167422f83f507e2032c1a88f85103101be00d805100de01dc041808781de036c0288025068208540c28025149e0eac00e8f291812363460a89ab1dba1efc2b180ed01c2021400d80ab030609a4552800d0cb501de00d805100ee020e5368cfc80ef014400d834112023fbc00e82dd010a006c028806f004a293c1d58f29182a3a4c0c58131068207f44808fd31d220dfc48483c91cf239ec697406f950a24a2028c449004b006c037805100ee0144012801d025610e4333405180a24404012407794fa0312028c01b00de29f44b1801b00de014403b8025087241e48d387fb225901de00d805100de00941a0843914fa13dc89f8cb10ff6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34426a80891906265431c8c4712b2255402681ed02e622ca068c01b0b0a059418890b115aa247c61340c1803616140b28879221e0422042c01b00c20c44028800b05e615f43c780010d3a2a3417183e515aa30344d884d510ea0302030c01b00a2002c179857d0f1e0004130915f0d3a302c60a83e51a02362476e89b113de018404280d111b238a4434938722a6317c810827f050a091c07b8d1700e6075410b40d180360214030800b00a215f4179878f0002098434e83e51362457c60a8edd018a1fdc46b8a0b01d203b404491f8818b006c130887710d221744088b5f0895021600d806100a2098434e80010f1e002c179915f181636244f7857d07ca26cc4d88c091b1a303c6d58c151dba1efc3d188d7123a207c04286ff26ba20ec94240858a3a0e7c77a406180360144130869d00021e3c00582f322be302c6c489ef0afa0f944d989b1181a3cb46048d8d181e36ac6cb87bf07d21e6c4988f1900c2235c46883cd1416192445981d910e613042458b6480c31a7448e8dbb10b6261c2b7922a80a30144030808502e2089c09d40618036014419480611516103c26b810c80c3006c02881170652002c34e813d01a20354085875d10e61f1c46b891d1896313c6c68f2d00c21e4406286e3143636ec5f789b3249234c2062c01b00a204f408b83290216235c06880d510e61a7448e8c4f1e5a002c3ae85510ad215bc2e384b51906447a030c01b00a2045c194810b11ae034406a88730d3a24746278f2d189636346268d890002002c3cd89ef222224bc6dd8ac32801014600d805126d5014e00d82db0dca44ba028c01b065200040058051015a04d402c81670de61c7c0d381a5215a01540298781059d0166439875d0d3a1b9446b891d189a312c6278d891d0a3cb43cd89ef13d644441f489b328023c6479f84c11e0a18e4102927a80a30144068842f00360c8c028c051085e006c02888750016135416d869d0dca0ca400080d50eba01840448d2b0216031486f893101b6154464d8059163e38fa06ac01b0e0a03c408380d52159014600d800b0652000409080610e0a0144054811880c3235c34e86e50eba21cc48e8c4d1896313c6918d891cc23a14796879b13d64444840868b136627248c494008003006c0058061023e1e3c2be8001022e0c740b78261081e0fdc4558171076e0cdc7768a870dea1eec47487e1182a303c6048c0d1b1e24446c68f2d237e05e426a808910f20e840758be306d105e600d811707ee0c7466b8df325a505be000811f00c205bc0b88a8d02ef10bc00d831d022e48720b8c01b063a045c2e884f321b240420b7c01b0d3a018446c80010016047c2be878f040615c40bf915f0f7e192460a8c091c523b746c6887310ba28748df8a1b1362454c5c58c6b0a921154006846f12ce022e0ec82188003006c005811f0afa00041308311115605bc0458a871ac5022e17988bb181a3cb4299854510f213546419247011626520b7c01b0016047c2be82f30002098418888ab117630347968c091b1a303c55c8e971816348c29985450f1e01848588ad50dea2a1c3dd8143215a00f40b7868b026e22ba0b7c0db11d22184436814102f6276481a414380360c446f98f1320220d3c96341418036036c856803d104d000600d811f00c210bc000831121622b5454684f70b8e40441a683b5033237ca000c01b0d3a018446c811f00160bcc2be82e3181e36ac48e8c091b1a3a5c60a89ab1dba302c69185330a8a1e3c2b887bf250a286c41d89b1000219244399153054a13f415b848f27d100063df857105e605448868f4f254a0aec00080f711160a9208fc01b0652047c08b81410e12103c77683f68283018408f813d885e04ee00d81170652048415e840b21621fcc162411f80364dac030842f023d04d600d83291512358a08fc01b0652047c056869d00c22364005832302421d74439891d189a313c6918d891d0a3cb4840868b026a04de26090dc826b14cc8c582c90267039468b411f803608b400d80610a8a047c21783228257006c54483290ec21c149a18808823f10bc34e88d90ae2002c08f875d10e6247462b8c4f13563a14345812102a21f1c952412180360ca43799097213e44ea08fc01b06521e8c05487050233425c0d48de5215a017c02e806f803602a41d783511315018600d800b00c2045c18e806f02ca161490b8d850db213840cf9073010a2a34305891f015e0fd41fb8e9f078a0d642508f6c810b006c18e811702ca067c03486d9242e12d42c2907309c2361400580ad0216187c3f787f30eba2b0416a829518ae074c0d5821a80df006c030800b010a04349dc869d00de05fc3c7857d22be2a346058c15181e362476e8ab90232192404488771c52352c31d806d1ef6175462f811f001a401a08fc695127e26cc4f2411980361e3c0bf915f181236346078dab182a3b743df800b0afa1a7446b891d073a0e7c10f8d4b08de476434a406f80c201bc825410d80360c7408b85d109e61a3c882847b20e901be00d8061063a045c0378709203a0fda037c01b00c2045c18e810b0f8e002c04280f101121d7426a88750426235c5608c4b189e3634796806f248e36ea085c01b02d21bcc0d240f180361c1487740858036018418e8117196246c49dc80850dfe0c8c38580e8810b006c030831d19624ee434e800b151a) (ReplayFast.packedGroup 6 0x5fc0008a910f1e158c29f805121a6302c60a8c091b12370c6c6879b0b7a0a2c25d84c7136226cc5748617154e287487a8f7b08a1014600d800100262a4402884331c6d014600d80010a7e004c3df817f15221e3c2b187e7181630546048d891b8636343cd85bd05163d0c25d84c7136226cc30b8ae9143a2d6c7bd844e8053134c1d58d9a8027006c02887090026045c30f80291fba46b202dc01b081d00a600d805b00260c7c02881170906187c0458029208a379405780ce8053006c8b0802900b9022e00d8013063e014408b87091836017600d831f022e1e84738405b8036004c18f8051022e120c0008b7901a9004e00d80510e1200042b1853f05be022c192825b213a23a43e380c5021a004c359811909a2280c84b84831bca42b402e805b1f5607446a641198b7a377c5ce8f2d248d004e2b1815111d20c0c3e382df0dca14fc08c8c9b192e323c4d58dc313e23a5c55c8d8d241e28ac99185bd0d7a43d4175848d009a131c3e480131db50466372853f0f360fa478184bb1bbd043600d805101160314384832504b642740a887c70002167c47482df0dca14fc2b1886d10f2280c84b848301b642b4879805d048a0ebc1d983ed096a48042de8ddf0a4e2e6c49789af1b1227a2062c01b064a1c2405387630906069c856805f0c9d022e00d800105be14fc02887090ac6134c2de8b9b17322e746808d891b1a364c796808b0182218443c80c512462324133939506a2014c1fb40e990c21d74372879b13de22cc76a897d03ae1f147fd40c58eba136c372879b1b1a2c2c06887c7241e22b444683ef136625ca060c75d1b121b9464181371e061c3ca00408b803600040288709010a3d642bf874d0ffa369401dc01b015200ea042c53f0dca158c16f84d30b7a2e6c6c4879b173a3cb45cc8d8d0f8e43d40428c831daa1c3c68c937d240502162b182df0a7e134c2de8b991b1a1f1c87a8b0b241e1b945cd8d890f362e746c98d011b8622344d88ba5185e21f4042892311924a046dd86810eaa06c49c440858dca1e6c4f788b31daa3c644c281d71a962fa403e913080a30004219801b00022a3c0288085011621cc18f81170d3a158c04a87c711ae24746268c4b189e36246c686e31d0a3cb450d8a1d136226cc4ac8f19018236ec5f792c3134a0e2c71c833b0f361cf46b4878710061df43a540c18036045c3a8924704ee0022045c01b0f4205f2042c0510002134c172808510e61d740458433012b006c18f81170215022e34e85630f8e235c48e8c571896313c6e18d8d1e5a16f450d89d5132d021600d831f08660352028c01b0002158c16f805100c20c9404286f32139021643986e50a7e1a742b187c711ae24746268c4b1b123634371879b07d227ac87a8ec080c321cc372853f09a616f45cd8b9d1b123cb4888940080a3006c0008a8f0e0a0144192817d0ec64d0a028c00105be1b9429f869d0ac6134c2de8b9b17322e746e18d89161636346c9879b00c2216c0288ed511b24e52030c01b0d3a000429f86e50ac60b7c26985bd173636244f78931173a3cb46808c83012a014c6d0405180361b94888869d0f360fa46b289ef10b62c844c28ed515b21f149ca81d917d2394c46b804502a900060308085000205c4543817700360c740b284e08003006c042800b00a215f43c7800102fe09848af869d182a303c1f28edd1b562ae44d889b30116247446c88d711a2192407480891a9601b431d8f7b0be62ba40ec800d188d022e00d805104c21a74000878f02fe457c6058d8913de002c2be83e5136626c46048d8d182a3b743df808500c2207c0609153018a217462f8c6b0ae223644088a1d01c2397c4b3800d08ea022a070c45503ae123c9ba893e8183006c3c7817f04c2457c60a8edd001615f43d182030dfe0e7428e839f1a96087c23a8e5e810b006c030831d022e002c028857d0f1e02140b88a8d02f222ac20783f709aa022443c83b7066e3bb410986f50f761f8460a8c0f181230346c78e97157224446c68f2d07421a2c8408ebd01d604dc457837a810b0184028878f000205fc130915f0f7e1a745468c0b181204346c48d8d0ae223643cd89ef125e36ea030c01b001601442be878f00020bcc0308311010a358c543869d07ca0b8c4d889b3181630546078d011b123b746d58ab913de030448e88d911ae1924074808901c201b473f40c180360c446b18a8700160bcc40f80c101db4e1c8a98b111c81030600d83111ac62a1c00582f30afa030427b80a92116357a060c81f073a217c1cf8aa7025e087a042c01b00c20c44028800b05e615f43c780851156434c6078c09181a3a5c55c8d8d1e5a0304076868b026e00fc08c87bb210222ba08cc01b001601442be806105e61e3c18880851156434c6068f2d01da00fc09b8001181636243cd81670dea425c26a8c83132a25543ce403f807e1afa084d27b2582081464140ed80360304028878f0002002c17980610622021445590d3181636243cd8c091b1a303c74b8c151dba34042be886110f242c437a87bb11d246fc068870f115a2a9c57e8b1301da04244ac856d1ced0426574803f035e3a2a076c8e91b1a46fc371927b224a15b40ee81ad035e22ba068ced51166077c93d40c18036014400582f30f1e018418880851156434c6068f2d181e2ae460a8edd181636242be80010182)) (q (ReplayFast.packedGroup 6 0x56c7a78fb91b962f92028c01b1a420244733913c8087006c00987610e0a1b94000853f033a0b942b1869d01b642b42228f1b2326174c25a811b0d19004e00d80010026010c3c78051022e0c1406788ab0eae04342b0813526c61eec47487e1181630246068d891b1a1b8c796822b023e3afc8df90f512b217cc052879b1b76185c263924703ea21e40d58a031d4e480466040a58f7643d42f98d230eae2a443c7853913b204bc96187c9014a07d209ac01b0ac21e3c17f90d3085630241958d8d0dea1eec08f8134821b006c021801300a20c1406788ab0eae000408b878f02ca067c36c86f50f761f846048d8d021a4a6c42281358f1e1d5c3f08c0d1e5a30246c684d3182e14e409a410d8036010c00080cf0f1e004c028830511561d5c08b81650db21bd43dd87e1182a3b740cf80690aa2088426982ff082e311a067c0010866006c0098051060a045c021800102ca067c067810d05fe2112086c01b0f1e043443987570d3a434c6078c09181a11146d58d8d1e5a280c48e8e3909a6305c79988cb141e04d6296812e821b006c22280a8819f006c028811700260c140b2819f00d2010c34e878f000215442ae85570442134c17f83ab07b2302c60a8c0f1b123b7455c821d043e074c0fc8ee51ade2d8c1298ae715ea190489e4051803600040218a910f1e004c29f82f900a203148698c0b182a30246c48dc31b1a1e6c0678561182e16f4215830b098e280c9b1935f045623a408f91bf0c2d033e00d804300020be43c78013152214fc02880c521a630546e180cf182e16f425a84d11406397486690ac819f006c00981650086000417c878f152214fc02880c521a630347968c0b1b121d5c2a8855d0aae033c09a810d09a21eac72e82112159043601f879b252e04344ca41358036059443c910f1cb9033e02180011522014404585570aba14fc3c782f9002603148698c0b1b121e6c6068f2d18121d5c26980cf1e6600fc641810d9ed61c3c78140cf8036218443c80d1089e2d7c456408b80361142028c04300020be429f878f0d3a10cc028875721a621cc1f28c0b181e30344d889b31b1236ac79692030f36247471c84bb04b9014600d8043000214fc548878f002605940288c17014e38ac8568f4306fe48ea028c01b0026059402180010aa2014418580a71c56442c08382c1059901462ab855d0d3a0be429f878f09a60eac44b83e5181a26c45048f2d2406216c91540438036004c6718043022e014430f848313ee00ac030c01b022e0fda028c0010866006c02181170026338c000816501e2025430f819f11ae1a744398069123a31346278d891e5a0144030801b11ae21cc34e891d18961b8c6278e8500d2111472e8db70eba420405886df2305018600d88730d3a045c00980010aa216ac2ae85570b5e088494b875d1e0638e472f806480a321cc34e88d7123a312c6c68c571b8631346c4800100a2018437185bd0976131c2d84061803621cc34e88d7123a313c7968e8518ae3b746258117002600042a8822109a61d740849081043a38e46624051803621cc34e88d7123a313c7968e851896315c76e81170026000429c80510dc601842228e5c80c3134c3ae9081043a04dc9238e4680a3006c08b85510b4e088494b875d21023e02021c01b0002010c0098ce308661c2421590b08087006c000853f00a21b94009804300c20bc489987090de61a7443988d7123a31346258d231b121b8c1f4879b22223c0c76a8d651e7e2fd41b683711cba036c39440618036010c00981650dca000429f8ce300c21c2485790b1034a134406d90ad0f9a16f402a8ab3059d018600d8043000214fc02886e500261a74030887322661bcc46b891d189a315c6258d891b861b8c2de84bb1e05010e00080130086006c0b28ce30e1242bc0d290ad0f9a01546b54043803600042ab855d0a7e014437280130d3a21cc04591330de6235c48e8c4d1896313c6808d231b1239847428f2d07d21e6c88889ef13d622cc78192971aca3cfc4988989141a3af43198bf500861764454408b8036000429f80510026338c02c84450049014600d801319c602b2009c01b0002158c009878f02fe1efc028808b21a6302c60a8c091b12370c6c680cf021a047c09a80290f3616f418b84c705164d8c4d98617045504d6000856300261efc0bf878f00a2022c8698c091b1a043408f8c0d1e5a1d5c29c852d0b6a04be69886170461047e46f8ed2821b006c009817f0f1e0004028808b21a630546e181170ac604342de84d10011043600d80cf021a014418b9363002605fc3c780010116434c6068f2d1812363460a89ab0eae1efc2b185390a5a0464268887917c608c4923861711ba36ea08cc01b062e045c8838d6902c234d4122911a821b004c0bf878f0002014404590d3181a3cb46048d8d182a370c6058d890eae1efc2b184d3182e0b0c69885390462185c4ab89590e1e0e2c3a78bee819f006c009817f0f1e0004028808b21a630347968c091b1a303c6d58c151b861d5c08b87bf0d3a10cc22288731c7200249239297123a0b0c69888cb0799022e548808b018b006c71b408b8036045c3df817f0f1e158c34e915f1816303c6048d891b563634045831712de406c87a84550a7222ca045c01b0f1e05fc8af8c091b1a303c6d587bf0ac6305c29c901b1b41014600d80130f7e) (ReplayFast.packedGroup 6 0x3f2120c001086603b400980cf04810efe000852d0a72010c3df8563002606741d582ff117630246c68c0f1b5630544d58edd0d3a1e3c48e8a1d143616d442e8869054a26c468c8c471c760aec05c813c81db004c0ce80430756000417f88bb181e36ac74b8c151dba302c6c48d010d3a1e3c29f843307ca27bc88889b3088a03b43dd88d7123a207c08f855105ba158c2ae85ad012a0d6409a870b26ba20f435a8657077e06bc892821f050a0864586804101ee2a821dfce5f083a318c2f3411f9812363460a8dc300260674000804305fe16f450e883b025d03b6009819d0002010c17f878f0d3a0eac29f83e5136622ec6058d89222227bc2198c0f1b5630546e18d231a0201441df80ed141623442de836f023e04bc0728ac681db24741b7886901d90efe00980010086067417f843300a205a429f83ab117630546e18c0b0ac60cbc2de8171066a047c05881b68087010c0fa80131611010e000843300850ef60fe80a900cd010e00980430655006e0b281b7012a39241a691668013006c00443a3803638ca1cec01b10250e6600d84ea871b006c6c24383803633021bdc01b256d0dde00d84b286eb006c4534371803639ba1b7c01b1b410db600d87a286d3006c324402d803600b21b0c01b10a10d7600d866c86b3006c887434580363a32191c01b0645096e00d825a8687006c8334341803633ba031c01b00c50cfe00d88168677006c6b44335803615fa198c01b0b71080e00d8202865b006ca02432b80360e0a194c01b2159067600d819c864f006c59e432580361ba2190c01b11550c7e00d9294863b006c868431b8036367a18cc01b220d0c5e00d93be862b006c9fd4311803644ea187c01b06550c2e00d8a2c8613006c767430780364e4a182c01b22790c0600d86d885fb006c25b42f58036314a177c01b09310bae00d90e085d3006c99342c180360b02170c01b1d6d0b7600d933e85a3006c88542c580364d8a15ec01b26dd0ace00d935e8543006c8b04295803646c2147c01b24210a3600d90aa8517006c84e428980363072143c01b20a509de00d90ae84cb006c80b424d803644ca125c01b212d08f600d90b08123006c04841638036058a0b0c01b02c108c600d8324831b006c0c641678036059a0afc01b02bd08b600d89f6844f006c671422380360c7a046c01b0119044600d81108443006c6bf41178036045a10dc01b1be9023e00d808e814f006c05340a9803602a20cbc01b032d084e00d8f4c8423006c6c0420b80361bca0fec01b0e0907ee00d86ee83eb006c38441f3803624520f6c01b0de9064e00d81928333006c0cc419b8036066a0f4c01b1ab5077e00d830a81ff006c07f41dd803639720e8c01b1ea5072e00d8d208387006c50141b7803636da0d2c01b034906ce00d83288353006c18841a7803625e20d1c01b06c1057600d815c833f006c18b419580360c120c8c01b0639063e00d8d1c8317006c7cc4169803605a20b2c01b02c9062600d8e2a830f006c49341858036353207ec01b01f9060e00d844e82b7006c0ad4159803605620c0c01b031d041e00d8106820b006c082417d803634520bcc01b0329054e00d815282ef006c69a417380362e8a04dc01b013505c600d819e82df006c0d341558036112a089c01b022504d600d81a280cf006c0d440438002111400d804319c605940338db7012a39241a68ce6821b26cc61092c2812b006c6db83c7026a1062033c01b1c6642b41bf80671f31010e00d80010086004c0ce831f012a035408684cf24c20292097c9b1136643e2086c001088a006c46b87c70026067400082e50ac61a740528db70162033c2de8b99173e2c2c6c68dab143a4a6c50d891d270e454c4d9885d162231ac12782b703ae4d9a067c01b1b6e0f1c24c40a58036045c0cf90bd12f1010e00d8013033a000417285630a7e010c22280a511ae033c25c84c502aa043409780b11b6d055646b87c70dca1a7448e8c4d18ae313c6c489ab1d0a27ac90789b316d204f496092c3028317543a9863a827b01fc09dc0731a2d04be25a8001088a04341d983b501620dfc4f640cf8036235c3e386e5000214fc009819d05ca158c34e85bd17362e645ce8b9f1a0236245858d931b5644444f7920f123a454c42e886918be2044810828501ee0fbc03992ae814b006c02180a5000211143798d2100d236dc04d80b1078e033c08f8c4d025e2b1409ac3a519cd04be34e810d1239047e00d8013033a000426286e50a7e1a746918d89222227ac4f789b322562f34631865f0d06175c08dc5d5127d043600d8013033a000426284b90dca14fc34e810d1942362488889eb22a64102086c01b10d22174009819d0002131425c86e50a7e0b942b1869d021a1f1408d912b1366092450b89eb22d6326c0d88b1f04fd046e637881112ce4ea2086c85d000214fc2b18ed3077d033e00d86e5000214fc009819d05ca158c34e85bd17362e745cf8d231b12364c6d5911113d631dc4d990e30e8e385c76b868322a6175c7bd891c814b006c0008013033a1a742b182e50a7e111408390ad1b6e0dfc02888d7014a3ffc2de40a580361f1c37280010a7e158c009819d17362e646808d231b1a014c0a089611439014600d90ad020e36dc69d40438036004c38280010a7e067417285630086014422280a9114e068c2fd813112f2))) (q (q (ReplayFast.packedGroup 6 0x1f146808f2d026e3d6a07ec169005a232456286db19b6186a067c001116e24749948dba817706cc105831100020cb445180c900d205a437280fb005a002c04e88b702e6106472d83a7074a241c2e58a8910e61d74412891d0ba631341658834813b000429e85470026082c0f6809d01733f64546842906ed0276000853d0a8e004c105823f000214f40058547002607b4105878f0daa30246c68c1513563b746058d230f7e03340c880630a8614c445b8cb102d22a3427b85c70aa2010c0eb81d503b2177472f878b18de1a346bd85d52585010e0bf82b70576091405c804302e20a4c03493048087036c109868d007a1764712401383220c440828213036e058c0b740018002004c0ce804305fe0eac06780fd013a133c0b68ad1085630540b28edd1b86095c2de85510176065419080890ae902ee0008013033a0274267804305fe05b45688c151b86095c2de855d19d2303c55c8d8f1dba302c6c4878f08560eac146808909b601b48fc8e5f15d2125c05d8b2f06960e82146c0010026067404e84cf00860bfc0b68ad1182a370c12b85bd0aba33a476e8c0b01fa10ac0b280cf075607cc13380db01ca03dc09a8069043a087c8fc8b6684cf3624680878f0e320a140d681af1cbe2da45d88b11036a1fe42f44257808605b4009819d00020bfc5688c151dba027426780fd019e0eac29f8117032a0c84044821f0356095a0b6c0010026067404e84cf01fa033c02183ab05fe1e3c0f681671d62022445d8c0b182a303c6c48edd1b1e370c55c806d025e14fc8fc84db18ee33a42de855d1cbe2ba46318b2f1aea0d2c4d8842b092e4f5c1d0412f822e0c0204ec0fd019e004c0ce80430756000417f816d013a1eec5688c15181e30246e18ab91b1a04342b088e91d7e16642de91bf225631bc1338069015204bc41d828c825f12e409789670bae1cd431a426784ce0004009819d0086027417f8ad1182a370c0b680cf01fa04342b085bd097213143dd8c091b1a23a48df8b69162212d46078e97181634043c783b3076a0d9c1a7822d070604d40ca81f3224a06b40ff820d115e053c55b4267802606740008043013a0bfc5688c151b8605b406780fd021a15842de84c5097230246c68c0f1d2e302c68087bb0f1e036c08b8329050a00f40d688ae821b04347248241869a062c6f9410d82ca0d6408681b7078e061c72d410d82ca37e401a927c813b033c0f691df019e004c00080ed0ac2067402182ff02da0eac45d8c151b8616f425a831f036e02c426284b91816340407e81ed047a06543c782410f6e04340678013000203b42b0819d00860bfc0b683ab117630546e185bd096a0c7c0548c0b1b1207b43c789e91256248c133809d020109060678013000203b42b0819d00860bfc0b683ab117630546e185bd096a0c7c0db80b1015201a426284b9181236346078ab91816340407e81ed047a06543c7888d237e287420e827f03624b0c4b08735025e175c31a416d819e004c07e819d00860eac00082ff0f1e14fc0b68117032a1584187832103da22ec3dd88e9181630546078c091dba3a5c6c6929b1d7e16644ea8953048201a40db809b04a60a4c0d58cbf043e1dac4d64241832a045c1c1817119ee04c411682550d7a1aec00882930bfa18044238a27035617cc39340fd819e004c0ce80430756000417f878f0ac61efc3f28c15181e302476e8dc31572363407e929b0482133c96485bd1e8602246a5806d211a2044432828d8bfe324a120c04301fa1e3c009819d0756000417f87bf0fca30246c68c0f1d2e30546e189ab0ac6033c14685bd098a0bbc0c1815114563afc474859913660902177c013033a0004021878f07560bfc3df87e5182a370c2b185bd098a12e46048d8d16ae2d7c5b189b307ca1d6c456428d808603f43c78013033a0eac00082ff0f7e1f946048d8d181e3a5c60a89ab0a7214b40b68151145623a42cc82418d7a211c152416d8a7e0bbc1e383c5036e0d4c37040fd80861e3c009819d0756000417f87bf0fca30246c68c0f157230546e18563019e022c0f692c901fa22342de89b3096a12e4262831f16d201a40db80a9162202c4146832f049e38ec08fc1d503b2266a07ec0cf03da477c07e40b7816e1a0a07ec0cf0026022c96480010a7e045c076852d0a7207b4021878f033a0eac17f87bf0fca30246c68c0f157230544d58edd0ac6287407e8069036e02a4058811f188e38ec25c824f16220e2a08fc1d703aa07644cd838a81fb067409a813102c60a8415d834f054a20dc93b40ed83da2aa2067c00101da045c2198445019e006e00d81950745033e021869d002606741d5800105fe22ec6078dab019e235c48e87bb181236346058d890f1e158c50d80fd13de207c08f40fd8026067402183ab00020bfc45d8c091b1a033c46b87bb0ac6286c4d9869d181e36ac48e8a1d10764a6c2228c151dba302c691878f0a720efc2da82a5025238ec10c82690d19033e000869d0086004c0ce83ab05fe22ec21980ed022e302c6c48a930f1e05a407e8195060205c4222808f036e033c7ba89ef0d861b04495927d02da13c425889a681fb000422280ed022e004c0ce80430756000417f88bb181e2ae460a8dc318163624691869d0f1e158c12083e5222216f44d984b9098a0dbc5b48ae915a6454c714868b1ef6175c5638683016e) (ReplayFast.packedGroup 6 0x1e3c00580cd0fc2302c6c48d231a02000445b811102ca16140848a8701d20a1a084c04300ca1eec3c7800b019a1f846068f2d181e2ae46058d891a46302402c8001116e21e4084813701d642040b68f028223010c03287bb0f1e002c06687e1181636246918d01000222dc13081f3035205942c280bf01d3151c4b489ef136604fa032c0cf00c903860fa8dc4819f03a402c40bf860e056411683050222019a02cc00b0086000445b80590f1e1eec06687e11816303c6048d231b123a5c6c680bf04c206a406780e1047227bc49581db09ee239454386e71986269a0edc001116e1e3c4f589b113de010c47487bb117a24c4128892f01f23cfc6dd81db0d7908e6070804300b21eec3c7800b019a1f846078e97017e09840d480cf181236346058d23000222dc2a18ad5150e09441f38239125a21b44d24239808623a400088b70f761e3c3f08c091816348c6078e971b1a150c12883df047246fc6068f2d0c2e285473b89d50ada2634430922884a3010c47487bb0f1e000445b8aeb117217642ea8dbb1072076e2b6814f115d038602180590f761e3c00580cd0fc2303c74b80bf04c206a40678ab9181636246918d01181a302400088b702ca161407089eb13de26c44d9813f19622a1c45e892f1e323cfc0ed80db0719076e7968043000222dc0ed88612102042439441db91661f2441381db170904fe07d82f301ea0a14140868908ea091432b841d04a2121c5868e231cf903862c281650352151c56a838d020a084c0db91d5123e05ba067c1f3015203fc0b7813102ca08b44748033218e1af205fc04300b21eec3c7800b019a1f846078dab000222dc46b8429123a033c4398377008601643dd878f001603343f08c0f1b56000445b88d7123a033c6058d89181a348c214813f2222454c62f89eb136627bc43988690e1634040bf8229032202fc14a80e101b6195c344422981f64084142413f90ba21cc434800b019a1eec3c788b70a62150c1f0837702f62bac3e481d712ca18845c240cf808601643dd878f001603343f08c0f1b56000445b88d7123a302c6c48d231a0204fc4f79111019e0bcc11440cf808601643dd878f001603343f08c0f1b56000445b88d7123a302c6c4813f13de207c8888429181236340c88cb1151a13dc067935c8453207c3c780fb01ea0a1438c8aeb0bd22eb45d78c5f1642408209fc04300b21eec3c7800b019a1f846078dab000222dc46b891d085230246c68c0b1a46151c1ee83e1032232c411c8aeb151a04a427b80cf9076171c2a88e7680b30164032c1f5113d016606780590366002c0b2813f0b0a04ac03281f515163fa40b786e71a0e023c0db825f1cf901963ae8043000222dc46b8873123a31346258c4f1696348c6c48e851e5a4204084868b026e00fc0b68f030f2201949618b3307de397c2d080e707720d241f5416d916e14c40b6412b83fa02a40b740598366002c0218001116e1f1c12b8059040608a4825811f11ae1d74439891d189a312c6278d891cc23a14796908102121a2c09b8f030f22019451383ef01e3051c35d405980b2033c078405980b203c60fa913e80b3095c005804301e2016419140f18086235c00080fb04ae22dc00582db0dca06cc0fe80a901e204ac0b78131034e0044019828d1a02348c6c482850d1a0fa44f788bd08ea17a45d38baf1b7e42dc8ee428d80862f748638f4e84af06cc0058043000222dc2a385310a860c8c101822911ae047c3ae8873123a31346258c4f1a463a147969081021204dc0b6c5dd1cbe1e2c0328728823f07f407883070222069a021c043000210dc08f4163833e07b414482f5020a088208fc11f03da058c0b68043000209840d4816701760c2402b8423242908962ec8d1682db010c0008437023e07b40b6816702c61b94000854701f6010c45b800b019a06a415e82f30fd60f940d2816f09aa302c60a8c0d136226cc03488a31a02348c6c48edd1e5a480c10e80b101ea2bac3fc91f910c608920b6c1630002010c08f843704c1058e08f8001008610dc00080431516108c826411f808603a621d8000818307b407440438086000421280c101d903f60f6892281d3059c05d808f06110306000843f008502ee033816f02c6084a05cc2230416042c196808f0425027616f8563000222dc26985bd17362e746e18d891b263cb407480c08087000405d8013041607b405c80bb002607b40008429000222dc05d801304161e3c04e800b03da1b5460580cd02fe0f944d98c0f157230544d58edd1a462d2c3df8191005a32c40b48a8d09ee02fc07e806902da0e7434784650086047c5b4416d801603340c881d70085038636a8c091b1a30544d58edd0f7e05fc7148a1d107621a48a98b0f18be31ac12780e10b4503f60b4817101b6084c61a837f1fa20ec419b83ea817f06446588a8d09ee490205dc02d0016027400088b701f61b9405d80cd05e60f943f58c35136226cc6058c0d1a02348c6c48f2d0e320a0414288b913de02fc0d7865f178e300422d87d1127e218409b40bb801600040d9820b062202ec38f816702de228c04780c70e061e1416740bb8176033c5458928819f10a400040bb8366082c188802d00160274000913f065a01a4451808f0136032c06480bb0aa203f4191875d05b61b9400080fb116e21cc40e88250baa24740678c4d189e)) (q (ReplayFast.packedGroup 6 0x1d44796889483b7045c1118cd71fa6069c0478170837314ac29b861682db1a4c4ca415982ca392404a82a88233046c439800100b20f542da85b7017a235c018891d189a315c6258d23135639846c686e302b208c408c81c302da04c40b281771e9e09c413786010e5105b646b800100b200c40b882a901b60ca43e3803d143a1ca44ac87951d51056646b8873123a315c4d58edd00021d740ac811704461eb41748e71048a06ac0bb821f00d205c20acc87311ae24740ac86e3189505ae118825a82b3235c439891d189e3cb47428c571dba313469185370a5600043ae84db19ea265409b908112aa459472f8d1718c6039432b87c90d0e175c38e411b800201641ea81fd0152046c81986e1078a252409381351aae054e1a781a6824f044c2fc411b8002016408485370a5602f407487c701aa08c40fe83d50b6a235c018810f0236247439086fb0c2e28746518f2d190626544c787551e45046e0008059021214dc07487c701aa08c40fe803118ae26ac0638131034e0044952410f8152031c0d3815b069e47841d7810b894213fa063c0a9026a0ca41ac91af232502f6000820b012e0ca401e805101b60094118822705b2016405c85370a5600c42da80ab10e61d7405e87210df6245c30b899518e631f46388d011dba363426d9395142e26e46438b7304e62a8204bc1691f92072c6688fd5036e025c40c40bd8002016410580ab0b6a00941188227017214dc295803110e61d7405e891d1896313c6c68e851e5a4e5467a8995026e25548b28e5f1772318c66585d50bae250205ec0250462000402c820b01561d7443983d50b6a089c05c85370a5605a401888c911a202f48b28ae917723dec40d85d7018e348c08580db020e0ca408986870372194c72686190db5042e0e58fd5036e026c40c83c719b62b12063cbbf18e64a5c66540bd890e075c4ac813708c631f41e291a5093902ae1b780658652044c1bf861500dd01660d98a83196100c60008551001a158c018822703ea1602018c5510002003421f80308087027438a4039844e042c1058385065a031c0db40318aa200342a882dd0ac6089c04a8359074500360d990c08003000402c8425001900be4308aa6801b000402c8437008600bc3dd878f0072000402c853d116e043c0e18065023613ec006816503be077440a90cf07660ed41098e3519b60cdc01882f915ae0c9c7f188b103a6302c60a8c0912a234045a58d231b12370c4d4828505020fac4ee8aeb117216f439e81f90e4a02f47a28f3f091e2e0a006c0650236043c021802f0f761e3c01c800100b214f445b817f1162302c60a8c091a4636244d58dc31b1a27ac2de89b3001a02ac6eb88e3091a0aec098814d104e036c07d819f0631046e021802f0f761e3c01c800100b214f445b87570fc2302c6048d231b1236344f589ef117a4a6c87a892f11663464760927b03ce1e2c4134065821e070c02c80010aa20b742b1855d06f6077c032816f023613ec86783b3076a38d466d8031001e3f8c06489511cb6247c4d3411b808600bc3dd878f0072000402c853d116e1d5c3f08c0b18123624781841724f5043e021802f0f761e3c01c800100b214f445b82ff075622c41f28c0b182a303c60689b11366348c6c48dc315723cb44f7810f02a616f4006912b09722da4631812701ce1e2c09e8601210218d4410811a82a7054c00088b700b214f401c8043005e0bfc3c783ab07ca1eec4588c0b181e3a5c60a8edd1a4634044d985510aba282c0ac85ad032a05940b5881500d206dc6238253245d05ae1d5878f116e2bac61a88b90bb2175432b8839022201cc28541598f1e22dc07d8719050a0a0445c8839035e4cda0a9c001116e016429e8039008600bc17f878f07560f944d887bb1162302c6c48c0d1e5a043c4f78c151b8626ac6918d011366158c2de800d225612e46318b6902a6049c07380f90f16053471341278f1e2bac45c811a821f0eac3c78c1709a615749018861116503460b28e5b08323b942568f94813b1574087402f80b2000421b80430002016429e88b700ca07d408f80fb0dca027411881c3051e05bc098816505ba069c0b087c705be0044017803121e64f741248247096a13ec2de8b9b173234046c48a1316160a141f481e103f2422204ec06503ea2c2402c806503ea047c17886e5000203ec02180390a7a22dc3ae84d3013a2074113816501fe05bc034808f036e031c06481270aa216f45cd8b99173a36247428ebd01a1049e0b28e7d1c6a106208fc223010b0a540828213036e05840b740398002016421b8043015201940f98039010a13ec0938fae810b0164042806503e646e201cc001116e016429e80850f1e010c3dd806503e616944588c0b1b1227ac4d98c151b86348c68080a9023e305c2de84b522560ed41d9919318c6054c1098135034e00e41c7864a82a722dc3c789ef01f608a43fc8aea823f000445b80590a7a1e3c02187bb0b4a22c46058d8913d626cc16e85630aba05bc40a82670329021602c8001086e0212088ce4f02a502160fe8059008601940748109022202140b54111815207f41188763051e04ac3288033034d0426111811e81d3089c0b2812a819f02a425a80cf09a6049c1ba40cf83fa08c43b1828f17fa04aa032c001087e0166032805908460002032c065019e09840d480430f76) (q (ReplayFast.packedGroup 6 0x5fc7798c151dba302c68080cd0ad215bc0788ae916b60552078c4cd035e0864151827e80b3000408e802505221efc005817f1de630347968c091b1a303c74b8c151dba03340789395143a286c02c895512b2143c08b81911c3615346688fd508ca13342378471171220643478219043e265c5da8cdb03aa01a443983250c1e05c40988f4e823b235c0b981690d1e435c274811c80b30094078800105221efc005817f1de630347968c091b1a303c74b8c151dba03349ca8a1d143625544ac850f00b205540678b5716b22d745b18bb5099a11bc23891fd0432265c09e81d510ce183c62e8bf081e3009400082910f7e002c0bf8ef3181a3cb46078e97182a3b7406685510ad215bc0b98127022e064470d85c70a9a33447ea84cd08de11c45c488190432265c5da883720d2076415681d510e603c47e441739192235c0b986d7121205a472681b70652435c66891851031049e0128001052215bc2b487bf001605fc7798c0d1e5a303c74b8c151dba033402c80cf024e055209dc2ad03aa03c2093c56f0ad22d5c5ac8b5d16c62ed4266846f08e247f410c8997027a076415681d510b603c63078f4e80b305a486b815522ce2d5c0db8b6307e218742328992804b00040188025000210fc02c40cf8cae03c205ec2270b2100960008025006307d45a04025800200940ed88d714f6067405e805900620f540ac87c705ca033c09d8239024e12e426282250e421bec48d8209194632941398e851d2e09245748b69154e04f42ff86370cea1ad2104c6fb11ae1f1c11c8001143a286c13485ff1f6a092410482b716462c9c6808e970d6a19f433c8280841308240ff82050c722efc5de8d011cc20bb413f42698df61c8425f8aa7027a31ac5748967049207649609213056d089646b800102b21f1c11c819d044a24746268c571896313c6808d23135639846c68e85143a286c13485ff12c21ad435e814d051a34fc124827f0cf609ea134c7c704d209244db82b703b20824102828284d3397c5b48c6f027a4b044b34225896a235c0ac87c704720674434885d04f2254c6e0873d044a286c6508273049209ba112c85d10d208944b38c6516c626dc5f8422590ba21a446b87c7047217f40ec82690a0e09244db86e1056e4e1c0348b271d2e2ae40e28635029a0892134c1d90bfa08e45748b69154e04f432a86b517ba2f946808edd1356085c15d82b7035a09b413482a5829a4d3a13cc7c70472000450e8ca11946348c0f3827304920a341374273995226ac6508d01056e07fc13f827b0f2a03dc76c426f95d22d1455383bb0caa224a0f3c5fd0e8e07645c2412785ca1f1c46b85bd17362e645ce8b9f1a0239846c68d931d0a36ac50e8a1b0f8e235c11c8127123a079c13785ff0d6a1af433e8679029a34fc142426f91ae1f1c11c84bf027a31dc5f741e7a582258409e84be824f1f1c46b886910ba079c63b8519029a049c26d821d03b2344a093c72d0c4a026435a40cf8002076c02c803103fa02a40678375206616f42fd86e117320f1473089490d7a049c098813483b7082c0288096804b09040ed826f004a00040ac87c711ae02f402c803105be08e41398279051f16f425a8399020e37b2146cb6908b62fbc64385d50f2a420c34142798f8e0b7c46b823904e621cc0008b9b17322e7c6808b0b1b1a1b8c6d58f1f143a286c48e89590e421bec3e88aa7190e26e476b845704921e5445a8e7504fd09ce43988d709a61d742de816d173a2e7c4aa8d931d0a36ac26d9081123a09c668b84be84df009400081590f8e235c05e8059006203540fe80a90212033c16c82310b7a043c5cd8b99173e34045858d8d1b564e5478f8a1d143624744ac87210df61f445538c871372115c1248177061a02ae06d813480cb02a403281ca804b000402c802505b200c405e820b02d6134c2de8b9f1b562e747968e851732089c05c816907aa02ac439875d1906265467a813712aa097c48e88c911962814137826b0a0e09242318b6d1c6a4a3a137c935126e0d7a135c95516d2185c5dc85d71995097e37d825b897e095e5dc85f3199509468b381b6824b072419d411b8f8e312c73090830d75046616f82f101a748cc19481dc817b02f40008059006216dc2da83d50236056408c819d027614ac29b80d30e421bec09242398cae483c0a3863e845304f48718b05157242043458d16824b29ec3cf8fdf1a8227f440c8837154e271c0928ae88277067408b82230f5a0294738809b039d034e3e388d70a5614dc069891d189a315c6258c4f1a463b744d58e611b1a3a149078a1d02761cb43a9823910160a9411482ba847314dc29587c70472203c4a74239854a1a7c114c2b7029a09c4137872882771f1c84084db1a2e45940eb89650471034e29b852b0f8e235c000886910ba034c50e8a1b054a08a409d823984722c8c5928d231b26087410c807304f209d4394423985760adc0a6827104d609bc39482191dba2f62114c72d0c5618943a987af0d6a2f745f28d2313561a1c13782b6827714dc29587c70bfa25948b2845b190e420c35a8be51dba26ac26d821d241e04ea069c85d10d232a46528edd13563a5c90781e721c631dc312874701a5079e314813d0d6a19549c34119817a000402c83d502b21f1c08d85b511ae00c443981190e421bec0ed8537037228740b68ca30e8a) (ReplayFast.packedGroup 6 0x44740428a7d182a303c6048c0d0e163b7474b8dab1b1a3cb448e886710b602c43c48153001615442b4856f0b8e12d4094811d0caa1ad435d82ad029a086478e8c38823b00045538d6519124d62058c025000e1bdc03d88d702fe002c88e8c0f1b5624743df8e97019e01640c880850e1602a46048d8d182a26ac0008cb114fa03340588a1d14364e544c0811d01b603e40b8813102ee145c713411d90b6219c0bf911d182a3b746058d230dee30d434689dd01322c842f187230276345a058c00100b206446588a7d004a001c37b807b11ae05fc005911d181e36ac48e88670f7e3a5c06780850e1602a46048d8d182a3b7406685510ad2171c25a80b101b603e40b881310d763d3c32a9131023a0a6c10f40b1800201640c885510b8e12d42b78569004a001c03d8cb114fa021438580b10dee235c0bf800b223a303c6d5891d10b6219c3df8e97019e30246c68c151dba302c6918b4b019a1a344ee811d202a0fac19e8473109e04ee0ea821881631bdc46b817f001644746078dab123a216c4338c0d1e5a30246c68e97182a3b7406687bf01621e2409d8153a72a1ebc76b8bb716f904ee00585510ad215bc2e384b5025211bc10c81d9055a1ebc35d41298002397c5e040b182fe1bdc00580cd07c2235c88e8c0f1b56247442d88671812363474b8c151dba302c69187bf000230d44ee8b21154e2ee464480b11436143c84140b19912002c46b80010aa215a42b785c715d2420c25a846f142a08644ab813a80f7001c21f80250f7e05fc02c80070dee000400580cd005a064465887e914fa305460788731dba36ac55c868b123a232446588d1024e01a40db9183281202c42ea85d7229e34645738d1703aa085c03d8c46824f06440b4817104260dfc4848c7f0d1d0166003800100ca016446b80250f1a001c07d86f7000205fc21f915f001603346058c0f181230d46808d231b56363432a8d73008e1a3448e88210466047646b861710b639dc408856f1cbd0166003800100b2019621f829080b300943c6800701f61bdc000817f087e457c00580cd005a302c6078c0d1a02348c6d58f2d1ae62b1c023805909ee29f42e486f7087e002c066878d02fe457c6078dab181a3cb407d8c0b1a0235cc6918ac7008e0164000820680b321cc48e813704b9011e07d8696800f00940038059022e011c6688fd51032336c032870b023a023c7e9411d875e054c09a4065800e016408b8241015212ba023ccd11faa206466d824102d23f240238e79078a1b8202cc12700b20094003819d0756000400d82ff0f1a1fac60a8dc30ac60cbc04b870b0152019412086e10b7a0f1425a89490766464c66d83292495025e125829502c20ca2032c007033a0094000801b065e02a412086e1078a01940b881531ab101960038001003614dc295805911ae00940ce83ab05fe1e343f58c091b1a1eec2b18a1b143a303c74b80cf1b56305476e8c0b1a46036c194803d232612d48718065123a1f54390893b1a2e00640d686850432420c0eb93e080cb1fac6058d231076246c61a868d0caa04a202cc00700b2014602891d080b30144012819d0002006c1978317008f06dc1e381691f92340c8b3401b89ee0bdc0d0868e800f011c08b801b004a011c00081171faa334440c8cdb000e016404b817f0ac6002488e80651b99025e08b81c3033e0c4c19d4065808e001c08b80090ac600940bf800100b21eec46b8fd519a2206466d8a950756447460a8c091dba363450d8e77135e256408a821f00d214bc1d74059822e3f54668881919b62a540b480971f9207ec73c8873078e06dc18b8195033e1efc8754047800e00940328059024e0be43c687bb0fce30246c68c0f1b5630546e189ab11ae158c60b8e7721ea4e542de89591302131c48e87210df612fc30b8afb049238ec15c804703d5016603280250f1a001c17c800102d2056402c90d3182a370c08e85bd182e0f5425a81c3185649f208ec025000e0be43c6805921a630347968c0f1b56305476e887302b205a41128a11023a3ccc0e14225800e155c2ae8873004a1d5c000891d0b5a0f5439086fb19ea265494b82af12a625547b58463097e11d41be820995f63a2a0acc065004a1e3400382f90ac6457c60b8c151b860a3a032c065024f09040ac411d919228446338f3306520622032c0070a6e14ac012878d05f200043df856322be302c6078c091a463a5c6c6806511ae033c73b90f5272a286c4ac91651cbe2ee464690830d6a2df43008d170bb203dc3424065981236346078ab91b56001c2b180250f7e05a402c875710e6019446488cb023a27d41948cd11faa206466d8e79078e0f140079201069e140a08ec757181a3cb46078ab909a604dc7998c8304d501964399395143a256448e86fb04d501660fd8064800f001c08b819119a23f5440c8cdb00b2341c2e38ef10a0501668cc81532339001e02c8001023a009414887bf001605fc7798c091b1a303c55c8e97182a26ac6058d010f1a049c9ca8a1d12aa05cc067800704920adc5f0827e800f009400082910f7e0474005817f1de6303c74b8c0b1a022ae402c8c091b1a049c9ca8a1d12aa05cc06789590f1a305476e80cd000e2d5c0aa400796c613340d78219050a075407b800682e71e340bf800b019a00b4439825f1c51049e012878d00b2000414887bf0016))))) (q (q (q (ReplayFast.packedGroup 6 0xb943f48c151dba26ac2698dc30b7a00d46048d8d181e3a5c0009285143625642878e1b022a11c410f8c070c520ce402cc1ed1fed00d617280d909b6016401a852b0a6e458a08dc001016200c2076c0010162001c0018361015207cc6e2892314fe232498e80ed0076042c033c117033e019a085c15102fe15c4000878d0fce30546078c0913563a5c6c68a2b257e1a8435e9395250a286c24d804d03d646ac841403b81520c7c16282370075009618f810b004903b600080b1000e086c0f98dc514fe05fc491931d119202a41b080030ae23bcc60a8c0f181226ac6e18e971b1a03642de9395250a3c7c4ac80ed022e335c02d8cd11316226469440ed865e459419a8bb902a2183c35e40b1800e01ee219800280df08c4105828a80b30514906402581520ebc1a782a100de04d4009c6150651001e000800700f62a0407040078002001c00984f714fa0992009c003000e080c009820b0f7e23640bf800b019a1fa46048d8d250a15c460a89ab01b2303c55c8dab157e00b411f895512b221cc345891d0e421bec25f805b1022345c1db8aaf00b1001e0018429000e1efc00188d900160b6c06687e9181236349428c0f1d2e305455f89ab000200941b481510d423d3c423883e804b00040128a7d09ee002c00380cd016103660a5921e8163000c3df88d905b61fa46048d8d250a254c809405f800a25ca02cc14506f2101a01ac2db27d5009600387bf0006236400582db019a1fa46048d8d250a303c74b8c15157e26ac0008955004a0544350883f1e9d009600387bf0006236400582db019a1fa46048d8d250a25542b89395181e2ae40b94007800610a40008a830366002c16d800311b215c409084d706460c743e38151096a341c11c8507000e21cc3ae822902da322c4aa84bf123a312c08d8db8800f25240fe80a9077a04ac194811300be262a001c001004a001c03d83d50162059472480d903be000c18d82cc8007001c058816501b2070c0ef816f03e60004012807b07aa00d440a8e4900b21eec3c6853b05f21f9c6058c151a02370c140824505a63b940e981f10ee2118c3bd850701da000c2ae84bb0b7903b653c8dcf1c41000e3c687bb0fce302c68082850356348c4ee8281181a3cb460481df0eae49ec3b493d50486000c32b84b508fe26640de8e4a81b30004003802500f60f540588e4902ca01643dd83ab05fe1fa46048d8d01b20654042812301da3a7c464891f143626bc99040ed80f60f547248165024610640ca8085006a07446828cb5123e0e2416987a70ef627ec6e780ed045d048e0ca8e4902ca38d423182551d3903b6724816509fe38d425181d108323b94682838881b30094000800700f60bfc02c87bb07561fa46048d8d182a370c1ea80b1006a1e3429d80d90b7a305c25a8a7902a6248206cc2ff0f760eac3f48c0b1a461e3407d89dd0a7634041408047181e3a5c000855d0aae02745b48b11036a03641b085d71022238c2ff86b50cae107206cc2ff0f760eac3f48c0b1a021e34023809d01f614ec38c8c0d1e5a00042698bc0806b39240b2927d01da11740db841924ba00d2058c0d9024602c427d81768163001c06c8123033e02140f98001004a01ec2b1817f00b21eec3ab87e9182a370c05881870b7902c60128059000e0364091819f010a07cc058800100f6056c0c3c4b502ed056e29485350f76158c0bf87570fd230246c690f5181a3cb46058d230002056c3c387890252256450c8991135e45120bbc19f05fa433c109833a82b70f841f187c9104e078c93d4153919232d450e89531a19048e003800102460164012817f223a30246c6807b0ac6001c0008a79004a01643dd8fef119232d450d89430729048e02c802502fe44746068f2d1812363460a8dc31dba302c69180d901620004003807b0ac61eec87a84d30b7a14d429483e107c6048c3c4815282470eac0bf800102522f040eb8af1188e048c10c41539b1a277409c892303e6209c3e481d524f504e64648cb5143a206c30b40d981620004012800700f6158c0bf80590f761e3407d853b0fce302c60a8c091a022d2c69189ab1b8636346b9828501c616f4234813901b2375c2478e7711923fba06cc53b01f60a1423489dd21ea12ec72f8ae910222d143bf83c301b20faa09cc53b01f60a1423480f509720a9495240b180020094003807b0162045c10a40b18002001c012807b07aa02c4076c10702b60f1c1c0908505f639e2058c025000e01643dd800100f6158c0bf878d0fce30544d5920f01da02c46e1813902ee0094000800701da01643dd807b0ac605fc3c687e7182a26ac90780b102a61d5c6068f2d0002001c076802500f6060c2da8b57132a25641734177800e000401280590f7601ec2b1817f0f1a1f9c60a89ab241e03b405881531812363487a8dc310da05dc2de818313022d5c73b88dd17e105de000800701da009402c87bb00f6158c0bf878d0fce30544d5920f0162054c4368c091b1a05645ab818282c337b40838bec82b31eec87a82e717e2256446e8e7682a7070c0f98923196a00d47be832881db3fbc0c38cb5036e3952058c32f012e07cc1d5817f0f1a1f9c60a8edd09a600a4295818321c604f45ae407b84c201960d491fa80b303b4003c001000e0194003843f00f6235c01287bf02fe016400386f70002002c06681911962) (ReplayFast.packedGroup 6 0x10e021801c817f045c5008e7125da0fda05ec7510f2a20044cb4031800200c4051c003088a0072032c6fb0145013660891fd12810076000801d00ca2a0413081a9009a0994279901108f60d5a026c01d00ca098400580cd000613543c682f3017a21e404490d3182a303c6068edd15723cb46238c110c724a5c09b804d1c8d02f6032800115020312032c06500f710ec001406580020194540801d04c206a42e884f30b0a10148084065800600048c8800b0002019403d80cd000621d426a842f02fe1efc779893d182a303c606895512ae3b7474b8dab15723cb44cb80bd011201b410f847518a102f6005800100f6033408b819100060da446b891d0e4212fc7488bb9060a2df40b887af02621c9435e821f00e2183a03dc11703222a0c00687ad220a0992032c0030002464400188750016135400e80cd05e61e343f58c0d1e5a265c6418c0f1572305476e800100ca022403691f918223c8a032c01d0f7e000c43a800b09aa0334179878d0fd63034796899512aa04dc4cb8c83181e36ac74b8c0b1a0200041b488d7123a1c8425f8bb916fa19f43d78719126e267c1248006809708a45b4401d8002003454181b30ba2002c001849f1e761402003cdad0a95000e000804b000e019400180bf0002012c003806500061094000804b000e0194001801d017a29e404582f90f761e343f38c091b1a08ac4a98ebf182a370c76e8c0b1a4615840ce8361004e3fbc6e2807b0b7a12d4809407b833a0eac4d7895305f21e3429589fd0ed637043b884b509ca33dc13180c1033605e41fa83f71132146c1e5834f07f20b5c007883703a600f410c82750362209c442807a8183084428d83f501b60ca40c0803d059e074c10c81b100f6203c4428826817b07d405e401d80060004025800700ca007405fc425004902c625a8e88813306540f980be806706540604025832a01941ea811719ae08b41bd8171036e094c872401d80060004025800700ca1094000804b000e019404c82f90f1a0f540018561004a070c0ef82b3058a0c8447490d3181630546078c091a02348c6e18e971b1a08ac75f8959006616f4263801d0a0e145c231827f03e201660d58184803b397c5b48ae9191a2c4484186bb026205240a7837b1bba036c00e40338a5614dc72f8ae9191a420c35d81310292053c1bd8ddd01b6176434240258002012c003806501320be43c680030ac2134c1d580250f7600a43f28c1518123b746c6822b12b2255c8b28afb1d1606c45f7402581320eac000804b000e019426982f90f1a0f540018561011602c43db802521a6306460a8c0d0a5614dc76e8f2d006625648b2812915f6042a019c3d5004a0eac2698991125601640808cd1006617d2012c1ed01520092058c04b0162232407e40b181320eac000804b000e019417c878d0fca30347968c091b1a305476e80030ac200a429b852b09a628744ac895722ca397c57d8e8b03622f0204cc0010062012e00380030002012c21980ec80f726e42ef93e08097000c21480030162000c219807b000e00040d4823d01861c2c054804b0127045c027c17119ae08b2025c04b000e000406183ab00f60bcc20f8c091b1a303c74b8c0b1a021eec0d4823d0e16000c46c8a1b1cee25544ab804f0e421bec25f87d11772321c5be9083013219f42878718809f01ec003800101861eec20f8c091b1a000c46c8a1b181634043c681a9047a1c2c054804f0a0e143c28b8d070502036c1c1404f80f6107c6078dab0006236448e88671812363473b895512b23a5c60a8abf000e08f438580a90f76024c0b881310d76238435e804f1021024e20f8c091b1a303c6d58c0b1a46036c1948c35007a1954049404b800e000406183ab00f60bcc20f8c091b1a303c6d58e97182a3b743dd81a9000623642a8856d0ace0ff42e388e1096a012c48e886710b62c8408e8afb0e26042e0d88e8a8097001c00080c3075601ec179841f181a3cb460a8edd1236012a049c7bb123a1a34433885b109e178c08e407b8126001c000807b01db06a453e8ad48127000c04980b18866002a049c0030852000c219800702ce06a4049811702e206dc04d8253052637cc0e74093805a21cc3ae800702ce06a4125812100062364179878d0fd638a460a8c0f1812303476e8ab91b1a3cb402580930f6e02c425a85c720220d346f98199076902c637d872110e6265472589550baa12fc5dc8cca81271bec439875d143a25544ab825a809704dc37d8721000e06a400185510ace171c25a8c83132a255430b84bf035e0822003c003000e10940588007000615c400080ed01260674018817f0f7e1d5c3f48c15181e30244d58abf1d2e3634085805b033e0edc16288e902a20c0c9918a2b019e166475f84070a2e093c24d804b15ed042e00080b1012600c43df819d000e000c08a88e90215045605881ed23be024c0ce8001016200c43df817f01da1d5c3f48c091b1a000c94289590ae2286c9ca8c151b86302c69181c3000e016418f881b096a48042de85070a6e06e4442828c812703b400080b1000e000c172811b0f7e0eac3f48c15181e30244d58e971b1a045453c808b004e0bac0a893231456166475f86bd0a2e024a08ac00705ca046c3df80ed07561fa460a8dc313563b7405880030ae2134c2de8035022e334408a88e900b104562b887bf0756)) (q (ReplayFast.packedGroup 6 0x254c3c18d8280bb017407040ed800207d469940cd8eba0b9452a853f0dca3c542de80c1173a03dc0728d931d690176001844501c2000c219805d01c1030616f84d30eba16f45cd8b9d1a02348c6c98f2d0086017c085899480bb000c21f869d000629540608873123a313c7968e8518ae370c76e8c4d1b12348c066820b0096002608b800900ba0b94076405d822e088c092805c81db295434e8873123a315c6e182c3189e3cb49238e851896398476e8c4d1a461d748408e390d1626544cb8d3101da04042de89e1021d04065748ddd028e0402087c1d712be257410c87af1bb61a0a085c82712b61ca2076c55b25062da46ee81c1019e071c158821880971a740018a5510e624746278e851896398462b8dc313563b746268d891a46340429f86e505be0fa44f789eb1262012c11880ed0b7a12ec0858249008609fc07b80e51cd21f0c73a410b92621b9472f8c8d01aa036c18c81310203071477f40ed85be15542ad92831cbe323406a80db01ee039418c90891bba04c413f860105561af206ac00100ca26ea025ca550d3a14fc37289ef12620b7c43984d30eba16f4161805f0d16156c02540cd800221cc34e8a55023e05ac29f86e505be134c3ae89eb0b7a0b0c02f8e390d1626bc2a8855b1a9e012e02580e5059103060018f4301820004001843308f903060fe8003016a014e21f8003018208c4269869d03fa047c16f86e50a7e02a452a8013018624746268c57189631546808d231b12370c73089ef0f3627ac2de82c31262156c02987c31dfd014e0008e5f191a014c09a81310d7619544dd40538dca036c029817b12b61d240ec86070e75030e054810f069a31fc0c590190269004e00080a903fa07a400981ca8183000c21f80d4816b0004699409d800240ea03dc42f001900ae000912c803b00048bf4003800229dc00180e0801b000491b4003800610bc0008a77036648da001c00114ee06cc2e640018006000451d8a4f148e292c1308342800700040068a4d0005003600e807b016a0074006842f005501ee0008a3b00f500360008a3b001a01ee51f80e08057000451d802b149a0382015c323003b0004522800383ea3e9a000c001003a00ac00188c911ae3fba024c5fd0e7e18e2001c049005603043dd80c3003a000c0008437088a10ac1ea819d14f20eac17f8f5f0fd230246c68a1b135e0c2c97f89f88093030c2ab855d0ac200ac06087bb00f600740018001086e11142d985ad033a0d8453c83ab0112009c3f480a3013a2da45748c15181e2bec0e08b2f1dba363c74b8ab90c82087424b84db18ee0d2c1d088651242204446486550d3e1ad4024908680f7030c00e800300f603040bf802b0f8e030c2b1801d0006000488e8437088a10ac1ea8c0914f236347af830b103224844a188c9213227e2060c001003a29ec07080c10187000400e8a7d0686000c0618261085e030c13080030876030c00e80010056098446b87c702fe002c06687e9181236340768a1b135e03f653e8e1113fa1a3c81583c51af103b6000801d14fa412401580c304c2000c2a8902b08be0f141859085031a4602061c001003a0034001842f016b29f4070400d836629f4823800c81471fa4743806c80f710dc0ce402b8056000c00e8001088a29e4045405b8a6e0a7a021c2df0a563582015c01d00060af421d802b003a0af400580010086033400188770016000400e8a7d06861efc0bf9027011210bc792828718163054607878d1a023b744d58ab91a9647e4345863b0baa016c25a85c90aa24a940248edb056e07fc051827c80b7000c005808910ee000400e8a7d068605fc7928c0f157218ec2ea806d0d1610bc1438c151dba47e46a58c091b1a36ac6058d231a021e343df8c47043e07640ea87b100b601ec14080a381ca3b6203dc01d0002001c13a850f0fae1d6c95d8d7a80b7002c0bf8c4703b246d2021ca7d0366082c18e8cbd201232ca015c01d057a01ec1b4401d80060074215802a806304c40b8402b8056000c0218879003a1344018875705f21e348698c0d1e5a26544ac9297132e303c55c8e97182a370c6058d231a02030c02d81df014610dc16287bb0a0a02d42de916517de1754499863b037201a432a818901b61a1205ac95512b216a450880ed126e11d449a827f050a1a7c05a80f7022103b62ab845b16d22c347de8bee80b7010c076802b818606540518165003a000c000843707aa32bc09783f700b639240b8802b07260d8c1ad8ed1123e3bba076c031003a0bfc001808910f21d5c26880010f1a434c7998c15181e30344ab8edd15723cb460891fd00da055a021c0c302ca028c0f98043014e077c0b74043814600c41d5801d03e6169406180990f1a1fac6048d8d181e3a5c0b288ed0f76010c87a8c170a5614dc49188c9196a04e473b881b0caa255c0ac8bb316f9010e01883ab003a07cc2d280c301321e343f58c0d1e5a305476e800309a215742ab85a901da320c0558b6300862bd408540ab982a3b746058d01035e47f41428069015503b600e85570aba00c41d581f30b4a030c04c878d0fd630347968c151dba000c268839f182247f409440c381da00c400e80030146020403a800101861e1c21b8caf1fda2802076c0310f1a030e018801d0006028c03a817f09a20004062875710f2434c6068f2d13e6265a060c4450005) (q (ReplayFast.packedGroup 6 0x216c0098aa7029a01140e6401d800600043c7817f0756001400e80770abe10cc7d68a6d01160cc40f9818f02a2305460789ab1d2e2ae406c910d11c2248403fc00300020eac4648e010d7a033c40d86df0bfe346443d813d0c7501de00081911ea10076002807f003a000c0bf83ab14b614fc2af817d1816305468089ab1b8610cc2de81ed0662131425c815101b24afc5b4910d002601da03fc005021210cc00ec001000613dc53880df003a269c24083b50ed602a200ec00109ee29c44b6896b0b761a441a68582801b045c02983f6800b014c0c583f68007000400181f52399000e001800b08660012004d20102ed0016001800b087e000c00584450006070c029823102d6058490084ef078a043c0c08d56800700040028227000629dc00e40038866000400287d3044e165c0b282d50006232474f84ad261500160008003000a088c0048a77001a236c3e7820b21a9002622284330011005e00b834880f7070407c878b038e04ea004c009000b0004002807f036629dc03d407f888a001202ec1690dae30b474f832910ae072c30d8304802703dc09940058002000c4648005002629dc1b840138866001421f8001000623240b482412241004648486d7065206dc0e540058002000c46d8005087e0042002c0010006236c002801183661482002c001000a0044534800311b6014c46483d51a8644840d3809b022603fc1d884ff094a1f2c1994011800200142698a5f0006236c46982db0d3a1b9429f801303fa030c008892d0f3634ac64d8c950e921d546e18f2d0b7a263c2ad91ca8023004c054853f0dca1a742698a5f11b6234c46682db19923a545d28baf19122cb400892830b7a2e6c5cc8d011a46362458583e913d6017402180d480bb036c07b81350bd204c434186a72549004629f86e509a6119449881af018e27bc0d38c9b00220d1c23b40138a7e1b9434e84d314be21cc3ae8d2b125a24c46648e952506033406080e502790016000801314de001400180b911b611141434013800229bc00280030172236c1438009844610fc02980a4800b041c0008a6f000623240028371088a00045378003119200141b88433000229bc00188c906e210fc0ed4005800229bc00188db000a11140d9800c800b000400188db14de001469384f7067d001621f80010f96000400188db002614fc52c88d3119a1b9434e8a6f12320024002800111920b6c372853f021601cc03f805d0b7a15445778333135e254c4f58c97192a27c406985f30d061a8c51387530c650176000807300fe1b945cd8b9d1a46362441389ef13d603944d7813d1bba343c68c89531272034c76b400580e601fc16d84c5097216b410682051db6001413f813d162a2c6c68c8b0b13e2175c15b86a70d050026000805d0006236c009853f14b2234c46686e50d3a29bc48c8115096a47945df8008822b14fc52c88d3119a1b9434e82db1192042c004c0012582050437282db001217cc31b86a30d5a1ac43418bd913e22c7c4d58c97040223f44f5405d8002000c46d805314de232402e800119ee26742c689cb1461042e0008bbf178a36246e189eb1bde16f2004d2c10505000e0048003065504260008fac817300041058a6f044640fa001c003088a02e2083c0011dbd0406000890508a502e60008009017207d47d640b9800610cc05c40e1800202b467b858d078a270429387771f6d02e6001843f0171029612880a48173014c0c580090172497a069c7c303cd001600280e5050a2d4c41340b980a60942056c05300bb09441da405380020d3c1a8834d034e242c8904021831a0d62009c00114de1d841ba80a9002637e46a140138002004c3e58001015207f43ff8775071e2bbc1d789051ff9005e00b8021043d0026000800300ba29cc222800100ba29cc00184330011012e0e1837b05aa0b4c01cc10705810026000805d14e6012c4398a3b14d21a7448e8c4f1e5a3a1462b8edd189a348c00487d3044e000c2cb8165020200e416980d309a61d74840899500a6045c037c253036e0e8a029c0010b2e00e4069875d09a61f4c113816505aa074c37281190216087406d80690745012e0008009044e01745398003087e02b2004c00100ba29cc0018433000201745398003088a000402e8a73000610fc000804b0172042402e8a7314d20024001404b80020174539800308660004001805d14d21b94539869d1476014c439891d189a313c6918e85087e111402587cf041605a40f4890f0dba01bc2fd86530eba18e4344806901b6072a029c001000601745348a7300a6000402e80e114e5044600081650b2e06dc1d18213022e0dfc8ea8419120a0f5a074c4d105e21d74701405d80ba1e7c0744105810a04140d3818122b104160008319020a084c1bf84191d3e24148bd83d6821f00046a1817106520dfc8e040ff834e0d3c80c40ed8002350c07681a7069e0ed41d78e3509fd03b61ac817081d300040df405d80060174070842b01d90386222800280bb000402e87d3044e03840fa897b100e20140748111000203fc4bd87770ede0b840e1810f02dd044600087d3044e165c0b2922681d3089c0fa80ff025602a4074815f021f08d411640e1800610fc0704101887e000a070c69d00ba089c0018a55015a21cc48e8c4f1e5a10cc00082270fa629542cb816501a60b4c269875d132a) (ReplayFast.packedGroup 6 0x1c21780030002006c00382610f1e295c0bf83ab0fd600d41b68a71013a303c6d5869d1a4e011448e806109da0d14659406180023f2a022c0030f7a01dc3c7826114ae05fc1d587eb181e3a5c60a8edd18163624691869d10d60114038806118c212246648655019e0e7c0778683043e14cc4da872323f235d2038c00302fe0eac038940280c3000c34e8a570f1e05fc1d580610026195c61a406180061e3c52b817f07561fac60a8edd1816348c68080131a2e019471f807d1dea1472022c00114e2493a01ac003000201dc538869d0f1e0eac43b80890fee10bc4648d27003a05a43af8e5a803b303c55c806d10ee141445280131991006e001800702fe296c2678011003a01d41ec8c151b860b0c00d80c5000605fc1ec8c0d1e5a303c55c8c151dba0eac04488791a96087c923868b01d6376200dc003099e05fc52d83d9182a370c1618edd181634043c783ab0a7e305c0788f430ab603a402f8b6903b2006a00ec0010006004400384cf14b61e3c0bf83ab25923eb404581f3004e063c3de80891816305460780a31a02348c76e8dc31572352c10f821d05862da40ec81d51cbe2ba40e0801b206218ec4328aa7115a1954341401b80061e3c0bf853f002647b2008c445000f000c000817f0756004400e8261005629ac0c8878d003600d452e87eb1816303c6068d0115723cb4022802d10e61a2c03084ab01b60ca40cd818d007a02ac0598d17028a091c04f82810aca15ac00340b380061c8401a887314ba0eac25f80b3132a02e64ad80c0816700040158a6b006a12ac0cb80b8813f000c390878d02fe0eac52e87eb181e2ae4439868b181a3cb460a89ab1816340488680b30182130476d809e8183000c4398a5d132a265c4238f230baa335205cc001096a2aec1da40b38006000437d872110e6297425f8aa7016502ae0018c0d1e5a1e341d584cd240e02aa030c0030002004400e803504c201140168873005606443c6817f075629743f58c0d1e5a303c55c8dab182a26ac00d8a6b123a232446a88cf08020ffc14b80c30b9201a41b940458006000400e8011005606443c6826102fe0eac01a8a5d0fd630347968c0f1d2e305476e801b14d605443de88db0d7a23840678061018215442e484b51a0e44544e0804513f224ac4cb89910e6a02e2060c00302fe00741308011005606443c680350036236c3de83ab14ba1fac6078e9702a21af406780610d76238460a89ab257e36ac76e8c0b1a46340488680d9057634fc05c891d0e4219f47368285169e211c102893c8173219c42d8e6c80c3000c1d58a5d0fd6303c55c88730bfe1804714868b04e100d6000801b14d627142c18945069a0e5a00dc0010a46006a00ec011003a018401a81170866029600080f2806b000400e8011006a01fe219806394ce022a01ac00300021e3403084d314c200742af801102fe0eac3de911d0866305c60a8e0703e63b744d5803480c300040308011003a2994219808a80c30004008801d00c2045c219863c80c3000c00087bd003a0544008855f02fe0eac3c68f91182a303c4d58e971572036488688e10866381c0f9807f1fdd007602980610002000c00880e1065e025c00e80630e1605a448783d52241018e0008cc6803b02a412080ec8023000c0bf83ab0f1e00745298011014a02e4101826100c61a7443992e31c5230546078c0d07fe2354467840113562ae479680c68173029408b8011003a10cc05c81f3015204d409880c101420a82060c00309a6157c529878f02fe0eac3de81bb182e30546078c0d0a5a14e44d58e971e5a443451588e103ae116c72f838b190e03044ef88ad180e20ec4c840c18002000c529817f0376302c6c4839b17dd02e60088433003a02e40f68001002210cc00e91b70173000c0008a5309a60eac3c7817f25c630347968c151356157c60b85390a5a05443de910d1456075c5b18c651dfe4aaa052c003002200740bf83ab014a09841718c15181e30344d58ab91e5a02e406088db11aa233c0fd887308020ffc063d10d04ae000c00088d514a631b48d9917c8187000c88683ab0be6460a060c001000605fc13083ab05c6303c6d58e97182a26ac6058d890d3a294c3c78387123a21cc42d836d02a21ef447092bf154e3464644839b13762fbc1f2910d0a8a15ac57440b9800605fc00e8011014a09841d582e3181e2ae46d58e97182a26ac76e8c0b1a461a7405c88c911b62354467836d10e610041ff80c10186000c886878f01b617cc34640c3826a37f415040c180060eac345817f00d206dc8fe863902ba199495240b98006098434e8a53123a21cc1b680a902a21ef425440a580061e3c29f855f182d00460068003003a05fc1d580a504c20b8c6058c0f1b1236ac00880210002000c69380530316466468383b5068206dc38586d6804300040018053121e242c385835d03160962008c00300021a746938a530f1e025c010891d119205540088b5716b223344698bff0fa224b49f3879a80430004693805310e6008412c8340814b000c0008053003a294c3c7817f07560cbc29f84d3012e05f460b8c0b182a303c2a885550ab634046918d891dba3a5c6d580f10f364a0c72f8b6916b632340c18a970d3a0f944d780a514622bbc4a987b3127a21cc5728e3519b6300a052c00100060eac464890f1e56033c48e80d521c6)))) (q (q (ReplayFast.packedGroup 6 0xd646f940278006001c0b280270e1604ba01ac001000e165c0b2810100a6005c05483b5075e0d64250837f19b613fc40c847b159e459c00740278006000453082ff07561e343f58c0d1e5a303c55c8c0b1a02305c003816509a621cc38590811e6602ac24a8dd10a220a0406d8013026a31b40348b34802f005c01384330031009e00b84250006000400b82ff000e0eac02787b30f6a01145368dc500be07cc3c78a5b0fd6302c60a8d011dba370c013853f032a045c0308171070637e40af8cf7020605d412a806b0665009e000800314da005c02f8a5b004e1e3c3d98007006a139467b80710b1e09540ca821080e3000c00b82ff000e12d467b85bd0a0e156472f801c80a305c46fe822c803b00745fb404f8006000400b82ff000e0eac0228a6d1b8a07cc02f878f0fc6305476e80510a7e065408b804f00c3000c003819505fe0eac03481b70136094c14981ab197e087c3b58e7280a3000c0008017008a017c52d8a6d1b8a001c028806102be064c14e4061822e001c0ca803502e233dc0db83a90da5017e0008a6d24d63fd41a8839680a300040228a6d1b8a07cc00b8027006a000c17f83ab0f1a1f8c6078e97182a370c76e8017096a33dc2de84db0a0e0ff42ac83ff15d21aec35e8657251500d60008a6d1b8a07cc3ee8467075a023c1c88034808b10cc00b4031800205942cb819505a6094c12a8110802f001c00b8051003710fc00cc0010105005e00b80030002001c0b28597021a014c08080190e1602a41da8355055e33da00cc001000e165c0b28359012a04d200bc43f0023000493140078006004400c800100060044130803103da34dc00380a901420a840b7813512260cbc10940078002000c00b87b9000e0044130803103da381c29e88b70f1e006c530817f21a6305c60585550ab63624848402983da02a405086151d42072a00bc0010006001c0088261006207b4703853d116e1e3c69b801b14c2134c0bf83ab0fca00a46058c150aa215542ad855f062a2d2c6c48edd1cb61e6c4f783b7126224bc9418b69165e011400b83ea8063000c0088261000e017c212803080bf000c000801104c2006c530817f223a30546e18edd1816362469184d3000e0eac3c788b70a7a0f944f782c3182e24c4497855b08b62da46438087008b000c00882610036134c003817f075603ec03d403180020044663401b8062006a01ac003000229b48094031800600441308425000d006e000801114da00040088e2e8033098421b80068023001c2148007087600040018011006a0644693801b14ba001c37b817f075600ac1ec8c0f181a36ac7968031123a232402f802d003224b496540198002000c00d817f07b2303c6d58a5d000e1bdc48e83ab0f1e011461a86ab1816348c57588d3119a1ef46068f2d19924b7c5d781c10e26129c00c85e8808b000c00d817f07b2302c6c4878f14ba001c1f0879b008a332202fc003000206440428d270e160e740b48127074e3f82018c0010006006c0bf8011006a064401583d9182a3b746058d891a461e3c52e80070dee0eac439886710b600b4054803116421f445d78c870736011461a8aeb0f5e17a40ec80190046085a022c00316221ef400d817f07b230544d5800701ce1e2c0a681d501ad00c6001801b02fe0f646058d230f1e004401a8191000e233432a89dd041e036c0184035800e10ec0008003000e03ec3c686f7003629740bf83ab0fd6302c691868d1a0235cc0238c0d1e5a303c6d58c15135630d40088035005a1ef40328657008a2474355805f00324a94463893d132e125441488c480bf000c0008011006a00b41d580070dee006c52e878d02fe03ec61a87eb181e36ac6058d2300ca195c022891d0d56234c3de868d1a0235cc0238c1513563b748718e1d118e397c95285e510210116001800701f61e3437b801b14ba05fc1d587eb1816348c3468d011ae6011c60a8edd10ce216c5908aa7175e2ba426081d721c6086400c92e0806b000c000800701f61e3437b801b14ba05fc1d587eb1816348c3468d011ae6011c6068f2d181e36ac60a8edd1b12004443985d91c521f5c46482990a8e25a407189bb190e116c55084c100bd00760d887148037001c21d8001000e004427b84291f95004621f80078002000c0bf83ab000e006c00e84d50022098403a8a6119fa03143de911d011221e4603893d1926305460780a30bfe3b7455c8061043e0504632847525d50046001801d14ba0eac003887509aa05fc00d8011006a1e343f58c0d1e5a265c495800114d63da201ac00114d6045c0c8826509e61e9c882401d8006000400d800714ca2fac00d8007002210bc0008d272056270407e401b8006001c0bf83ab0f1e006c1308a570d3a1fac6058c15181e30346918edd1b563cb401a84d510ea21bc4ca899700e22474420892f003a01141b68cc91d2a2ebc635806100fa213c68b85e9016d0186001800109aa05fc1d585ea808b000c1d5878f02fe1fac6068f2d01d613546078ab9182a3b74044863b1ca640a200ec00304c21a743c78a5702fe0eac3f58c0f1b5621d448e8c0d1e5a13544ca8841182a3b74038886f1816348c680801d06da33244668013102238fc346884f00323bd200ec0030002210460a8edd09aa01c443a8c0f157205fc1d580891ca6352c00e91db0c7100d6001801b04c2) (ReplayFast.packedGroup 6 0x45c00381a9025e09dc8e4822c803f0004003800f0b12007c0d49242803f005c217843b0002000c013801114ba0eac00b84d510ea0bcc3c687eb181a3cb44cb800f181e36ac6058d231a02001c2c481a902ca0a4434e886f125e247474a93d919922c3c1828baf02e2036c61a868d0cae007c2f440278006003c0088a5d002e21d4179878d07561fac6078ab91816348c00381a901121c2c024842f1d7a0504036816505221ebc0d2869d01b61a22008c001001e001c5388342801f005c21b8017085600040088117000e065400b859702ca00740b88445015e23fc74f80572392003a00ec001000e165c08b8007032a005c0b28171060a02441e3825301a100660008a67017d004600880190a7e0074012c00100c500660008003000e00440b3878d003a1f6c0f68f9d1a6e006400b8c17086e10ac2a8805c8033004400e80188023005c21b800100061e3417f83ab002229843f58c0d1e5a303c55c8c151dba007400b84cf004a14fc295853714ce031443c808901d23ccc4cb806d09364f8c02640258006000400e878d05fe0eac0088a610fd630347968c0f157230546c78edd002e133c0038c17085615440b288ff1d3e0d9c0128879011203a426d83a11d7a47e4036834b1666124c63782be804b07cc4914011802e10ac00840218f6a1a7a008c011003b111400bc001000e005c0d485890c0a00940018001000e005c00e87db02ce008417981a900560eac1718c0d1e5a302c6c4869d14ae009c2c482d503a60b4c016878f10e638a401f88c907fe0fec1b2892d23ae00cc29985c71cbe12d46838ac90a4a33e2019c0030002001c00b81a900561e3c00e802d0d3a295c3ed816700420bcc4398e29004e16241d582e3181636246068f2d11920d94496917d1a020b4c12282d507ca0a044d78013147200f425840278002001c00b801d0fb6059c2c481a905aa180c9534021800216240d482d304aa309200ec00100060eac0038017035200ac010807714a61e3c00e8c551b2e1f843d985890b8e341c26e8255042100760008003000e005c0d4802b004247d434e801d11b601dc52985890852247408b88730b8e02a468384e902e2095411682930e861db401b40218002000c00e8007002e06a40158589075600842a389c515aa294c44b8a75181e236c34e8dab123a0e1c0a1800310b60eac44b8c0b1a46340434e8a5305e61e3c00380db0652019461a868d007a2c8432b884f1622007a010c001000e005c0d491f500060004179801d000e005c0d4802b0f1e0eac46d8a570d3a0b8c6058c0f1a02348c6d58429123a4534439886710b602a4028800305e6036c1948285007a06b4427401d8002005c00385890352059400e80310b9a288c74f839d09d2048a00ec007002e009c0d4802b003a151c0104027800206a4012ca7515a90086000800305e6001c00b81a900560eac1bb88bf181636246918d0114a605943c785890d3a0f944f7801d01f60a0428b813e803b00040d481650b12309c010823c802f001c013801d002e00cc000853f00fd005e01384250006009460a8edd000e011c0ca801709a60bfc1d58117008a01a40db821f04a64892022c195012500960018001009e011c00e801714c20bfc00383ab186e0f643f5802514ce0f543c38d39090e0112027c433004d011e0018001003a009c00b8a6109a60bfc00383ab0f1a14ec29f87eb181630546078c0d1a463b7474b8f2d0866381c0528a6707aa1de40f980db0652040c26d803d008e121c231897713820b1a023c003000214dc295853f0a761e3453082e722ca2ba46b78c651a2e304c62c81490cae1a2434285d50bae2504461899125561cc44704033886600ca00ec01d004e10cc00081ed236d00760138425003901160008007032a13d4231401d8006000417f8017004e10cc53080070756007401280990f1e0f6460b8c0b181e30342a985591b123a5c796879b07fa0ffc01a8931007e27bc4f48861110a2a9c6448dc8803b000400182ff002e009c2198a61000e0eac3c68c170fd6154c2ac8c0b07fa0ffc00e81f30152381c13380db026a057c0ba8922803b000c53082ff07561e343f58c0f1d2e305476e8c0b1a02305c269800709b600740d791fd00b601cc0728a9e803b000c3c680071cbe2da402287b50039011635e86bb0c02037201ac00300021e6c574845b190e00a43da8eff1b9100a635e88e12269009e0008007004e00a429d87d9006100a60008027000e05942cb8035121e475474f8cdb087e07b437c8b2b0c3600a201ac001000e05942cb803511fe475474f8e35008a0654109806f1cf901160008003006a009c003801714c2134c17f83ab0f1a03ec60b87eb181630546068d011a463b74796804701ea1c6414089dd0a2237442498495188e3ccc4c8881f008a331c1b588b7146e1ed45c2404580061e34317886125de06d201ac43f004f000c000800702ca165c0808035008a009c385890f23aa3a7c1948cdb19a22062013c0030002014c0139167036e005c01a8007008a21cc0b2859714c2134c17f83ab047a04bc09a878d0a7e14ac29b80db0652044c0d187eb1e661f548ea82af181e3034485846315723cb440d848715d202e455340278002000c00b8035000e01144398597004e1f6c48792db00621e34799895306662a5c1ea40458002165c0b288ff24fa)) (q (ReplayFast.packedGroup 6 0x156003808c80a7001c1104051800e029a027c00903f5013600481ec8097001c0ef404980022892023c0090395011600381c28087001c0cf40418002002467e403f8002381a01ec00902d100de00381c8806b000c17c800a806305fc001402f8a76002a016c425001500a6219800a804f1e3c00140238f1a000a00fc53f001500762de800a8037157c00540158006298c0054013887e002a008c0090db90036004800b000e006c0ce4009801600342128007003e00240f98015033e004404240098016003421b80088023002c21b800c8013002c006842500160034004853d00250026001800b000e0054008875714c2008c01487e1181a3cb46078e9718163624013801d0bfa004c01680210a0e0022016c00b00060044530865520b21ad2010c0030002002c3ab8a6113de27ac49889bb190e322422d802f0976144a00ec0030016001c008875714c2008c01487e1182a26ac6058d23004e070c00a819f003a077418c812502fe04c401085070aaa480415d81d31a91007600a801c8053000c00580070002007c00a819f001a1e1c3c78a6707aa350c0824021804e008c01040278002007c00688b7198d008e00180150f661ef40184021800e000c00580110eae29843f08c151356302c6c48015004200f410981dd02fe078484880128043002c001800700221d5c53087e1182a26ac6058d23002a003439480db01ce03e40ee8e251bba05fc82d807905690056005800d084a002c00684370006001c000800b003e00540f9801114c2003407d853b05f21e34703800f116e06ec3de8c0b182a34046918d8913560a14071804313ba2bac4b481f91426008c4dd814d1f3e321a00ac00b001a109400a4019886e002a00ac0030016003407d853b05f21e340088a6121a6302c68082811b12005428b896900250056001800b00021e3400680fb05f2004453090d31816348c4ee853b1a020a141408c0d1e5a303c74b8c151b861d5c00f801508aa131c0de84750b7a265c4368861005e2fc468c8b93188615dc47582a7143d0056001800b0002001c17c878d001a14ec07d801114c2434c6058d010502091460a8dc3003216f42a8801503be059499740158006002c003801114c21e3417c90d3182a370c006853b0b7a03ec6058d2313ba34041428c0d1e5a156c9418b63005e319405e8045002a422200cc0030016000400680fb0f1a348c4ee8d890022298425d8e5f191a004c4dd89688027000400f8cc68023002c00684250002007c931400d800e000c00f819d001a1e1c3c7878d000e067c00c400d8006001c00680130022045c00f81df06420674149825304420b043b4823a8027002c00f800d002610ac0038001003e008400681df0026093489b8103004e06043ec804a804f000431e4021800e002c001800d003e077c190819d14c20be48698c0d1e5a303c74b8c151b86302c6c480130eae14fc3cd80290b7a0ff41ff85530ab200d4498803f13de2644430870f004e1c4c01040298006001c005819d0026077c1908a6105f2434c00b853f1816340425a802901b60ca414281ef00b100a600381c303be0e0a00bc42b0015004e003800111fe165c0b28e5b078e0884016400d8016001c000819d003e004c08b800d0856070c03381f301e6002c00380030eae298400b8c15135605fc3de8a2b02a2067c6068f2d181e2ae474b80370a5a14e40208d3100522ba424d81e51aee264201bc00b000e000c5308017182a370c21581c313561ef40bf8a2b03a6157c05885bc801b001c0098117033e007c0068e91008e088401b40478102000a022c00b000600043ab8c0d1e5a303c55c8a611669004e0038003001600040ce8a61002e30347968c0f15723a5c60a8dc313561ef40bf801f002605442af9323145610ac95f88e1008a44dc53380c50eae01042de80a5065200f402384870936118c4c889c1125627e2023c0030016001c29b875722ca2ba476d8afb005e176450381ea8083000c00580070eae238426384bb15d22da457d802f0052175c31d8633008217f40f5402991c246f4014402f90da00ba022c0070006002c0bf87bd033a298400b8c151356004c2af920f181e3a5c0a888e1257e370c55f8c0b1b1214fc3cd85bd098e12ec5748b45154e0f04473840710921af2009c001003e331c00380030016007c0ce803900ea3d0c00580030a7e298400b8c151b8605fc26885bd0ab60b0c6058d890f3630347968c0f1572348c3ab88790a0a03ac923899516d2004c0bd895b17dd00e6003800111fe014c05692010b1a0f141fb8701065100de0d38170803f002c21f801e805b1f64015401f8016007c0198433005900ce222800a805b001c053800700a6062c8c3402b8002001c0ef859702ca0624168803905a9009e00093ec803f002c219800b000610fc38584450002001c0e1809700a6461c0c6832906fe3eac1d88d432479007606d8213007a1ca200bc00302fe3832008c007000207243ec822d1809003e00381c303be05940b7400b8016001e000800f003a1a6c00b843b0002001c00e87db001e06a42c4816705aa005c1b480890022045c0b885c700aa128c0fb40118002000c0088a5d002e1354003801d0fb6003c0d4858902ce0b540e983ab0f1a0bcc6d4401d8002001c00785890352490c00b843b0006005c00f80270e1610bc00e4027801e) (q (ReplayFast.packedGroup 4 0x14003811700d900360168005000e045c0b8400b800e00140268074801300dc738400180020022003c005008500060138000800b008c00040038f0e0006001801500020134323400380060014003800b002601da005c003000a001c025805700b601641698245001a00d401780fb05023404605801900be013c007400780b2017402d802b00e6014a002c0290006012c01680648007001c001801300660012001c0070062003400b800b0006017c026803d00a204d4005805d0021002e026803d008605bc01280608007302c6c48d01002e001c026805d007a00c4006802f01f635cc00c8285008a011c01f88b712d2002c001801180e202d409680cb019200440248e5a800722dc6068f2d1816362469180030d1201ac4478020802f001c01c80690081001e0148031007630546e18017005a011400d804d0012001c00f801d096a01ba01dc031001a017c0168029007601a4062402580aa084a004c0090049001e00380668077001c004803a80ef001c004816280eb002405d407380121b5a038c0090cd1000e5758002801707e4005406f80120c7a036c009062d01ae0038f4480d301d40014065800e0024162406380120a82030c0070511017e8698002800300240008d3680bb0004004890e80b700043ec40598002165a02bc00902cd) (ReplayFast.packedGroup 1 0x601140198000800700140018007001600b400681170012018a005c00b0026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700452 : (runProg 6 (evenMask 217) (s700452,get4 s700452 0) p700452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h24 h40 h94 h109 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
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
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2483,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z569,(R (R Z3210 u94 94) u118 118),Z569,Z569⟩,⟨(R u24 Z1158 24),Z3722,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z1772⟩,⟨⟨Z157,Z2681,Z157,Z157⟩,⟨Z695,Z3305,Z695,Z695⟩,⟨(R u89 Z1323 89),Z3866,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1943⟩,⟨⟨Z270,Z2823,Z270,Z270⟩,⟨Z797,Z3433,Z797,Z797⟩,Z1444,Z2072⟩,⟨⟨Z353,Z3061,Z353,Z353⟩,⟨Z969,Z3589,Z969,Z969⟩,Z1585,(R u109 (R u105 Z2320 105) 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 Z2525 49),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z593,Z3239,Z593,Z593⟩,⟨(R Z1199 u88 88),Z3774,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z1821⟩,⟨⟨Z182,(R Z2731 u118 118),Z182,Z182⟩,⟨Z735,Z3321,Z735,Z735⟩,⟨(R u89 Z1369 89),Z3882,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1977⟩,⟨⟨Z292,(R (R (R Z2888 u88 88) u116 116) u118 118),Z292,Z292⟩,⟨Z819,Z3460,Z819,Z819⟩,(R u89 Z1490 89),(R u41 Z2125 41)⟩,⟨⟨Z401,Z3094,Z401,Z401⟩,⟨Z1013,Z3618,Z1013,Z1013⟩,Z1604,(R u109 Z2359 109)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2586 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z616,Z3267,Z616,Z616⟩,⟨(R u24 Z1217 24),Z3814,(R u24 Z1217 24),(R u24 Z1217 24)⟩,Z1848⟩,⟨⟨(R u1 Z213 1),Z2754,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z761,Z3340,Z761,Z761⟩,⟨Z1404,Z3910,Z1404,Z1404⟩,Z2005⟩,⟨⟨Z309,(R Z2971 u57 57),Z309,Z309⟩,⟨Z903,Z3515,Z903,Z903⟩,Z1517,Z2229⟩,⟨⟨(R Z481 u9 9),Z3135,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1067 u17 17),Z3654,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1639,Z2399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2636,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u109 Z659 109),Z3283,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u89 Z1277 89),Z3848,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R u109 Z1899 109)⟩,⟨⟨Z251,Z2803,Z251,Z251⟩,⟨Z781,Z3395,Z781,Z781⟩,Z1427,Z2029⟩,⟨⟨Z332,Z3016,Z332,Z332⟩,⟨(R Z932 u81 81),Z3553,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1562,Z2266⟩,⟨⟨Z529,Z3177,Z529,Z529⟩,⟨(R u24 Z1109 24),Z3684,(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z1729,(R Z2456 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2487,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z575,Z3224,Z575,Z575⟩,⟨Z1185,Z3758,Z1185,Z1185⟩,Z1783⟩,⟨⟨Z161,(R u49 Z2688 49),Z161,Z161⟩,⟨Z704,Z3309,Z704,Z704⟩,⟨(R u25 Z1342 25),Z3870,(R u25 Z1342 25),(R u25 Z1342 25)⟩,(R Z1948 u40 40)⟩,⟨⟨Z277,Z2830,Z277,Z277⟩,⟨Z807,Z3439,Z807,Z807⟩,(R u25 Z1448 25),Z2076⟩,⟨⟨(R u24 Z365 24),Z3068,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z979,Z3601,Z979,Z979⟩,Z1589,Z2340⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2530 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z600,Z3252,Z600,Z600⟩,⟨(R u24 Z1205 24),Z3787,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z1828⟩,⟨⟨Z186,Z2742,Z186,Z186⟩,⟨Z739,Z3325,Z739,Z739⟩,⟨(R u89 Z1379 89),Z3886,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z1992⟩,⟨⟨Z296,(R (R (R Z2892 u88 88) u116 116) u118 118),Z296,Z296⟩,⟨Z823,Z3465,Z823,Z823⟩,Z1502,(R u41 Z2171 41)⟩,⟨⟨(R Z405 u88 88),(R Z3102 u116 116),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1029,Z3633,Z1029,Z1029⟩,(R u24 Z1608 24),Z2369⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2591 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z621,Z3271,Z621,Z621⟩,⟨(R u24 Z1221 24),Z3824,(R u24 Z1221 24),(R u24 Z1221 24)⟩,Z1866⟩,⟨⟨(R u65 Z226 65),Z2787,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z768,Z3370,Z768,Z768⟩,⟨Z1408,Z3916,Z1408,Z1408⟩,Z2011⟩,⟨⟨Z316,Z2990,Z316,Z316⟩,⟨(R Z907 u17 17),Z3525,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1521,Z2233⟩,⟨⟨Z496,Z3146,Z496,Z496⟩,⟨Z1072,Z3666,Z1072,Z1072⟩,(R (R Z1654 u88 88) u94 94),(R u109 Z2410 109)⟩⟩,⟨⟨⟨Z141,Z2640,Z141,Z141⟩,⟨Z676,Z3293,Z676,Z676⟩,⟨(R u25 Z1291 25),Z3854,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R u109 Z1911 109)⟩,⟨⟨Z258,Z2807,Z258,Z258⟩,⟨Z785,Z3413,Z785,Z785⟩,Z1431,Z2060⟩,⟨⟨Z336,(R Z3025 u57 57),Z336,Z336⟩,⟨Z941,Z3560,Z941,Z941⟩,Z1569,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨(R Z533 u9 9),Z3181,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1114,Z3699,Z1114,Z1114⟩,(R Z1736 u33 33),(R Z2460 u40 40)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z35,Z35⟩,⟨Z581,Z3229,Z581,Z581⟩,⟨Z1189,Z3762,Z1189,Z1189⟩,(R Z1791 u33 33)⟩,⟨⟨Z174,(R u49 Z2700 49),Z174,Z174⟩,⟨Z715,Z3313,Z715,Z715⟩,⟨(R u25 Z1352 25),Z3874,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z1965⟩,⟨⟨Z284,Z2834,Z284,Z284⟩,⟨Z811,Z3447,Z811,Z811⟩,(R u25 Z1459 25),Z2082⟩,⟨⟨Z384,Z3075,Z384,Z384⟩,⟨(R Z988 u81 81),Z3608,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1596,Z2344⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2557 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z605,Z3259,Z605,Z605⟩,⟨(R u24 Z1209 24),Z3794,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z1838⟩,⟨⟨Z194,Z2746,Z194,Z194⟩,⟨Z743,Z3330,Z743,Z743⟩,⟨(R u89 Z1383 89),Z3898,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1996⟩,⟨⟨Z300,Z2959,Z300,Z300⟩,⟨Z827,Z3495,Z827,Z827⟩,Z1509,(R u41 Z2182 41)⟩,⟨⟨Z472,Z3107,Z472,Z472⟩,⟨(R Z1039 u116 116),Z3641,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1613,(R Z2381 u106 106)⟩⟩,⟨⟨⟨Z113,(R u113 Z2614 113),Z113,Z113⟩,⟨(R (R Z644 u9 9) u45 45),Z3275,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,⟨(R u24 Z1225 24),Z3829,(R u24 Z1225 24),(R u24 Z1225 24)⟩,(R Z1870 u116 116)⟩,⟨⟨(R u65 Z233 65),Z2792,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z773,Z3376,Z773,Z773⟩,Z1412,Z2020⟩,⟨⟨Z320,(R (R Z2997 u106 106) u121 121),Z320,Z320⟩,⟨Z922,Z3542,Z922,Z922⟩,Z1553,Z2237⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3163,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,⟨Z1082,Z3672,Z1082,Z1082⟩,(R (R Z1658 u88 88) u94 94),Z2417⟩⟩,⟨⟨⟨Z149,Z2644,Z149,Z149⟩,⟨Z681,Z3297,Z681,Z681⟩,⟨(R u25 Z1295 25),Z3858,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1924⟩,⟨⟨Z262,Z2815,Z262,Z262⟩,⟨Z789,Z3420,Z789,Z789⟩,Z1435,Z2064⟩,⟨⟨Z343,Z3043,Z343,Z343⟩,⟨Z956,Z3570,Z956,Z956⟩,Z1573,(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z544,Z3187,Z544,Z544⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),Z3706,(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,Z1754,Z2473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z588,Z3234,Z588,Z588⟩,⟨(R Z1195 u88 88),Z3767,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z1810⟩,⟨⟨Z178,(R u113 Z2720 113),Z178,Z178⟩,⟨(R Z721 u94 94),Z3317,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u25 Z1356 25),Z3878,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R Z1973 u118 118)⟩,⟨⟨Z288,(R u24 Z2847 24),Z288,Z288⟩,⟨Z815,Z3454,Z815,Z815⟩,Z1471,(R u41 Z2121 41)⟩,⟨⟨Z392,Z3081,Z392,Z392⟩,⟨Z1004,Z3614,Z1004,Z1004⟩,Z1600,Z2348⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u49 Z2576 49),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z612,Z3263,Z612,Z612⟩,⟨(R u24 Z1213 24),Z3806,(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R Z1843 u40 40)⟩,⟨⟨(R u1 Z205 1),Z2750,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z748,Z3335,Z748,Z748⟩,⟨Z1400,Z3904,Z1400,Z1400⟩,(R Z2000 u40 40)⟩,⟨⟨Z305,Z2963,Z305,Z305⟩,⟨Z895,Z3503,Z895,Z895⟩,Z1513,(R u41 Z2186 41)⟩,⟨⟨Z476,(R (R Z3130 u45 45) u57 57),Z476,Z476⟩,⟨Z1050,Z3649,Z1050,Z1050⟩,(R u24 Z1623 24),Z2389⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z2626 u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z652,Z3279,Z652,Z652⟩,⟨(R u25 Z1261 25),Z3842,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1881⟩,⟨⟨Z244,Z2796,Z244,Z244⟩,⟨Z777,Z3388,Z777,Z777⟩,Z1416,Z2025⟩,⟨⟨Z328,Z3006,Z328,Z328⟩,⟨Z926,Z3547,Z926,Z926⟩,Z1558,Z2241⟩,⟨⟨Z519,Z3167,Z519,Z519⟩,⟨(R Z1094 u81 81),Z3679,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1725,(R u109 Z2424 109)⟩⟩,⟨⟨⟨Z153,Z2648,Z153,Z153⟩,⟨Z690,Z3301,Z690,Z690⟩,⟨(R u89 Z1316 89),Z3862,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1932⟩,⟨⟨Z266,Z2819,Z266,Z266⟩,⟨Z793,Z3427,Z793,Z793⟩,Z1439,Z2068⟩,⟨⟨Z347,(R (R Z3051 u107 107) u121 121),Z347,Z347⟩,⟨(R Z960 u17 17),Z3579,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1581,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨(R (R Z564 u73 73) u107 107),(R (R Z3206 u94 94) u118 118),(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,⟨Z1148,Z3713,Z1148,Z1148⟩,(R (R Z1763 u97 97) u106 106),Z2478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2484,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z571,Z3211,Z571,Z571⟩,⟨Z1165,Z3724,Z1165,Z1165⟩,Z1773⟩,⟨⟨Z158,(R u49 Z2682 49),Z158,Z158⟩,⟨Z696,Z3306,Z696,Z696⟩,⟨(R u89 Z1324 89),Z3867,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R Z1945 u40 40)⟩,⟨⟨Z272,Z2827,Z272,Z272⟩,⟨Z804,Z3434,Z804,Z804⟩,Z1445,Z2073⟩,⟨⟨Z354,Z3062,Z354,Z354⟩,⟨Z970,Z3591,Z970,Z970⟩,Z1586,(R u109 (R u105 Z2321 105) 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2526 49),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z594,Z3245,Z594,Z594⟩,⟨(R u24 Z1202 24),Z3776,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z1822⟩,⟨⟨Z183,Z2736,Z183,Z183⟩,⟨Z736,Z3322,Z736,Z736⟩,⟨(R u89 Z1370 89),Z3883,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1989⟩,⟨⟨Z293,(R (R (R Z2889 u88 88) u116 116) u118 118),Z293,Z293⟩,⟨Z820,Z3462,Z820,Z820⟩,(R u89 Z1491 89),(R u41 Z2126 41)⟩,⟨⟨(R Z402 u88 88),Z3097,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1017,Z3619,Z1017,Z1017⟩,Z1605,(R u109 Z2363 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2587 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z617,Z3268,Z617,Z617⟩,⟨(R u24 Z1218 24),Z3820,(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z1857⟩,⟨⟨Z218,Z2756,Z218,Z218⟩,⟨Z762,Z3341,Z762,Z762⟩,⟨Z1405,Z3911,Z1405,Z1405⟩,Z2006⟩,⟨⟨Z310,Z2983,Z310,Z310⟩,⟨(R Z904 u17 17),Z3521,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1518,Z2230⟩,⟨⟨(R Z482 u9 9),(R u109 Z3139 109),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R Z1068 u17 17),Z3656,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1642,Z2400⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2637,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u109 Z660 109),Z3284,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3849,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1900⟩,⟨⟨Z255,Z2804,Z255,Z255⟩,⟨Z782,Z3397,Z782,Z782⟩,Z1428,Z2057⟩,⟨⟨Z333,Z3017,Z333,Z333⟩,⟨(R Z933 u81 81),Z3555,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1563,Z2267⟩,⟨⟨Z530,Z3178,Z530,Z530⟩,⟨(R u24 Z1110 24),Z3686,(R u24 Z1110 24),(R u24 Z1110 24)⟩,Z1730,(R Z2457 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2490 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z577,Z3226,Z577,Z577⟩,⟨Z1186,Z3759,Z1186,Z1186⟩,Z1784⟩,⟨⟨Z165,(R u49 Z2692 49),Z165,Z165⟩,⟨Z706,Z3310,Z706,Z706⟩,⟨(R u25 Z1343 25),Z3871,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1949⟩,⟨⟨Z281,Z2831,Z281,Z281⟩,⟨Z808,Z3441,Z808,Z808⟩,(R u25 Z1452 25),Z2077⟩,⟨⟨(R Z375 u40 40),Z3072,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z980,Z3602,Z980,Z980⟩,Z1593,Z2341⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2532 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z601,Z3254,Z601,Z601⟩,⟨(R u24 Z1206 24),Z3789,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z1832⟩,⟨⟨Z187,Z2743,Z187,Z187⟩,⟨Z740,Z3326,Z740,Z740⟩,⟨(R u89 Z1380 89),Z3893,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z1993⟩,⟨⟨Z297,Z2946,Z297,Z297⟩,⟨Z824,Z3467,Z824,Z824⟩,Z1503,(R u41 Z2172 41)⟩,⟨⟨Z459,(R Z3103 u116 116),Z459,Z459⟩,⟨(R Z1036 u88 88),Z3635,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1609,Z2370⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2600,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z626,Z3272,Z626,Z626⟩,⟨(R u24 Z1222 24),Z3826,(R u24 Z1222 24),(R u24 Z1222 24)⟩,(R Z1867 u116 116)⟩,⟨⟨(R u65 Z227 65),Z2789,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z769,Z3372,Z769,Z769⟩,Z1409,Z2015⟩,⟨⟨Z317,(R (R Z2993 u106 106) u121 121),Z317,Z317⟩,⟨(R Z908 u17 17),Z3528,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1522,Z2234⟩,⟨⟨Z497,(R u109 Z3147 109),Z497,Z497⟩,⟨Z1076,Z3668,Z1076,Z1076⟩,(R Z1655 u94 94),(R u109 Z2411 109)⟩⟩,⟨⟨⟨Z146,Z2641,Z146,Z146⟩,⟨Z677,Z3294,Z677,Z677⟩,⟨(R u25 Z1292 25),Z3855,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R u109 Z1912 109)⟩,⟨⟨Z259,Z2809,Z259,Z259⟩,⟨Z786,Z3415,Z786,Z786⟩,Z1432,Z2061⟩,⟨⟨Z340,Z3030,Z340,Z340⟩,⟨Z943,Z3561,Z943,Z943⟩,Z1570,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨(R Z536 u9 9),Z3182,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1120,Z3701,Z1120,Z1120⟩,(R Z1737 u33 33),(R Z2461 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u113 Z2506 113),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z585,Z3231,Z585,Z585⟩,⟨Z1190,Z3763,Z1190,Z1190⟩,Z1797⟩,⟨⟨Z175,Z2705,Z175,Z175⟩,⟨(R Z718 u94 94),Z3314,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u25 Z1353 25),Z3875,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z1968⟩,⟨⟨Z285,Z2839,Z285,Z285⟩,⟨Z812,Z3449,Z812,Z812⟩,(R u25 Z1460 25),(R u41 Z2085 41)⟩,⟨⟨Z386,Z3076,Z386,Z386⟩,⟨Z989,Z3610,Z989,Z989⟩,Z1597,Z2345⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2558 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z607,Z3260,Z607,Z607⟩,⟨(R u24 Z1210 24),Z3799,(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R Z1839 u40 40)⟩,⟨⟨(R u1 Z195 1),Z2747,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z745,Z3331,Z745,Z745⟩,⟨Z1392,Z3901,Z1392,Z1392⟩,Z1997⟩,⟨⟨Z302,Z2960,Z302,Z302⟩,⟨Z828,Z3496,Z828,Z828⟩,Z1510,(R u41 Z2183 41)⟩,⟨⟨Z473,Z3109,Z473,Z473⟩,⟨(R (R Z1040 u88 88) u116 116),Z3644,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R u24 Z1614 24),Z2382⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2615 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z646,Z3276,Z646,Z646⟩,⟨(R u24 Z1227 24),Z3830,(R u24 Z1227 24),(R u24 Z1227 24)⟩,Z1871⟩,⟨⟨(R u65 Z237 65),Z2793,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z774,Z3378,Z774,Z774⟩,Z1413,Z2021⟩,⟨⟨Z321,Z2999,Z321,Z321⟩,⟨Z923,Z3543,Z923,Z923⟩,Z1555,Z2238⟩,⟨⟨Z512,Z3164,Z512,Z512⟩,⟨Z1083,Z3674,Z1083,Z1083⟩,Z1712,Z2418⟩⟩,⟨⟨⟨Z150,Z2645,Z150,Z150⟩,⟨Z682,Z3298,Z682,Z682⟩,⟨(R u25 Z1296 25),Z3859,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1929⟩,⟨⟨Z263,Z2816,Z263,Z263⟩,⟨Z790,Z3422,Z790,Z790⟩,Z1436,Z2065⟩,⟨⟨Z344,(R (R Z3046 u107 107) u121 121),Z344,Z344⟩,⟨(R Z957 u17 17),Z3574,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1574,(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z555,Z3190,Z555,Z555⟩,⟨(R (R Z1144 u88 88) u118 118),Z3708,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,Z1757,Z2475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2522,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z589,Z3235,Z589,Z589⟩,⟨(R Z1196 u88 88),Z3769,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R (R Z1815 u97 97) u107 107)⟩,⟨⟨Z179,(R u113 Z2724 113),Z179,Z179⟩,⟨(R Z722 u94 94),Z3318,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u25 Z1357 25),Z3879,(R u25 Z1357 25),(R u25 Z1357 25)⟩,(R Z1974 u118 118)⟩,⟨⟨Z289,(R u24 Z2853 24),Z289,Z289⟩,⟨Z816,Z3455,Z816,Z816⟩,(R u89 Z1484 89),(R u41 Z2122 41)⟩,⟨⟨Z394,Z3082,Z394,Z394⟩,⟨(R u24 Z1006 24),Z3615,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1601,Z2349⟩⟩,⟨⟨⟨Z87,(R u49 Z2577 49),Z87,Z87⟩,⟨Z613,Z3264,Z613,Z613⟩,⟨(R u24 Z1214 24),Z3808,(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R Z1844 u40 40)⟩,⟨⟨(R u1 Z207 1),Z2751,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z749,Z3337,Z749,Z749⟩,⟨Z1401,Z3907,Z1401,Z1401⟩,(R Z2001 u40 40)⟩,⟨⟨Z306,Z2964,Z306,Z306⟩,⟨Z898,Z3505,Z898,Z898⟩,Z1514,Z2195⟩,⟨⟨Z477,(R (R Z3131 u45 45) u57 57),Z477,Z477⟩,⟨(R Z1063 u17 17),Z3651,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R u24 Z1624 24),Z2390⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u109 Z653 109),Z3280,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3843,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1887⟩,⟨⟨Z247,Z2797,Z247,Z247⟩,⟨Z778,Z3392,Z778,Z778⟩,Z1418,Z2026⟩,⟨⟨Z329,Z3007,Z329,Z329⟩,⟨Z927,Z3548,Z927,Z927⟩,Z1559,Z2242⟩,⟨⟨Z520,Z3168,Z520,Z520⟩,⟨Z1095,Z3680,Z1095,Z1095⟩,Z1726,Z2428⟩⟩,⟨⟨⟨Z154,Z2650,Z154,Z154⟩,⟨Z692,Z3302,Z692,Z692⟩,⟨(R u89 Z1317 89),Z3863,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1933⟩,⟨⟨Z267,Z2820,Z267,Z267⟩,⟨Z794,Z3428,Z794,Z794⟩,Z1440,Z2069⟩,⟨⟨Z348,Z3052,Z348,Z348⟩,⟨(R Z962 u17 17),Z3581,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1582,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z565,(R Z3207 u94 94),Z565,Z565⟩,⟨(R u24 Z1155 24),Z3716,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z1765,Z2479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2485,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z573,Z3222,Z573,Z573⟩,⟨Z1167,Z3726,Z1167,Z1167⟩,Z1775⟩,⟨⟨Z159,(R u49 Z2686 49),Z159,Z159⟩,⟨Z697,Z3307,Z697,Z697⟩,⟨(R Z1340 u94 94),Z3868,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z1946 u40 40)⟩,⟨⟨Z275,Z2828,Z275,Z275⟩,⟨Z805,Z3436,Z805,Z805⟩,Z1446,Z2074⟩,⟨⟨(R u24 Z356 24),Z3066,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z971,Z3595,Z971,Z971⟩,Z1587,(R u109 Z2326 109)⟩⟩,⟨⟨⟨Z61,(R u49 Z2527 49),Z61,Z61⟩,⟨Z595,Z3247,Z595,Z595⟩,⟨(R u24 Z1203 24),Z3778,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z1826⟩,⟨⟨Z184,Z2737,Z184,Z184⟩,⟨Z737,Z3323,Z737,Z737⟩,⟨(R u89 Z1371 89),Z3884,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1990⟩,⟨⟨Z294,(R (R Z2890 u88 88) u118 118),Z294,Z294⟩,⟨Z821,Z3463,Z821,Z821⟩,(R u89 Z1492 89),(R u41 Z2127 41)⟩,⟨⟨(R Z403 u88 88),(R Z3099 u116 116),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1018,Z3620,Z1018,Z1018⟩,Z1606,(R u109 Z2364 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2588 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z618,Z3269,Z618,Z618⟩,⟨(R u24 Z1219 24),Z3821,(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z1862⟩,⟨⟨(R u65 Z221 65),Z2757,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z764,Z3343,Z764,Z764⟩,⟨Z1406,Z3914,Z1406,Z1406⟩,Z2009⟩,⟨⟨Z314,Z2985,Z314,Z314⟩,⟨(R Z905 u17 17),Z3522,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1519,Z2231⟩,⟨⟨(R Z483 u9 9),Z3140,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1070,Z3660,Z1070,Z1070⟩,Z1651,Z2401⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2638,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u109 Z664 109),Z3291,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1288,Z3852,Z1288,Z1288⟩,Z1901⟩,⟨⟨Z256,Z2805,Z256,Z256⟩,⟨Z783,Z3399,Z783,Z783⟩,Z1429,Z2058⟩,⟨⟨Z334,Z3018,Z334,Z334⟩,⟨(R Z934 u81 81),Z3557,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1567,Z2268⟩,⟨⟨Z531,Z3179,Z531,Z531⟩,⟨(R u24 Z1111 24),Z3688,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z1731,Z2458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2491 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z579,Z3227,Z579,Z579⟩,⟨Z1187,Z3760,Z1187,Z1187⟩,(R Z1788 u33 33)⟩,⟨⟨Z172,(R u49 Z2693 49),Z172,Z172⟩,⟨Z710,Z3311,Z710,Z710⟩,⟨(R u25 Z1344 25),Z3872,(R u25 Z1344 25),(R u25 Z1344 25)⟩,(R Z1950 u40 40)⟩,⟨⟨Z282,Z2832,Z282,Z282⟩,⟨Z809,Z3445,Z809,Z809⟩,(R u25 Z1453 25),Z2078⟩,⟨⟨Z381,Z3073,Z381,Z381⟩,⟨Z981,Z3603,Z981,Z981⟩,Z1594,Z2342⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2548,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z602,Z3255,Z602,Z602⟩,⟨(R u24 Z1207 24),Z3792,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z1833⟩,⟨⟨Z189,Z2744,Z189,Z189⟩,⟨Z741,Z3327,Z741,Z741⟩,⟨(R u89 Z1381 89),Z3896,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z1994⟩,⟨⟨Z298,Z2957,Z298,Z298⟩,⟨Z825,Z3488,Z825,Z825⟩,Z1504,(R u41 Z2173 41)⟩,⟨⟨Z470,(R Z3104 u116 116),Z470,Z470⟩,⟨(R (R Z1037 u88 88) u116 116),Z3637,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R u24 Z1611 24),Z2371⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u113 Z2612 113),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z632,Z3273,Z632,Z632⟩,⟨(R u24 Z1223 24),Z3827,(R u24 Z1223 24),(R u24 Z1223 24)⟩,(R Z1868 u116 116)⟩,⟨⟨(R u65 Z231 65),Z2790,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z771,Z3373,Z771,Z771⟩,Z1410,Z2016⟩,⟨⟨Z318,(R (R Z2995 u106 106) u121 121),Z318,Z318⟩,⟨Z920,Z3534,Z920,Z920⟩,Z1524,Z2235⟩,⟨⟨Z499,(R u109 Z3151 109),Z499,Z499⟩,⟨Z1077,Z3670,Z1077,Z1077⟩,(R (R Z1656 u88 88) u94 94),(R u109 Z2412 109)⟩⟩,⟨⟨⟨Z147,Z2642,Z147,Z147⟩,⟨Z678,Z3295,Z678,Z678⟩,⟨(R u25 Z1293 25),Z3856,(R u25 Z1293 25),(R u25 Z1293 25)⟩,(R u109 Z1917 109)⟩,⟨⟨Z260,Z2810,Z260,Z260⟩,⟨Z787,Z3417,Z787,Z787⟩,Z1433,Z2062⟩,⟨⟨Z341,Z3032,Z341,Z341⟩,⟨Z945,Z3564,Z945,Z945⟩,Z1571,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨(R Z538 u9 9),Z3183,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1127,Z3703,Z1127,Z1127⟩,Z1750,Z2467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u113 Z2507 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z586,Z3232,Z586,Z586⟩,⟨Z1192,Z3764,Z1192,Z1192⟩,Z1798⟩,⟨⟨Z176,(R u113 Z2718 113),Z176,Z176⟩,⟨Z719,Z3315,Z719,Z719⟩,⟨(R u25 Z1354 25),Z3876,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R Z1971 u118 118)⟩,⟨⟨Z286,Z2840,Z286,Z286⟩,⟨Z813,Z3451,Z813,Z813⟩,(R u25 Z1464 25),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z388,Z3077,Z388,Z388⟩,⟨(R u24 Z995 24),Z3612,(R u24 Z995 24),(R u24 Z995 24)⟩,Z1598,Z2346⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z2574 u116 116) u118 118),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z609,Z3261,Z609,Z609⟩,⟨(R u24 Z1211 24),Z3801,(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R Z1840 u40 40)⟩,⟨⟨(R u1 Z199 1),Z2748,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z746,Z3333,Z746,Z746⟩,⟨Z1394,Z3902,Z1394,Z1394⟩,(R Z1998 u40 40)⟩,⟨⟨Z303,Z2961,Z303,Z303⟩,⟨Z829,Z3498,Z829,Z829⟩,Z1511,(R u41 Z2184 41)⟩,⟨⟨Z474,Z3114,Z474,Z474⟩,⟨(R (R Z1041 u88 88) u116 116),Z3645,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,(R u24 Z1617 24),Z2387⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u113 Z2616 113),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z647,Z3277,Z647,Z647⟩,⟨(R u25 Z1256 25),Z3831,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1874⟩,⟨⟨(R u65 Z238 65),Z2794,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z775,Z3384,Z775,Z775⟩,Z1414,Z2022⟩,⟨⟨Z323,Z3004,Z323,Z323⟩,⟨Z924,Z3545,Z924,Z924⟩,Z1556,Z2239⟩,⟨⟨Z517,Z3165,Z517,Z517⟩,⟨Z1084,Z3675,Z1084,Z1084⟩,Z1723,(R u109 Z2422 109)⟩⟩,⟨⟨⟨Z151,Z2646,Z151,Z151⟩,⟨Z688,Z3299,Z688,Z688⟩,⟨(R u25 Z1298 25),Z3860,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1930⟩,⟨⟨Z264,Z2817,Z264,Z264⟩,⟨Z791,Z3424,Z791,Z791⟩,Z1437,Z2066⟩,⟨⟨Z345,(R (R Z3048 u107 107) u121 121),Z345,Z345⟩,⟨(R Z958 u17 17),Z3575,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1575,(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3196,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),Z3710,(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,(R (R Z1760 u97 97) u106 106),Z2476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2523 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z590,Z3236,Z590,Z590⟩,⟨(R Z1197 u88 88),Z3771,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R Z1817 u97 97) u107 107)⟩,⟨⟨Z180,(R u113 Z2725 113),Z180,Z180⟩,⟨(R Z723 u94 94),Z3319,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1366,Z3880,Z1366,Z1366⟩,(R Z1975 u118 118)⟩,⟨⟨Z290,(R Z2861 u40 40),Z290,Z290⟩,⟨Z817,Z3456,Z817,Z817⟩,(R u89 Z1485 89),(R u41 Z2123 41)⟩,⟨⟨Z397,Z3088,Z397,Z397⟩,⟨(R u24 Z1007 24),Z3616,(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z1602,(R u109 Z2357 109)⟩⟩,⟨⟨⟨Z88,(R u49 Z2578 49),Z88,Z88⟩,⟨Z614,Z3265,Z614,Z614⟩,⟨(R u24 Z1215 24),Z3810,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z1845⟩,⟨⟨(R u1 Z211 1),Z2752,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z750,Z3338,Z750,Z750⟩,⟨Z1402,Z3908,Z1402,Z1402⟩,(R Z2002 u40 40)⟩,⟨⟨Z307,Z2966,Z307,Z307⟩,⟨Z900,Z3506,Z900,Z900⟩,Z1515,Z2223⟩,⟨⟨Z478,Z3133,Z478,Z478⟩,⟨(R Z1064 u17 17),Z3652,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1629,Z2391⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2634,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u109 Z654 109),Z3281,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u89 Z1272 89),Z3845,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R (R Z1896 u33 33) u45 45)⟩,⟨⟨Z249,Z2801,Z249,Z249⟩,⟨Z779,Z3393,Z779,Z779⟩,Z1425,Z2027⟩,⟨⟨Z330,Z3008,Z330,Z330⟩,⟨Z928,Z3550,Z928,Z928⟩,Z1560,Z2243⟩,⟨⟨Z521,Z3175,Z521,Z521⟩,⟨(R u24 Z1097 24),Z3682,(R u24 Z1097 24),(R u24 Z1097 24)⟩,Z1727,(R Z2433 u107 107)⟩⟩,⟨⟨⟨Z155,Z2651,Z155,Z155⟩,⟨Z693,Z3303,Z693,Z693⟩,⟨(R u89 Z1318 89),Z3864,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1934⟩,⟨⟨Z268,Z2821,Z268,Z268⟩,⟨Z795,Z3430,Z795,Z795⟩,Z1441,Z2070⟩,⟨⟨Z350,Z3054,Z350,Z350⟩,⟨Z967,Z3582,Z967,Z967⟩,Z1583,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z567,(R (R Z3208 u94 94) u118 118),Z567,Z567⟩,⟨(R u24 Z1156 24),Z3718,(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z1770,Z2480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2486,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z574,Z3223,Z574,Z574⟩,⟨Z1174,Z3756,Z1174,Z1174⟩,Z1782⟩,⟨⟨Z160,(R u49 Z2687 49),Z160,Z160⟩,⟨Z701,Z3308,Z701,Z701⟩,⟨Z1341,Z3869,Z1341,Z1341⟩,(R Z1947 u40 40)⟩,⟨⟨Z276,Z2829,Z276,Z276⟩,⟨Z806,Z3437,Z806,Z806⟩,Z1447,Z2075⟩,⟨⟨(R u24 Z359 24),Z3067,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z972,Z3598,Z972,Z972⟩,Z1588,Z2329⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2528 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z599,Z3248,Z599,Z599⟩,⟨(R u24 Z1204 24),Z3784,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z1827⟩,⟨⟨Z185,Z2738,Z185,Z185⟩,⟨Z738,Z3324,Z738,Z738⟩,⟨(R u89 Z1378 89),Z3885,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z1991⟩,⟨⟨Z295,(R (R Z2891 u88 88) u116 116),Z295,Z295⟩,⟨Z822,Z3464,Z822,Z822⟩,(R Z1497 u94 94),Z2143⟩,⟨⟨(R Z404 u88 88),(R Z3100 u116 116),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1023,Z3632,Z1023,Z1023⟩,Z1607,(R u109 Z2365 109)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2589 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z620,Z3270,Z620,Z620⟩,⟨(R u24 Z1220 24),Z3823,(R u24 Z1220 24),(R u24 Z1220 24)⟩,(R Z1865 u116 116)⟩,⟨⟨(R u65 Z225 65),Z2759,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z767,Z3351,Z767,Z767⟩,⟨Z1407,Z3915,Z1407,Z1407⟩,Z2010⟩,⟨⟨Z315,Z2987,Z315,Z315⟩,⟨(R Z906 u17 17),Z3524,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1520,Z2232⟩,⟨⟨(R Z484 u9 9),(R u109 Z3141 109),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1071,Z3665,Z1071,Z1071⟩,(R (R Z1653 u88 88) u94 94),Z2402⟩⟩,⟨⟨⟨Z139,Z2639,Z139,Z139⟩,⟨Z671,Z3292,Z671,Z671⟩,⟨(R u25 Z1289 25),Z3853,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R u109 Z1905 109)⟩,⟨⟨Z257,Z2806,Z257,Z257⟩,⟨Z784,Z3412,Z784,Z784⟩,Z1430,Z2059⟩,⟨⟨Z335,(R Z3023 u57 57),Z335,Z335⟩,⟨Z936,Z3559,Z936,Z936⟩,Z1568,Z2269⟩,⟨⟨Z532,Z3180,Z532,Z532⟩,⟨Z1112,Z3697,Z1112,Z1112⟩,Z1732,(R Z2459 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2495 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z580,Z3228,Z580,Z580⟩,⟨Z1188,Z3761,Z1188,Z1188⟩,(R Z1789 u33 33)⟩,⟨⟨Z173,(R u49 Z2698 49),Z173,Z173⟩,⟨Z712,Z3312,Z712,Z712⟩,⟨(R u25 Z1345 25),Z3873,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1963⟩,⟨⟨Z283,Z2833,Z283,Z283⟩,⟨Z810,Z3446,Z810,Z810⟩,(R u25 Z1454 25),Z2080⟩,⟨⟨Z383,Z3074,Z383,Z383⟩,⟨(R Z986 u81 81),Z3604,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1595,Z2343⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2556 113),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z603,Z3258,Z603,Z603⟩,⟨(R u24 Z1208 24),Z3793,(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z1834⟩,⟨⟨Z191,Z2745,Z191,Z191⟩,⟨Z742,Z3328,Z742,Z742⟩,⟨(R u89 Z1382 89),Z3897,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z1995⟩,⟨⟨Z299,Z2958,Z299,Z299⟩,⟨Z826,Z3493,Z826,Z826⟩,Z1508,(R u41 Z2174 41)⟩,⟨⟨Z471,Z3105,Z471,Z471⟩,⟨(R (R Z1038 u88 88) u116 116),Z3639,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,Z1612,Z2375⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2613 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z643 u9 9) u45 45),Z3274,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,⟨(R u24 Z1224 24),Z3828,(R u24 Z1224 24),(R u24 Z1224 24)⟩,(R Z1869 u116 116)⟩,⟨⟨(R u65 Z232 65),Z2791,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z772,Z3375,Z772,Z772⟩,Z1411,Z2019⟩,⟨⟨Z319,(R (R Z2996 u106 106) u121 121),Z319,Z319⟩,⟨Z921,Z3536,Z921,Z921⟩,Z1525,Z2236⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3158,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,⟨Z1078,Z3671,Z1078,Z1078⟩,(R Z1657 u88 88),Z2416⟩⟩,⟨⟨⟨Z148,Z2643,Z148,Z148⟩,⟨Z679,Z3296,Z679,Z679⟩,⟨(R u25 Z1294 25),Z3857,(R u25 Z1294 25),(R u25 Z1294 25)⟩,(R Z1920 u97 97)⟩,⟨⟨Z261,Z2813,Z261,Z261⟩,⟨Z788,Z3418,Z788,Z788⟩,Z1434,Z2063⟩,⟨⟨Z342,Z3034,Z342,Z342⟩,⟨Z954,Z3566,Z954,Z954⟩,Z1572,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z543,Z3184,Z543,Z543⟩,⟨(R (R Z1142 u88 88) u94 94),Z3704,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z1751,Z2469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u113 Z2511 113),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z587,Z3233,Z587,Z587⟩,⟨Z1193,Z3765,Z1193,Z1193⟩,Z1801⟩,⟨⟨Z177,(R u113 Z2719 113),Z177,Z177⟩,⟨(R Z720 u94 94),Z3316,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u25 Z1355 25),Z3877,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z1972⟩,⟨⟨Z287,(R u24 Z2844 24),Z287,Z287⟩,⟨Z814,Z3452,Z814,Z814⟩,(R u25 Z1466 25),(R u41 Z2119 41)⟩,⟨⟨Z390,Z3078,Z390,Z390⟩,⟨Z999,Z3613,Z999,Z999⟩,Z1599,Z2347⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z610,Z3262,Z610,Z610⟩,⟨(R u24 Z1212 24),Z3803,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R Z1841 u40 40)⟩,⟨⟨(R u1 Z201 1),Z2749,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z747,Z3334,Z747,Z747⟩,⟨Z1399,Z3903,Z1399,Z1399⟩,(R Z1999 u40 40)⟩,⟨⟨Z304,Z2962,Z304,Z304⟩,⟨Z883,Z3500,Z883,Z883⟩,Z1512,(R u41 Z2185 41)⟩,⟨⟨Z475,Z3120,Z475,Z475⟩,⟨Z1042,Z3647,Z1042,Z1042⟩,(R u24 Z1620 24),Z2388⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u113 Z2617 113),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u109 Z648 109),Z3278,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u25 Z1257 25),Z3832,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1875⟩,⟨⟨(R u65 Z239 65),Z2795,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z776,Z3385,Z776,Z776⟩,Z1415,Z2024⟩,⟨⟨Z326,Z3005,Z326,Z326⟩,⟨Z925,Z3546,Z925,Z925⟩,Z1557,Z2240⟩,⟨⟨Z518,Z3166,Z518,Z518⟩,⟨(R Z1093 u81 81),Z3677,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1724,(R u109 Z2423 109)⟩⟩,⟨⟨⟨Z152,Z2647,Z152,Z152⟩,⟨Z689,Z3300,Z689,Z689⟩,⟨Z1314,Z3861,Z1314,Z1314⟩,Z1931⟩,⟨⟨Z265,Z2818,Z265,Z265⟩,⟨Z792,Z3425,Z792,Z792⟩,Z1438,Z2067⟩,⟨⟨Z346,(R (R Z3049 u107 107) u121 121),Z346,Z346⟩,⟨(R Z959 u17 17),Z3578,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1579,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨(R (R Z562 u73 73) u107 107),(R Z3205 u118 118),(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),Z3712,(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,(R (R Z1762 u97 97) u106 106),Z2477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u49 Z2524 49),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z591,Z3237,Z591,Z591⟩,⟨(R Z1198 u88 88),Z3773,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z1818⟩,⟨⟨Z181,(R u113 Z2726 113),Z181,Z181⟩,⟨Z724,Z3320,Z724,Z724⟩,⟨(R u89 Z1368 89),Z3881,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R Z1976 u118 118)⟩,⟨⟨Z291,Z2874,Z291,Z291⟩,⟨Z818,Z3458,Z818,Z818⟩,(R u89 Z1486 89),(R u41 Z2124 41)⟩,⟨⟨(R Z400 u88 88),Z3090,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u24 Z1008 24),Z3617,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z1603,(R u109 Z2358 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2579 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z615,Z3266,Z615,Z615⟩,⟨(R u24 Z1216 24),Z3813,(R u24 Z1216 24),(R u24 Z1216 24)⟩,Z1846⟩,⟨⟨(R u1 Z212 1),Z2753,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z760,Z3339,Z760,Z760⟩,⟨Z1403,Z3909,Z1403,Z1403⟩,Z2003⟩,⟨⟨Z308,(R Z2970 u57 57),Z308,Z308⟩,⟨Z902,Z3514,Z902,Z902⟩,Z1516,Z2228⟩,⟨⟨(R Z480 u9 9),(R u109 Z3134 109),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1065 u17 17),Z3653,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1638,Z2392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z658,Z3282,Z658,Z658⟩,⟨(R u89 Z1273 89),Z3847,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R (R Z1897 u33 33) u45 45)⟩,⟨⟨Z250,Z2802,Z250,Z250⟩,⟨Z780,Z3394,Z780,Z780⟩,Z1426,Z2028⟩,⟨⟨Z331,Z3009,Z331,Z331⟩,⟨(R Z930 u81 81),Z3551,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1561,Z2247⟩,⟨⟨Z522,Z3176,Z522,Z522⟩,⟨Z1103,Z3683,Z1103,Z1103⟩,Z1728,Z2435⟩⟩,⟨⟨⟨Z156,Z2652,Z156,Z156⟩,⟨Z694,Z3304,Z694,Z694⟩,⟨(R u89 Z1322 89),Z3865,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1942⟩,⟨⟨Z269,Z2822,Z269,Z269⟩,⟨Z796,Z3432,Z796,Z796⟩,Z1443,Z2071⟩,⟨⟨Z352,Z3056,Z352,Z352⟩,⟨Z968,Z3587,Z968,Z968⟩,Z1584,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z568,(R (R Z3209 u94 94) u118 118),Z568,Z568⟩,⟨(R u24 Z1157 24),Z3719,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z1771,Z2482⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)
