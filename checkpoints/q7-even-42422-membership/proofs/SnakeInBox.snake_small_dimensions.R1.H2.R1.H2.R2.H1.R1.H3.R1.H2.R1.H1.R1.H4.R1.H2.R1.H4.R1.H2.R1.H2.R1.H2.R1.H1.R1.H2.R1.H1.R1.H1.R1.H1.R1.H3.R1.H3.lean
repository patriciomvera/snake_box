import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s697822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129856946281) (lf 57349) (lf 57349)) (node (lf 102265051635850) (lf 3522857) (lf 102265051635850) (lf 102265051635850)) (lf 9076653869361651826838) (lf 16443482325)) (node (node (lf 79791760605869319544422404) (lf 66528440295481) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351717) (lf 3342667) (lf 1351717) (lf 1351717)) (lf 12953493677) (lf 136903761928345)) (node (node (lf 17043571204103) (lf 14093884496544902398014) (lf 17043571204103) (lf 17043571204103)) (node (lf 828759099802157192) (lf 3441009) (lf 828759099802157192) (lf 828759099802157192)) (lf 17248559281) (lf 15101304993)) (node (node (lf 47832446984199) (lf 3424519) (lf 47832446984199) (lf 47832446984199)) (lf 132503030849681) (lf 50032947060747) (lf 7449976939))) (node (node (node (lf 4630814725) (lf 66528306044981) (lf 4630814725) (lf 4630814725)) (node (lf 34636696870927) (lf 3309875) (lf 34636696870927) (lf 34636696870927)) (lf 66524816023577) (lf 5839052823)) (node (node (lf 110512261243017) (lf 1121531563521802424) (lf 110512261243017) (lf 110512261243017)) (node (lf 1026919682362613892) (lf 3293523) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823350956091) (lf 123709890863261)) (node (node (lf 87420906365063) (lf 9445881521099733975230) (lf 87420906365063) (lf 87420906365063)) (node (lf 129204227498123) (lf 3309943) (lf 129204227498123) (lf 129204227498123)) (lf 117111747322053) (lf 7047258181)) (node (node (lf 963870386419851398) (lf 3178773) (lf 963870386419851398) (lf 963870386419851398)) (lf 450613) (lf 7449698375) (lf 15772246187))) (node (node (node (lf 4764917767) (lf 1135043461982748852) (lf 4764917767) (lf 4764917767)) (node (lf 105014031999119) (lf 3277119) (lf 105014031999119) (lf 105014031999119)) (lf 136901614280857) (lf 53332287348761)) (node (node (lf 10403045515) (lf 13946306040904549089338) (lf 10403045515) (lf 10403045515)) (node (lf 96218610196615) (lf 3211615) (lf 96218610196615) (lf 96218610196615)) (lf 106115691405487) (lf 53332690001951)) (node (node (lf 11879456905) (lf 141304224751809) (lf 11879456905) (lf 11879456905)) (node (lf 25841409253391) (lf 3375485) (lf 25841409253391) (lf 25841409253391)) (lf 56629748359175) (lf 7047274535)) (node (node (lf 10330573028832560988168) (lf 3522841) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1515701) (lf 13758963857) (lf 59930162339885))) (node (node (node (lf 22541129293831) (lf 140204444672183) (lf 22541129293831) (lf 22541129293831)) (node (lf 123708011454623) (lf 3211591) (lf 123708011454623) (lf 123708011454623)) (lf 11585104751532957843482) (lf 103972048106303450790821912)) (node (node (lf 3020136465) (lf 17249050845) (lf 3020136465) (lf 3020136465)) (node (lf 57728185999369) (lf 3424613) (lf 57728185999369) (lf 57728185999369)) (lf 9371810785588751548590) (lf 139653010940118)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403384938639) (lf 1277980) (lf 131403384938639) (lf 131403384938639)) (lf 57729259970569) (lf 62129454243913)) (node (node (lf 1269787) (lf 3490079) (lf 1269787) (lf 1269787)) (lf 4228309015) (lf 185823505596500) (lf 8523735143)))) (node (node (node (node (lf 1106053) (lf 202317723713644) (lf 1106053) (lf 1106053)) (node (lf 156132597514260) (lf 3326251) (lf 156132597514260) (lf 156132597514260)) (lf 66524816023607) (lf 16443416725)) (node (node (lf 92919001325703) (lf 66527500640313) (lf 92919001325703) (lf 92919001325703)) (node (lf 29139809902597) (lf 3457357) (lf 29139809902597) (lf 29139809902597)) (lf 16980123821) (lf 9150562459341049888920)) (node (node (lf 2080514063) (lf 141304358887647) (lf 2080514063) (lf 2080514063)) (node (lf 58827026571307) (lf 3539313) (lf 58827026571307) (lf 58827026571307)) (lf 46734412161093) (lf 9445746397716005191840)) (node (node (lf 87421443301511) (lf 3178765) (lf 87421443301511) (lf 87421443301511)) (lf 106114751766673) (lf 129206375243915) (lf 8255299691))) (node (node (node (lf 11074183301) (lf 68727329169461) (lf 11074183301) (lf 11074183301)) (node (lf 52231030431767) (lf 3506485) (lf 52231030431767) (lf 52231030431767)) (lf 94300641405253634983526424) (lf 16577667287)) (node (node (lf 7379454317793767399556) (lf 69827377979499) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 25841275035655) (lf 3473749) (lf 25841275035655) (lf 25841275035655)) (lf 35738356146207) (lf 139103053717661)) (node (node (lf 96217938911367) (lf 141304359002361) (lf 96217938911367) (lf 96217938911367)) (node (lf 1053944578930204810) (lf 3424633) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 125908377247941) (lf 7852564549)) (node (node (lf 48929945346069) (lf 3293461) (lf 48929945346069) (lf 48929945346069)) (lf 1499317) (lf 7449698319) (lf 62129722712109))) (node (node (node (lf 10134560903) (lf 69827109511271) (lf 10134560903) (lf 10134560903)) (node (lf 8191210140627843104910) (lf 3408193) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 136901614182553) (lf 53332287332425)) (node (node (lf 13624369291) (lf 138555311341754) (lf 13624369291) (lf 13624369291)) (node (lf 127004935774343) (lf 3440993) (lf 127004935774343) (lf 127004935774343)) (lf 106115691372703) (lf 8523604059)) (node (node (lf 29139004497941) (lf 141303956250849) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142328850567594852390) (lf 3473789) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12027736550504451858438) (lf 7986798663)) (node (node (lf 101715094462601) (lf 3277083) (lf 101715094462601) (lf 101715094462601)) (lf 1482917) (lf 16175079625) (lf 69826572574827))) (node (node (node (lf 40134925950983) (lf 140204310323415) (lf 40134925950983) (lf 40134925950983)) (node (lf 106113677893777) (lf 3342663) (lf 106113677893777) (lf 106113677893777)) (lf 2056379) (lf 136903762043081)) (node (node (lf 5167620101) (lf 69827243729007) (lf 5167620101) (lf 5167620101)) (node (lf 89464347826474012186542088) (lf 3178857) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 175926223028280) (lf 193520556818520)) (node (node (lf 954862087519273109) (lf 3285391) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8781505959783715651726) (lf 1425454) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12101532526851584983048) (lf 66528037642341)) (node (node (lf 50031738724379) (lf 3260709) (lf 50031738724379) (lf 50031738724379)) (lf 7986405399) (lf 5973385285) (lf 110621361578709332567834670)))) (node (node (node (node (lf 1089541) (lf 16175194289) (lf 1089541) (lf 1089541)) (node (lf 10805813397) (lf 3408175) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 5973401671)) (node (node (lf 92918464454789) (lf 113643491687329514818043960) (lf 92918464454789) (lf 92918464454789)) (node (lf 10773348927599370608644) (lf 3440975) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16980025501) (lf 8255135819)) (node (node (lf 3154239499) (lf 140204578824415) (lf 3154239499) (lf 3154239499)) (node (lf 58827026554891) (lf 3277173) (lf 58827026554891) (lf 58827026554891)) (lf 46734143692805) (lf 194620672491620)) (node (node (lf 118207768879239) (lf 3244303) (lf 118207768879239) (lf 118207768879239)) (lf 132504104607913) (lf 59928551710789) (lf 8255266859))) (node (node (node (lf 1006706695) (lf 13724936101521842143284) (lf 1006706695) (lf 1006706695)) (node (lf 10551960982613777399830) (lf 3506487) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 101717107875993) (lf 14967038103)) (node (node (lf 352267) (lf 68727732002875) (lf 352267) (lf 352267)) (node (lf 56627600613383) (lf 3424599) (lf 56627600613383) (lf 56627600613383)) (lf 69823216705583) (lf 1135030266232471708)) (node (node (lf 1187857) (lf 141304358969585) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 3539321) (lf 7315234853) (lf 7315234853)) (lf 1026937276696404100) (lf 16443547845)) (node (node (lf 31337759285257) (lf 3277079) (lf 31337759285257) (lf 31337759285257)) (lf 1482805) (lf 7449862159) (lf 68727060930661))) (node (node (node (lf 11208351879) (lf 66528440148023) (lf 11208351879) (lf 11208351879)) (node (lf 88521357631633) (lf 3522881) (lf 88521357631633) (lf 88521357631633)) (lf 9150418326558640242840) (lf 48933972287513)) (node (node (lf 3020038155) (lf 1711436586065756268) (lf 3020038155) (lf 3020038155)) (node (lf 1035927981531652230) (lf 3539297) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 140200686117023) (lf 6376054815)) (node (node (lf 46732801155093) (lf 9482770506747171700960) (lf 46732801155093) (lf 46732801155093)) (node (lf 91277957943849737030778894) (lf 3383707) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 126458200121478) (lf 16577847527)) (node (node (lf 119307280490633) (lf 3391773) (lf 119307280490633) (lf 119307280490633)) (lf 16443154597) (lf 131956429390024) (lf 7584211047))) (node (node (node (lf 22541666164741) (lf 1144050661371723990) (lf 22541666164741) (lf 22541666164741)) (node (lf 123705863905425) (lf 3457353) (lf 123705863905425) (lf 123705863905425)) (lf 16845856939) (lf 136904298930389)) (node (node (lf 9887797112474236436484) (lf 69827243663423) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 92919941079177) (lf 3457387) (lf 92919941079177) (lf 92919941079177)) (lf 175926223028280) (lf 193520556818520)) (node (node (lf 17044108140551) (lf 3350935) (lf 17044108140551) (lf 17044108140551)) (node (lf 106114751783085) (lf 1835104) (lf 106114751783085) (lf 106114751783085)) (lf 14564270279) (lf 66527500738601)) (node (node (lf 10404368998033204142090) (lf 3211559) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 12416639127) (lf 5704818709) (lf 132507192058031)))) (node (node (node (node (lf 172037) (lf 68727597867109) (lf 172037) (lf 172037)) (node (lf 1302559) (lf 3162419) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 6376054855)) (node (node (lf 110512261111941) (lf 136905641107641) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517145063557) (lf 3162451) (lf 99517145063557) (lf 99517145063557)) (lf 1135009372759752860) (lf 123709890928845)) (node (node (lf 3154370575) (lf 140204310257855) (lf 3154370575) (lf 3154370575)) (node (lf 102816082665643) (lf 3211639) (lf 102816082665643) (lf 102816082665643)) (lf 55531042021381) (lf 15705358564)) (node (node (lf 118209782210711) (lf 3440913) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827497320616) (lf 1495254455082893380) (lf 16040943819))) (node (node (node (lf 1543626759) (lf 136905641205973) (lf 1543626759) (lf 1543626759)) (node (lf 87421577519247) (lf 3326265) (lf 87421577519247) (lf 87421577519247)) (lf 106115288703129) (lf 9076798002144061472918)) (node (node (lf 5033287691) (lf 69827243499579) (lf 5033287691) (lf 5033287691)) (node (lf 10846928735012546469894) (lf 3342681) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 69823216672799) (lf 69825498701915)) (node (node (lf 9731956873) (lf 141304358904001) (lf 9731956873) (lf 9731956873)) (node (lf 11879686309) (lf 3244411) (lf 11879686309) (lf 11879686309)) (lf 6912811079) (lf 1892455)) (node (node (lf 10330428896601853558792) (lf 3408153) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3557072917) (lf 1504262754990112782) (lf 68727060930605))) (node (node (node (lf 13356032135) (lf 13798705064517816729654) (lf 13356032135) (lf 13356032135)) (node (lf 106113677910169) (lf 3227973) (lf 106113677910169) (lf 106113677910169)) (lf 8254906427) (lf 66526963769369)) (node (node (lf 5167751179) (lf 208915598835820) (lf 5167751179) (lf 5167751179)) (node (lf 31338833174537) (lf 3260771) (lf 31338833174537) (lf 31338833174537)) (lf 105015642808479) (lf 140202833862871)) (node (node (lf 10182981059645284720644) (lf 9482761497348356702400) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 131403384971431) (lf 3506559) (lf 131403384971431) (lf 131403384971431)) (lf 57730333745223) (lf 16577781927)) (node (node (lf 7969822190145161576596) (lf 3359007) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655847) (lf 131956429357200) (lf 7584210991))) (node (node (node (lf 40133852274697) (lf 66528440393833) (lf 40133852274697) (lf 40133852274697)) (node (lf 8265006124671624773784) (lf 3195211) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 16980123835) (lf 136903762026649)) (node (node (lf 1171471) (lf 69826975096895) (lf 1171471) (lf 1171471)) (node (lf 828759099802173604) (lf 3260783) (lf 828759099802173604) (lf 828759099802173604)) (lf 17248559295) (lf 17248821471)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318524493969) (lf 2080894) (lf 97318524493969) (lf 97318524493969)) (lf 1663051) (lf 62129453998121)) (node (node (lf 102815008792731) (lf 3326247) (lf 102815008792731) (lf 102815008792731)) (lf 16577454263) (lf 14564368581) (lf 1144046262788374758))))) (node (node (node (node (node (lf 90117) (lf 1657386792662171752) (lf 90117) (lf 90117)) (node (lf 102265185853578) (lf 3244331) (lf 102265185853578) (lf 102265185853578)) (lf 1515577) (lf 14832803989)) (node (node (lf 84122371432583) (lf 66528306077785) (lf 84122371432583) (lf 84122371432583)) (node (lf 29140078370853) (lf 3375437) (lf 29140078370853) (lf 29140078370853)) (lf 12953493661) (lf 9150593986187843240136)) (node (node (lf 25839664226311) (lf 14093884496544365527102) (lf 25839664226311) (lf 25839664226311)) (node (lf 1400875) (lf 3457393) (lf 1400875) (lf 1400875)) (lf 17248559265) (lf 17248821465)) (node (node (lf 10256777044239291973655) (lf 3522823) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 106114751766697) (lf 7181393995) (lf 8255283307))) (node (node (node (lf 10000343173) (lf 66528305913909) (lf 10000343173) (lf 10000343173)) (node (lf 52228882915343) (lf 3326259) (lf 52228882915343) (lf 52228882915343)) (lf 66524279021593) (lf 7986667543)) (node (node (lf 7379382255801213173892) (lf 1153058410315055288) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1026919682631049348) (lf 3342675) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738356211759) (lf 139103322218653)) (node (node (lf 96216999387271) (lf 9445881521099197104318) (lf 96216999387271) (lf 96216999387271)) (node (lf 102816082649227) (lf 3342711) (lf 102816082649227) (lf 102816082649227)) (lf 125907840344261) (lf 7852630117)) (node (node (lf 1253401) (lf 3195157) (lf 1253401) (lf 1253401)) (lf 483381) (lf 5033746447) (lf 1126030764498567338))) (node (node (node (lf 4765048839) (lf 1135043461982617780) (lf 4765048839) (lf 4765048839)) (node (lf 7010483411371519295630) (lf 3309887) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115288604825) (lf 66526426882121)) (node (node (lf 11476787339) (lf 140204713140459) (lf 11476787339) (lf 11476787339)) (node (lf 127005338443943) (lf 3318163) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 8523620447)) (node (node (lf 792721505079378056) (lf 141304224686305) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 61026049777679) (lf 3391869) (lf 61026049777679) (lf 61026049777679)) (lf 6912925767) (lf 7986864231)) (node (node (lf 10330573028832560971784) (lf 3162395) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12416622757) (lf 16175079629) (lf 68726792233005))) (node (node (node (lf 40133315338247) (lf 136905775440087) (lf 40133315338247) (lf 40133315338247)) (node (lf 88521223381137) (lf 3227975) (lf 88521223381137) (lf 88521223381137)) (lf 1564859) (lf 123709622509769)) (node (node (lf 5167620113) (lf 16980549853) (lf 5167620113) (lf 5167620113)) (node (lf 10920724715757726105608) (lf 3359079) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9371810785588751548574) (lf 123160269340830)) (node (node (lf 99516071190661) (lf 3227907) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010555477762724118670) (lf 1294366) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 57730333745161) (lf 62129454243881)) (node (node (lf 17044376608779) (lf 3522847) (lf 17044376608779) (lf 17044376608779)) (lf 7986470967) (lf 1761493) (lf 69826438291503)))) (node (node (node (node (lf 1138821) (lf 202317723713640) (lf 1138821) (lf 1138821)) (node (lf 10537361557) (lf 3391789) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 9003002018649834291348)) (node (node (lf 110511187370119) (lf 13872496543863466164312) (lf 110511187370119) (lf 110511187370119)) (node (lf 55528894308389) (lf 3539277) (lf 55528894308389) (lf 55528894308389)) (lf 16980123805) (lf 6376087627)) (node (node (lf 3154255887) (lf 140204578889967) (lf 3154255887) (lf 3154255887)) (node (lf 58826892337163) (lf 3178869) (lf 58826892337163) (lf 58826892337163)) (lf 55530505183301) (lf 843877)) (node (node (lf 100615985504407) (lf 3244301) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607917) (lf 15705145547) (lf 7449960523))) (node (node (node (lf 13221798021) (lf 64328208916533) (lf 13221798021) (lf 13221798021)) (node (lf 52231030431759) (lf 3522869) (lf 52231030431759) (lf 52231030431759)) (lf 106115288719529) (lf 14564384919)) (node (node (lf 1138699) (lf 69827377979483) (lf 1138699) (lf 1138699)) (node (lf 56628003282983) (lf 3490133) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956079) (lf 139103053652125)) (node (node (lf 711647915559436422) (lf 141304359002353) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1053944579064422538) (lf 3449251) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 125907840311429) (lf 7852564517)) (node (node (lf 31337759301641) (lf 3326229) (lf 31337759301641) (lf 31337759301641)) (lf 1532085) (lf 7449862215) (lf 68726792478797))) (node (node (node (lf 11208302727) (lf 69827109511255) (lf 11208302727) (lf 11208302727)) (node (lf 8191210140627843072142) (lf 3440961) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7084382990303170461848) (lf 66526963769429)) (node (node (lf 13624500363) (lf 139654822969530) (lf 13624500363) (lf 13624500363)) (node (lf 127005875364007) (lf 3473761) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117047) (lf 6376087583)) (node (node (lf 46731190542357) (lf 141303956250817) (lf 46731190542357) (lf 46731190542357)) (node (lf 11142328842320922066958) (lf 3506557) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 127008023060679) (lf 7986798631)) (node (node (lf 119307280507017) (lf 3293467) (lf 119307280507017) (lf 119307280507017)) (lf 1482901) (lf 15101141137) (lf 7584211051))) (node (node (node (lf 13745036271621) (lf 140204310323383) (lf 13745036271621) (lf 13745036271621)) (node (lf 123705863938193) (lf 3375433) (lf 123705863938193) (lf 123705863938193)) (lf 12819325083) (lf 119311441666201)) (node (node (lf 5167751173) (lf 69827243728991) (lf 5167751173) (lf 5167751173)) (node (lf 10920940896786378440712) (lf 3211625) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 175926223028280) (lf 193520556818520)) (node (node (lf 954862087250813060) (lf 3293443) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8781505959783715618958) (lf 1572928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12101532535098123534344) (lf 62129454227529)) (node (node (lf 50029859659787) (lf 3309861) (lf 50029859659787) (lf 50029859659787)) (lf 93696104730989123407757334) (lf 7852466261) (lf 140203907735787)))) (node (node (node (node (lf 73733) (lf 17248952497) (lf 73733) (lf 73733)) (node (lf 14832378013) (lf 3457327) (lf 14832378013) (lf 14832378013)) (lf 35737953542169) (lf 7986683991)) (node (node (lf 110510650499205) (lf 13872496543862660726840) (lf 110510650499205) (lf 110510650499205)) (node (lf 99517413531813) (lf 3457359) (lf 99517413531813) (lf 99517413531813)) (lf 16979959965) (lf 6107521051)) (node (node (lf 25840603750407) (lf 140204578693311) (lf 25840603750407) (lf 25840603750407)) (node (lf 10994736874783114616842) (lf 3309941) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 55530236715013) (lf 1892581)) (node (node (lf 118209782161559) (lf 3293455) (lf 118209782161559) (lf 118209782161559)) (lf 132503030800529) (lf 5167996997) (lf 7181262891))) (node (node (node (lf 1543577607) (lf 139104933028069) (lf 1543577607) (lf 1543577607)) (node (lf 10551960982613777399822) (lf 3178809) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 136901614297257) (lf 16577650887)) (node (node (lf 614411) (lf 68727731871803) (lf 614411) (lf 614411)) (node (lf 30239724199943) (lf 3211609) (lf 30239724199943) (lf 30239724199943)) (lf 69823216705567) (lf 1135030266232406172)) (node (node (lf 1140973577) (lf 141304358969569) (lf 1140973577) (lf 1140973577)) (node (lf 1351139264859291684) (lf 3187075) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 1026937276964839556) (lf 16443547813)) (node (node (lf 48929945329673) (lf 3293463) (lf 48929945329673) (lf 48929945329673)) (lf 3825639461) (lf 1504262754990112838) (lf 62129722662989))) (node (node (node (lf 13355835527) (lf 69826975162455) (lf 13355835527) (lf 13355835527)) (node (lf 106113677910173) (lf 3547567) (lf 106113677910173) (lf 106113677910173)) (lf 1531963) (lf 66526426865689)) (node (node (lf 5167521803) (lf 1711436586065756268) (lf 5167521803) (lf 5167521803)) (node (lf 1384489) (lf 3162467) (lf 1384489) (lf 1384489)) (lf 105015911243935) (lf 69825364418591)) (node (node (lf 46732801187861) (lf 9482770506747171700928) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524477583) (lf 3408255) (lf 97318524477583) (lf 97318524477583)) (lf 1646665) (lf 16040911047)) (node (node (lf 101715631349897) (lf 3473693) (lf 101715631349897) (lf 101715631349897)) (lf 16443154581) (lf 123158994157712) (lf 62129856897071))) (node (node (node (lf 40133852209157) (lf 1117028512710705334) (lf 40133852209157) (lf 40133852209157)) (node (lf 123708011454617) (lf 3490121) (lf 123708011454617) (lf 123708011454617)) (lf 16845856923) (lf 123709622493337)) (node (node (lf 9887797121270329458692) (lf 69827243532351) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 101716168335497) (lf 3178861) (lf 101716168335497) (lf 101716168335497)) (lf 21475369016) (lf 23623114840)) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318524526737) (lf 1966192) (lf 97318524526737) (lf 97318524526737)) (lf 13490512009) (lf 57731139051561)) (node (node (lf 10404369013426366930954) (lf 3227943) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 16577405111) (lf 7852433429) (lf 140203907735727)))) (node (node (node (node (lf 303109) (lf 68727597867093) (lf 303109) (lf 303109)) (node (lf 17044242358287) (lf 3195187) (lf 17044242358287) (lf 17044242358287)) (lf 66524279119897) (lf 7986733143)) (node (node (lf 92919001391241) (lf 1153058410315284696) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229469349) (lf 3195219) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 139103322218709)) (node (node (lf 81604190059559036492267526) (lf 140203773386943) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218878664843) (lf 3228023) (lf 96218878664843) (lf 96218878664843)) (lf 11953940561512800755716) (lf 1876069)) (node (node (lf 118209782145159) (lf 3457297) (lf 118209782145159) (lf 118209782145159)) (lf 8855234388183685070992) (lf 13758980293) (lf 16040943787))) (node (node (node (lf 2617368583) (lf 136905641205941) (lf 2617368583) (lf 2617368583)) (node (lf 105014032031895) (lf 3391803) (lf 105014032031895) (lf 105014032031895)) (lf 136902151184565) (lf 1777753)) (node (node (lf 2885902347) (lf 67627146502203) (lf 2885902347) (lf 2885902347)) (node (lf 10847144912192706764806) (lf 3359067) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823216607263) (lf 53332690034719)) (node (node (lf 10805715087) (lf 141304358772929) (lf 10805715087) (lf 10805715087)) (node (lf 96768634470564) (lf 3277179) (lf 96768634470564) (lf 96768634470564)) (lf 4899528711) (lf 7449944167)) (node (node (lf 10330573011789929414664) (lf 3424537) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7852171301) (lf 1504262754990080014) (lf 62129722466349))) (node (node (node (lf 7305658333200028598407) (lf 13798732086115580952630) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123705863954585) (lf 3260741) (lf 123705863954585) (lf 123705863954585)) (lf 3959775259) (lf 66526426767385)) (node (node (lf 1946296325) (lf 141304224768221) (lf 1946296325) (lf 1946296325)) (node (lf 57727112241161) (lf 3309923) (lf 57727112241161) (lf 57727112241161)) (lf 140200551833775) (lf 123710025162911)) (node (node (lf 10182981059645553156100) (lf 3162371) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 131404458746027) (lf 3539327) (lf 131404458746027) (lf 131404458746027)) (lf 48933166964745) (lf 15503777959)) (node (node (lf 7969822186296669536392) (lf 3408159) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655831) (lf 712789) (lf 8523735147))) (node (node (node (lf 40134926016521) (lf 66528440393817) (lf 40134926016521) (lf 40134926016521)) (node (lf 8265006124671624773776) (lf 3244363) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12550774941) (lf 136904298930377)) (node (node (lf 17043571204107) (lf 69826438225983) (lf 17043571204107) (lf 17043571204107)) (node (lf 792726454291169416) (lf 3285391) (lf 792726454291169416) (lf 792726454291169416)) (lf 141300197744817) (lf 15101305049)) (node (node (lf 30238650327047) (lf 3547567) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849705) (lf 6107537483) (lf 66527500509225)) (node (node (lf 102814874558603) (lf 3424553) (lf 102814874558603) (lf 102814874558603)) (lf 12282290327) (lf 16443449557) (lf 1080995317913796782))))) (node (node (node (node (node (lf 90119) (lf 1657386792662171752) (lf 90119) (lf 90119)) (node (lf 1286173) (lf 3260715) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 16443416773)) (node (node (lf 92918464454791) (lf 66528306077753) (lf 92918464454791) (lf 92918464454791)) (node (lf 24741763391493) (lf 3391821) (lf 24741763391493) (lf 24741763391493)) (lf 16980123829) (lf 8265118743802991411352)) (node (node (lf 1140973575) (lf 14093884494345342271550) (lf 1140973575) (lf 1140973575)) (node (lf 32438747504683) (lf 3482023) (lf 32438747504683) (lf 32438747504683)) (lf 9445602264933327044768) (lf 15101272225)) (node (node (lf 10256777044238889312262) (lf 3178761) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 97318390276241) (lf 6107521035) (lf 7315742795))) (node (node (node (lf 11074084997) (lf 68727329300565) (lf 11074084997) (lf 11074084997)) (node (lf 52231030431771) (lf 3391797) (lf 52231030431771) (lf 52231030431771)) (lf 94298575369917379513745432) (lf 103367511432038939215052822)) (node (node (lf 7379454313395251101828) (lf 1153058410180837560) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368103) (lf 3391829) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 139103053717709)) (node (node (lf 96217938927759) (lf 9445881518900173848766) (lf 96217938927759) (lf 96217938927759)) (node (lf 129205167055019) (lf 3375481) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342661) (lf 7315693637)) (node (node (lf 13745439023113) (lf 3227925) (lf 13745439023113) (lf 13745439023113)) (lf 483383) (lf 7449862219) (lf 68727060930667))) (node (node (node (lf 79187223900077411688054791) (lf 1135041811574325428) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8191075032088930599054) (lf 3350935) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136902151184553) (lf 48934106505241)) (node (node (lf 13624270987) (lf 140204713140411) (lf 13624270987) (lf 13624270987)) (node (lf 100616656707719) (lf 3375457) (lf 100616656707719) (lf 100616656707719)) (lf 140200686117051) (lf 6510338079)) (node (node (lf 1220629) (lf 141304224686273) (lf 1220629) (lf 1220629)) (node (lf 61027123585039) (lf 3416479) (lf 61027123585039) (lf 61027123585039)) (lf 5839052807) (lf 7449927751)) (node (node (lf 84122774184073) (lf 3195163) (lf 84122774184073) (lf 84122774184073)) (lf 12416622741) (lf 15101173905) (lf 110016824868412175078228012))) (node (node (node (lf 22541666164743) (lf 136905775440055) (lf 22541666164743) (lf 22541666164743)) (node (lf 106113677893785) (lf 3260743) (lf 106113677893785) (lf 106113677893785)) (lf 1532075) (lf 136904298930391)) (node (node (lf 5167751185) (lf 1153060609606975708) (lf 5167751185) (lf 5167751185)) (node (lf 10920940896786378440740) (lf 3424615) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 9371806279240076607646) (lf 139652943757470)) (node (node (lf 117108257235077) (lf 3252619) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 1376296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532535098123534404) (lf 66527500755017)) (node (node (lf 32437673631771) (lf 3178789) (lf 32437673631771) (lf 32437673631771)) (lf 3691307031) (lf 1753300) (lf 7449927727)))) (node (node (node (node (lf 1138823) (lf 202317723697256) (lf 1138823) (lf 1138823)) (node (lf 121506572230805) (lf 3522861) (lf 121506572230805) (lf 121506572230805)) (lf 66524279136297) (lf 1761367)) (node (node (lf 110512261111943) (lf 13872496543863466164280) (lf 110512261111943) (lf 110512261111943)) (node (lf 10773348923201055662084) (lf 3359055) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 12148121757) (lf 8255168603)) (node (node (lf 25840603750411) (lf 140204578889951) (lf 25840603750411) (lf 25840603750411)) (node (lf 32438747488267) (lf 3195253) (lf 32438747488267) (lf 32438747488267)) (lf 42336097181701) (lf 876645)) (node (node (lf 118208171548823) (lf 3293453) (lf 118208171548823) (lf 118208171548823)) (lf 132503030833297) (lf 15705137290) (lf 7449960491))) (node (node (node (lf 882795696851320965) (lf 13724936103172250566708) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 10551816850382935736334) (lf 3359031) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 106115288719513) (lf 14967038151)) (node (node (lf 122891) (lf 69827377979451) (lf 122891) (lf 122891)) (node (lf 30239321546759) (lf 3539285) (lf 30239321546759) (lf 30239321546759)) (lf 69823350956063) (lf 1135030266232471756)) (node (node (lf 783705509597364358) (lf 141304359002337) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1417261) (lf 3473785) (lf 1417261) (lf 1417261)) (lf 954875284611965060) (lf 6778560549)) (node (node (lf 48929945346057) (lf 3162391) (lf 48929945346057) (lf 48929945346057)) (lf 1532087) (lf 6375923727) (lf 68726792478765))) (node (node (node (lf 13355786375) (lf 69827109511223) (lf 13355786375) (lf 13355786375)) (node (lf 8191210140077751713934) (lf 3473729) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9150449853405433594024) (lf 53332287332377)) (node (node (lf 909820593553129611) (lf 2072701) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1035923583082487942) (lf 3490145) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691307167) (lf 69825364451359)) (node (node (lf 29138736029701) (lf 141303956119745) (lf 29138736029701) (lf 29138736029701)) (node (lf 11142328850567594852366) (lf 3539325) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 117661167575174) (lf 6912794663)) (node (node (lf 119309428007063) (lf 3326235) (lf 119309428007063) (lf 119309428007063)) (lf 2007221) (lf 16174882961) (lf 62129856929839))) (node (node (node (lf 22541129293829) (lf 140204310192311) (lf 22541129293829) (lf 22541129293829)) (node (lf 123708011454621) (lf 3408201) (lf 123708011454621) (lf 123708011454621)) (lf 16845889723) (lf 136903762043033)) (node (node (lf 5167751197) (lf 69827243728959) (lf 5167751197) (lf 5167751197)) (node (lf 10920940896786378424328) (lf 3359083) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 175926223028280) (lf 193520556818520)) (node (node (lf 954862087519248516) (lf 3318163) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8781505959233624260750) (lf 1638472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12101532535098123517960) (lf 62129454227497)) (node (node (lf 50031738740763) (lf 3326245) (lf 50031738740763) (lf 50031738740763)) (lf 12819308727) (lf 5973385237) (lf 132507192090799)))) (node (node (node (node (lf 1409359877) (lf 140753663541424) (lf 1409359877) (lf 1409359877)) (node (lf 14832345237) (lf 3506479) (lf 14832345237) (lf 14832345237)) (lf 66524816023605) (lf 5973401623)) (node (node (lf 92919001325701) (lf 13872496542763149099064) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119098552453) (lf 3490127) (lf 95119098552453) (lf 95119098552453)) (lf 1135012671697354924) (lf 8255135771)) (node (node (lf 2080497671) (lf 140204310388959) (lf 2080497671) (lf 2080497671)) (node (lf 10994736881380184383498) (lf 3342709) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 55531042086981) (lf 1925349)) (node (node (lf 100615985488007) (lf 3375377) (lf 100615985488007) (lf 100615985488007)) (lf 132504104607889) (lf 7315497035) (lf 109412288176133265261412394))) (node (node (node (lf 2617319431) (lf 139104933028053) (lf 2617319431) (lf 2617319431)) (node (lf 10551960982613777367054) (lf 3211577) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 136901614297241) (lf 14430036119)) (node (node (lf 1812062219) (lf 69827243630683) (lf 1812062219) (lf 1812062219)) (node (lf 56628003266567) (lf 3277145) (lf 56628003266567) (lf 56628003266567)) (lf 34638307647519) (lf 1826911)) (node (node (lf 149534722342920) (lf 141304358969537) (lf 149534722342920) (lf 149534722342920)) (node (lf 11879686315) (lf 3195259) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 15369543845)) (node (node (lf 48932092846101) (lf 3326231) (lf 48932092846101) (lf 48932092846101)) (lf 3825639445) (lf 1504253957554880526) (lf 62129722662957))) (node (node (node (lf 11208417415) (lf 69826975031351) (lf 11208417415) (lf 11208417415)) (node (lf 123705863954589) (lf 3178821) (lf 123705863954589) (lf 123705863954589)) (lf 4228341803) (lf 66526963769417)) (node (node (lf 3020136459) (lf 208915598884980) (lf 3020136459) (lf 3020136459)) (node (lf 31338833174565) (lf 3195235) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866543) (lf 8523603999)) (node (node (lf 10182836931263069331460) (lf 9482770506747171569856) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105015105904807) (lf 3441023) (lf 105015105904807) (lf 105015105904807)) (lf 48933166964805) (lf 16040911015)) (node (node (lf 6789122479188201341064) (lf 3490077) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 131955087179920) (lf 8523751535))) (node (node (node (lf 40134925950981) (lf 1144050110474928310) (lf 40134925950981) (lf 40134925950981)) (node (lf 123708011454609) (lf 3539273) (lf 123708011454609) (lf 123708011454609)) (lf 12953542829) (lf 136903762026697)) (node (node (lf 9887797121271134765060) (lf 69826975227999) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 101716168319113) (lf 3244397) (lf 101716168319113) (lf 101716168319113)) (lf 12953575601) (lf 141302345490653)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 2031736) (lf 132503030849709) (lf 132503030849709)) (lf 14564270277) (lf 66528037642313)) (node (node (lf 10404369013426501148682) (lf 3260711) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 12819292327) (lf 12544308436063486509076) (lf 140203773485231)))) (node (node (node (node (lf 565253) (lf 68727597867061) (lf 565253) (lf 565253)) (node (lf 34636696870935) (lf 3227955) (lf 34636696870935) (lf 34636696870935)) (lf 35737953443865) (lf 6376054807)) (node (node (lf 110511187435657) (lf 1153058410315284664) (lf 110511187435657) (lf 110511187435657)) (node (lf 125905424130181) (lf 3227987) (lf 125905424130181) (lf 125905424130181)) (lf 35738356244527) (lf 123709890928797)) (node (node (lf 87420906365067) (lf 9445881521099734106334) (lf 87420906365067) (lf 87420906365067)) (node (lf 129204361732267) (lf 3252619) (lf 129204361732267) (lf 129204361732267)) (lf 11953940565910847266820) (lf 7315726437)) (node (node (lf 963857191877664902) (lf 3490065) (lf 963857191877664902) (lf 963857191877664902)) (lf 8855301943827497320592) (lf 120960038027460) (lf 16846250187))) (node (node (node (lf 4764852231) (lf 136905641074869) (lf 4764852231) (lf 4764852231)) (node (lf 122606218076311) (lf 3506491) (lf 122606218076311) (lf 122606218076311)) (lf 101716973658265) (lf 53332287348809)) (node (node (lf 5033385995) (lf 13946306041455445884986) (lf 5033385995) (lf 5033385995)) (node (lf 10847144912193109417990) (lf 3391835) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 96114251527134608856891438) (lf 6510338135)) (node (node (lf 11879456911) (lf 141304224751857) (lf 11879456911) (lf 11879456911)) (node (lf 1433647) (lf 3309947) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 7986815079)) (node (node (lf 10330573028832560988180) (lf 3473689) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 7852171285) (lf 15101173961) (lf 68726792429645))) (node (node (node (lf 1122313) (lf 140204444672231) (lf 1122313) (lf 1122313)) (node (lf 106113677910161) (lf 3293509) (lf 106113677910161) (lf 106113677910161)) (lf 8254873643) (lf 103971162662587912732344344)) (node (node (lf 3020038149) (lf 16980599029) (lf 3020038149) (lf 3020038149)) (node (lf 31338833158153) (lf 3342691) (lf 31338833158153) (lf 31338833158153)) (lf 140200551833759) (lf 140202833862815)) (node (node (lf 86321931657349) (lf 3187075) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384971407) (lf 1179664) (lf 131403384971407) (lf 131403384971407)) (lf 57729259986953) (lf 1108016365720617126)) (node (node (lf 7969822190145161576584) (lf 3440927) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7986421815) (lf 745557) (lf 69826438324271))) (node (node (node (lf 40134926082057) (lf 66528440393785) (lf 40134926082057) (lf 40134926082057)) (node (lf 8265006124671624741008) (lf 3260747) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16980074669) (lf 123709622395033)) (node (node (lf 25839664226315) (lf 14093884496544902529118) (lf 25839664226315) (lf 25839664226315)) (node (lf 828755251310133384) (lf 3375473) (lf 828755251310133384) (lf 828755251310133384)) (lf 12953526433) (lf 141302345474265)) (node (node (lf 47830836371463) (lf 3358983) (lf 47830836371463) (lf 47830836371463)) (lf 106114751783057) (lf 7181279307) (lf 108807751456828358694338600)) (node (node (lf 102815008776331) (lf 3457321) (lf 102815008776331) (lf 102815008776331)) (lf 16577388711) (lf 14564368533) (lf 1144045712696983726))))) (node (node (node (node (node (lf 141837671120900) (lf 1657386792662171752) (lf 141837671120900) (lf 141837671120900)) (node (lf 1946378261) (lf 3309867) (lf 1946378261) (lf 1946378261)) (lf 35737953558553) (lf 14295802005)) (node (node (lf 110510650499207) (lf 66528305946681) (lf 110510650499207) (lf 110510650499207)) (node (lf 55528357437477) (lf 3440973) (lf 55528357437477) (lf 55528357437477)) (lf 12953428125) (lf 9150593986187843240088)) (node (node (lf 25840603766799) (lf 141304358953199) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841543503883) (lf 3506545) (lf 25841543503883) (lf 25841543503883)) (lf 1613893) (lf 17248821409)) (node (node (lf 10256777044239291965446) (lf 3260681) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 132503030833321) (lf 12175328519691929477130) (lf 7315742763))) (node (node (node (lf 13221568645) (lf 68727329300533) (lf 13221568645) (lf 13221568645)) (node (lf 34636696838159) (lf 3473717) (lf 34636696838159) (lf 34636696838159)) (lf 94300641436780481776877592) (lf 14967054551)) (node (node (lf 7379454317793767399558) (lf 2056315) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 30239724216359) (lf 3424597) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956087) (lf 121510330736797)) (node (node (lf 96217938911371) (lf 9408965512754617893054) (lf 96217938911371) (lf 96217938911371)) (node (lf 129204361715851) (lf 3408249) (lf 129204361715851) (lf 129204361715851)) (lf 125908377215173) (lf 7315693605)) (node (node (lf 31337759301653) (lf 3277077) (lf 31337759301653) (lf 31337759301653)) (lf 168229171806260) (lf 6375956495) (lf 62129722712141))) (node (node (node (lf 9597689991) (lf 2023543) (lf 9597689991) (lf 9597689991)) (node (lf 8191210140627843104918) (lf 3375425) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 66526426882073)) (node (node (lf 11476885643) (lf 140204578791611) (lf 11476885643) (lf 11476885643)) (node (lf 127005875314855) (lf 3408225) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372719) (lf 69825498701855)) (node (node (lf 15944596496389) (lf 141304224555201) (lf 15944596496389) (lf 15944596496389)) (node (lf 11142112669538808283150) (lf 3441021) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 6912794631) (lf 7449927719)) (node (node (lf 101715094462613) (lf 3244315) (lf 101715094462613) (lf 101715094462613)) (lf 16443187381) (lf 16174915729) (lf 1957999))) (node (node (node (lf 40133852209159) (lf 136905775308983) (lf 40133852209159) (lf 40133852209159)) (node (lf 123705863938201) (lf 3293511) (lf 123705863938201) (lf 123705863938201)) (lf 1532059) (lf 123709622509721)) (node (node (lf 3020136453) (lf 2089087) (lf 3020136453) (lf 3020136453)) (node (lf 10920940888539839889416) (lf 3457383) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1581121) (lf 1843297)) (node (node (lf 117110136316053) (lf 3260675) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781442908838841073806) (lf 1409068) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12101460469257547055112) (lf 57731273269289)) (node (node (lf 50029859676187) (lf 3195173) (lf 50029859676187) (lf 50029859676187)) (lf 7986405415) (lf 1744981) (lf 8523735087)))) (node (node (node (node (lf 9262121092) (lf 17248952559) (lf 9262121092) (lf 9262121092)) (node (lf 14832345243) (lf 3359023) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 6376071255)) (node (node (lf 84122371432581) (lf 13872496543863466033208) (lf 84122371432581) (lf 84122371432581)) (node (lf 10773348927599102173188) (lf 3408207) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 16980025517) (lf 6376087579)) (node (node (lf 2080497675) (lf 140204578889919) (lf 2080497675) (lf 2080497675)) (node (lf 58827831894059) (lf 3228021) (lf 58827831894059) (lf 58827831894059)) (lf 55531042054213) (lf 876647)) (node (node (lf 100615582834823) (lf 3326221) (lf 100615582834823) (lf 100615582834823)) (lf 106114751733905) (lf 1679437) (lf 8255266891))) (node (node (node (lf 1105927) (lf 13724918087123332661300) (lf 1105927) (lf 1105927)) (node (lf 10551960965571011592206) (lf 3424567) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 136902151184567) (lf 16577716439)) (node (node (lf 221195) (lf 68727732002907) (lf 221195) (lf 221195)) (node (lf 56628540153895) (lf 3359063) (lf 56628540153895) (lf 56628540153895)) (lf 34638576082975) (lf 1008927826794610844)) (node (node (lf 783713206178758790) (lf 141304359002305) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7315234859) (lf 3506553) (lf 7315234859) (lf 7315234859)) (lf 1026932878649892996) (lf 107598678076773038304034852)) (node (node (lf 48932092846103) (lf 3211543) (lf 48932092846103) (lf 48932092846103)) (lf 12483739828) (lf 7449665551) (lf 59930564993069))) (node (node (node (lf 10134610055) (lf 66528440279127) (lf 10134610055) (lf 10134610055)) (node (lf 88521357631641) (lf 3506497) (lf 88521357631641) (lf 88521357631641)) (lf 9150449853405433594008) (lf 66526426865737)) (node (node (lf 1946296331) (lf 68727732084845) (lf 1946296331) (lf 1946296331)) (node (lf 1035927981128999046) (lf 3514795) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 140200686117039) (lf 8523604055)) (node (node (lf 46730922074117) (lf 141303419248833) (lf 46730922074117) (lf 46730922074117)) (node (lf 11142328850567594819598) (lf 3359103) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 126457260597382) (lf 108203214782563847118569510)) (node (node (lf 101715631349909) (lf 3375389) (lf 101715631349909) (lf 101715631349909)) (lf 12148056213) (lf 16175079569) (lf 69826572574823))) (node (node (node (lf 40133315338245) (lf 135805189939383) (lf 40133315338245) (lf 40133315338245)) (node (lf 106113677861009) (lf 3424585) (lf 106113677861009) (lf 106113677861009)) (lf 12550758555) (lf 123709622493385)) (node (node (lf 9887652997286160580612) (lf 69827243663455) (lf 9887652997286160580612) (lf 9887652997286160580612)) (node (lf 101716168335525) (lf 3391851) (lf 101716168335525) (lf 101716168335525)) (lf 21475369022) (lf 23623114846)) (node (node (lf 1237015) (lf 3326211) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 1671244) (lf 97318524526761) (lf 97318524526761)) (lf 13490512069) (lf 66527500738633)) (node (node (lf 10404224882845128286218) (lf 3162407) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 12416639143) (lf 7852433477) (lf 140203907735783)))) (node (node (node (node (lf 4630585349) (lf 2007157) (lf 4630585349) (lf 4630585349)) (node (lf 990879889489084564) (lf 3522863) (lf 990879889489084564) (lf 990879889489084564)) (lf 31339638497305) (lf 52232775720983)) (node (node (lf 110511187370117) (lf 136905775554745) (lf 110511187370117) (lf 110511187370117)) (node (lf 125905692598437) (lf 3539279) (lf 125905692598437) (lf 125905692598437)) (lf 1135012671697354908) (lf 12765696389844702937114)) (node (node (lf 3154239495) (lf 140204310388927) (lf 3154239495) (lf 3154239495)) (node (lf 10994736881380318601226) (lf 3162487) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 55530505150469) (lf 1925351)) (node (node (lf 118208171532423) (lf 3408145) (lf 118208171532423) (lf 118208171532423)) (lf 7084346957107568115856) (lf 7315497029) (lf 16846282987))) (node (node (node (lf 4764803079) (lf 139104933028021) (lf 4764803079) (lf 4764803079)) (node (lf 86441664369572064459407374) (lf 3309881) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115288703145) (lf 16577650839)) (node (node (lf 2885804043) (lf 69827243630651) (lf 2885804043) (lf 2885804043)) (node (lf 56628540137479) (lf 3293529) (lf 56628540137479) (lf 56628540137479)) (lf 69823216672815) (lf 6510338139)) (node (node (lf 97316511015049) (lf 141304358904033) (lf 97316511015049) (lf 97316511015049)) (node (lf 11611234469) (lf 3219847) (lf 11611234469) (lf 11611234469)) (lf 5839069255) (lf 134155788124324)) (node (node (lf 48932092846089) (lf 3375385) (lf 48932092846089) (lf 48932092846089)) (lf 7852204085) (lf 1504262753647902734) (lf 68727060930637))) (node (node (node (lf 13355901063) (lf 13798732086666477748278) (lf 13355901063) (lf 13355901063)) (node (lf 88521357598865) (lf 3195205) (lf 88521357598865) (lf 88521357598865)) (lf 4228341787) (lf 53332287234073)) (node (node (lf 5167620107) (lf 208915598884972) (lf 5167620107) (lf 5167620107)) (node (lf 22542605918217) (lf 3228003) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866527) (lf 105785658228184424664186910)) (node (node (lf 10182981046451145187332) (lf 9482770506746634698944) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 96218744414351) (lf 3473791) (lf 96218744414351) (lf 96218744414351)) (lf 40136939708425) (lf 16577781959)) (node (node (lf 7969714099905612644488) (lf 3522845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228325431) (lf 131956429389968) (lf 69826572574767))) (node (node (node (lf 22541666230281) (lf 2039929) (lf 22541666230281) (lf 22541666230281)) (node (lf 8264866511433774596240) (lf 3162443) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12953542813) (lf 119311307448473)) (node (node (lf 9887797121271134814212) (lf 69826975227967) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 3260781) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953575585) (lf 15101321433)) (node (node (lf 47830433718279) (lf 3482023) (lf 47830433718279) (lf 47830433718279)) (node (lf 106114751783081) (lf 2064508) (lf 106114751783081) (lf 106114751783081)) (lf 972888033719779464) (lf 66528037642281)) (node (node (lf 87421711769739) (lf 3309863) (lf 87421711769739) (lf 87421711769739)) (lf 12819292311) (lf 14832836821) (lf 140203773452463)))) (node (node (node (node (lf 4630683653) (lf 66528306045013) (lf 4630683653) (lf 4630683653)) (node (lf 52228882915351) (lf 3277107) (lf 52228882915351) (lf 52228882915351)) (lf 66524816023593) (lf 7986667591)) (node (node (lf 110512261177481) (lf 9445854497302812229816) (lf 110512261177481) (lf 110512261177481)) (node (lf 125905692565637) (lf 3277139) (lf 125905692565637) (lf 125905692565637)) (lf 35738356244511) (lf 139103322218701)) (node (node (lf 96216999387275) (lf 9445881521099734106302) (lf 96216999387275) (lf 96216999387275)) (node (lf 102815948431499) (lf 3277175) (lf 102815948431499) (lf 102815948431499)) (lf 11953940565911115702276) (lf 7852597349)) (node (node (lf 963870386017198214) (lf 3522833) (lf 963870386017198214) (lf 963870386017198214)) (lf 8855301943827363070096) (lf 6375956551) (lf 16846250155))) (node (node (node (lf 2617434119) (lf 139104664330421) (lf 2617434119) (lf 2617434119)) (node (lf 122608365592731) (lf 3211583) (lf 122608365592731) (lf 122608365592731)) (lf 136901614280873) (lf 66526963769431)) (node (node (lf 5033517067) (lf 13946297033705294348346) (lf 5033517067) (lf 5033517067)) (node (lf 100617059377319) (lf 3473755) (lf 100617059377319) (lf 100617059377319)) (lf 96114251522628260181950494) (lf 69825498701911)) (node (node (lf 10805715081) (lf 141304224751841) (lf 10805715081) (lf 10805715081)) (node (lf 34637770743847) (lf 3342715) (lf 34637770743847) (lf 34637770743847)) (lf 47833655336967) (lf 7047274567)) (node (node (lf 84628054252196339615170568) (lf 3490073) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11363716797751741415444) (lf 16174915785) (lf 68726792429613))) (node (node (node (lf 13745036271623) (lf 140204444672215) (lf 13745036271623) (lf 13745036271623)) (node (lf 123705863954577) (lf 3342661) (lf 123705863954577) (lf 123705863954577)) (lf 8254873627) (lf 103972048137830297584173080)) (node (node (lf 5167521797) (lf 16980599005) (lf 5167521797) (lf 5167521797)) (node (lf 57728185999397) (lf 3391845) (lf 57728185999397) (lf 57728185999397)) (lf 140200551768223) (lf 140202699579551)) (node (node (lf 99516339658901) (lf 3195139) (lf 99516339658901) (lf 99516339658901)) (node (lf 131404458746023) (lf 1245208) (lf 131404458746023) (lf 131404458746023)) (lf 57730333745221) (lf 66528037642343)) (node (node (lf 7969822190145161560200) (lf 3473695) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228309031) (lf 745559) (lf 7449960495))) (node (node (node (lf 79790579942186610048679940) (lf 66528440295513) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8265006124671490523280) (lf 3293515) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 16980074653) (lf 136904298930329)) (node (node (lf 1140973579) (lf 14093884496544902529086) (lf 1140973579) (lf 1140973579)) (node (lf 828759099802173576) (lf 3408241) (lf 828759099802173576) (lf 828759099802173576)) (lf 17248559289) (lf 17248821469)) (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 5167996939) (lf 1925227)) (node (node (lf 86871888846986) (lf 3506473) (lf 86871888846986) (lf 86871888846986)) (lf 16577388695) (lf 14832804037) (lf 1974385))))))
set_option maxRecDepth 524288 in
private def p697822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x330632c86ed158e25cc5a188d711b232fe34a881d183932f63778cbb98b6203265ccb051605329e6468ac8843f05145b081e1042e30dc5b8821f0bc9322e61086c71915087e0a28b6103c2085c5fb8b7719662d9c2f385f70c021a9c5b787c3197232b4653821f194a056c5b989a1126225745bc895b18421b1c0038b4112fe276408a8234997322946534c3796c232cc5b38bf716ee17942f386a716de30dc3e1845703de270c4ae89a102b60ed41de8cb791b232d65a18973149213ca659c48d08f60eba61ec247049204840cf4c3796c21a9c61e8b6f076a0ef43e18c36987f05141038b6103c22fdc5bb8217015e00645af8c69187e0864658cc55195532be1de88d8995b0ed41de8c3789da30dc46c4cab83b2077c02481a0995324c45ba4ca799462dd2652c7b909de29244b98b4311ae236422f8c1f8d2a307a651c4210cb232862768c9f949e25e456686f2843f087c0d381a9193b13b464dc6ed149e32665678acc992f13bc64acb0319272c145264c918382323e5258c8d965626ea61ecb7116c205142f386a702b62dbc4d087c312ba270c61e81ef03e2117c34788d719172d0c4b98a49158e13b40da86ec99131b6449089250f2e2322643cb75190b2f7c63f4c8396120bac500c97b140132064bd8b4c98ff219c4514c7d885a064c6354c7996c21a742f2860d09162ddc2438b670d422dbc3e1848308ee0ebc1ea814507ee0fb426384cb16d22de46358b5f18e231e446b8903168231ee5a88b4e98f31f5c2e78b7298e322b434a81f3138e259450e8a9d074e05442f04c6b8cce0762628c14516c2078410b848b090611dc1d7858f085a314463981d898a305145b081e1042e122c5bb848716ce120c23b83af16e231ac3e1858f085a0ffc6388b7518ee31e42828c5118e6077a628c7c3013a026c5b68b6518a22de4374893915962dcc4bb8b03182d31e61ca838f16e62d943bb8c5e98ef18ec32a81df18eb02745b64c718b1e31c4639c5f70d5931c65bb87c3028a077c451809d0136252c49a8b6d16ca2dcc5bc8c17184231be57f8c6d968a2d0a635c42d028a0fdc26581d916f218ec6284c699312262c4ae896513862694633c15502ae0e8c632c5dd03e531463e18c5098c71a742f281990db6091a630cac712e62d0c46b88d908be207460dcc1b03dd024e0498b6c98b313240f0850506fa0e541c78b6916e62d943dc877718c2091c1ff8c5898c31ad462fc80d18bb1ba462dcb03160a2b2a62cc7d910122bfc4b98b4311ae30844538c5792422de262ac5f70bc92ec65d88b4298a70ffc43086e1048d31466108b43189f25cc56386e8989b13240c5842d048e07642fb8c4b8c4e1792623c18b188e020c09081d70c4e0912623c18b188e189c123824507da04740ea8c49811e003a623c18b03b2075c1f6808f0486311608e800e9887100c20f8c2b03a9310643384350cda227a61fcb5d119a05141038b6103c2085c057801901e203bc2c78c3d12ba26840ab85e70d5930f63e1832d0b1e2d7c5b888cd09ce270c58b81ef03e20e94229845f08ae177c347849511ae1ab41e083cd16822d0c2fb81df12fe25cc04e809b169e2b1c57f8b6d16ca1ba460b865516e62dd4452893116f230ee48089030e86216261cc4ab16d130de5a18b45149130d620f84ea98670fb40ec4c31884213aa617c3ed075d30b6201840503be30ae04d8b649853235446b8723105d309e29d85b4984b217c4514c238a76159a610c8d711b222b445583bd183f17cc60ec1f31837056c60cc9c31666268260bc7791019305624d84ad16c604941254c1397be228a608c3f307da2482607c3ab075a112a14cc00b052a0a6419483af17ce21845f74c0d852a0bdc2478c0b857e0eba604c27103b92ff64308bfd075d301e41a8837106617941d78bd50db2217c26d892497cf13545f34be18db22f82602cb7f0b1a032c1b64c038d361792600c6d917ff217c4904bf990662fe45ea885f123d2ff61e088a497f72ccc4f24bf9906a17925fbc49108fe0eba5fac16f028a06945f9c1d516bd2fc6419889c97df1fd4461891e97db2e7c21a8b6500fa2d7a5efc66517bd2fae5b6807b16c92fa648e8925118a2f9e26d83ae97cb051c0a58bb697c714342848bb7800e2edc2f04be190be18e25efc6710bc92f76091811f001d2f6e07c86d504652f66186810d06992f5e44b830097ab1fd43fb871897a7206444a4bd191b222545e6cbcd16852f3e583880a979b2d1459344cf899e2da25e5cb4515092f2644a888f0ebe216a5e3c9d5178b2b3c5a54bc38d8a1baa5e0c7a9177f2b6c3884bbd860a0d325ddc00712da25aa5dcc007176f2a7c5dacafb12cd2ece48e8b78886f10ac21b83ae975708245d586f297632d145634baf893e13b25d6c7ed16d12eae5638ba9968a27425d3c6f1174b27645a88ac497471fcc5bc4ba1914a228c41b8865075d2e7e21f8433075d19be3ba88948cc7198c33785e484bf097c5ae4b9d894213b25cdc31b06752e663af87690e212e5e24f86bb03da08c45cac233007206125c9c3ff031a21ca5c3c421170e02845af4b918eea19544454b8f96ca0b0c5b44b8d8f661e9c3884b8b901a20243b48b8097131adc35e85e0970f100c20f8b8585fa2d925c1c7750caa15925c0c7cb0fa21c425bfc0c50b192df63dd880c96f7225444583dd10b5) (q (ReplayFast.packedGroup 6 0x17412382450936342e07c8d0989de341e64981349a0b2d7c5b18145040e2d840f08217015e00642f385f70d4e055c5b789a101ca25745b389c3196607bc0f8818b08ae1a3c0ec8d038dde100c680cad1189e13b267fc5e102b633f634a83bd11a933ee31b862f048d33e644e8629114933de1d38cf582b6117c679c5f311a933c63798cef826a33b65658ceb960a266a674c13519cf13cc649cc9313353396527846312f2091c5668cc98d6a1bba620cc411983163c3564cbf95a2314e2778c4f92f62942620c5f70d4e2dbc0728b67196610d40c581d8843f081c5b0814503c2087c23b8483075e0f542438b6709162ddc5ae821716e202bc00c8c41189e32fc30686ad0b1e03c44c48c6912ba256c50c8ad3000e33046648b750cb21bcc5628ac712fe25cc5a78b4318a61ee43d687bf16e61c4449c8b790d8e31c442488d51202207422b83a699932d842438b6709162ddc62cc94b126a2dcc5bc87b918b133060b883af19922dd432c8cc119ca1414201842b16ca01940e089bb12ea2b245e14ce586fa0e541c78b6916e62d94211877700ca0aa40e08ce385d626f44fecb0513f933260178867085e228c31d862b19821414200837d071e0b3438988451139330624d84c709962da45bc81130d8e2e9c11a4cbf989e179260cc1f318320552628c8a316e9313e5b0814503c2121c5b3848b16ee120c23b821716e2179c2fb86010d4e2dbc3e18c4f18a233046648b750cb21bcc56389731686235c46c845f197d332649a8b7918b31b1c62c4cc1875e2ddc664842f16ea19643798ac712e62d0c46b8c21114e117c5bc8cc10d6a3042664c505072a0e3c5b98b65114a2dd432c8cc38eee32ee65d86f298a32d840a281e1042e1a9c5b785e716e22d7c0ab8c5113421aec3608c6192ba2a642f04c4f96c2122c5bb848716ce1a9c5b787c30bee11dc24183af028a0fdc1f684cb09f20fe40ec8b7911462d7c3638c2116ea2d0c32c8c4e988305141038b6103c2087c2458b5d042e02bc00c8c1d01e2163c498814516c20784245858f042e31043564c5391ae236422f881d074d31060a28b6103c2122c5bb848716ce1f0c10b847709060ebc5b18c4d16be2dc42f385f718a631046618b750cb231843794cc3926a2de43618c5999863082629c4c903c20fc4217824716ea1ad432c8cc10dda117c5e2cacd178a235a620c14503c231345af84c916ee2dc461c8b750cb2316261ccc531145087e5ae8145040e2d840f0821716e202bc00c8b6b043e0ea41d683d519922ddc35484930d56238446f88e316ce2dbc2f28c391882126c256822509522de45b4886d123e1f1c3f98b7319c31eec66fc80919bb316c3774cd78fd61c62620cb6b1872310466b840307e613b45278979159a1bcc31d86591137226c5ba4cd799ae293c4bc8acd0de618ec32c8cdb914a2dd266bc4ed08422dd463ac86711393106306814516be064c6208b75188613b45278979159a335c0ab89a112ba2a642f086bb0dda18ec32a8c7503ad335e2f68bc2987307845b1819919ae126c12382430dbe049461c8b7899af05140f08b63188e2d7c30683d519b6270c4e289c712ba25844b289a11632287454e8cd7074e0ed40a884ed0bc2293c3478cc592f2331266bc14503c2311c5af81990c1a0e8c22f815b0c9a335c12382430d6a1b7c09286ed16f22da456287e712fe2d3c4814cd789ba335c3618b7899b705140f08b63188e2d7c0cc860d03de07c41d1845b08be1774347815b1342257458b8cd7048e090c36f80f9024a2de45b487e70dde0d345628cd996a2283a66bc3d509ba13645bc8b6909de291c527897f12f22d3c566890112061bb43f1865910b133265b58207015e00644668495065a03bc4c4898b18d230744ae8965138628644d28cc899a333442764cd58122003a664ccd508ae332266accd3074e056c22f864d0be623545d886f299a70e8c1da81f309da322e35d8c3794a21bbc4bd8ad0843f2dac0a2820716c2078410b8b71015e00645fb8b771966087c20183c1092a114c61b8c8b0bc61ab42c780f11312262c4ae8965138626940f985dd0d2a056c27983bd19a3294464088d4991705141038b6103c22fdc65983c1092a114c2018b6716ee2dac10b80af0032322c3e18ccf96de1a9c2f24c8b983e12941128c8b12e62d0c46b88d90d2a0ef40f98ccd874e332e4e38b1d1439307e2768cad149225cc5a188d7183e236261bc145040e2d840f08bf716ba085c0578019183a03c42c78c371263178c356421f96e22dac0a2820716c207845fb8b77042e02bc00c821f0bc61ab42c780f1131225744e18a19183a24c422b84a5199308940f983a70d2a0ef446a8cc3968625cc645cac70ddd24c60578019040e163c078898912ba31a460e898b12ca26944e18b6119662d9c5fb8b7716ba328c5ba8cc319161ee45b984ef1262293c5bc8cc792f21b1c662cacd0ddd322e60e8c69195a322c6528b7912622dca661c20716c232cc5b38bf716ee02bc00c8cc30f72171c5b94cc396c22fdc5bb8cad1916056c5bc85dd10be07cc44e8c3f88a60f341d74c1d931625944d2898912ba270c0f781f1074617740ad421f840e2d840a281e119662d9c5b88bf716ee2d7410b80af003230fc61b821f08ae08942f28b610bce1a9c5b787c30dde2b1c4b98b4311ae236434a83bd1839) (ReplayFast.packedGroup 6 0x307c24d84a51afa33fc42388d9179a223a60fc4ed183e29446408d3e9b0f196c2e58b6c9b0b2f7c42f88a31afa30be1e08463185d360e1038b6103e205140f08b5d04d6085c34e85e50db21a845b786a316ee36045b987b7015e00645b18c1d01de07bc52489731686236446b83bd114e329424d8cfb124136060f88d7f8b9e2d726bec6d9124211a46444d7b9492117c6bcc9731686235a6bbca471aeb2d444ec4d73840e2d840f8814503c22d7413582170d422dbc3518b770d3a17945b580af00322d7c634866701de0cb43e18d730b9e2dcc6ba8b63183229244b98b4311b20ef46528c2119f935d60c681d7027209126b9cb7716d6051436d86d90c622d8c5bc8c6b095a100c1e08c1f08a612526b8cb1910b135be2008d6d96ca0afc5b44d6b8dd62b14564897f12ea27644dd8cf69ad31c7c4174d678b2e15b26a6cbf7092235326b2c89f11ba247a633c95b12c625744b289a1138e319a6b1c637033d35864b180069abb04d410fcc9309d107c61038b6103e22dac245821e9aaf131426583ae9a831e0c4604d3f874a357267ac00703e633be69f896298b333bc378421f96ee081c5b0821f03e22dac1298b6304ca2d7c62c8b71015e006467a4d1b88ee120c1d749cd92e2273267bc173046a0f5c0e04cf59a8225744d08cf70dde1bcc35d864d1a36056c54e83a319e933de6a0895d13422b1c5648acb12e625d44bb8b431376266c13e8cf70742056c2ee81f3138e25944b1800700be040409a4d4192b62a64003805f020204d44cd897715961bbc37986bb1a3533de13e8d41077a235434a81f3138e25944b18a9d000e346c02f8cf69a830e9c0ad8a1d0bba33d64b289c703e509f61d18cf483e33164098821f16e2081c05784e71aae068c13e821903de293c4bc8acd0dde1bcc34781f11a82346a6afcb1d153933f622b84a5138625744d0815502ae0ef42ee88d911aa07cc3d589cd118225c459f49c3938628640f98cfd074d357622f8cff11a9356e3f98be706c9356619b82f89aaf081c5b0821f16be093c5b18019015e2dc460c8d55949e25e45668d2c9aa7115c0f94d2d9a5a1b043774d518ace353e5468b5114d535364308be898b3081c5b8821f16ba02bc00c8c589a4f349c0ad4c5996c209445b1826916d6098c62c8b5e9a972f9c3f9836a9a93195c6984cd1895a31c46684d478c5a1d726a2c07d0381335e3f78cd69a87346c0f98d41953a34fe58e89c69a0334043774d3d96f234ee3f988149a6728641d34d318b9a2db262ccc590de62b344bc8a4f09e613bc203841319a7115c632c3a7143228744ae89651342271c6324c598c9a06d462c84f315322a74527895d12ca25e44d089c7159a056c377822519a53196632815a998319342f98c8b8de62ec446c4c59836a346c64584f2843f2dc410f8c59198133fe1de85f302b626844ae8a1915320e9c0f685e098b300640578207028a2d840f082171a26121c5b3847709060ebc0728b6f1a622d8c5bb8b610d4e1794699860d07aa31645ba86590de62b1c5648acb12e625d44bb8b431376266c67b805f000e256c4b1896712ba25944b489a1138e2a7c67f85dd0be634e40f94cf7826a040410d80070382256c4b383b512ba25a44d08a1f19ed34e622f88d498b32ddc5b086a70bca34cc2178c5918fe18ec33486f316da2b2c03c8d3792ee266c69ac109026934ce306814516be10b40c981d503b20174336866b0c522dd45b68d2d15922b2c4ba897713f6266c5af842d026a0404083800716d2256c263895d0802268415282bf02aa2d941dc877b05cd34c61038b61028a078410b848716ce03945b786a70bca183423b8483075e0f546898b77015e00642648c4d03322d7c12382430d6a1b7c07c8b7918e21bbc5638acb12e625dc5a1899b11aa0ef42f981351a5f056c02f8d23934e33365da800693c325e44f04cc196e2087c5b58cc11a4634bc3798acd12f2293c27984ef036208846664d2f836a06cc2798ccd149e088c6624d2399822dc45b5820716c205140f08217015e00646918b6f0d4e179460c860d149e25e45668d2c82f712940bd82349a5b1bcc37785ed0d76055c695c5e113422ccc54c4d2399822dc45b5820716c205140f08217043e344c05780190b1e03945b38cb30d5a2d7c0a285e70bee055c4d0895d12b6001c0808d231a53075c1f881de9833306427984ef0bba07b41da83d702ae349e1d389a11a4b2ccc50c4d2380ba3332690c7f10fda1c6260cc4f309de0ed422b8c189a3b02845b24ccd826a266c4bb8a4d159613bc11286ee99832dc45b5820716c205140f08217043e344c6608ccd1a222dd2560cb37158133365b88b6b040e2d840a281e1042e087c6898b771982006405788771a3a327c0f7c4f309de101c2098457199a07ba68fcc9f09dd347632681b509e629244b98b431a3a0e8c1de81ef11aa271c34a8965153a346a68ec15b134226a44ae896d13862c4c0f7845f1851346e320864d0bc1342e24d83f71a16091268ccc9309dd345e2798d15992a2032689c4930d562d9c0728b6e9a23108432c8d0f8de6343656689791a0b293c2794ce591ce1b82660c019015e081c60e8b6316d6087c0a28b6103c2085c5b88b5f1a0a343420183c1198203d419685e5092a13cc0c68ce49a1b2dc410f8d0516be2d8c0a281e10bca06340ec81d50c4e))) (q (q (ReplayFast.packedGroup 6 0xf5434e85e50c1a1a8c5bb81ef0dea1bf45b5821b16ea26ec057801916c6066463182450936137407c84ed16f229246388973168623541de85f31a5e357237ec14503c2081c5b081f116d603bc0f7821b16ea26ec057801916be319c1338007042e1a8434e86fd16de17940728b671966064c6948c6b00ba0fb46318b6309e6040468349bb880610845af8267042e1a8434e86fd16de17940ec80e50326088e6598b66843707bc0778b6b03e2081c5b08877127e24cc5bb8b791842099c12a8b5f16c612b42778a471496088c4bf8975169e26ec60e821b1a1130760f78b6b040e2d840f88c2112662de412a8b63095a13bc1338b5f127e2ddc43b80af00323072610c0ef16d607c40f7894916e624cc5bc893f16ee081c5b080af03c200640a282170d422dbc07287b716ce30846598b4307aa25cc52484f309de0ed46694c698e9a0aea60cc46908c6247a5e4c37b16d1258e09a834d04fb33644ca41ef98d22d8c60c80ef16d607c41038b6117922de40f78b75021209f45bb849316ce03945b78d0b095a35ca13ec0ef183231a45b181ef16ea2dac2108bc916f212b467e41ef96d631a45b18bc916f212b41038b61183203bc0f88877190213b45238a4b12fe25d45a789bb043609f45bb849316ce03945b78d0b03dd09f60778c1918d22d8c5e48b7916d612b443b8c8109da291c4bf8b4f149625d44dd821b1aba088e52489731686291c4bf89d904f9086e10380af0032040410d81330446001c0e0895b12be258c2f6895d12c225944d08b19138e056c1d083a303e6177c34a8c3a990321dc5b58c6916c62f245bc84ad040e306407780af0032101c20981b109de291c526897f12ee2d3c4cd813518ca117c0808223000e2404481895b12be1d0c4ae896113422c640ad85db10b130765288c8119592f261038b6118d22d8c60c80ef16d607c40578019183a2ddc2498bf716ce0f540728b6f1792115c1108c65076a13cc52689771336342c09a4bc981de081c5b08c1d16ee124c5b380e516de2dac5fb83d511ce31a45b18c1903e202bc00c84ef148e292c4bf897513b22ca42e18b731a7e2dd421081091ae6017c0d281b3000e08d44ad895f12c61a3c4ae896112ca268458c89c703e60e8c0ad85db0be62f226b9c4211ab934fe10381f116d603bc60c8c6916c62d8460e8b7717ee11fc4308d3f0212357403b807916ca2db45cf867b114534fe5b08bf710c2100c6094d0b80f216f62de8b6c990f2cbc4dfcacf137d307660c8b6b190e108460e8b74990f239c6348b6316d6081c05780191a16115c2528c8718c9342e6348b63183203bc5b58cfd89da291c5248a4d12fe25cc4bb89d91686266c69a827d840e02bc00c805f02660694003823512b6258c347895d12ca26844e3827d03e530764738c6916c62dac10380af0032307422b84a518ca0ed4643c3bd196a235446c86950f0623040f98b3d13972b0c4e54c1d98d22d8c60c80ef16d607c460e8b6f09de29342de897716da266c6434cad880e104c632845f1a7e09f42ed8ca5935630a460fc971162930760778b6b040e2d84057801901ca2d9c65983d5183a2dcc3db8cad09de35ec6324c1d840e2d8407780e516ce32cc4308c1d18d22d8c60c8b6b03e2307c2768a4d12ee266c0f885c916da321e03c8d34983f100c38288a2983b31a45b18c1901de2dac0f8820716c202bc0f08019028a085c35186a10d3a17945bb8b6f0c1a03945b38cb307aa33fc60e8b7919a2100c6434c1d840e2d840a281e101de07c410b86a116de03945b38cb3091a1a742f2860d0d462ddc6348b6318322dac05780191b0a21b46be8b7509362f9c2108b69183e041c3db8c1d1ab931a660c80ef16d607c41038b61015e078400c814504aa085c35186a10d3a17945bb8b6f0db603945b38cb318c6126c26e8b7909de29244b98b4318421edc6858c1d96e601e460dc5c916d930660778b6b03e2081c5b080af03c200640a28b5f18ce099c00382170d461a8434e85e516de199c0728b671966064c6948c6b00ba100c1f983ed18c635f45b18b79020207be2568d5c81df2dac0f8820716c202bc0f08019028a2d7413582170d461a742f28b770c1a35cc60c81ef18362de425680ef080e33fc63888d5168625cc4e1ca4909dd03be1038b6103e205140f08b5d04d6085c34e85e50c1a1a845b786a316ee02bc00c8c1f09da1f0c5248b6701de25cc659898916860f544ae8d3f1385306e0a28b6103c209ac10b869d0bca18343508b6f0d462ddc499893716ea2dcc21087b7183e129467f8cb683df081c5b081f1028a07845ae826b042e1a845b786a316ee02bc00c8c1d01de1f0c60d8b4312e629240f74c1b91b2235c1de85f308be306a60cc145040e2d840f081f116ba09ac10b86f50d3a17943508b6f0d462ddc057801916be31a407787c31b062d8c6528b7918422d0c4b98a49183132963e18019015e081c0f888e7126e2dcc60c8a4912e62d0c67e8cad1949360e623818d18d6091c1e08d8188c60eba6b9c20716c207c40a281e116ba09ac10b86a116de1a8c5bb8b6b015e00646b98d8116e61edc6c18b7918422d0c4b98a491b12362e25684ee990f10846434d89840e02bc0f74d83840e2d840f8814503c22d7413582170d422dbc3518b771b022dcc3db869d0bca183405780191b0636145ba84211b0e) (ReplayFast.packedGroup 6 0x26bc0ac85db0309368e4ec8232840f368c5ae8b5f040e2d9404d8b6308062dc407781451b5e1a942e385e516e636ac6d68b751b6a126c2568b791b6632c46d24db588120ed46cc4db38caa36c62e08b6c9b5f2d945b88b631b5e2d9c1c28b5f013608141da8403003205145b786af01ae178c2f385f702b2076c4d0895d12b6001c01781a107f60bfa6d7cb5f01360ed420180ef0032051407680d516de1a942e385e516e636ac6d68b75081235f42f686f315962b344bb89791606293c277849b095a36945bc4dad8cda360c61281db09de05bc52789e1046136ae313863103b536966d281db0cd618a45b689250eea1f1c4054da58c6e237c4904da396ba081c5b2820516e22ddc6d186b31b4a1ac26d4c5ed0c7e366a6d2c58f16ba2d945af809b16c60ed420180ef003205142f385f702b2076c4d089a3134a05bc4ae896112ca286454c8a35131603cc05680b11b4a129411689d912fe2b146d3c6c50ddd36961d38429093e08b44ec89db12fe25cc5628a3b08c222cc379863f0bc1368e1028b7101aa1ac45af809b16c60ed420180ef003205142f185e70bee05640ed89a112ba256c003802f03420f546be4da183de1aba6cfc453075d081e1038b629b3b17b431e8d9b9a5605626ccc4ef1936327a6cbc5b91b2b2b1469fcb511519326e2778a4712fe276407780190bda05646be89a1000a02b44ae89ad0c2d081e20f8b75080a2d7c10283b508062dc40778019040e1794357860d0cda163c6c18c25193634fc2f686ed158a25fc4ec8231046602b401c8d9381e6364600389891b1f2ccc4ad4d3f803205644d0895d135a286454c83a71a7e36364ec897f1b132b143774c9b81de006406a8d7d09de17b464d4c25895a30926c1c6c7184b30945bc4d7d82b226844ae895b135a286454c8007074e127c6858d7b9aee13ba6b9cb51148d081e20f82069a17127c6858d3f972e1782697c61d0309185e11682330c2e0612685c6c102fa08c2656c6c7095a32b43774c4787fe228a5d2cb5f16ba095c5b58145174a311c5ba4cfd823a30e41804cd58de6334e62d8808999f0a541804cb198b61bca63fc49b124531c64bb8b03101931ae2e38b73185b1f544054ba5828a100c5af8b5d04ae31c20f8cb61042607c218ec31d16d11ab65998ad283e32dac616842116ea07c42f284030d5a238e4718cf88d5b2dac3568c2d18d60eb41d48b71080e069c0da842116ea10745b281f10bca06c41da8403126231fc2c7866916da12545ae80ef00320cb41c280f71312262c4ae896512b628644d283a702b6127c2f88cb118f2050c07c822d174a1bca658c0ab19a6001a635c1a7036a10845ba8b7103e217940778cb116f2217c2018c6b0c4e333a669c6f3158a2b244bf897513b229bc116803d0acd333e42f8cf9079a0ebc2348463124132c636384ad0dda32b65d2823098d7100c4514c2d96ba2d845af8b6b0d5a08640a28cd316ba2d845af8263080605146168ccf0bee31ac1ff81d8985b0ed400c8155134a25944c589a112ba28645ae8b6116be098c2018145196219b40ec81df185a064431b808f074e32b444f4cd384c62dac2018b75083e310c5b2809b03be17dc668c62b0bc9333e2f2866d03260762656c00f08a602ac1d780f1106e163c4984c4981063122610cc6516bd1ab65ae8b630d5a3082642c7d710113206090800e98f3021466a46ad96c209445b58145188e2d84473840316d62dd463c841d0d5a2d9263ac143060204740908c39852a003a356c20f04a21ab461c86a911c631d42f24c39875a0ea424a8385187217dc2f281990c4e091c12283f5023a0484007829501220bda61ccc7f11460fe461c46ad841e09445fb86ad190a228c31586271902091a642ccfb0c6e18bc640c46309c204941224c7996ea2d841288403028a2d7c638cc6503de1792635c5f71145311e2018421083e2d7c5b28c43013606346354c2196f22d845b1825108062dac1078c21084206d45ba8c4710c2228c2fb85e518ab137436f8199048d311e107825116e22fdc62386ad8d5a333a623c6df10be228c31582470936347a356c58f03de1ab2610cb6116c609442018b6b028a2d7c6388145080609445af8b7518ca17940a2840304a2083c5af8c4717ee1a9c6104c47988e062c62a81d898e3310c20f818d16ca026c635cc5503bd2e4e49089230ea22e4a633c5e518cb19b4631c18d03b1308610386ac8deb0d3c4048601941e2d4457e420796ea07c620181ef8bee180445240ef803205140f080af040e2d840f880ef04da085c350869d090e346c2f28b6f16ce0f5430680e516ba07bc5b18cff0dea1bfc0a28b6103c209b410b86a31a361a742f289bb16ea31f45af8b770d422dbc2438b670f8623645a18973164e173c2e58d8716e619bc5b64c1d8eee20124ddcbdf085e31fa37ecd5710da35f237ac1e116c2051413682171a360f541da8c6508ae1bfc20181e116c2051413682171a3607bc5b1869d0bca31f45af8c8516ea108c5b2838f0a0a31e426586d516f107be13684c918c503be0f881ef0e0e03ba10dc3d5196503be37e814503c2081c5b081f116d603bc0f7821b16ea26ec0578019042e1a8c350869d16ee2dbc2f280e50c1a2d9c65983d50dea33fc6688b79126e2dcc3db8cb68deb081c5b0814503c203bc0f882170d422dbc0728b671966)) (q (ReplayFast.packedGroup 6 0x14ec3798ac5158e2b244bf897312ea2a345a18a6f11b2159c2ca8031102a1f1c2db4ddd871a126c6d0849d1bba2da26f1c3b5040e12b424f8a19143a25744b289a1167205642ee85ed0be61bcc56389731686378646a8d4111b1377e5958a6e9bbb095c092814306d20c6c6244ddb96be0ed420181451492293c4b9897916862b3437786f30c1e17b40ac89a1135225744b68a991626178435d868d16c630a412b8c769b072dac6aacb5f16ba0ed42018019028a2d840aa82631342085c4ae8a191a262d8c10384ef00323552689c46704c607dc62481df03aa30960c4818d0316003c2f283af0bf20f24016420787ae127c1d341f188062dac0f8820708422dd46128d831a252ffe24d84a909562ffc5b14daf86de0dac1b482bf06320eba612cb7116d607c410381b1184a06d43798acb12ee266c09a842116ea101c1da840316ee370c6df8daf1bb1363e0038d8f14a93766056801902b637246e680f49b7f26244c5895d12ca28645878dbe9b9b1ee46604dc98f6e33026dec2970e31326e40a85bf0de637645b646b1840a1ac2612cc2516e5318e3e387f316f222b43618902984b10745b281b1036a101c1da8b71170f00643798acb179225dc1d3899b143e04d44b480ad12ce086e0828006840f2dc45b581f102620ed42018019028a2d7c103821b119a2e1c5b98c2516ea1024631820501c2038c0678b6f0d4a17943068c9b1b462db46b3c7751acd368e050866b03be076c0c6827a9acf19543798ac9159625d44bb8a6f1652266c581880b101a1e04639800712b6257c4b3895d12c225a44d08af31632287c0ac87c5074e17cc38584a110b62e4264dc40916be0ed4201814509de293c4bc8acd0de618ec32a8c9b16da2d8c050818d03b5318e2048b5f076a100c0778019028a2d840aa86a90d5626845b785e512ba034c0728c6312b628645b38ac515922b2c00383a712fe25d44bb89d914de266c5818dcd1ace2db4050866b03b637240b78b63020208b26b3c6550eea018c6b3880c984b100c6128d8381c636f45b74c2596be0ed420180ef003205145b081550d521aac4d08b6f0bca2574069866d1882318c4ad8b63158a001c6c18c25020225fc6d14b87876a00645c38b750812344c07080e3019e2d9c5b78387102a16fc5b686550de637665658acd12ee25e44cd8a4f1baf13bc6d083a7143e25a44b380071ba3018c6ddc1050269368624e84a117472e8c5b44d139a262d825c3c40303de36ea359c85f16f1086e5b883b501de00645bb821b040a038406786b316ce36842048dd1170e1bcc5638acb159a25cc4bb897916862c0c52784ef1bae0e9c50c8a1d143e25744b2896913422ce456c81590bba17cc46c88d50f0623045cc88f11015375e5bb83b508b2235446b8723110a375c4054b8788122dc45af83b50806051431d85ed0caa05646be8b6d13422d8c05086b112ba076c2f185ff143206240c58577074e114c2a883af0eb60a4c5c34dd796ee116446a85f302b226844ae8ad31701374620483b5003237426eac6c31209374e2b6856b0be214ec6914dd196e616fc5b686550de62b245e48975074e29bc50c8a1f12ba25a44d0896702b2001c2f88063184536861028da09b9f0ed42148a33146a25744b08a1913462c341d38159172e36ae2f686f29a5b1fc43f68719052e36ac17c4d2588520e9c6928a3284372dc41698b5f076a100c00c814516c205544d0895d1432086c35385e518c62b2c566897712f2266c5278d2d08120e9c2778dcd8936127c2508b6316f2093c0c686df0496075407c8dcb80ba04d2696c3b5003205544d18961146a10a41eb84ee98c72d845af81450de634b431d8b63049e318a5e4cacd12f2293c277849d179234f2639c0630ad600f409a421b876a00640aa89a112ba28645b08b7116be100c0a28b6f01ca2d9c10d8b7518e610245b183a7093e32fc696421b876a05544d18961146a2d841698877043610a2639cc731b93093c0ec8dad831632ca69ec49d094234f45b448e387f60682103c1f116d62d94103820501c636b45b2841f16ea2dbc35285e50806238a6e3cc7b148d371608286b719db04d467686ee9b8726844d4895d12da28645898dbe9b8315b42b581350be200f4691cd2302b136fe5cb83a69b5b2d9420f8da196ea100c6d64207883e2dd42028b5f16e20ed420180ef003205145b08155134225744ad8a19074e081c35486ab16de1794069866d000e01846208b63093e04046c181351b4a33ce6ba8994840f0ed4202801902aa26844ae8a19074e26a44b68b13083e2dc45bb820718cb1bcc5cbcac7159a25cc4bc8b43149e13bc22c8cf31851081e1da8405003205544d0895d14320e9c5bb8b71135225b45898a99135a2d8420f8b7516be100c0a285ed040e1a9c2f2860d0bc222cc6148b4112fe27645cb8b631883093c63242078bda0ed4202801916e22d8420f8b7516be03bc0a28b6f01a635f45b1824f188107c62018b6b03e2081c2108da116e935de2778d77045936866d78dbd1b412ffe5bc86df17fd36de6db856a9b7b1a946ddc8e30bc936e61d784d906c536de405880d0e8a1ed46dac7110a3e2b4c5998a549b4308146d04db388fa0eba6d7c2051b5b07bc3584ba5874e25c4511420783e22dac5d282069b570d6419d4da5846208cc01c800712b6257c4ae89611342) (ReplayFast.packedGroup 6 0x37d63b587610d5b20bc38886ad1615318e128832490bf2d742e38b6f16d6026c5b881b5034e0ed407780190de62b144bf89d910be2d8c362822f0462045410380ad176b001c5da8a1e98730da45b4485f96e22dac5bb809b036a1bcc564897514de2b1c4b98b43083a2d945ae839308422dd40d8840703e20ed42018019028a217c17f83010b9a2db461c8b610296035c0768c2316ce0e9c149829708a60ebc1fe88a3113a17ec4224c3984a2085c0a1832503f20f240908c390929217e09f841d16ca31e408e80ab013e2db40428b71036a1bcc564897514de2b1c4b98b43158a25fc5a7839308422dd40d8840703460ed42018019028a0c945b0814b01da2d9c61183a71a7a217c6318df5113a205c2fd88d50d0a22b43158627102a2de412287eb0fde031c38c82970675318e63188149beb211c2298b691b622de445686c30fce23f26d8c85d10c20b441d7829305f1360e1ff819e988b15b42b585970a7614dc46b88b317c5217e45188a5102e2354456881516f2245448b886110be067c1254c239432287c4ae89691616259c003853b0ace142c2cb88e3905e2362192c1f7042d026e0f88b6b188a308c5ae8b71064a2d941da801911c62dbc04d8b6318ee360c5648acb07ae081c256897512ee286450d8b29160625744b089a114662c640ac84290bb617b42f98d990eea36c26cccd99101533f64ae8a330851026e5af8b6501362dc41da84030032051412b8b8d03be07545b4863b031a1bcc5668979149e13bc1eb849d074e28644ae89a11466056421485e710ee170434148e396be026c1da84030032051467e8b6311c6098c5b080ed16ce0e141808293052a0a5c6fa8dec9b672da415f8db29beb126c25684a916f22da45ea8bdd1b5d238e0a2840316be33f45b1809b03be07543158df501da2d9c1c2814305fe013c4714df5876a00646aac1551342257450c82071bd933f604d82571aaa07545b0818901da2d9c1c28cfd02853666445874316f5360e00c8dec98cf1f644054b8d81360de463a491f923e2de2192c41f16ea2d7c5ae83b5080600640a28ccf18ce2e345b78d9904ae2d8c63b8ded1596126c25684a912ee2de45b48b03064a1f1c40585c10ef22db2192cccf1b06228c45281db1bea0ffc42e88371066013c02a8719075e0c941b64d99883e2dd45af8403028a077c6c1c66d0bc92e3620f8b75080a2d7c1da840301de00640a28d8304ae098c5b18b611b32035c10384ad1afa287c5bc85ed12d2259c003802f1bea1a045b68779171937d645181db07fe217c0d04d83883e2dd45af8403028a077c3368d82971b006406b86f315922b2c4ba897714de2c0c4058c170b2e15b42b280690e8a001c5c68df392d62b0c56d4c67883e2dd42028b5f16ba0ed4201814500ba02746248b6d01561de46fa8df318ce2d8a6facb5f04ae37c45b14df396be2d7402e809d18922db40558df0934b269458e898a9be303bc00c8c771afa2b242f685f11bdf25d4537856c98472dcc6228b5d03e22dac6118de69bdb32fc63b4c1998322de26f2cd3f148d333e33c88351149308e5b98b5d076a100c5b880ef0032308c5b18de501ae03b45b3838d1bda333c5b2881506022e8c149847d075e0f546cc4ccf96ba2dcc0768b67071a035c1da80ef003210142e68b6d199e20526f6c38d16be0ed404e809b16da2d9440a8405199f1b145d18ccf1b4a001c4ec895b12fe257456289a1178617b40ac4ba3895a12a45d14de598462d8c5af83b508062dc400c814516c2055413189a117ee124c4ae8b6712b6286406c8007040e37940ef81d50c560fec6c18b6507260bfa6f2cb5f01de006404e8ccf16d9378e4ef8ddd960a2a4a6edca0f12fe291c2774dcf8be2159a667c6c5022a14ec11989d913be25fc4bb8ac515262f0c2da857b1b39308e5af840316e200640a28d5516c2035c0768b67071a2d7c12b8403028a308c0ef81d5028606240c6811d001e360c6678b649b072d7c20f8b750cf21792611cb5f076a017404d8b65080a2d7c2e68b6d1b062b24566897512f229bc52784ef1bba0e9c50c8a1f12ba25a44d0896702b2001c2f685f11845360e37786f30d6e36726aac2571a26085a622c1f116e22dac5bb8d8316e235546228b5c98ef1bbc379860f0d7617b46cd4c7584ae31ae0928142988b00645b88ddb16be100c0a284ef07ae378c5b1825718ea2dbc63b87b916ce31ac5b28dcf01360e146218301028606246224c6b98ee1ec43d28b5f1bb613bc6f18b6304ae0f5c1da8145083e37b46358a1915322b4c1d38b8108b2202c57f8b0312e625dc5a18acb11aa1bbc2f98b8898ef2d7c6ed84ef1bc62d8c12b83d7076a100c0a28de51bda373c63b8885191531d65af80191bb613bc6f18b6304ae0ed4201814501da1edc5b38de51bda2d9404d838518e937b6201841f0ef22dd45b6809d0d02077a635c95d13422c2c0ac85dd0bda17cc3798ac715962e5c4b98977074e2d0c5818a1d11aa31ac4b28b39118137964068aff160625cc4bb8b431596236446b86ef0de617cc307868d1b35360e5bb8b5d16d637946c14deb9a160e9a622c295188937966f28b729bd3179c2f24de5876a00646ed84ef07ae378c5b18de51bcf171c5b74de596be006406b80ed16ce0e342e68b6d1bba0e9c50c8a1f12ba25a44d0896702b2001c2f685f30be2)))) (q (q (ReplayFast.packedGroup 6 0x25944ad8a59000e14ec2b585670ed6147a701c7d909de12741d38a19144225744b68989154203cc5c48df7816602b42dc4db78de62b344bc8a4f159625dc5818ac912ea29bc563897314162b144bf8a8d16de2d9406a84ef093637dc5b48379024a0c0414085c116da38143e387cb06d20c0c19988011b6e15b26fbc4ef093a0e9c50c8a1f144225744b4896d15d2259c55080070fb237dc5c481171012202c2dd871d0e7e1df26ffcb5d16c209446ff8b6918d70de46354dff96c2124c5b38bf7076a100c00c87d91c0637fc24e84ab074e2de450c886112ba26840ad85e70bca2ffc46e889c9c0702b408b80f09bff13bc5238a4d12fe25dc5078b03069a36f6197880890bf2dac0f88b5d013603dc58785c7083a2d942108b75036a101c5b88b7310be0e141bc8b6716d21eec6d9c7d919a9217e5b88b730b1e0ed4201801910be2d8406b80ed0de62d9c5628acb159a25fc4bb8979141e2c0c52782ff06020a941498db30fb213bc404849d0f4e0e9c50e8a1f12ca25a45018967062a001c08b834a99030474640485f8ba22fdc17f83fd114619a442f4a85857e36bc26983ae93c725dc56586f28b8f2dc42e3879796c61b140da81a7076a03bc00c8dff0de202b4568822f0b9b25ec4f145c7883a2d9420183930b9a2db418082ff0b8e2dbc0d881b5080e0ed45b880190f2e36f45b0814b01ae03b43798b67052a0a4c40a800f0f8e0b1454283af08a60e9a6dec2a5072609440a180f9024a04845fb8b69001e0b1c14e8719102a1fac3e38b790956358e2778bb998ca0d3a3cbcb6d054a10745b2842116ea171c5b78393036206d420381a3076a100c5b88019028a00340558c6316c2052c07686f316ce2b1414b897f102a31145078b4f0f8e1d545b482d1150a1c641d683fd074e1fac3cb88a31b422de441a86850d86240c306845d11720d442f08117177125be003897112dd2c3e5ae8b6b013610745b28c79015603dc0da81a703e20ed45b880ef00322c3c5b98dbd1c062d7420e8b6518f202ac04f8b6d010a10845ba81b1036a101c0d183b5080600640a28c63023a2d840a586f315922b2c566897512ee25e45378b03149e050409f8d6301e626244c5895d12ca256c52c80070a76381e2b3856b0e42147a6b1c0ab09de126c6fb8b691ac61f1c702c80910161c743d487610e222b4c56d895d12da29544b5851f1c09358e1b58369057e0b0c06383270e32090c6b18bf09c0b159c29d80069bef1f6424e880910160e9c38e87a90ec237da6decb6b16e207c45ae809b01ee2c3c5b9841d16ca31e405581b5034e0ed407780191b7a380e6ff8b629c0312a468f4dff8d8a1bc4562897f13b208c41178207022a2ed26fdc96114c136f620e8b6518f206c40da8407076a00640a28c6316c2052c07686f316ce2b344bc8a4f159625dc581838518f20474055809f16da37ec5b4831b1b7a1f1c54283a708a62e6c6dcc2f1052636e26fec4d9075d37ee3ec84ef1016202424e876b0ec21e9c6fcc3a71bef1c4450f8dbf95f62b626dec36909a613646d8c48f075d2c3e20e8b65036a069c5b880ef07262c3c5b186c517862b144bf881513b22e8c1184d73958a1baa587c41d16ca10842e38b6f072631e404f8085036206d40d38407076a100c00c814518c604745b0814b01da2d9c40a813f188a2da440a87c701562db45b886f3158a2a144bf83a712fa2d3c6d08b0e988b0e4c60fcb9b0fda1fc46de4b0f88a61f1c0558b6d16ea2dc419e8797106e20d41d785e50c1a219c0cc88a30c4e092c26e8b790d86240c45c89050bc22a6c54f896112d22c644b38859000e0ad42a0811700891e5e44e88e50ea236c43cb87fc950b2b244ba8a6f158a25fc5468a1f144225a44b689671542001c5c4853b0b66164c2b3485f8cea1792078cd9101e103de542885f16e62dc45b5809b083a2d940da840708422c3c07b814b16d62ddc3798acd12f2293c565897716062b1c4b98b4316de2d741da8403183e1ee45b3838505fe0c0414a82a5158a25fc50780191b7e03cc05580ad0162003c1608b690fb20d2a60fc8d911ae17045b684ef101a11643b58c1f074d03de5b58b77036a101c21080190de603dc3dc8c4481ef0ed400c8dbf01ed31966b98a0e961f2a1442f8b7316e22dac5bb809b083a2d9421081b5080e068c5ae83b50806027c63c8b6d01562c3c0a586f3158e2b2c4b9897716862c0c6fb88d918ca2d8c68f880d040e1dac60fca23183e20ba6fbc0190f7236fc0794cc18a3e15b2632cb5d18f22dc43798acd12f2293c565897716062b1c4b98b43010a2dd446c8817113a33e46c1813f16ba05045ae811d09de202424d87c70fb2090c5b480c706d12c3e00c80f11312262c4ae896514322c3c63283a6984725dc5384a8590be2dcc5b88b6b16ee026c20e8b65036a101c2108b5d0f6e1bcc5638973150a2d0c6118cc116ea0ed4201814b01da236446b8b67102e0e1444e8cf905fe0c041fe875905260a5c43a83af0e32239c229877f074e286450e895d12ca2c2c59c882f11821ca4348859895f325a457c4c2396e22dac5bb809b036a217c5b986f3159225d45378ac712e62d0c3db841d16ca10840d8840716ba0ed400c809f18f22db40558cc10296308a660c019188b06d4379840708420ed46608dc302b5308e3db88d711b2308c1d38c451162) (q (ReplayFast.packedGroup 6 0x368424e8b6906ea205269ec0630b7e2db2696c3b51a171bcc37785ed0c1e310635b8d9a970f0ed400c8b870de62b344bc8a4f09de0f5c6798b6906ea0414003896712d2287c69e83a6984b093c4b2821703be07540fc8c24970f04cc05683b5003231022e3cb630b8e33c2511ca230bc225c455145c7876a00640568101000e259c4b48a1f040e347a050cb6b16e207c404d8797014210745b281b5080e108402e83b500322e1c07080cf02962d9c3798acb159a25dc4bc899b149e04d427780f919e62da468583a7143e28844b4896d12ce2a842e34d0b86de126c3798b75076a100c22984a116f22f244ae8b0b172e2ddc2478d0b075d2f264ad8a990b8f171c0034b8796e206d45c3805d179202b467849e393c6266a5e4c05d003203d44c4895d12b6001c5e486f299a3287c1d34b8781a22dc40da86f3159a25e452784ef00ba2e1c5b981b50de62b2c4bb899b026a2d8420e8b6508422dd420383b50806006424d8cf316d20414003895b12ce25744b489891342287c0ad8dd9074e179c5bb84a116f22fdc43082bf114633442004d0b90c20afc5f88bd506d533f628f815b1bae296a679c103093a2c3a5c3c41d16ca06d4203805d076a2e1a64dc3871a59217e1bd8d3a8b8f2e240828c5881ef10745b281b5080e2dbc1da80190de62b344bc8a4f159625dc4cd8e0316d20dec40a85bf1b6d028602e8b6f16d60ed400c8b5f01ee2d8c42f8b730b8e2d9404480a1012a2db400780ab1bda0f5c1038df114321dd467e4617876a326c4d245c780ba0ed40778019080a185c2e38005019e02b40aa813518b226844ca86c112ba25fc4d68a1913b20614103822c8b8f017430b885f16e62d7c1da80190de637b45648acb12ea25dc537899b1b82171a64dc3b5003203840aa89a112ba256c50c8007040e0404684485f80ba00646ce8b671936217c5b24c9b876a03bc00c84051936001406780ad02aa04d44d0899512ba25fc4d68a1913b2081c119822d0d82061264dc617080a2dbc5b383b50032326c701837516d1269600c80f5134a055230bc405076a03bc00c85ed02b226844ae895b135a286454c8207074e185c003810119e6342a30bc005015a185c679ccf30269367602e83b501de006407080d102aa26844ae895b1432001c1038101026a26544bf89d90d8a08ca07bcb5f16d600640a280f701120254007896516c203845b3885f16e62d7c0448095001e02ac0508b6d05a601741da8d9d0de62b245658acd12ea25dc4bc8a6f1336293c09a84ef07ae371421487751ba537165198a3512ba25844ad89a3000e056401e8dce9b3b2d7c0448095001e02ac0508b6d00ba0ed42f68d9d02b226844ae895b1b8a001a42fcb5f0112025400780ab01422db402e838710be0e1c40a8981183f380c5b44981870e307a42fc2d3076a17b432a81591342268c4ae8961102a256c54c8a350f8e001c5c4842907b60f64082853b008a16ec4c08b2b152103de5af805d16d60ed42018019028a2d9420f8b7510be2d9c07b8b61019e37245b98e050de62b245658acd12ea25dc4bc8a6f1336293c6e084ef0b8f2db420f8b750d0201745658977133604d420283b508060414003895b12ce25744b48b0b143e0e9c2298b970942171a702c05d188137063bc8dc09baf25a44d34dc980ba37241ba8b691bae380e3798dff959625dc4cd8deb821604d26ebcb65080a01741da85ed02b226844ae895b1432001c1d38103093a34222e3cb770b8e2de26e4cb65080a01741da8c9b9882326a6dbcdd716d931062f68159134225744ad8a99000e2e243778bc9959625dc4cd8dba90bf2d7c1da84030032051407080d116c2055412789651882268410b895d03f2256c2f280070cf200bc0ec800f0316009c1d783cd0c151e5e5b88b6b01360ed420180ef0032038c06980e516c22d9c3cb885f0842101c20e81b516ea2d945da8bc916e524964928b78976b0e1c17f830105260a5c65983fd114622742fd84931089217e5b38b61076a100c0a28b5f02aa26844ae895b1432001c42f8b63040e04045da8dad806635da42fc24f1b5a07523cbc09b01ca2d9c0718b6101a607c41da8b7116d603bc00c879716e6217c2108407036a2f266d586f31b8637240ad4bb5876a040409a899b12ee2b2c63b4797813603945b380e316c2034c0f883b516e22dac077801910be101c20e81b516ca1e5c1c3805d0b1e2dc409886f3176a2da42e98099011a003c18d812708f636e419d4bb5959625dc4cd81351792040c587cbb5074d217e02e8b61076a05145af8155134225744ad8a191532001c017885f16ca028404a8b6d001e25945b1820702022c3c63b4dab89262dda587cac5159225fc4ba89d914de08cc11686c10d7601042f08d9d1b9d2596127832490bf0ed40aa89a112ba2a6450c89ad16be2d842018145083e10145ba80f716c6040409a8995133625fc4bb89d9159636ac6f545c7914622944308837075d03de1278c41196617940c5867903b1026e58780f716d6026c5ae81f116e2171c5b9885f0f2e2dbc20e8b6508422dd40d881b5080e2d741da8403003237fc0a586f3158a2b24566897f12ea25e45468a6f149e36dc5b383851c062da409285c116da259405980ad091e29642dc86c316f2137c6d78bd5052e0c0252cc7c70faa36bc26f8b7892cb03cc4c4898b12ba) (ReplayFast.packedGroup 6 0x170c5b783030bf6205c3e3880f0fe62de44b5853b020a34bc4bf8a8d0b761ad436a8d2d0e1134be5358b410ace165c46c496d8b9e25b2696c25516c52b6e08584ab1ab925b65ae8b7516be01742e485c316da028c0548b6f001a00bc0258047079a124c23d848710822ddc5b587150e361ccc17c833b18160c0c1958daf1a961f1c5bc896b8842196c40b85e701be034c003896712d625a44b68a9f15b634bc696857b0afa17843888765173134b669e8d2d1aaa178429b8d510b65355645588d49a7b1b2436785e09a5f164c2cb88d91a5b2d045a1897f12e62a345768a49164e2f2427688f9111d27e61e882a090830f342498840857327642d1857b143e178442487650e9e2a8c15c897192e227e24eccb8b179227642f04d0b98ee2d3c4bf8a4709d933ce1d3818714362cdc4d74c779206241445488ab184b212c4248a18983f14dc50f4c0d86320d8a605c3ed19652fae2548232979316cc29c871111521eac3ca4bb58af62f8a5ccc5370c8622545cbc56b18462cb25c5c8ab0d2d2e261ba8b72970f0af41d389f1166e286a5c0c977160729342794a998806107c2108a8596ca2d7c0ef8a77811202540074a3383b22d7a50fc57b0afa28662f08a0f8e2227666df8a9e935b098428249a98dba248a4d2c7d9100d268e4918b78843f34d4256821e92bb1f0c3de8290907f1d343a0856a90030a9c25b834e8f2f0c14258834c8d5b061c0e0461788ea12041d745c7890a11e41d78437040d10e656c871086d31324217850485fb2b5c38842c38a6e16ea14cc439075d086e26181f9048d081e264850483e3202440688d911ae1cec3c4871f0d59075635285e482ab1b1c25682328143022c04b800e81372dc45b5809b02aa06d40d880a10b8d03de4b689a881432dac0aa841d16ca06c40da840701421e5c5b78b7101360ed4201801901ee2dcc0ea80e1019e2d9c3798acb159a25dc4bc899b149e04d427780f919e62da41b7830105fe0a54149829705860afc54282c106b2003c38c83af0b1207f406641d5836206d467881b50de62b344bc8a4f09de02b400c81d501ea26244ae895b043507561da840719e62da424d81b501f22d8420e8b6508422dd40d88403065a07546e68b77020a001c4b38969143e0e9c22984a117ee2de41d48861057e2fc417e8bd505460a641b641d582b626844ae8bc881ef2dac0aa841d16ca06c40da809b08062dc407b80e116ce0e1c40a8c9b183d03de5b5815508422dd420e8b6501421e5c5b8809b08062d845da8b6701a206c407b415581421e5c5b88b6b013604c41da840301de00640a28b5f03e22d8c0aa8205019e09ec6f681df03aa0f5c3158de91af905565b183b501de00640aa89a112ba26b450c820706d2185c0028d7b1a5d185e1b483b5003205544d0895d1432081c4ad80ef0c2e36b40034369815a04cc30b41f1813626945af80a10f2e07c42018019028a30945b080e1019e27645b3814508062d7c6128b6b16e62dc409883b51346107c2048b6514662b145638ac915962b344bf897312ea25dc4bc8a0f151a2d0c594899b1606293c09a84ef170e2da441f85db0bce17b42f98369074e287c4b48967000e018c5cb4369883e2d945b3836f093610241da840308a6128422c8b7911aa2ddc606880112ba26141b4800f005e359c040436986de0c6c093833b06d20a5c5ea480192b62b4c58b80071716366401b8b9910021e142db483f96d6107c5b28409028a100c5af8c2516e22dbc09883b502b226844ae895b143229dc54c8ad3162e001c1d38063006e114c250845916da368c41f8b89171616d42dd878b10022e042c387230bbe366241fcb5f0806051431d888703b623540c585e516ee0ebc290883f0c152e1e255849d074e286450d8a1f12ba25844b489a11632259c56c8159000e176c2f685f3006a36645cc87cd10121e1c1a54a33876a1bcc37786b71b51268e5af83b5080605145ba8b8709360f5c6968ac7159625cc4bb8b43133604d451983a708a6128422c849d16f22da44d181590be623545bb848f075e062c43081db08021a0415f8bea934726844d1895d12c2256c51a8c0a9467286450f895d12d228cc4b38c0b885201840034b879a1213bc5278979159a1bcc37785ed0c1e05644d089a312ba25844ad8ab3000e018c33049d98136051420181f101422d7c6128b6101c22d9c06789a516e62dc400c81331a5a2dac1da8b7113b213bc1eb8cf316d2100c5c38b75083e2d941b78105000e259c4b48a1f074e114c18082ff0526302a5cbcb6d1b4617925c3cacb12ee266c564897514de2d7c1da8403028a21dc5c38c7716da1a040ed818b020a001c4ad896712ba25a45858a1f074e114c5cb83af091e2dda63bc3b51b8237142144b8790ee2d7c1da8403028a18ec2f681db02b2062c4d08dc312ba2ddc50c83a708a636c24ecc3b5149e25e45668d0a934b2dac5b881f101361e5c5b780a1170e2d8c1da80191aaa2d9c08489a5019e34f463b49a596c6355408483b501de00640aa89a5134200144ae89ad1432081c69789d912fe291c5b1820709dd34be116823307b634ba6aacb63076a00640708d549b3b01ec09a4d3b82162da41ba8d3a970f05142018b5f184a2d840708b67019e0ed400c8b871a5a34f65658acd12ee25e44cd8a4f026a13bc1eb8d3d000e259c4b48a1f074e))) (q (q (ReplayFast.packedGroup 6 0x2dba705c6c70de1382623f8bf7173e218444f4247848e077412580c101410dde5b2837716d1381633986670bc919f633e8b5e9acb11e424283af10c235926fec10b0f2d37ce21d842f075d27fe21e815f03bd267640d8819184925e64ce82eb12f227fa643c81b0296194c64349d1841206e44e88b451371321e0e18c87112937c615582a91a59285e4028973161220044bdc97b142d37b62568dd982121b5411a41d783ae2d7a6ebcb071b9f2b3c4ce4dcd8412036c0678149161d2d0e6e2888d1116106c3298a2292e7201457f89731686372646b88d9115a22ac6e2c81b103a288a6e1c6990bc9090e6df80550485288e51183a69b8319643784dbf84860924318819e9b6f041c3638c589b630c642608364857f0afc1d48daf06ca36b602380c3001d368e02e82fe9b430bfc17c80250545366603b8d7d8cb2316214cc42d053135ee24d84a90fdb090c5b141ef83de2dd22e7c12703fa134c12440a7814e1a742e786990fda2d826a5cb691a962de2606cc0d16d1359e41c8475086d25fe4bf8504938325ec4e04d3d885e185a697c1e503c62c3a68ec17512cd2c5e5998b16953f2a7c2f04d0b9792235a122c24516c533be0b78ccb848e2d8a659c4a9020e342263fcd1d16bd31960ba86470381311e3de8920986703140074c1f91aa23a4447496b801625aa5fdca4b09e52f2645488ab143129ce4bc8a7297332214443856c97170e9c66581f49703046436a85b89583081c30b47ed8fda2d724cfc4ab1205081e215820692ff132430b497798fe2de236bc5e10dae2b0454d49758a721d942b5496b801a028a4b3c5e1153e2bec0b88967000d25862dd8d4f0ad5228e2dc8c1f0b7521065fd8b168c2b185441cc5050902355a053c5cf16ba029c5b085c30fdb038c5b74707893613c2331c40309e5185621686168c17100c6ae45c9895213ba2a6c047025514be20f84f289b314dc30a856a8927107c6ae436b86d62da21bac95b000d0d9e632834c814b002c00680a485732da42698dfc847f10d422083ae83b325ec4cf40a989b22da2053c1d9126e2de44a18b77129e2dac40986f9101e1c1c38185c9014e173c5ae884100ba32cc11f8b5f015225d415c8adb16d20afc6ac8366847f05845cc818b1866092a0ecc5c316de17245b680a7108220e42f3805d09262ddc2a68b5f0ce6099c0b088a314ee182c3848b9903c208f45b28507004e1ad411f86dd1966121c0ec852f16f20fbc5b58403086a1c6c5ba86630ef62da41ba836b06c61f1c181896a8a9b15342438b6a8a9b20e42a6849316ee2e0415cc05d1082029c2e481a30b9e02a45ae82f305ea2f2419e838705a6170c5b78b6d1072179c659848d07aa10cc1f683f11a962dd46d7836316f21f1c3f687f106061c6438d87370a0e181c013800f005e0ae436a84ad1a150ae632d8b6304aa092c10b86b503c20ae40e0897712c22e2c29b897f14d6159a5e4c5cf16ba2a4c5b44b819072029c2e785c9034602a45ae854d070e01746598a9316d20afc6ac8c9b06cd2a4e0858ce88a9b121c5b589d908422f7c5ba408d81320234007404d809a1532538c3a9075a0fb46d7832a94df0d9c5b449618432061c4d7896112be037c6bd4977970229c45498af10ace14dc2d18187179226bc59b8ad4857326dc4de897f12ee2a3455d8ae315da2e2c53882b90a6e159a4ecc4030842336a4bac94f12922dac2108b7486db0db45b4496b99de311c4bf8a8d15762bb44b58a4b12ea29bc2b685690c86168c4ec4cef83c2179c5c5897f188f291c4b54b8b951a2aec2dd85390a6e2e2a331c4ab0fce342c38d85c30a5d029e4208839008e003c01380230c16198c33985cf014d302e4238400814f011c0078025014e0e1c381812d06760d7440a4b99842e11ec1014ad9846a08cc0b88cf492d333bc003492190322362451c26702c2085a420ccb30b9e21042e4800d0016028c21880a49083170c2e785c9001a002c41c80a3014a19cc133816103b20e1c30583fb0a5e0a5c17c48398bf6182441c8267042e32cc2e485cf0b862dbc42084351292311c0ec484196da121c5b5849316ee11ec65982670c1217ec40b85e700ba2dd442087150e361ccc46488a304062a640c581d907e60fb42188b650ef62e644908b7912d62924525897312ea2d0c5948d55111a17844248a9f12d22b6438888a90f56234a490c6dd126e24824b5ca9909e5228e005800d018e02941c3833a887325a421c48398bf625ac41c8cb308f6121c5b5894900ba17242e780a916ba0e1c5cf88a310c221945bc8719102a1fb45b48a0f821612ac684496b92d60e1c1c685c9015125b625481071ab902a60548009014d25ae5ba8b5f0c12205c2f3805d079a32cc249847b10820f545bb84870e2a1c6c399833b16d610844b680090016004419585c90b9e170c5b68b5d014e2dbc32d82bf1ab2302c4b588151b5e24dc38380f902562de410b821903c2283c4bf89b7168234bc0e08d550a7614dc5cbc1870bc226bc59b8a9a941f196c5cb8a8d1576283c6b38b8b1a7a2a7c4b489671af7034c0034b8b943e16e45c587db14312e5e29c8b969acf1b3c29b85bb0b6a2e5c3ed857f1a5b1c446f98006941f2abc546865b0a762e5c5078a1f0d9e212c0bb8624941f16d42db8d3d0fb6283a5cbc8490eca2e5c447496b8b9e2d742e48b6d0cb6) (ReplayFast.packedGroup 6 0x2d72380c70116e104fe09f8b5c89f313e45b546f98df22dc2381c70316e1203e4078b7291b7236c5bb44ff89fe2daa484c90916f1241e4838b7892b32dcc6548b7892672dd45b8893316f124fe5ba8b77127e2dc2496cb7916e224b45bb494b96ea2dcc4a58b6a92932dcc5ba894916e124f65b98b75127a2dda494cb7916ea24a45bb494196ea2ddc4a08b6a925f2dac5bc892f16ed24ae5b98b7912562dda4a2cb7316ee25145b5493996e62de449c8b6a926f2dcc5bc893716e1250e5b98b7112862dda4a3cb6b16ee251c5b845038a062daa4a7cb6b16e2253c5b9493b96d62dc449d8b7890e321dc47388708d1321dc2a981a30d1121d643b88cd0ffe139c373895885470cb4151439f96d22f745ae427b865a0b4c09887ff09ce0e7a102c2050dce086409884e704f509de10286e703460864098827684ff081437381310346139c13f47f98ffe239c3fc47fb91ce21d22a7c5530a9d0cf619e87ff0ff52f565bc8bd516d12116466884486cb0d945b44bfd96ea2ff45bc48c9919a23223fec33d11ce1ff2465c8e71195249e4938b7898032dd45bc8c0116e108061028200892f233410284e7092d07fe10c820503fd09e637382050346139c10c827897d32ddc5bc8be916d12fbe5b48b7717de2de210bc21716c10ca61968328863b0c745b3435d86ba2da21adc35b16d10c861908b6686372d9c18d8b6886470c8c5b44327864e2da218fc31f16cd0cae19e832a91cb23945bb436186c22da21afc35f16d10d5e1ab8b6886b30d645b4435586aa2da2177c2ef16c90bc61788b6485e70bcc5b242c196d20b045b242cf85a60b3a1a9c35316d10b261648b6485a30cf416842cb85962da2163c2c716c90b161628b64859b0cf416982cc89cb0cf410c88e709c921ce43b8872834308640d0419f8346067a0b4c1a3040a05a224cc205119a0cb424c4be796f22f9c5b4444b8346139c169844a9087233443b8842889f21dc0d184e7089d114643b82d303461142226c87705a6139c226447d96ee11f45b3447596ce11d45b5431996d20c645b3447996ee11e45b544cb96d6132c5bc44f589ea2daa26acb7909aa2da2271c4e711ce086427144c596d613145bc44c196d213045b544c796d6131c5b4424184822d8a27dc4fb16d513de27b8b6a89c30cf427388e709c1137e5bc8b6309be2da2054c0a916c5135e5bc84d716c5134e5b184d316d113465b58b6309a22de2267cb6b099e2de2266cb6b16c613345b444c996d613245b144c396d6130c5b14be196ea2de45f08b708a5714ac5b7452396de148c5b645298a522dba2b7c56f16d914865b7852116d914965b7852516d9149e2938b6c8a5b163c2a9852c92a3233443b86e711ce1ffc4a8430186022d9244fc89f16e9077e0ef8b5e83b7076c5af41dd83ba2d7a604cb5f16e230245ae45058a0a2daa450c8a116e9227644e8b748aef15dc5b64ba196ea2e845bb45d58ffe154c2c781310ba91746373858f0ffe154c2e845d98dce04c43ff85530bb1174e37381310b1e154c2e9433b86762d9a04fcb6d16ba027c5b2413982722d7217ac2f516c9025e5b6809716bd072e0e58b5e813b2db45ae809d16bd024e0498b5c811f2d740478b5e81332db404c8b64812b2d9404a8b5e98ff31fc5b6409196ca02445ae408596ba02145b2414182822d72051c1310346154c051439b867a1ffc09882d3065a0e6a1ccc2d309ce0cf419687ff07310a8616982a08b1316245b74c05980a2da22c5c58f0b15166e2cd8b6e833b068c10c819c825704c410c812a825b0cf4098812c8287050c5ae424984922d8a126c24d16c5092e1258b628a67163c299416d840a05b20b5c1a302d514c62a985308cd32db43348b748ccb2dc43328b74832f065c5b1419983322d8a0c6cb63031a2d7a243cb6b16ce121c5b0448d96c212345b34dab96c236ac5b3448996ee2dac2448b66866b0cd45b3438596ce2d941c28b5c86df2da45b3836f16c90e2e5b38b6b07162dca1c4cb6b16ba0e245b3437196ce2dac1b88b6886e72d9c5ae837316d11b9647382190dc904be19e8219025d0e7619e87ff09ce04c4196839c872f0cf427382d302620cb41cb45c196da2d742e08b6e8b8b2dbc5b885c516b916fe5b98b6d0b7e2dba2e1cb6f16e6170c5b84de796e6379c5ae4bdf96ea2f7c5b846ab8d562d8234dcb710d362dda354cb770d522d82351cb6116ee1a8c5b84c0396ee300c5b846fb8df62dc2353cb6f0d4e2d82352cb6f0d4a2dda34ccb6f0d322dc237fc6ff16e11a7e5b78b710d3e2dda357c2050b1e1b9c35746b18dce2334358421384262d82350cb6f16c21a845b848e191c22dda36ccb790db22dc236fcb790dbe2d8a37bc6f716e11b8e37382190dc533963738ce48dbb2dc45bc86dd16c51b6e5b186db16e12e6e5b48b9b16cd205640a8b72892b139c466832d0929255e46686e709ce1ffc473895692a7233443b84e711ce1ffc4a94955919a239c27386e710ee25521bfcb6916d60dfc5b9437786ee2daa1becb6b16ba0df45b4426196d62d8c1308b70926b2dd45bc893516d525365b58b75129a2dc21c8cb6b16e60e445b2439596e62d741ca8b6a84eb2d745b8827516d51b86370824a914b24a441b88a49c27196421086f31c23224c707cac912472cac594491d92460fe448e4e0d8f721eec355cb770d56)) (q (ReplayFast.packedGroup 6 0x2d8a103cb6b16c6081c5b240a196da02845af432d865a36845b249ad96d62dc44d68b6285332d7c14c8b6a94ef2d7c53b8b648c2b2d9c5b58b790c2a2d7a2a6cb6f1b862dc2052c2d30aa604c40524219826208642a649bb96be2d8c5ae8d1316c123365ba8b7113762daa37ecb79119a2dac37e8b7093032d9c5b48b7313022d92622cb5d16ca2dcc5b38c4516d1326e5b38b6916e6326c5b24c7996ce2da46d78b6498c72dcc5bc8d3b16cd2e8e5d18b7298ab2d7463c8b6498932d746248b5e864b2d8c1928b6092cb2d845af896516c5139e5b18b6118c62d7204dc6e709ce026a5ffcb6318aa2de25c9cbff16e921de5bc887716be2e4c5b14ccf96ea2ddc6678b5e9aff068c6c14b8d96be2da45b28b5d171a2d8a42fcb7316d22de442f8b6498d72d945b48b5d18d62d8a63acb5f16ba2da463a8b6294b32d9c5b28b6314b22da2610cb7518422d8a6adcb6516d22d9c6dc8b6283ab2dbc0ea8b7699032d746408b6299572d7c10c8caa989b2d8c5af8c4d16d535665b38d5916c9355e5b58d5716f135365ba88cd16f236145b84d1b96c2346c5b54c8996f223346448b7099f733ec5b14d4b96c22ddc5bc8b691a9a2dd26a4cb5d1b0e2dc2694cd2916bd31f65af8b6b18fa2dc2698cb731a922d72609cb7518262dc2111c22316c133e667c8b74987b2d740d18c3d16c530466088b78981f0b4c0d184e7181d30565b48c1516b924c65b98b691ab62de22c7c6e70b1e23344984ca99a962dca621cb5f18862d723fbcb790fee2da23f7cb730fde2de23f8cb730fe22da23facb690fea2de25d6cbad16e51fae5bc87eb16e5231e4638b78922324445bc48c396ee230c5bc420b84162d8210ac21516c108361068b609217242c5bc486390c62dd2434c86916f124364868b78922b24545bc4917922e2de2487c90f16f121ae4358b7890cb21945ba485d96f221745ba41f996c207e45b14bd796ea2f5c5b24897912e2dd241dc83b16e920ce5ba883316ed237646e8b76847308e45b1423d847a2d8a11dc23b16c50d8e1b18b6890db21b45bc486790ce2dd2430cb7510c22de20cac19516c512465b0849116ed20de5ba883716ed20f641e8b7489072dac2418b60840708641014bed97da2dd20b2c16516bd05765af815d16c105865af816116c1057e5b0815f16bd059e0b38b5e82c7058c5af419383262d7a0c4cb5f03122d8a0e2c1c516bd062e5af818b16c510c65b2843116bd152e2a58b6c8d671acc5ba4bf996f22ddc5ba8bf916d1301e5ba8b7916d22dc46038b769237246c5bc491392262de248cc91916f123165bc88c516ed13765bc84dd16c5136e5bc84db16d1226644c8b74885b2dac2168b5e88872d7c5b5844316c910ce5ba843316c910d65ba843516bd10fe5ba843f16c910f65af843d16c911065ba844116bd11265ba8b6508922d7a0e4c1c916bd10ee5ba843b16d510be5ba842f16d5071e0e38b5e839b07345af444796ea2d7c2238b6a891f2ddc2478b6689032d9c2408b6a890b2ddc2428b6a97ef2d845fb8b7689172ddc5b0848b16d5237e46f8b76841f083c5b0447b96c211ec5b3447f96ee11fc5b0447796c211dc5b544fd89fa2daa340cb6d16ea1a045af429f853e2d9a14bcb67052e2d9214ec29d16c90a6e14d8b64866f0cdc5b3433986722d9a5f8cb7717e22dd217cc2f916c90bee17d8b6485ef0bdc5b2429396ca0a4c5b3429596ce0a545b242ff85fe2d92215cb6b08562d9221bcb65086e2daa5cfcb75173e2d92615cb5f18562d72222cb7516ca11145b5459d8b3a2dba0c7c18f16bd06460c88b5e810f2db40438b5c81172db40458b5e81132d7c0448b6481072d7c0418b5c83f707ec5b041fd83fa2d8a0fbcb6103ee2d8a08fcb69023e2d72091cb6902462d7208ecb5d023a2d8a093cb69024e2d8a094cb6902522d8a090cb5d02422d8a092cb6316d204945ae469d96e21a745b0483596ea20d45bb467796da19dc5af467996ea19e45af467396be19cc5b847f396f22da43f98b72827b04f45ae4137826e2d721bccb6916ca0de45ae438d96ce2d741c68b7287072d9c5b5838316c92e265b38b8916d10dee5b48b7306f62d921c9cb7316ca0e4c5ae438196d22dcc1c08b5c871f2dac5ae838f16c90e1e5b38b73070e2d92280c50116d51c263848b7083a307445af467d96da19f45b845718ae22db22bac57516d919ae5af866b16d919b65af866d16e9199e5b8866716bd19fe5ba8b710cfe2d7a33acb750cea2db2338cb710ce22dd233dcb6d16e219ec5ba46858dce068c2a986848d0f068c37388770d0d1a0e373855310ee1a0a408c81116e515ce2b98b6c8b7b2dbc2de8b708b972dc45b685cb16b9306e5b88c1b16e52f765b98d7f16e1204e5b98d3116b91ffe4098b728baf1b9c098858f0ffe175a129cb6b16c6094c5b0425d96c62d7412e8b6a84b32dac5b1825916bd096e5b18b5f04b62dc212bcb6316ba095c5af425596c62d8412a8b7084a32d845b1825116b9093e5b08b63049e2d7a136cb6116d609b45b8426596c22d7c1328b6a84d32d845ae826916d509be5ae8b5f04de2daa139cb5f16d609cc5b8425f96e2097c5b147058e0a2dc20e7c1cf16bd074e0e98b5e842308445b0426796c22d7c1338b7084c72d845af826316b909c65b88b5f04e22d72135cb7116c209ac5ae413b8276) (ReplayFast.packedGroup 6 0x14ec2b54ef18d8a3702777cd1b08563bb626585049dd71b642f24ee98382070c0b981710292051c5874ee78a1215b2772c84d11252d3e5a789049dc70a040164471899e3b5c48f836b018611c41944e799c7e11dc14c44c1898e130473c4edd82121b1476e4ee1971e0bfa76fc6550de53b7632a8c589db70224702c2c105fd1f7618488a90fba240c702834c9bf71c442a48dfb15a93b6615582a71bf138fe71f85049daf133c1b24a5b95f6296a101c47704053b5645388d695432a842f04ed3903a2362768c40f1d9b05cc0e0497f84b23b344bf466b8cd61792767ceb91d9b11d414c4ecb88860bfa764c77117a53b1e03c8c1a92b7070463281c302e605c4003895b12be2ccc59b89a11632216c447881d1036056a5b7c07716dd3b1621b8b8f1a253b0e2e3897e9ce71cb47394ec18526387a75fc6170902219475ecc51113a17ec4224ebb8b8e3ae628284c70c2d3ade5c78e089d6b133412c85049d670eb41d484989d5309a47544eb184a613347504eaf946632ac756c637113d28365298a0c9d5709b4754ce3f1d4110ee21d8d569d4f0aac1754e199c320d32752c6db0bc93a8e75084cb1a353a862828e9f885e346a74ec5f1003e056a6a1c0bd1a853a6e349868b045d288651083a69d330da468d4e9790c2346a74ac15f14653a4e0858c5888db2ecc492846d11913a3e13480791d1d3a460838c589d1f09a46db82529d1b05240a5882e9d17102c1754d33966634ca5fac05d17e90dd659983749d1313444924d5f8bc2357c53d4e19869e0c2470c4e8794663a160b68e8383ba008c5194e8182da076a73ac4c31ce939fe12e8e7d86d239ee23c8e79890a0eba73bc89d18a220d43424e7589920eba739c72105d91abe2fb86ae9ce31b1c25d8107046539be1768a4b13f72cac4fd4ddb9bb60d32065c46501961672195c65718b1032e3d080cb065539b639a85309cd711941954a13960a284a566c20b19952a36665820b17e5266e08584ab0fce1b0c2778a47149a293c5a88b05159e2a344cd8acd0b7604d4734c55b0de1138e4ac84e29ccf218444e4e659256138a731c2ff07f6076a730c93d1029397e0c581da9cbb017403c8e5b88620bfa72cc2c106320d6c21b82f905260a5c1d78e3d0e31395e1e887330545395626084c7075d394e267836a9ca308043f64e4f86ca154c726c2970675392e196873305f139260ee8bf30bfa05b2169c73305a5391e298859c9c8b10ac68d4e439ada346a720c2ff05f200946d64e3f898e346a6d6c3651b5a0daa71ec75105fe38ee02484009c7321144504e37890611dc21b832c9c6b04242dc4e338f6e2022718c4df06d938be00a85ed1a4538b63aa82ce9c57375c4054e29887620dc4a08cda9c4f10746874e258e522362711c6590de638865688a5194a6294429748eb91d6235270fcb9f0601387645588d69c3701f43bc82ed101627ec5958b0094172d145054e19860e37c270bc18d1995385633f8cda9c1f1b0c3774e0d895613ba704c29305f138164bd8b5a9be7195432c8c7e8a5b009c2964dc3971e2d8a6dfc3011b73012c16846a98d5217920f7c48f03de0ea46d8c0e117ed2d8e1e08b629b5f0f1c1e882f89b4734343784da1893612ac256812506d533ce1e08300933f1f9c4cf41ef83de33cc2018d8787920c02679cbdd102607bc6798d858caa343a6c1ca5314a213ca6b3c43d1acb057c5f94d3192f60d3a679c3a9075620dc49e8b9f113a34841808cf90eb20a6c3fd84e399ae20520f7cbdd185634c427181ef122b108468741ef97ba30ac1d58d31027204fc0428813075220dc49e8b9f19b6227467c8685108e35fc0f789150d8a2f0c5628b51169e33cc3ac885d0ea20dac2558d3d8fce2412679c7fb102a242c4724915927a092c37089151029138e5ee8c2b075634c409c813f010a204c1d4849b1a7a359441b8b9f19b6227467c86851afe07bc6b384e10ff6138c5c787f119e5359e48788e489c70ea41d584e319ca09126b2c421194134f649e8943084219546504d2185f60f0c17f4cf398aa04e40638a6e878b0f141e782f896f316942cc4af58d6a249256bc71115ea2c7456b4b5590922412573cb0515ce1d3a544cb0515112ca65948b2b16a92dde42488fc96eb03b4128814296e7049461c4b718942129c2568cf294372cdc50d83a696db0b040074b6b99321bc25b4c4211b82383c44a4b659256217a5b1c3c905f1239e3a887fa8cd319a433a85e48dcf0f4c304816a8dc3239c37386e116c522965ba8b77114a2de248ec91d16f12d867068b6096bf2dd45bb8b6116f238245b2424796da2d7c1238b6296cf2d7c7028b7093ff2ddc5bc8b751aca2daa4fccb751be62daa4b5cb6116be27fc5b242d385a627e22e3cb6b16ce34f45ba40a796e62d9c0538b708aa72dcc6908b68847f2d7c11f8b7486d32dd45b1836916d502365b6808d16c9086e5b58b6516ee171c5b141a396c22dac10d8b62809b154c0264131834604c42a9896a99af2de466b8b729a77068c6df8b628487068c1218b6285730ae45b14d1396d22dac6d88b66981b30345b342bf96ca2da415f8b668c2f2dac30b8b6696df368c5b24b5d96d62de45b28d6716cd2b065b38b6b16c62b045b2483996ce2dac41c8b7894e32d9c5388b6493532d8c5b889a916f1173e5b485cf16c525fe5b38b6b12fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2aee0f988591576271a7d3c7e116a93e961f281849f4722b448141558fce046425d86c70b92291c6ba8cd918f6055411a834d069e1e5c4cf89050d2a188c01f830907ca22fc0c28fa1936a2cfa7cfc1f30a9229944e44f9d821e3e6e0f182329f33061442c8f97936a2c8a7cac895133a224a7c9c14700e6070a7c8c81b11b13e3e418851f14ba2c4a7c6c4ad1f171b1c7c24f8988363e1e0a481c29f0b32fc3774f8390b224127c0c5390b653dfe6b682f69efb11241804f7b852a0c027bcc41d09e104be004800b025d3dde3f2834c9df7348477d4f7593562c8a533ca6716413dce7a3833a9ee3127c2528ba51646216a7b7c4a9186939ae735833a9edb1e2446b4f6b989e17227b4c28505d93d9e3dc88089ecb24ec1368eee9ec729fc5034b7797763d845df88ab16ed3d864b78a810b0d3d7e17e854715793d767558f5b8856185a7acc63b0cae111c66d4f57899e2f5461c4f5590c231427a9c0790cb63d2a7a8c77718592b561b58ad506c53d3e028804f08013d3673d8861125e314271dc04b1c753d2e3ba856c9e93011c6d64f478f4216327a2c7d30f9a2efa7a1cd6d1cf53d063ba8f3f98b637024bec2830292105c4be89fd05d93cf62428479075e21844fc89411e77314479cc66d1e613cde5508b2110b13cd61378f00966b1ed41438b349e671bbc62dcc5b101522d65dd896f177e22d42f048cb91ca11a44654f318cf21792797c6c70ddd3cb62f7851e9e571dac3b084389e531ea4793c7cd10113c96222894118a238a466d8e5910660ff43ac82d11b72002415183009e0704d406880dd0202333275fc93516b939b60c885e48407080c10b4e599b5e336a6d6c027001d3586049800e9a9b195c65888029983108c32d8c871981318e0838b6990162d466eb8134968b37145a18aa11662288420d8149077d2cde3d88819166b20145548b009667052c329881b0bea26e40dd4b2b8eea1de458ec445060128a62598a28963725343ba880c945307945144b0d90322342514c8ad14512c163238afb9096224a57bc02b1cd92bc602882fe8cd719dc3354aef8be607c2576c5c70a092b960b385e495c7218430b4ae1890231e256fcb8f1b5a0bfa56ec7131d7d2b561b88e5895a725646314acf8cb22da237ec93b0df911b638b846c958725647814a459266353251cca451471263e522898e935729144d549ed948a27b2504ca45141126d652289b495432b0c5504ab795862ada53fcac314fd299e5618a6694bb2b0c52e49939586264a4c6cac3131926ce56189b2957f2bec57b4a7d95f629f2532cafb14c927a657d89e8930f2bec4c34a0595f628124facafb13e90bf658e82fc945b2c7451643a7963a0e9a55ecb1d1ac12aee58e8b1a94c72c7453149f3963a27ca553cb37154d28ae59b8a2a800f2cdc0034ab1966e2cd2552cb37161929e659b8a7894af2cdc52b49e7966e279a4e2cb371389294e5998aa493df2ccc4f743bf94a60efa022ca530089275e52989d6947b2b3c51e4a95959e2a524eacacf13a92abe5828aae8e9f2cac3a74aa996562aa2312cb2b0c4928be5958a2e944f2cac5134795968a1e52397cb450e5d1a5e5a286968beb2d142fa4461968a118250ecb4514392ab65a88aac95572d445554a9d96a22a7254dcb51153528965a88a2492bf2d444af479595de1e52557caf10f292ab657687948e9f2b943a74aab95c61d3a397cadf0e5d2aa6570872e8e232b743884aa795aa1c42552cad30e211a5e55e869695472afc34b4a9d95761a5a312cab10c492a6e55786248beb2a942fa4a3d955617d251dcaa90be928c655685f4945f2a9c2fa45e195461782516ca9d0bc128ae54d85e088c328ec2304a29947a11821f5ca3107d5289e51783ea944b28b41f543bf94560efa50eca25077d260e51483be92fb289c1df43a7943a0e9a022c9830089257e4be8044800f257c0034ebf9d7e122272cc79b1cb127fe49489fe9c9f0dec72746fd87521bf26adc36f1ab53c2e0848f0a980f24a46034f038d6622726a5c9291a9538f61638e3c9bfb1f9c6fe4335866a356271bce37090d2fe64948bf8857f0dbc15f49bb841626ea52cc7d914b12f6e5ed81249d8b130477f4eb786de3b1274cc36f1d6d39fe1298e989cbb250473f4e4b80f639725bac0e516e936be6d78e4a982b12ac60a4beb820e2faa6d4c6591b51313612c8c4c9a9319646a44c438842310a5ecc4af17b13c064978f029d9f24bc7804e4586ee391273cc2651cf13aee1b88ece9d730dc475d4eab86e23ae2754c37d1d513a8e4a68eaa9c5f24d475141b3836638ba5aec38316b92b061c18ac09a270dc46894be18cca2f820d1c2530345370e1bd8dc298fb09cc63e4c0192663002791c37317352fb61d68bec9aff18dc6bf4f21899a30e278ec2531e393c7e0fc8e178dbe385a78ecd1b085a13242824e898d6a1b0c7444f1b9762372278ac4ff09f23c5468d4f198252003a78bc1610bc93c560c584009e271a9c2f246b18bee1ac2788c2a705d511b636c886908d93c3e53d85869e1b0a9c1a34f0b8d8a3162784c86b123d259e632896703813c1e14182ec9e0b05d436082349e073bfc2428d569e03121423c8d57086e141277fc5051dfb11e414c4efb85460bea77cc16f04693bde1fa8d1a9c8b391471f4eed885a3bb277ac3f31a352d3e5a88b4e9de7) (q (ReplayFast.packedGroup 6 0xc021aac2b906aa3ed280ccc0d075d08663118de70caa0864682c77b00f6107c682901794e6373c64c90118ad604d42d686f0843332a410c8daa94e3001c5dd89af14420614456884b120108668048ca9044635b43118de70caa404436286f115a2313c80b8337066a0c6c18e840309da0bec5d1821914e1405e31190091952088c6b6848d067624c414b89550aa6205280ac01d1b2140468048ca90c46195448a9010a027229c46a5011844602a4807c4311ada0cd4727500d8812402e25184f0a013379c3118ca91dbe2b442e68c4f0caa380c03780632016364480480af0d8a2faa805c0cf17763efa804cde70caa32a43118e0300f601e402e824f0446266c218818b17e607740b0820b17fe1a0a4c5c4d709ba0eba311cde7131601ec65486231c96185a311cde7131601e403d806f00c6017465486550216122476f8ac715a22b2c5628ac9175231b42e68ddd18f6248c80586c5090e033c8038007157a2eec4d78b390c2e0f5431181e703ca4022311c233045e082425781851442188c40e83b5111d402e240844304b2121c30b830103160a547245009944220746f05007a00e078c7384edd816636424c5cde71dba262a6c8cd9101e934f624d8d3d1aad3ece4498fb30ad5401e08486c50fce39c425d81e71c6a16ec481853b11523d824c5cca9131612227f4cfbd057933f60078a771ef533061ea8616931732a432a8de71c06133467e8fe90de231645658ac901f2041407f8c231246401c4b78abd14be262c07a90090ef6108c7648cc0a0132b844078c9b09fa3d72803c0db090d3fa63618fe899fb195470184cd12fe203c49c86c30de231645688acb01f2041407f8a0118462b841b5877b090e0a942b680db05d60b9c5dd84190e5a27ac1484ca98caa379c67e8ca90d8a3c2c37880d101ba018c5688ccd200b313c7ff50038812400625284f09fff13cc277841508123fee24f8cd0995333f46f48ca89f8f10845494de9884236126b3ca4f19323b7a654cde719fa19547fd8de91f8e017403d806300de3ffc3788ad1189e0384068824f1ace33346548bf7024e10c40c5800f02ba2fca7e3cde719fa3fec6f48ffd0caa04d407080d101ba03e40828ccd20021bc45688c4f14a232a60f78bf71f8e35b465450018d6a1b0c7fb84df12561fcc0fb81f9134630e446183289ffb19544cc8ceb12462b2c37886b50d86137c49587f31ffa24943bd841f108e224a6f4cffb1bce33f432a8de900c601bc068896f199a297c3798ac715a22b2c6368c4f184613bc27984150812334422c88d511ae206444287ad1e5a1c447eec5390ac937a632a80e101a203746f486f118b22b1c5688acb020a31b46278c23177613bc2798975082a1024510845911aa235c40c8fdc9bd3093c35a86c30d7a1adc26f8cf101f20414125896f031a37a42f04ffb9bce33f47fcc6551c06018c03786f31f872b446278fc31f7d3fde1278bf709ba062c6654ff595423efa3c5c5bb0b6a1e2c7b04ff183be2fcc31581a09fd324e47efc7f310293f567fa85ba99fb379c0708cfc9deb35b41b54db7903a3fda67ec6551bce33f436281091b6e01ec62c4db79bce36dc03c8edd19f936de6db8de719fa110c76e805d1d27390c17f4db79bce33f46db8e9300f63b72749c9391bce3bbc13280791db933f632a8de71d2601ec7ea8fdf1dea37045688acb140227046118cfc9deb094c36189390fe63fa477a8e889fbf3f542668de71d2601ec3bd82530caa3c7440789390d861bc462c8ad1159603e408280ff1402308c7f88c3906d625d40fb81f906520a9406e877f05ce25bc14387109fab379c749807b0caa042c09a899919d632344fd8ddf159633f47fc4e9384a6379c74984cd1ff639144078fd509fe3f7c0938d1b0906003c6b6832d053a0be27eac4cd0886346c6b6836b05fe049c53b4e939bce037406882531fae19540858e9300ba01e40318f1d088624e417f86c30fce0a943788ac715a22b2c5628c6d12f6377463d834b06123f527ffc6c312563ff26b3c1290312093c04482c11ace016c15c8ca9049618b43704ffd8d86217a7fdc253099a3f244078e449fa31adc3754cfd8ef6108c2b681c305da39cc2f8801f050633f2749c2531d263f427fcc65501c23c747d789389fef106444a4ff58f8e20527f9c30908713fc63f68fef8316346a7f6c189001d3fae77f84c91cf53fa649c84d10a093f9e0b787ec9fcb0a5c17c4fe3903a3f8645688a91bf13f7e68d8d6d06c60dac3cd8d1b08ee35b41b182ff02620ca27eec7ad177d3f6e38a87130ff93f662fe86829faf251410d4fd5957a29ec36187e70b72161c5bb87bf1c393f4e184834a9c9735b47254fd192723bba7e7c7291e593f36611856a9f97296c54f4fc9858204a41b546bf8d7e1ae45114fc789de13cc25084a7082a33427e2c1f9075d3a4e3618e9288d7092c23582449f8703445dd4fc19b2a16d27dfc4ef09e60f5c24e841514413ef600389f09f773b2444a8fb9977e29747964fb78a6e28626dbc6551c162b442e686c7020e36dc25d805d00f201ec031806f046a03840688443000e05bc13289af03ba2fcc0b086830c1a06141ea8d1a9f6b0a4c19d4cbf9c1612b465f4fb38c3e216a7d8c5e30aa13ebe36186f09f5b052c5c582089f570c0414a8c8088df11bc1944ab3956619827d4c8ad1201) (ReplayFast.packedGroup 6 0x32e6f3820503a20d545698cd7052e032c7be895919e22a4c31d84031b7e0be2065c1d106aa335c14b820512b21114243861705f221846df889d0e620cec35880ca9efb017403c8f7c9b6310746d143559b620744102903f200e0d52807c2b918f1401e6f3805d00f201ec22482ff060235b414983af08c6408a1aac6c31bce33b46f381d1200e36c41028355208e41121aacde703a236c408480f90d86401c1aa86570de22b4462784ef093631e47e4900e86ab379c08480f9200e36c40e8820506aa4102824c4a709e140fe0e88db1200e08146f39049207d412e18c8b9ea093379c03c807b0892326a81fc6c3207e411c67690458d8603e4084810501fe411482050478cae389a820c223086a4102822c6ef15a2313c81d904381b62eea820c24f091a088c15c818b0dc21fb41058c20a07f326c20184492043195c687500783a212246f382050d8636c40e8894b0dde2b1463d8ad103b22b1c6368ba9200e01ec75c81350212041407f897f04a6036c66689c90b8e185c1ea902111aa205c40a87c711fa40f6423889ca04322b445581f51b99401e4a58445193620526d8cde7133636c40e884889b63379c4cd820512961b0c6f3810b03a21bbc6768ad115962b1403c806f0b9a377463d897f200e121a0fdc4ab1a3d074610281fb03a224f47ef81fb03a20814810863b0cae36c281dc4f309de104420284a1144136c649e8de7102a154c4198cdb086a36c2810c1fb03a2081436190211bce1bc45688ac5189e31ec07086ab127a20543e385531066239445388fd09e6211c81cc403113907460fd81d1040a16264ac8fde83a340846f381fb03a201ec10286c30b1218f432486ef158e2b446368c4f09e640d42088b150bc222ac6145037905e234a81ac4ef09e6129c250903388222e92818cf9b0b0d40be29c853b177e0a1c17682e707b20af2810cde703a208140fd894b00f640847ef502d850e0b9a810c6c30dde2b440ec813501c204247584f878dbe07542f2883511c93a4646288e49c0f2e5c63080010a7629547034de5886a2fda682c4171f0d07ee6f381d103f601ec0858213826a33ac5268a9309de1044202849d174a33b435e86b70bc2192467841fb9bce074403d820503f60384717826504a6195c3628e9083f7379c08581d100f634120e8cde701c20814810885f040a084c6f381d100f2408402e844905fe35b476d83010d8607ec81683c9049e0a8c1d7815d03f2085c6108f1283f71b0c6b6829b053a0ebc00781fb06463794815902d895a3e12815c2b9024e30e26f2c6c30f8e0d7c1b080cd0af240ac2568e351bca13ba815c24f04921fb4814c18d19c94086102902112b2074402e8de700f2112418082ff09c61ccc6df8cf91e614086109899b1bcd402632485e083a3379c07081d09def18ec66d41d19dee08140e8885f92b2217a0e8cef71bce084c36181d10cae1bc462c8ad1020a03fc62780dd177616245fb84ef09e60f543d6c4a1201116266f387ad20421c6c2a941d19dee1624102893d0892084c73085530fe220cc5f88cf919b61fec31d8d6d197e07422c4cde7042616247c0c109095a34222c4cef7040a112476d82131bce093c7c08553204218ec8139029024e162438c5029971e370c196502794ee003c0ae81de8b130c9c2c4902583ee0332810c6c30de231643d68ac715a203e408280ff0f7e282c62784ef09e6126c1eb84a101ba30e45dd830314420ecc1994f818426379c38d87ad0c7a19243618f8119d9257e29d895e9f031b0c08280ff0dde2b1c5688c6d189e13bc27983d7094203745dd896f144217841db8d548f5b1b0c3788c59158e2b44565810501fe31b46278ddd09de13cc1eb84a101ba2eec4b78a21076e236446a87ad11e222ac3888f611f013bde6f380e11dee195c7018de6a03b2e7c44e50098826288277bcde70426042c09a8ceb149a172477b4fb590c22fda77bcde7040a39a44ac81d10892138c79c8dbe9b5f062c5fb41d1889236bc17f8e5919f229dc0e88e8f9e2625926dfc71318a236fc66d4e69821634163618cec842708146f3894b088a084c02e807905fe03846824e4b9cd216ea682c2651dee1412109cde71a0a0384102894b10be1b0c40a85530f8e11146f38e7f1c8a39e432b8d1b042635b437882f915961cd46ee859d0af238d2682c205129620543e38de7021634143628135132a34fc71a857901c2392a6dfc73310c236fa725c205129620542228d1b1abe3a8410982650b3a195c7478cd710c21cc444e4d5f87ea0fe46d7889c9a0b379c102894b01c239fa654c6570de5188e6af85868433218473d42059bce19543118d05043240243118de71952195480e807906aa1b1408482050de22b4462785cd1f6a07bc23e8e4b075d40766f386551e1640727dad0212046125c14983c116c60cec1ab8fb4a0470c64234833b1c9e0a5c14a82ef05822e3c2a98719001e3ed406287a2a043126c23184ed046a125c201816f05260f2c5f9901f86760c6c53b501d843240243118ca90caa1bcc5688c4f06aa406e21084f2a01f0a4c1e08dc3079a0cec180831d01461c64013873686ab0d540f7847d0572403c1d7435586aa04a40938a77001e0a54704c33b08ca0d5c690849686ab0d5421e82b9092e0c6460682ef06750d567da82b906aa38227dacc9b18f230e4149831b14ee))) (q (q (ReplayFast.packedGroup 6 0x16fc4cd87ff021601ec09a8ceb159629344cc89fb191a0e5c1bd886d0cae10746828fd103863e4c0a584e9093a128c5d28e0714be39cc28f486d9256123c867898b1f0d14a625182a7069d0dee2df899b0ffe24ac065865521a22a141bd8387171201ec3bd841f0216405c8468c59165e126c35a8893108e24921bdca850ffe266c49590d10b7e195406580e10a520dec03d877b083e360c7858a7515a23ff48084529872e21b4294891d80f23f1a436c6550d8a3f0c7854529a08e3fdc80981f70a52230c48e8bf68a531aac2c6859d0a521c644358bf68a5314a45fb886d0bc9411e08586550d6a31647e1c6f100de018c7e15013849e24947fb823b131607dc21e8a771ac92a163ff848b019603841c54977914e25da3ffcde721a216fc4cd80cb20262a141c38b890ffe411c085807b19da01ec09a8ceb149a14bc35a9137225f126c277506f931624927fcc6bd0d6e44ba542c5bf01962a1432b8079208e380c1bd4a858b7e266c065906f06f603847fc89590892430c7898a8522731b1489acc370b912a1622490c3049e179433c816112ca2a12837c5bf1336032c1cb807b20de03844ac913521ae137c12791370dbe179433c8161042e07e411e823f146544de4d1892510c21acc234823f075e0f342f2867919b544d6789866d0d663144201844120ce2f9c57a50138b7e43444cd80cb12720e44809837ea26715e42ce513181a225ba809c10b00f604d46758acb1dbe265c6368ced19e21ad43628f5909a2205c80989a2a25f1924550512d88221274510512b90362dea894c89b18a2205c20183c709e62f9c524891f18da229c46951278fca10e2892c0cf223d448e03b8a9297ff093c5ff8222a24301dc32c8cf0a23f25bc836511d934618bc48f511b854e0b9288ccde5199d266e065899b07020dfc5c4837b0b7e01ec36186ef19da2b4408280ff189e445e81d911581ba2eea889c1f9047d444608b82a9069d04de09b90fb1901266e6f39111133616fa888c0cb072216fc03d8e68a21f3c4c10a8c20a21b211466d510b80c6040c09a5109850e0bb26b0c251031a31240fb8244810f021c6b0510788fa08fa882c4831ce92e5e0c38b97135e053c003510394fe2efa880c0dd1a5943fe11f90f2a1f7093c87d4fcd9f9a2b2a87ec15d190143ee0ae81d6a1f322ac87bc1e70d2d43d620184f0a1e7093c74150f18d8e041c67650ef886a088a163c2c710de1d72876c9231f29428645688ab14451efe40c87bf21413e8e2588fa2a1d70bb417582a915a543a641a85e4a1cf14dc322856aa1cb07942578232a1c7212442682bc94af295c28f50e188722c7a86fc06f177543764608b0ca1b70a0c20c82eca1b3040c07e8ccc832f065c02d50d7821243563628cec9a8f20d441b8833107a17941d7871917d20b2c6a350cf918a08fc66788dd219d434e44a888f0eca216a41ec6b310c2179441e83aea1a3204406550cf99f21792866c7a30e31432e31d86ec9f0f3e1c4d150c980ee3c2a863c6df1249299e2a48a6710b1302e0b78c0aa18b23744198cd7123d430e33690c18d663142788c40d1e2142fe85c824aa17b096473a83af03161b8285dcccf19f219b40c68c21106e3a1285cc18b1cf514fe630853f06e942de33685e4a16b1b7c2f250b383ae34a40d050b19246224a857c8a90fb6240a57dc64315f542b640d864f11291ffe3ff80caa1572d9c0ee50a98a6e212c2dd8905152a2d62853ca470b91424e8498a20a14b41544ac50a38d863e12850c771050e1cba84fc6e10c4e092a84ecceb149a383284dc6f115a242666278e0ca12f230446a5095903617d2849c3071775032e06585c2a12309cc75d508f84e61852846c07b0925381e6468ddf0382159c29b8e06861b001c1868a1aa11732345fd508986320802843c8a90f0e235a842c1612107075c11e8216a103081c68d507f9416284283ec21708ce125247ac893112a23d440d881920812f4e3b78bd2a0f714ec6665079801e29dc14e8300a0ef0bec18083ef05a141d608586d5097616e42dd834f1bb208cc34980bd0a7214ec1f28587057625c454050739152235a838c8a912053ef67de82ba92f33c2c26f8c3906ca03e41528979026941be2978a4d149e33ac64c906b0dde1af4836d06920d941ae068906b00c201b44b7506d8dde1adc2f0506b826a034406e810512dd41a632586f2a0cf343437740cb819616fa832c6c320c737045689061989e406a82fd05b15a1417661c805106c9416e20e8d82a0b32eec81d5057915623f282ac6c320a712ac7c2505194d21522827cc7f1d9541364e08a30a08b12ec482417f887241040bf8cd0a08310e45e48cd1109a240281fc2ed05d60a1c6f8500793c22d620f5c439177e2a7c0f58bba9bf320746fc49a19a6626840ac4e6591aa23b44454bed90362a7a569c28505062c3a1aac8190f7e2362109ca1313bd08161e683c90e6d074656486f2819708141aa89591fbe379c0e880cb06aa081456989591cca20cc2448dab091e11f41d783d510c2227444d8403047e2fb431d8d5d026a12a44cc8ceb191a377c56581c303821bac0a586bd0d6e381a065c355040a25647ef8355040a256440a8de703a20d541028ad312b21fac065807b0426401a811c49d09dd401e2e3861708ea04d4265886119d63144565863b0dd61ad47bec8c918ad) (ReplayFast.packedGroup 6 0x1414664ccc90b893cd613789470e1217143728f35199303b41c441b380f601a403a807d00ba100c202841f0822459c0d9867f1812077c0a28cc9230605940b38bdd22c644f449f8ccea27b17143db9017227a305a8b1c18b0312458a0ffc00f03fe06228c1c07d00ba19fc0ef83cb230546160c685e4a30701f402e867f00f6302403480750b8a035c5dd8a2108a60ebc8b2c1930bc9451649f9144a02f34bc1044f31895a12ac0924cc980fa459c02e8403083e1044202806900ea45920d9d1670822107c202806900ea01f402e8403036645925dcc33311ae036422e8b0e8b7f18f480b41b380ea01a42028411036616fc798916705b201ec03e805d19922ee28bfc37318e92ee68b580af1776288422b8bb909de0dcc5238cd90fb20d22664c1e101aa2eec5108457177213bc8518399149e137c0928c99199209220d9c5bf0822107c170806900ea45fc8c1820901aa026c5dd81b30de62b445658c4f197240ec40687b91251460e4e98ba919722924563880b101a13bc37786f30f8e23ec3dc849b0d6a18ec49489a3124a231446e8bfca2ff16fc79891670822101417082d900f601a403a807d00ba45fc1b98403230608240a281df0c76460637991811595460e4e991819972319a5d5cbf303ba051431d8baaa2ff45fc5dd8a21177331d40a1849d01f213bc3ec8bb8a2ff31d40a180f90fb2202c584897b01620d2a8bbc239028516fe02e807d00ea01a403d8405083e10448b38f3122ee032c2df917b071a31d424e917d9442035c5dd4ff98dde3fe4379517b81da032a2dfc05d00fa01d4034807b080a107c20891671e6245dc06580ed00ba0e3463a805d080616fc8bd90b797e607742fe90b6a2f7123c0c5917988fa0eba2dfc4ef149e326437986ef0c7a192436186b7154225642df5177880645928bac18b04453cc6201805d00fa01d40348405083e10448b382e11e6245968b2916f0bc9424e1829092a2e720cc47251718a6e16d28b7c1610cf2077a8b6d12f123d45ae22d80bb161d45a625481190465459633681dd03be06460c8819322c93cc602e84031a5e45a4798866d03ba05bc31b916d18a13cc602e840322d6051479881dea2db32b44ac51678822107c20282e100f601a403a807d04c6095c138916922da459c5688c4f013613bc2568958a2db09c4131825722d745ac697916ca2d334bc8b4916b22db45bc24f8a2104122ea4563916ca2df34bc4e1516d8de61bbc30786bb154145ae6978649175545a68b38ac715a22b2c6368c4f1972202c406878109de127c2568a21174a03dc59f809b02b224a42ee85f3212d459e37986ef0c1e192435d8d9a938708245d489c2a2cb057c0ae9163875e003c22980ab161d45863a282ed05ce0f6402187d90579457e5b08c5e9d1f312408e8e8f1316057c4b28f130dbe3582747c1f704921fb436f81c51d1d45762ea8c7ea2b71dd45be515981f633328abc7bb1011453640591499b062c22723c91f223a21ca470c3c906760c6c18e800f0e3214ac102450387222052165c4cd091211e473d8485091645248a6894111c224bc27f85010a06038409291570eee45640c587ed0402002c06380c906c63c840a182cb013a42f43fc85d10bc61c547235159824a45641fd824b0d6a1f5479f515986d61f1c3618f3ea2af04946b6836b06c61e6c3fc8713065945362458e7b091245341f880e122ab13341be825d0a0945362458e7b08f213348a7812506fa09743f6914d0a09454e3618c58a2a3023417f514f891603842445149891639ec23c8489128e45240708261099a04941be87ed135a453610083ef018e0d8a8a4ce7b128e122c24484cd2291452e41a889ea2930fc44d680e106f940be4fb902ea28f06340e6914598061c228a1c831111945060ae81c71fee1fb289fc127001d44f64eb8b08a2771ed489bc76d101944663e487a910112ece32686f2970f070441f83e5007e2e1a317c62f176543e63178637049519d633a90d1906a336a867c5e5218f19d441a889aa0570eb41d5800d024e0c8c8158e2d06c5264655e899097831d7c5e050c58aa215da846c3631c5a3c82237c0c708dd411e100824ca02f1af4375501380ba0bea341cdb905f117de2fb8682a023126c61c4ffd86b20bea7fbc1271e31313668d821518993f464fe8b2c9f2f01845dd4f879e2243aa703c2d70695289e18487108b871034153884d144d032e06585c29bcf10741764d4b8e5623626a0c2bb03e6272c4fb4bef91b2235459e8d40976718dc1264a859f2e061a4cdc6cd21f11ffe26f90c68d570bac17682ab050e2efa2dfcb13144212742778a49175231b4614845f072f026c104437b8be60ef46cd40cb9bce266c3ff892b0b7e032c1bd839717121fcc07086ab1a9612445fb8be710c22fbc48f90c5113a226c86783ef0c4e1a1460285f90b390e5e1bd85bf13361ffc49583971c0e3e1c8688bf710c210cc5428cf918a223743138bb29f8713745fb4f878ffe266c495844922323e1a703c0cb072e03841c34a859cee30645cf486d999e3e1a1cbc7ff150a032c1cb8dab150a16fc085807b026a266464689951aea21b425486c521ca08cc0f18e070cae10747744e07950a032c2df899b0ffe24ac436839706f6381c86788e5106a11f411f8f87a1861792703c10b00f612a40ea860b218521b68688a850196)) (q (ReplayFast.packedGroup 6 0x2ed26b5c1a51ad6032c1ca8f3510263b7c5658c231bba2b1c5d48ac51d56196470884030836103c29c8bb912ea159403981b103562a6c5da87e5099e141480b8268976b16ec2d9810f17693cd675586590d8e1bb45628ac912463af663d88490d8e19643f08dd511fa12e425988ab1686150c7ea4eab8eca204a6b5cd6b0911384632c8e111b8135ae06580ed09152b762f187fa8aaf11146af8e7a834b155c0d280cb105703b42444557834a032c1ca894b102620ac56e80ed0b8e155a573c7bd0f561c422abc0cb12961b1432b86eb159603b46ee84f70c2e20e475583f90fce04642ab85950b7120ae3628e4b0dde20ac55dc0ed0c2d20ae5628c7b1596377456885cd09361b141ea84c7099604643f382350b76375402085370a723e620d2c0cb072a252c750848b034a111c2438d1b0f860fe4628863b0aaf1b143748ac718da0d7e46c8817113906961ca82691c5e252c40980cb09163aa43f38ea1093604643628657034a1bbc6b58ad115962b142e68ddd18f608cc78285bb0b7237547d185390afe15ec55d41a595ba126c1ca894b1026032c02e807d088a140c17f87c7054a0d7c08c806700e6195c36286eb15a22b2c56485cd12f637741198f05046a0d442dd85b9034a05cc05d85570a7215ec2be916b199a25bc3888a9f105628ba56ec3951296204c750917b1d7a01f41ca894b1d42204c362865701961bac565917b0c2e0f54244847509022bb427e8ad113823af46828ac518f6308c5638c6d102a2b743e38f3518a2336c4238861102e235446c8dd508b222a43de8ba50e2220fc3b3853915cd3cd63e383d518f6195c3628f35108e18a443086850bce23f485085371fab05d454d4f35913a17ec34288450c4e18ac38a87330802232419d8c570ffa0d6275ec39512962bb4222848108ea185c244813f1c3e0bfc14b83fd1d792ee66ee8bb89d4309a47504ead888e28cc0ef804922c60fdc0d083cd1d59392e13784470a0938fe08c8e18977314ec08a8fd48c2b041c09a42dd8966288216cc38b127218520d9c655115a1b0c3748ac715962b146368c2318f6311c46b88d50ada15ac4ba87ab10fa206c2c88537177e240455084570d2d064602e807d00ea01a403d82dd0366064471f82d90196251449c894b081a195420c86c30dd22b1c5658ac5141631b46ee8c7b1c962ee4243917d115a235443e8901096645fa5dcc7c31771392e0658bab8fce3e8c6688ccd022215fc2dc42d99c7e06440d982e105b20b7403d806900ea2eac725838918ce2bfc5848afd141631b44bd8c7b1e6a24bc49a87b9081a10648ca4f358fae3cd4855841921260d241a584b119a2044466650ab8fae3cd44a087b90666461c8494e4b9c7e064403e807b036609bc170805d028603e4855880b15fa2c1c69f8c99231a24d43618e4aa31b2eac0c882e1230719548c050ab8fb22eae71f819100fa01ec0d982e105ba01a403a805d215645fc201805d00fa01ec0d9807500d20b7417081911c7e42ac243837d04de185c1ea814301f21b1479986ef0faa2b4449a85cd083234bc5d5816f045d42ae02e840321560df4137814318ea0e7c08f86c502ba077c31d915f040542ae855880b160e32648c68edf128142ae8c687d5125d3cd61eb83dd1ba939261d483f71c9138fe03e807b036609bc20191931e6a0df471f4f35a326100c03d81b300fa460c855819105c20b7403480751e69465e2bc80cca32b424c1994f3584de3cd42e88c6715fe282c24587b906660c1c0785193880601ec0d9807d04de460c79a90ab03220b8416e806900ea46348c98ec584de3b128c9d0b923231f648c7c6c51e6546363dc880d15fe2bf45838a0b18da34fc63d8c990666236446b80d5076e1e4422e8bbb167a281c510831707ae0f743ec8dd511821adc34886e90ab616ca8c5c7b91975460e02e840300fa01ec0d982d905c242ac8c1837d00fa01ec0d9826f080601740ee863b03220b848c051899962202a8c3c3b711b1460e1378bf30a0a0f2c24d84630286355c1d780f9098e1f5c300c34f0c02202a855c19100fa01ec0d9826f05b2017420180cb072a141424d846321562fcc0ee83cb0c76050c6ab8e75075e03e436384c70fce0d3c5b58a14a157100c1378f3522c603b424141918366100c0c8807d00ba01ec13790aa832301f45b381909d8b0df47624f35871212048b1419180fa01ec0d9826f00ba100c0ef819102ba058c79a8cc922c7461c2824f3580fa01ec0d9826f00ba100c0ef819102ca05bc170894f128e24ec4a6840d230a171436a8c2d0f6e2bfc57e8c6d22ce37220c8c07d00f606cc137805d0806077c0348075032232041e58189001e062c2018e75075e07f41248ea50c123cd44a68e149e6b103420c9162832301f403d81b308063cd40c883b1083225342e29183230f0fdc6c0518384de14141c480ed1a3644f61ff8c509e6b01f403d81b304de017420181df05c20b641ea83d7081a25341e583af08f2185c231850506fa0e543dc81190fb2201c300834e832301f403d81b304de017420181df079601f403d81b304de017420181df02de0b8403480751e6a05840c885e49e6b09bc20181df02da178c2f386031e6a44f45ee85c50daa1b943ea87b70e12202c4a68aff15fa31b463d91672142234443e88fca2cf190c29b884b153544f6137893b1aae) (ReplayFast.packedGroup 6 0x17345638c6d01b6033c3e391e523de133c57080f9090247e48fb87391d6e28fc7b68aa6a3f335b430b51f786de1f1c76b8d13063a10dc7f287189d6f133c75b8b8f1a260ebc1ea886b080205bc117823508ae12f28f9c23307c208ba8f7c6ef15a2313c5638c6d175213bc27984a5093e47cc66891ef076a079c10451f38dde2b1c6368f6d1596377456885cd03b23af46668439026a1d14019822f03ce47ca7b6c7811ed947ce53e85870b6947be59d8cd1076e461c46a87811181479607191e38faa032a8edc29505ee35ce1ab833a8f171b1407180cb01b6038406791db0f16478c3778ac715a22b2c63681d9140232e46b991ed23de3aac1ba896f13ca47943e487cf0e21479606591ed23ca01ec03b91f30eee20343c091f58fa21c428f9c681088e47aa8f2c4cf06e204d407c836b054a47c43bb91e4a3e30bac17383b3052147be7a28f970c2947b63b687b1101947ae49a84cf0c2e218448f889f114e205c46a51e5926a04d430a80f9099e0dc461c8465063a185c4648d8d90c2247a6b9c6ef15a2313c27784f3094a127c2088a2119a22eec75e8d728f17038424486c51b1a036c06791e5000e26bc08480e30d8a435c03b878b0dde2b4462791eb030a1294277478b8bbe1bbc5688acb189e37743c5862123d708d411784a51a5e47a620884f2a3cf104468651e582121b146b951dd9a7e2b1479751db8212038c07080cf01b6032c36287c723c6476c86a80610dde2b2c6ee8cb923ba20228f1c6ef1e662b2c3b1876d197220243d287111d5625ba8f0c86122f1433e49490cea3bf20cc44d51dd8b7616e43c28f610bbe0dd40038af314c21f143858548a3b71f1c06591d98ef23cca8ebc23307c206125bdc0cb0eea2a7c5508a5b199a2c8428f85410e522dea8eac80b101a1f643dd8370a3a71f5436a85baa3a3107c20e867ea39f1ea43e58806a39b096c8e5c6dd0e113ede29c8fb698b7316c3784ca78cae01f421181c3194e1bc245dc01d1a5e08240a5851f14aa34cc1ba8c6114a602cc45d8a9ca393093c8e3d1850495471631f86e8a387038c243461d9096187448251c19a52088a8dfc0e5019546f664f8c34a3772a8459e5173927a45ca8dcc0e51b5546de1278216a36b2e3c17d51b384aa085a8d8c41d09e546be15482e49f0b3e1477651ad882213b28d5c15d04c6085a8d4c13501a6018466651a782e605d46b8ca1b1ae130ee324863d214230ec6148aa5954a2c628d2c9751f65468e0348ef2a3273bb48c9841f09e6293c8d0cc991b4d467e2cc801d0a3946760f2919b9542466659e88c0a32725643638c372325465651080eb1775464e4ac8d8b1dd9463625686c71a0145ae0698bbaa2c7269c74e5159903a2252749c4431d2542ae2228e92a08335b417f4fe381ca121a7eac0770c293bb60bf80cb01ca3bb2766c40b1d993e6649c83911ddd3cd67aa8d1a9e3726c40c24eed8f12121a16ec4b905b93af60809158956728ac5594eab820235ce0308cec984f14342b64c1f879e05b251cc02b0e6a14ca47ac75b00b21542476c05d060123a66f98542909f20cc271482b95c631423c4c17f0ddb038c06545f58d761bba2a1c81506020a5c66b442d863a30e20bfc0cb085a05fc415440d80ce3ba20d9c14b0be905fe0d286c5109e10b4065854302fe1f8c3768ac715a22ea42e681b3081e106c2068ae7174a07942598209034e08c2206c0cb18da103c5cc41b381961b140d2884f02fe1f8c3768ad10b9a2b1c6368543072a09bc0d98b99097210341ed8c2b046a106607c814283670e540d286c50a86213c216817f0fc6032c3768ac7159637744098ba90f862b9c6608a3904de06cc6158425076a08240f180e90b2a050c4b780f9184d06ce20c81910ef606cc5d2417f834a1b142a1884f085a032c4098da70caa2b1c5658ac5159231b44918bd302fe1c448438d6a82ff2f4c63d8c6d11da054c47a817f12021e2446a417f915a23a40bf48f5903a307a476c4b909662e9440e88d511da223a0a9c903120a31dc456884d0a122e940a990948f1321e440c881b11d2212c63d87db143e23d44ce81ed153905fe63d8901120a1e244478bd3103641040bf9166885b032c0d286c50a86213c21689450fc61ba45638c6d17712abe45487ab155d35ae573871111522abe2be87db155d2ee668d848707aa2ed63e18b99988e235c7f188d8885b09a40d2884f0d8a0e540658bb50a0a122c68d8487080610b41ea842b0f8619645cc86ed158e2b246368923160a37225dac0cb034a213c362849b0916346c24383d5098e1f0c3f388130caa046437490a91e352e663bd8812945f106c20781b1202d213e49c8395102a213c66b871b0fe604643e381a5072a24e440986550d8a150c06586f115a22b2c56489c11bba308c5dc85b9114615fc2be85090e2225bc0a78073145e2e640e1484f92720e54065826f1769150e427826f034a0e540658543109235aa2a1c84f04de0e5406585431ad724e45dac2d91dda03b468d4543834a150c3f1c6551025150e6b9884f18f6150c4a28ec50fc641122a1c6e9034a2b244918c7b1a7e1f8448288fd097212cc4558eab111637142a18a9b044e16ea427c1a50cb2213c4a289390d8e1bb45628ac912463aac75e484f8d8a069406588131dbe2b2c6118ddd1d5619646b587430e92213c2b2856b00ce)))) (q (q (q (ReplayFast.packedGroup 6 0x146c4f588eb02e205cc1df8f5f11aa236445687b1119e28845df828d0ebe28745938f94877f194c0a58b4d1696275c4e08a3d041207946978871119e0efc3968d8e91d7194c0a580cb11d6017c4e88b4d13ae270451781bc93a3194c40d80cb11aa236445687b1119e363c82681bc91d7194c0a5881b037626e45d48c6d04123d7c46c81e50f62233c5df875f190d146e329814b1036032c52e8bbb0202017c0b88b33037626e44df8c6d165e23643d8851b0c2e1dd41ea8e6511d50c4e27e832b033624ec06d80cf06261b340f389d1177604040b8822e93a303841958489033624ec18988ab03ce1b3427e921107d605cc084823309660b74909881d130727545a588d487d70cac0cd893b242208c411784b305ba04cc467814913a10c4e27e832b033624ec908870501c603842448e2b0196036c0678d1d15422a7c75e8ccd00be3c241898b4d13ae270410481b903ca233a189ca9f199a2a8450389eb1a3a3d7c1898a29119e06e44df83eb09720b746e48dc50f620a344c14f0981de052416e822c919f103c20d8a2087d727044df8f5f119e372446c88d7109a103c1f58819056e2f22467c7b1177e1f3c3af88ce89fb0424071832b09f9363e03c805f1b1e146a438c1bb1f1205c469744fd93be33ac09a84f780f216f20cdc0e301c20cac24492111c561c148fc83831eba4244784819b0e2e0c7419d861709fa13dc1b183650f3221c42f1870115ee16f2380c7010b39486e3af8bbe90e321c42008f4f0339066e07084891c561c147ae84fd01c2066c30b4e4182e208d20cdc0e101c60cac2448e2b0e0a39040cd52198e2228241894fe58a7625827e5c7b11b922d2465c886f8ed2200a0cdd1f92122131c38c921910de10040cd85bd212247e41c18fcb06c604ac09882fe9f9747e41c18d589c8303842448e2b0e0a47e41c18fe4945312cc0f28e4114513cb640d8fcb1e59486630b8383242e0cdc1b287511c7a0674200521787060be2784d1f909123c247ae91f907060a5c27e82f8a42b1b4429b89609e13133c1c18bd51a260d9418e871911923c2430b52118e0a038419580e3091238ac9084d4f9a9e15a2909c21d02e23732908c94d212211148fc83830b7a0be417f8293052a028c72a8047066e0d8a382c0e301c20cac2448e2b0e0a16f25a2c34d069e0c5450182fd056a2af2467cb3116b631dc3668aa1184a27ac47f828d119e22b45a2840f1119483e077822ca41b1b4c0ba9007920a401c11a520b920a481e9038b56a4132d24903ccb91011342e7c88d0aa40727c415d48eb845a08d40f381e5168637144754705820e032c1c18705129a24ec3ba84bb0fae180440582a51612076430a805d00f23b2a83ac295005e028a382c4890706185c21587051a6a017403c82730a0a39241fa829505ed1c1606587d9132a373c6ba8cd91a7e2c1c742870520ea47fe3d288088e0b185c2158b5d0e0a3d52742c77518cd38ae07180cb0656036c07080cf1c561ddc74291ff2406481c904807710163f548f687d3133227ec86a520981961ddc901842300ee0dc42678d35133227ec17582a5101647b43e387d10e223b5c1b5896f063600bc095520780ee481658481d91a69480e49d80cb212204243ec880b161207646ce85bca3ff038c06587a5065638ac3bb91ff100a2c240ec85bd240301ec69a51ff8f96032a742ce851612076469a80e3065601ec2de47c98f4a1f2440251fd96a6240a8fdc175045d438e4fd892305d6438c4464e8581c647ec7154c7d84e6185c24084ff18fa064c74251fb9ea2032a8f8cddf23df15a42b585e90a3d38ae07180cb065647bc2de877900f61f547158d34a3df0cac07085c717be253441550d594a637c44f291f0a19b1e946965073826a375c406501380c6318a7c5c7b10f4a47c415884389c83278411648ed8fb220223c6c347069e1e3418a472b8e560a423c5c7d901950cae362832b226a0384476848886570384476848902123e34195878b01c223b41b7847d091e0ebc6b68bd5052e404c86a432b81c223b424784890656126c7c58be6865703843c588ed09120dbc23e86c518f20ebc07c8d6d06ca0c6c19582ff0866418c218432b80ba29dc195808c91db038c06588ed0f621b143778acb19722b1c636880d0e3e2362476c0e301961b143778acb19722b442e681d9158e31b406d80cf11da041c87281351c8220243eb8f450f9a1f4c5dd843900662cec11781e71d6f230446b4e4181c6033c06d80cb0d8a23b408386ef15a2076409a87d901961e943778acb1bba3ccc2dd8ad58e7e00dc69648ed81c61b143778acb1bba2b4462781d90f1603841b78eb715aa13bc6c584f30936100c7208bd5052e23b469a4e4186de39041b782c1171e41cc4708496a0e70dbc5c783ab063211a463c833b01f216e414b857921992b563c580e115aa41cc21b91f91a2541ce1b7848123f239541b2833723ed2b568f78eb70f16038407186c501b6033c7ad836f090239548fc80cb0dde2b1463d8acb1bba2b442e68ac718da2b541b186171ebe03e42dc85bb18163c3a7afc7a520e53c3e7af8f0e981722ac74d8c0b11f92b561b7835d063647dc14a8ad5001d47de1b782f8a3df1e2c070836f23de2f5414b91f906760c6421b82f8a3df1e2c07091f91a2610dc1b791e59ab23b5a75bc78b01c2038c36286ef15a2) (ReplayFast.packedGroup 6 0x231c6ce8ceb1b9e2934583880b0f8e47844ee404d8212032c1f58a3d009a36745178dcf0f962f3a026c04d11d72f543fb846d852e2382026c36f021224cc47588e110ba2e3c236875d009a0bea475ca9b17ce0dbc14b819b0e3201e44754abf86760c6424b4a9b852610fc74c88e0947b032c3bf8717063a1fd4517836f11c20a4c14a849708c611a463c905d18661e8a517c1091b3a33ac6e78a4d160e28a640587d113a12776499916d118a2f7c6038663113d274627791ed09e6127c252843908223342463c4a90a57325c633413381c60cac09985bc86731f5429541338266063c463810709520ce2463c0e301c2274446380cb0ed61de43b0813305de063c06d80cf11c20a5c38c877f08722efc5dd8101026a0ce4675849f094a293466889d5882613ca470c36f06760c645cf82f91ada0b0447083ae93a3042407180cb0ef204cc177818f01c20ce424d84ad09521fdc1b788eb971e23ac825836491d70dbc5c782f9052a342424d84ad0fee2b7a463c0e301961de409982ef031e0cac0708449118e042468484a906de04245c782f91a1212b40cd48c781c6032c3bc82ef08921dac3b08133031e0cac06d80e1019e231c19c8101020e25bc1b78edb0e221dfc38c8297173641e2463c4ad0952066c1b7901f06010ce6684818e82670bbc07180cb031e036c07080cf00ba04cc43887610ef21dac03c8063089225bc5dd87110efe0ce438c8297170a0c0415288c706dd0ce622480cb11d60bfc19c8b84939f13bc4dfcc95101123ae1528b8f118f12a47a28d6290e30cac435c0e30b791f263c291030b0d1c161ba898501011c065f383648c8f231c3d1458382e206e2177c18f01c60cac06780e101b60bbc2de4545893e1294668452b8daa38d2177c0cb0eea0bbc21080790cb6151453a8b0916623d4c2b5880b101a19bc39287450f023ee2177c0cb0eea0bbc295854514ea2c24405880d0f02160c080813519d629347ff8abf0f8a1c9429d85688b071e04065877506ea001c6668af3135e1f1439285691e96193c3218a9f021234d42d581e7132a35d48eb822e8a8b076462781351d7a3ffa295c2ef00c633342959005161114ae03d805d01961dd4295851b185a066a295cc670195146e1b7848f08fa0ebc6b6843105ed0bbe065877507d60bbc28d854506de14ac02e833b08ca33cc24b452b81961dd41f5854506de0bbc28d8d37149a3ffc75e8ccd026a00bc6e78b07101a1ec43d2833b0872119418d831d0e72125c53b800f0e320f2c295802c8a8b1dd420f852f00f6292c52689fb19d632e41758d9d23da202c40687470202433228dc0cb0eea0a040cd841f0a5e01ec737419b96ce066a177c4ad1b16293465c880b101a1f243e787b1177e2eec08080631a11066e1b7829505260a5c5f38bd5084a003c18d819b06ca2bdc6b682ef05e2178c30384fd8342076a212cbe717aa31e41b7905d063a0c6438c83af10d610c47a7419b85262f9c14b8bd518f20a540cd80c502da1a642ce43eb820e12a42778d09149a018c65c8bbb05bb202c40687b11e89066e149829717ce0dbc5ea831b18f20d9406282ef05e21c040ef418f8656038c06d80e1019e122471583830e0a48440cd82dd08860fac51b818f0c763b6c21285e318f9109619580e30a9a03842448e2b0e0a0b742de9211019e036c0cd83eb146e063c321864f0c760e0c8fc827309f213f419b836301f20d943e382950c2e0f5406583bf1276003c062859d0a0e2bdc30390b300ba109428d853b0a7225bc2f085831f961c4228dcd4f23a5109636a8e35151e2a444cd8ddf153e0c4e83d8568831f13f430b893b091210940c9818f0a9a47e413984f90c2e032c2de8383077e110c49d8489052a0cdc007836506c603143e380f90e060c4c2ce86d512de141c57b85e70c0e42cc02e8f4b242a29b453a8a6b0bc2173463d8c0b1335109628d84f901960e0c8fc83bf084a2cc459684fd0b9a377465c833706ca0d8c3e380f910061b548e98e350f621e9474d8f0e8a3713e4065838323f20efc0b78425165a2c946ee8cb918f613f419b836506c61f1c07c88030daa474c71a87b10f4a01045bb44fd888647e490b44258886185c27c83d50802211c4458893103a10921f5c0e30196038419584891c561c1416e85bd070647e490883bf088609cc0cd893b01b6033c5dd810100c60fac0b7804102fa146c2b584fd14d5146e065863b0c9e28cc550814503ce08244e784fd9a7e474a1f5c0cf01b62eec08080f701c60384195848905ba16f40cd893b24220fac327864315421b340f388ab045e276c5d48c6d041223541de815887d7033c06d8bbb01c60cac0cd893b24220c4e08086d506250efe3ba904e8627032c2de87d50a761dd4031896085bb0cac0cd893b2422036c067831310961b4c323817505ba2eec080805f077e277411a822f097203bc43889b70a8a2a6a1dfc5450c490b7618981752422191c195819b12761b4c42580e30196038424480db019e0efc4ed89dd13c231b464689230c4a2d6416e8c65111e224c40c8f5f15a90b7620d88cf05ba3ea21dfc31302ea4844323832b033624ec369884b0bbe038c06580e109120fac07781e5119e06f44dc89bf18da2cbc7af888f1f2a206490d43138656066c49d80e30196038424492111c56036c06784fd0626177440d814b0ca6)) (q (ReplayFast.packedGroup 6 0x42ce3e7880aa1631ed43b4880ca0f72034663ccc7160d41365688f2e9bf3224c44787691bf1412e7768c1aa03f23f4424884b0a91404e3fd88a0a00f0ddc8fc8364a00b247c2678ed706d6030c3cf83289fd33d0c17f4fcb8e2221345d24fb9862e28243884fa992820ddc7a18e589f4b336c41e8c509e9f06141178e9b03c6161a78bcf391e13336c8618c5110c232ac30485e49d972d9c3844ebd8c0e15da738c7150e260cf236cc93b0e121ad436c85bb1c6a179429d85390a6e179c5df8fb713663a6c34991d69cdf3ca454f8aa11c561ed47a284391ccb1d7c4054e2b901a20243b48f449bb30ddc6ded0410c2d363e8fc8d8b86ee3b2a6c4ceed129d35de1d483ce9ac70a0418043cf9db60c041e78ff09a8331fc180416b83be057c0b0815d02d6346a698c7d510112cbe34e85e4964b203488c913b0ec62efa4b1c8a911fd000e00180cb01ca258a57bc41705160bb24b1cb2515ee01ec00180cb020e04d44ca8d3f19b235d425d86d50fce444471a823312c6034c2be845b062a280c06f8abc95ef1f9c36a804d164a2cbc031806f0006032c25d810701a6039457b89df1aea37745098a47090e16ec1a784e90a720f647de4af7964a018c0378ccd139226c43f386d500f2000c06584bb020e37641198af703e6177c2bd81851c6a0f946988a9695ef0e9422d8185069a14dc57b8a14965f01345974c6385020be2605c41309d10ad6116845b05692cce3a0874d0ad12cbe00180cb164a041c09a89951a7e33646ba84bb0daa1f9c6ec8e350b7608cc4b1834f0afe15ec29d853908b60f946a04b25964a000c77684bb21452c960018c1a8dcb212c369890480071b943eb84bb020e000c1a68cd915fa363c3ba880a95bf02cc3c28ad4807f3c5c85940039aee1b9456f80030eea16f2001c0b11aee000c3eb803f060a363c809898986ea262402680f4807f1f5c25d81070c0200fc05886e500061f5c25d810718c600d455e8007138e26bc4058b0915fa173463d804d056a18747d244f782c2077a01fc0b10dca000c3eb84f7060a0c246c58b25007e01dc2118df1207e1ed44fd8b0110092c9608384bb0fae1b9459980030ebe1da46b18bbf0e22272c5dd805f05662e9420d8b2f16b62c944db8d751b792c9620d81b90382054443f8aa10d9a241215ac22d181608d201fcd8b09ee0c2418280b10dca1f5c25d8107164a017c01f82b51b12272c6338b090b9a36f61168235009a302a6c4c8cf177e1ed44028b09165f27042e68d88964b362c27b8309060a041c25d87d70dca02c40018bbb119e2cbc36a8b24965f25bc5dd8b331f7a2efc4268b2f0f6a1b3440285e11602194c8584d8f9aee2b7c2de4d8b89ee0c2405887d70976041c1a78cd915fa202c3eb810709760d3c50a89e10dca000c3af8769177e2eec0b88dd889ef30cc08384bb0fae1b940588d7700062b7c2108c31148e292c6ba8cd9191a0d3c27b804d1b2200fc6c4c22d01de06e26bbc0030fae12ec083804d01a603946bb8d8910122c2457e81d90b9a25ec63d8615069e00d45dd8abd000e281c4e389af069a362c1d2845d08b623fc481822d0c3606126c5c3150f2223fc481861b07ce1b340c281f30459362607287b7147935de06986e500061f5c25d8d77186229346758cb90c2a202c404805f0ebe1da43d38d2c9aef0394619c04d090d1b963728d7702e605c43eb8107097630cc584897b069e0d3457e8d3f03b2000c0588fd51f7a1d348e94d778fae041c25d8c33161225ec1a685cd03b21b94001822d046a116c05d86cd0c2a013402f8cf49ac71d040b8817317763ef469bc76d177d34660ba8858986730cc3eb84bb020e34644ca8cd9069a36f451e4d1995be30cc02686e50c2a01e48dc85bc98fb2a9c9014aeb954e2bac3be4c338dca2b7c3eb880b10121c743db87a50f7230cc4ca84f70c2930ce00187d70976041c6ba8cd9069a0d3c3a0871101620d3c1a6896f168a00fc22d822c8dcb013437248cd8752059c65546e595be1f5c25d86e5186631f435087b70bca20245848c4f09de25344668d1a98fb2b7c25d86e500061f5c0838c7d09de34245238a4d19b232e41a6834f101202c401a87b70f72364263ec2670cfe253422384870e1231443dc86b5108e482a619c2670cfe041c2f1869d02c2085c0f08467047e28cc655816f07fe35dc4a68c508dcb2b7c13386a30cfe24fc38486e50bca122c3188c330c2a01746f281dc986712ec68c46e58bc61b92605c6cd03e52f3e42388fe970b079c36682329667212c90640038daa1f5c08384bb1666265466c834f069a373c5838c7b1aea000c119845b1206202c4048b250d2a1e4438e843905fa2cec50188bf0f720c52599c0130c292cbe1f383e5200d2c963a0874b1016241463d8afc95bf1b1c3eb84bb020e3cbc8788f3315a22b142e6897b18f639c411a834f120a004c057803305b61d041f38fbc82d705ac2f28b6715bd2bde54a85ba95e725ec54b4adf8326077251ec04d1b5528be69f8d889223244431c48718a7614e47f4418f918a063a195cf55075d0bbe3c38d2c831f2e7c1d78861182504ce60085e4809b0bbc07180cb031e0cac06d80e1019e04cc438804d13bb12b41f5c7d50337325c405404d819601341f588c7091e2f9c1b7847d173e0ebc6b6886105f20bfc14a819b1c76028a1f5c48f0212) (ReplayFast.packedGroup 6 0x2f9c61c8e4d17a94a76149929ca53f0c842338463019a1e6461c529d889230ac1c28300a5371124615838502863dec1cf52998316185a94bc4e51cb94a561c282f706c60a541cf5293927e19fc138889f03be20dc41a816c94771424328814b14754a4636392078fae481c82243c387861cda947c6b30bc94a3691191b095eb2bd4568528b8f720b2a944c83704094a1e005815d04054a1632a865700ad4a0e3dc880c9c4b1ec471252818cae01f47e6cfcd0de149fe328814b0385324620e807d236219140ba8c90a4fb1f343d28804a4f71ee490d52798fae498a83bc2951cd61c5c83b5277a1260d1e7de8346a4eb05c40e050a7869e336485352738cb63e5291cc76b247149c634688d6a4df10cc111526d906a0812932c77524c949ae22282fea4d33cac54f5267a09a095a932c65518b5498e3638c5aa4c31ee464b8804a4bf010c01e834ea0b7416c584525d8eea10848a6525b85560b927f9c34f069a0aac7f94f6b9ed62c22929c4ef24a6293283dc7b920f5496615e925792e21c4292acc951009494e65c922ea4a33cac405524f90660812926c37905f529ce405856514e62c1a669c7b919a5323e64781c2a49727045844c838eee108c6418804a4932a845898a9f140a22b44548bc90ec60c5c4028aff141631b419988d9077620ba923c79111813a9e3b18ea6a1c3438442d519d83ce4672101c269040549165d28b1496532ca4482512b977e10e45508b1f2255490e14a92410862088a920cbf31fe20fec17b5009a0121bca91ecc491856023c82692410d8a48f4791822305a610d44308f391141490682687b90f7624a47da8bf7040a20cc362923d11ba136c91fcbd5123d48f6615809d0ef21f6479946218f0a1b146808f330dde1c7439f8ad1177e17344d9823507b601043108184a477237448f52398ec22efa91ac379227b30ac0a14d159a2a13ba886c7d520f712b44e7504d9f1a015a7cfc44922de25ac0ee8c510c6e0ffc3fd871322193cf615582a710b11406404880b23da1e942804cc780ae331c8268c4f2069331e3eb8cc71012202c91787630e3a1c443d385c08a031d8c388405789ca140402b4ebd8bc219243744ead82260aa43004e6da3b2170202bc4e5072a0e2402b87bb0b8a13941ca8e6d071e0df402b83890f761f5c75687790b813ab63638f329cdb13941ca838900ae1ee479e40579e72015c223826f1cda3a0c51984850916333c0b64e6d80ae39ec223913c80af111c736868118a2172c7368f4f088e1a04137809d03ba3ab431b83ff0342002402b8f9f1d7a05b27cfc4471cda1a04137809d03ba0ffc75683af08a613941ca816f06fa0e3c74b86c709763e7a736cf391cd93abe3c983070b0d39b6272838f072a1de4736880d160e326413784470dde1b1c7844e6d89ca111c137867f1d5e39b462886371eb305040ee4e6d8cfe1394223826f028230248b78c511cda0ffc0d04eaf99921392756c4e5072a0e3c223826f07520f341e58f4f1d5a19fc7574f4f888e09bc340809d03bd3ab63bc880d15fe2c1c6368c9911b21bcc40b8f5889cb09bc272848524663d3c83d8e4b09020f241e587b91d5a18ec33f8681165632ea83dcf4f24661394242844704de253449a86c709020f241e587b903be18ec3408b2b18bd3d3e91984e5090a0ea4615809d1e9e1de491a894d20f624d291bc3dd05d548d604e8c2b24661de413784e5075212147a78e4b07963ab431d8cbb0cfd48ce0bf8bdc9e9f3d3c06587c30c2d3d3e3dc861689cb09bc2728d89129a250449a86c724661ec43dc87a50f6e185c24383d51e9e30ac04e86ef159632e43ea922e9e9f1b1c0a180f90b821bbc3ea8ad1159617346ee91d30b7214e429b853b08722efc4d88a7f1e9d3be62e68ef890cb1f54432523389ca24d46c487d5129a21963638cde8f3710041b5836310ca1e6c3fc4f9f82321f5c4048b0915fa17344bd8d3f18f608dc1a7911123a616e448280bd0d260aac30f8f9ea463015416881a10e261d642f18e38a45f1de440544e59e721392916c77918b513967258e55088e118c6ab84e507f23142915c16102be262c8e4522990622a84589521f8dbe433a863c929218d0cae452832aa2f315f43ef85b890c7218c3368c50a073128c27483d9069d402e202900a9d2321847da88df01da081257acc4f0cc5237e247917884333cac66842059252081410c86b3121e07544724219840a24a4617889c840b24a41028219113517e632b8c5e843324a435981d511ca23145fe420592520864314886110ba075490f871911ca179446285f9040a0eba10cc92911be3a44494863b0432032c5ef8669207240742798a4d149e32e464c880b0de21f1c57a501d8ef2407210cc219125211e44fc889ca44f1f6429b86bd0b75237e0ea88df0c4e315a912c2a70816338c76644c5918a131448f52238ef201f432b9221949629345278ddf197232642b5880b0b561bc290fc8c311c948763ec921b99a61bc2837c6dd20dd07fe906866704b62d9c2f281df03ba05940c581ff242f07f41d7521389561f5c0cd5211882a424a906c66704b613de5b384f70bc9199e12d818d0cce0772905c80b23af32542784ae595ca077a7f6c1df03ba058c7f64fc58572092c124818b1f8946e62049048a2db037466651038f9e3992878c5cd03b2040409a80330469))) (q (q (ReplayFast.packedGroup 6 0x28cc12281611d4928a65f38c3893a328a44e8432b92520caa883c2a90f1943563ec84a924a5367e58a87fd1832192431e8aff160e17846368c9918521a343774c198ef249f48f6922f0fa610e20e9c0ab09e6114c5258a4d13f632e46cf847c8393111c0288165011e3124041823f086a30640e981c9185e119c68184a9080613a45278c99149a32e452589fb08fa114c055809d00ba367c6d38bdc9b3f1de48f6922f24fa0bb417587d31db20a2486a4d0399021fb260cc31f06e60e7c617866d981a38b461c416582ca100c2239107183219b4361917f16e712ac680466d983219b44099107071a032c0b28447047e01445b9847d08f6114c2018d03190200448b286b70d7a13cc5248a4f18da32647fc86f3167a19242f08d9f06f6464e46c88d50f5623028b2c40320cd340e12b814296e7135c1c687f306322dca60cc66d220e0e340b28435088e08fc02891930d8a30bc2328d03174612b42548c19225b0d9482e885d059d441e3368bdca013464c4a4466d82ca111c2019149201219b402885cb0b8a42de3db8c16a013441c0b24e6b8faa482a477d1d7101919b60b2823f0cda11f2436c7a71e4d19b60b2844700a208fc229840309e629245268a4f18da32e464c86ef0342402433687b722fe1f6485b466d834247b4406880911ae1d8c477868d118210e459d41a18f4a3db4404416580a2059402b81a11cd64134336892910da44b2804d12d00ad21b60b28e6b0342014402b904d0cda24a43d2886d0f962022436c7a515fe2c245838c6d189e326446c88d709de13cc2fa886d0de528a63d28cbb101a2bfc5848b0718da313c64c88d911ae13bc27985f510db1bbc2f588b1094a10443608a228cdb0684735866d02ca014402b904d10da28a48968c5119b6217480449d18d8a1bbc7998ad115961f446278cb913a144b636286ef15a22b2c6278cb913a243163b18f08a013205c3bf87a50e322364399883b169a313c2e48373157d28a631d868114521de43d28cba9453015c31d86810ef21bcc5688acb189e32e45144f098fa2202a436c165034241344364e6b8342059436281a102ca19b4733c057071a01448c980cb0dde2b2c6ee8ad1189e25ec2e688150f8e2e8c8d68e670fe6138c8b481190e3607948bc8ed9069d399e028805723260e3440a8ba30f8e1bbc5628c7b120a211c79d46078952046411a41a197ba01440b280570b961de44ee81a087a714dc42c41a1926609c433f8f0902cb095c0d0867f0cce30240ef818b0c0e2f740b287150e2e1fec4508c510c120f4c422893e82cb068412b867f03be30242e5866d0cce45fc303818b00a21f5c3bc85c502ca32040a183890956202c57e8c7b1c0a4a4c8a288470d6a2412702c7d70ef2202c57f8c6d0f6e235c07488ad1c0905962e5867f04ae0144005801102ca058c0148ea5075e114c8a28e6b0712381625587790fae202c57f8b0918da25ec627911109561de43db8e0509d62364413840522f938163eb84ab0f6e305c57f8b0918da25ec6278f5f11ae13ac45684050822334476c8a050c0202de1a480b70629181e0d0867f0cce095c02889330dba1c24601854d17ba172c3db8c170b172bfc63688d9102e38520d0c2570cda01447338c81034238140c4818d0316003c1d781fd063e45fc0a180cd071a1f6489690090d6a3ce42f281df0c0e47642e0858b0e2e4312896c2571cce32040a1838920aa45fa819c7d50ef2404e3db88028343095c0d04ae59e722b920b3c16703bd40264c58e05049206240c59217001d06861e581a09fe3262c1d784670491399e81983891cce45fc008825700a2404c3ec922f23b23fc458386b70d7a045c0888c9912de402285bd22f0b8140ce733917f04ae01443ec903312fe185c49a818b0d86077431d922d0d0140ce12b814301f2399c8bf80511fe2404e34081df03ba05948c24ff18fb248bc5848b0712f6313c64c85291df313bc2798ff92259399e8bf838d1cc641540058e671cd61c542714e67853e138a731c94b12fd39360b18bf29b3f27344318ba9149213cc805903290c7082405781f48ffb1bcc5658cb90cf31f64917466d8446098c8b79165216d13f66cf8ba48593486c404863b16123be40ee41a19e72077a02ac05100aa014419d82d30446385444e8cc710c101565ee919300aa1c54389833b102a0b4c11187fd1ccd0156150833a80a30e14615844910c60bfc1808295052e0a4c028826322de050c64081a1216d01461c28c2b08920c0414a805104ae32040a14051985611241c2886306020a4c14b829505fe014472685e30cf20154007866d1142182473184fc80ab19e42f1844906020a5c17f82c500aa0b240ed86092026138a726cc2b08920e1443182ff06020a54149829702da068479c81da8cdb0ff43ac83af0e320b4494f41a180aa0fec0d086370cda228462888451279014609d80511c0a0fec0d08ff10bc6307a702cbf303ba19e40b6486390c6381472650a7902e336a726c26f1d7d38161c28c2b1c0a39340a182712272095a726d267070a30ac22482ff054a381407c8c8109521f648534863a4ce38142248c2b070a39340a18c81209a19fc0ee804f05fe0c041fd829305a20684918893f10c5499e2248c2b070a3dea726d26704e138162248c2b070a3dec1c28c2b08924a6c13892671c0a0e7c007831b253a) (ReplayFast.packedGroup 6 0xb4e49784c483a7134c81541cb841e31320e4c93b211d05fe4a5850282db00a460f41658a161dcc2b6405597ba01540b2878904ba3ae20b2c051102601f40b2840317ba015432b80cb06e620543f986c30dd62b444e0927f1a0a2b1463d8acb1846313c5008ac718da2eb43f885530f8e303c0b6817f11360f1c3998abf106505fe361884707e6375447e87fb075e129c30690a1091d05b603e840324fe195c7c98d050e36226435788cb09da2e742538b87174a34cc58a89e5105e0a4446c82e90ece2b9a02ac16508062f741b988150fe61b0c02888130cae01f475480550de22b444e081c102da226c4098bdd02de1fcc36186570de22b4462781c919ca05fa0e4c7f30c4e05fe2768ba304a230520b6c051102601f42018bdd0cae1fcc36186f115a227040e0816f03862b2c6118c4f158e31b42a9871b01960dcc40b83c70e6620cc225833b07da0c0c1ae8aaf09da23546aa8ba304a21b84306816d0a1205442b3853b16e105b63618fb717921d9c940416586e620542a98bdd102601440b28c51113a17ec399883b10661a14315816d06760d6c1ac8401044505b64098bdd0cae1fcc36186e915a2313c1b9816d157e45520b6c17f17463de20b2c5530e362f743f986c30f8e014440986570196211c02a86eb158a31ec0b2817f174637520b2c07d0cae1b0c3758ad1138234145628c7b1596308c6ee8a0122aa10747c9927f038237541f084a1170e2884699899313ca0a441748767114600e406b811a80ab211c5ee87f30d861f1c409865700fa3aa420e86f115a22b144e08c7b038237540b7849b1e622e8c12890f90dc101460288165011e31240e4816d071a072c02b900900aa2f7436286ef158a31ec791881505a61f1c5d187f3113a211c6ea405582da2f740b6838d0396015c0e98119095220543e380550606376a02ac165011e05b41c681cb0392209402a41d382da072c36281c91ccd072e0b2816d071a0724624808f00a2095c6408e6317ba074c1f590a509ca062c0e58609063e0c841d78c5119b620ec38c905510b913963f680c711c913860fb91750fd90fae73190a51cc60fac4c5849b2146398a1f5c3ab0752138427188151076245c44e41d382da0e345ee8165011e320412b81c91892020c028831b03a6209415c41d398720d8c40787f31c5a0ff41fd909f18a105b60b683eb02ca0274028877903a6274402b41d382ca02740b681d307d604e409f80510ef2072427289571452126c29584de945304e40a0809d0ef23124663880b1612313c27784f3080a10445144cc78f8e1f64655c31b187128a604e85d1027204fc0a087791892020c4058e6d160e1ad464c8cab1ff2031c510849d1219139649a848708ea120430b84f9217a062c84f85e31d0d074e0b28141013a01443bc8c4909ca074c18d8c67161225ec90b8a28995744bc1244a2982ca31240a084e503a60c7c18d816d07d604e409f809d00a2072451484970ffa0f3477b4a299452088a272c4e512fd074e0288165039205b409c813f028202743bc8c49104a074c1118a29247a2e8640691a1160d28a633683f91e7519b60c581f70fd9074e0b683eb02ca04e40a0809d1892020c02e8051092e0eb422984630cda074c2028411174a367c668482587920cea1f5c3eb104a05940a081c900a2023c472cf390c110fae412816502824a5c0288139013a1de40478929091e0cec15087150e260fac24d84ab0ff230e2412c16502824a5c028809d0ef2312418d8825242624a2412c1651892031c18f831b00a207240b68139027e123c1d7882511ca227c43083f907fe331c3f648e5904a0594624831f064207244198ba10e3120960b28c49018e04fc09c8141252e0c6c0e58d7b0c76347c0b6c165027204fc0a081c91892023c028867f02da46b4412893f0c120c7c063848f075e062c3f68e8707f2452a304c60919b520960b281c90cfe05b48d685c5027204fc0a0809d00a21de40418c4900ba1edc472894d12661be43ea903315fe2c2457e8b0118da313c63d8ddf11ae23647af88ad1c0a0c6c486849b057213ac1d88405174a2c54412870b0a7220bc2848568904b0ae41d888ad093613ac2028ba516463344412843910b2142c29b8568921b092c61c8363031638b2412c8ad09360ae42758905076210143678cd12142209421c48e58b8a1edc0b281c90cfe014404e8c1707ef2bfc63690a711b105b62e2867f02ca04e409f8141013a01443bc81c91892020c047805707ee2774499816d0f6e305c57f8b0918da25ec62788d9242e13bc2e488170936227c61c836310c238b20b6c9330cfe05b4628460985a60cea0b6c9330cfe1acc4308c03228a32ac486848f11ca18240b643f78cfe0fdc8ec815f044608546d583d50f6e305c5848afd12f6313c69f8c7b242e494c2569231019a15e42758411232e046451485b30a7214dc4818905115a35c2929c9331ea9465e91880cd0af2465c2dc8a298f8e1f5451452318d6a48c28cbc7d9232e16e4918c7090daa24ca90bc30306361f64254811906990fde10580c703c219fc3bc8a3302de485c1118dab07ee0fec3db8363134a046458485cd095208da90bc67f0d6a1b544998709165e18dc62851d99466085c1118193165d465e35a87d9023248bc5848afd12f634fc1a685b90606465a8d6c2631892023c64081f722ea)) (q (ReplayFast.packedGroup 6 0x1ee446c881d1f2218fc1fb86b7145a36a44e3886287ef1ee41fb4abb8f72340c66587ed00221ad407c81250fb23d9c57f8afd18da34fc1fbc0d511ae0d542dc85bb0f1e1a440768f0e834b0eb455d80ca805335c41d5802912960692014cf391ae2111c1d68e7b0c2e1ee4014893522aa1f641fb88088053111c12c83ab18de00a41d68e7b0c2e1ee42338d7109861b0c3ea880915fe2c2457e8b0718da25ec69f8c991c3a236446b8f5f0dd236fc2f587d501f2049464085b90b76200406a80110c22428407688271e1d00a61d68e7b088e185c3dc84671ae2130c1d58259071e30ac28289350d861f544048b0719321ba431d8c6f03be33941248c8100520c026dfcce5049136e636187d519bd367e0ae8ff69ae30eb46b88d1a9af70f8c42c4d7181c211d26afc63b03bd355631f864b1541351e22183771d6a254423289091e4135062bd857f176d0bbe6ce8dd7245d0b6e3778f3319da2b4456587630eda018403682db12f632e41a58809019e0bba3e1c7b719bd1ee63e187b9019534f6023812c98df178c63746998a9a1a64637c18d1d0d1a6e339869b0e11313663788d882cf17945b3816683ff0ebc0fe8a7703fd31160ef86670c06179261dc7771ed1307e75286f721a12ff632c86f3159632e45688a010eee01dc211912110160d0c1754bb989920eb412c8b9d8316030235fc6bf0dd50306665824b018208025bdc1bd038600cc0c34b1b860a12741a648cd954248a4590828324b6216a408c83319b51bb667d8c568717228c368828b8d962a820d2c39500ae39d4725405580aa2f7401283b100aa06942099021102506961c681a51cea097457640558196038c243805505150b8e5278c99149a33ac065864d0c82042c09a80df01a6017c6668a9f05431adc3774055804a104c02a80cb09e6293c64c86f30dde19343208a930d6e01ac02f80d3176d0a2e0128487082601547638a92804b01541d880cb00a20b8c012838b08223ce415086ed04ce36ac4668c1b10220a2c3848ea502c2029c23d8d29075d0a2e085841107622cbc4bf84ab0fce13ac5248a4718da33641a6834f2222037c0589087055637c44b78ae70ee6142c413828b0e5d25fe359906e919b25b403d8c1a8ddb1bb402842a185c600941c591e900a20b8c1508055004a0e2c06580e31b562934675910b01be01ec09a80fd12de43645278c99149231b437986ef0c7a192454f868d11ae1eac573876711990a8615082e3004a47a41c542a1949e326437780cb00a20154171810b004a0e2c071897f1e720ec435a86c313160a847da91df19ae24924bfc4a90d8a3e12012c05100aa25fc79c802492ff25fc0018eed0391009602a82e30822009458d8b738d862dca58dc05100aa009440a82e30196335c08585d3054220cc74891de854310441d184f3149229345278c6d19d6326446586ef0de62cec55a86bd0d6e19842f59192804b0b8c208805100aa0ec40658025183601ec071896d04ce36ac4c591cd0dba2cbc60086b3191206342398cca804b0b8c208881500aa0ec402884ab019613c40718a4719b20144001825b0f8e042c7ed834d06060cec150822302ba009469448cd882213cc52580df01a627ec17582ed051637c23a8c1610db72cbc752870887731f9c6ea42e3870e20543e383b100aa0b8c1c38051000625fc255844901960ee46288cdb0ea2136414b810b0db60bfc63f85d3014e096c75288450e12451485d86a28db7211c15283fd05e20d3c3fd8a130cce1ab65ab8dd489b30be418083fd1b710ee602a82e3070e0144001897f095618ec68f867e85c711241c380510196138c14b82f9166e36fc2e9867e80ab2e2402a88151712154c14b8c9b173e0c6419d429f9ada0eba10fc43311bd083e14f82550492083c0edc25517be1c2202ac1db1712032c02a8c1b119a1f1c3f9821f05c62c6a14fc35d0252049c007829f06750b8e065807b01c610441d884f301be034c5238a4b149a34fc64689fb1bbe33ac6e88135000e333407c89af13e20b8c2628ea50db6029c87784f685c70e8435682e30c8a2a7c0c386c90af606e42d983b90ab20bb2171c3a10382070c0c383b909b20b8c3b382bc8d5b176c32886ac9637098475c421f80f6087c0718ea2843f104410f4609992647a20edcb7b17122c6c0658bfd03b620542a987f3053e1b0c5ce8bb9066e1a0411f860897fb2c6c108c5d30195076e5c48b7b1636032c1d888150fe61b0c5ce868117720ebc11f8c5107fe0cec18d80a103b607740718210977311d48f386ee9747014c2a84b9d8dde2b4462780e323623f8a5bdcb891636032c4668553052e174c5bd82f9185e2e1e5c48e4f05f60c6c0464b7b86b20cea59bc4491a812c6e5c48055102a2e242a98297188a315419d83191c3d2bc632a8c3a942f1ddc50b45558aaa2dea557c0011f1528a65dc848a93a324a46a349938d9e42a248bc83d17f9138612784e091cb099c8ec48cd97122052465c0df2351226612b91769077011c578416b84e605aa3f8c7291e59063e49f818e8f13096c8a341cf839e4502357c3ed1abd19b669e8e548b871da459b452b9636253a281c24f0cd913de13384f689cb1dd480e44c5849e3f12200c10923a50fae2f188cc877f1ddc1df43e18d9e459a1e3c4b70b850d6e1288e8e86430fb4724431f895a3dc2174c6c51d11) (ReplayFast.packedGroup 6 0x12c40a08029053201742138499079a336a213c7791612280457f8c6d0106014426184b10f72253449a8e1d1ebe236427d86490c7a28ac6308aa1146a2c2c3559187084e0f64816882e8987162c0a9808300a212c40a087b900520a6412c812506fa4554261893509320f2c1e483a91e9e28cc0ef853d0312312461580ab211a20341818aff160e1b0c5058c6d19320ccc70e88d70dd20a1c324863d0faa49222c5c0831e7114f63bc8c2b165513ee3dc87d7039720245838c991f5d054e0a084b10106014401482990936134426681cb0a7a054c66d868122f61ee43eb89451011054e0e584d104b200a414c8e750fc613ec3618153028514f61e68e748397020c0148299099a134402884b10f722f744a687d70b1620220a9c4cd09a21f9c2588e750762126c04180510f72017404e8c2b02a61de44d28aff16122bf45838c6d140231ec64c8dd50dd22bc4153923682a70504041917b00a1050688281ca8107020c0a0809d0caa054c6d4853d09621edc65d44f597e605840ae85e519020f1e36f91c88283050427a81cb01da14f20a0c53d0106054c014829904b2185c0c581dd0ba219aa041c4f500520a6412c8083078e14140a086170e06062c60443c78712050601482990106483412c80290532199c25881670931020e3f8818b02de054c04e808f190236a46158083189212c429e87b709ea00a414c8259028214144dd893b0df22bf458087d507c209244b980c7078e24323f8c08f190213d4014829904b2092c0a086f90a0914f62e284f500520a6412c853d1fde1fc45f981dd02c2057464085e52392427c36f47f1811e1afc624453d89ea12c40a980290532096429e805d011e02746248083185636a4640865501561fc40c6818b13762c045838ddf124632647a5856b0dd214dc36186b70bca179c00e8554937719e41be908d25060c6a3f8c6550fda092c06386b50dd22b2c65c867906fa45547908951121114f612c853d0286320400880f90b8219540a9877509ea00a463a84b118ce2bfc57e8b01160e31b469f8ddf1932489c37486b50d6e1fc45ce86168fe319543dc80d511b23e443f88a9f1e962e0c01b8ccc8a7b12c40a9838f07120df43bb87b90fb2200c57f8b01160e31b46ef8c9901aa235c7c885c10caa1ba48d1868d0d7a2a7c0738ccc89eb13d412c8029053239d47168e75076213340a984d10fae126c258805d013a30ac6d4922f16122bf45838a0118f63264788853d0b8a1b0c6ea89031f46212c455874f974a3af229ec1531b5230ac02e84cd09a21f5c258809d245e2c245008f1115fe31b4580853d090239d229ec7b9176a372442482ab0a7a1d3a3f1c11d189235c20a9c7e309a213340a98bdc8fc7204c0148299072a09642828939129e054c09287e3019612c440786c31e420dac37482a5158e2b146368c47137605bc0c583e10c2e1ee468587e1109214e43b28aaa93771fb484f80c7189207720a9c4b1019600a414c87e3072a09644dd87b910261b0c3748acb158a2b246ee8c2318f6248c0a9849b096e072c30b818b0f7a1dec8d18db71756143403a856c8f7b30ac1808bf303ba17f40b64153896226ec36187e70fc6032c3748ac518f63e8c56388130f7a3754424884d15ce054c5d281cb076239d24ddc7e309622c948bd81cb09361b0c3748ac7158a31b463d8dbe839700a414c82591a36072c4dd818b2356340a6dfc7e71b7d2c9625880cb0fc6204c36187e70dd22b1c5658ac518da37746118c7b164a36fe6ea884b1a8f21346e44b2598f612dc24388d91b922e64074881d07c225d40198baa957718ec7d7494595fa2c1c63d8c991a8d12c6014829904b22aec5928945128224bc165914f1b7e122425890b91c0a39d427d8e2d9ae2050a35cc6b90d22240a70fc78f117d381655d8b25128a250449782cb229e36fc24484b100520a6412c8bf303ba17f42f286270496030487e46bf83ee340a258c7d70f7620245838c991602377c584897b14022bf402e809d189230ac6d490db1e221954055856d0ad6059428685091c0a12c435f4e05a4be38648498349107e37c429b85a3116a2ab26dfcb25125e2aec361894505961f5c4a09265229e17026d4c7770eea31fa625ca3303ba3a0c0b0815f001e17941d790f91c752c96592914f00520a6412c84f5091639ec0c58c4b01821b7c2f28f590bfa05045f94c4b84b200a414c84f51cf6062c242848b157603046d48c4b1d0d36a62f18ce49ae309047268c809a8f1b0c6ea86e9108e18ec32a889e95772aec4a38b2584b23faa55dd14f164a3a9409e84f515752c968a7894700520a6412c86731cf613240c58eff0282302255dc259217d130e223894d0a0900a60148d710b8a0eb430b80ed08ed0fde65c8b2480530eb40148d1a83fb320400781fd04910ace18488c0834b3b8c19940299ae2130c1d6825908ce185c73d84650052069455d8189056604941be8f2106c609247168d4685670964261846708a635c41d686171cf600a40d282b304921ad43ec8f6715fe2bf45838ba9179631b469f8c99238a1ba4073865506aa1ee446b8f9101aa0fdc08b8ccd12de2a7c52f86910a3a16642e042b38f7203e464080110fb23d9c57f8b0915fa2c1c5d48c6d12f634fc64c80d51f22236446b83f70dd21b0c35e86b71b8a2a842f08b3d12de23041598fd287ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb34942886b02c63174401416390d6011c762894700520b3494284f91dfa11e428186c71b12243407c839f002217440b1816f0de22b4456585cd1bba08bc2dc91d30d2602f43c2853b1ec1058e0238c2b0052015c1378bf303ba058c7ec8e55075e18a46b7490d808e09bc91a486b8052011c7628d890faa140a166cefd0052011c7628d8908f213e41e78c2b0a06251c36385c11b1e1eec3778acb19720b321e7c04718560df4014805704de0efc6b683cf075d13e601480471d8a362402b87770a06251c363848909f217043ea928518b51e2e5048b3e8a2b00a402392328a07122c023826f1e02332402383950052015c1c7877723220df227cc7bb1979111e36287d918b50fde3628c5a85b32f544ff404780520134023426586121f341a64247a49e08144308bd52475064e08080fb1775011e01482650326111c023800305b1011e0c98265008e00a477683f71c8a0ddc0b58941126a017453b8c7f0d8e13e42438d1b0f7235b412c87c724362024324863d15fe2c2463681d91c3a091a27cc26507ee13e472243f78052011c77684870916034406e85030f721b1c7978eab15962eec1fb45038326111c79c8427926a3cd216cc9351e2d0b5e3b190b28327121c02380291dda064c3bb82d70c9618fc16c880d16122c1c0ec8c99091617d42f08a9f0a2a140c78142d3908e0b4a16bc1930052011c77682d70915064e01480471dda109c0c9863b0cd61dd416c8cba884f00a40238eed05b2042421346d996c232ea0c9c44304ca077c0ee81610bca064c68d465d8d8a1f6466f45158f721ddc16b880d0c962c2454f806d03b23c0a281c0612261109e02e8da920e50b5e3dc8cc284e74a246ab40838106211212cc36b01860d92123cf03153d020e398859c808f00a41398047009a020c0018f9912762d74072878b0916091c02e86151b9e2c1c7b342478052011c02680830006110c68d848b0dfa13da041c029008e01340b5805d04e600a4023804d1c8a251c04184870f724814295416b86ee3a4a041c029008e0134221867d18fe05aa023c029009a020c49d82730052122c1238047010619f460d877700520424139893b0b7a1edc4068aff16122bf458081d912f634fc491813501be232c02e806101ca034c0038abd156a05ac75d8a611406100c14c87d908a60964387857d22f216dc368854884b30c541a582d71be220643978ec90a2a2234309865c8107011c014904b0106251c4a681090faa1b547a88b0915fa076469f8c7b009a04d419c840100da0184059800714c2407c45486911fc63d82041c0470b7a00a400180e52121011e01482590006011c2138d890105109e01481090ef2011c12c8d9d1b9e2c1c24382cd05b31ee424542cd8faa201a12cc0470916011c12c8029021224ec13982cd1b3a26546e78d751a7e2c1c16c928321210b66014810904e61f6474289a50cfe1edc3d887a50d421b62166c0cb01ca0b6212cc93b04e600a43bd8247888e3c5a041c37f1cf1011e02680298052091c36e82cd1772185c07080828053109c04180290fae26ec023808b82160bba023c247010621ac1664029848e26ec2818029053209642668047099202840458ae50636049c1b88ebb0df22432264c1dd0cce062c0b383ae808f011c5728616896304145db40479376140c0418029053209640c58047014a0772123c9bb0a060b3404180290532096407084c9048e0294578424797220b3404180db019e038421384b11376140c014829904b22c945c18b9d2532091a5cec6b50fb22e725c1cb910992003404182cd01c226ec12c83711d760c6c0938f2112122432592c4c9059a020c07089bb0a06109c014829904b22c945c18127090231bc85e4b9d85b61bbc0818acb12de32e42804b9181060b3421389bb09a213345928b8382161b0c16d44c981060b340708617008f096401482990a06050416684c903163a0c00780471ca120ae49a882a828307747f681409657040c6784b258faa109a4ddc25915ca2b04595894d164a020c4dd805d1cd23afa595c083164a31fc02e8427059a12c46d48b2b1be61f8a595c25915ca2b04166802909f2185c0c586f901812c96572850300520a6412c8af1a5320772572c08301c20b324ddc2cd010603841bb84cd137528d64b791f48fc71bcc65d8ad115961ec43d280cf01b6076465c8c2318e6202c3f1856a9377185c6b68d8b14ee2516093831b06c51fc603780210ad91f8e3a28d2c8d57033c821458ba4e21ba229fc5550a7e187c52a8fcf17210b361668503884e140c041453d94ee2fca281cb670bb219aa166d1051fde0964014829902a6020c2138a3302c2130c75282cd0bb231fa166c02904b20a6451981610bca121c041842704b200a414c8e830932003c519815f075e140c093839b1e3a130c0fb81611d4a12c470b8cfb12a20b3478a449982a6003424c44c3959a28ca24cc04718950b3616687131c71109e21384870196038c041442781960394041415383be07740af814183160eba041c02905320964041815302820e544a585048283020c028853d028212c43dc8029084e12641e58c171e9d109e041853d0b1600a414c8259084e0274261453d8b1605040418051096200a414c82591856077c1e58498884f020c2c580290532096421384c383ba06340c58ae5075d109e04180510b16) (q (ReplayFast.packedGroup 6 0xa408c812f0f72011c02b87d910122c244bd834d060a1dd43008265160e3264580892315fe02ec5e1893b0b8a0a646db81631db10a66023826f071e3bba144c7d30e9a1802140c78f0d2228620e4c2810176011c1c481c9025e00a402b82890b821b143ec81190eea4a142438da715a22b2c56485cd1bba32e449192270b76200c190853b0a721e9438886170a0626d41ea8185045d0a2614480bb008e0e240e4812f0f6e2e840144289808e0e24014805704de1ddc1df84430c2e121c1fd87bc850302ec02383890392133c140808f013a31241cf8cc70ba20a22140c047071209bc0a18281053204bc3db80bb008e0e240e4802900ae04e436286ef1b1e2b2c3bb8cb910050d4638b82ce8533121c02380bb0712072414085d1013a00a4362826f083200a405d80470712072409786ef158e31b414080570fa21f2c62380290176011c1c481c9025e1bbc56885cd158e31b43db843916760a640f381e51d6d0b364288892853304bc014804700ae47cc1a842818176011c1c481c9025e00a402b85c10d8a1dd49428281059a2b445658ac90b9a3774491848705121f443e584bd08060a642218ec908a636dc21c850323e6334225ec04705121f2c3e8802901760e240e4812f059a2b244918acb1bba2b4450085cd158e31b45d4828104de170494280570eea1b1430b83d506a21ec421c8711148225c44f68503046608bc10484bd02de051400c8bf507462fcc1488fcd22c230aa281cbbf14fe078c0f3858722e244aa1a8c8d911ae207440c843919a2079422c8232859b011c05d83890392369c0144289808e0e242e080bb039200a402b8775231d0a0602380bb07120724014826f0b824a1402b87750d8a133c09780f9022a043c0a1805d18920c6c6638f570e361bbc5658fcd1972308c29c88030ada1e9411bc711003a25ba05dc12f0052011c02b826f050202ec75d89510b8a00a40238057025e09bc14080bb1d7625442e587750faa1b543db880315fe2bf45808d3f1bbe08dc6368047071204bc014805704de050c07c839f0b7616e4008853b0a6e3e446a0423780521b54097804700ae017462480ab090e08dc08a82890b6615ac2b4857b0c862f8a144c1151796168c29b899b17c6166211bc5bb0b7214ec29b857b17c615b4074864f1a8102ee3ea80290daa04bc0238057097602ec4818b57197208dc14487b710061dd42e54289808e171211bc7d5005212ec36a80bb120602f66628b58817700a408c84bb0faa1b5405d8b5b16ae17346ee85b9046e02f411942378052011c02b812f0faa02ec5ab8cb906421b5408c8ddd0b7216ec5ad897b115622a445684bb05020e2411b80bf06a20a943a683bf177e200c53f850e846f280c50382fd14fe1cfc8098586817704bc45488ad0052011c02b82810512046425d87d50daa41143728849109a0b3454b8d3f0b9a25ec57e832108721c444d889711412140c0c282bb046e0d4405d83148a0704bc4548029008e015c3ea86d5208a21241668d3f15fa0c843888a09158a2a5c4bd88ad0502046425d8389000a0c541a882a5077e200c3db86ef0b890b36014804700ae1f5436a812f208a213442484bb0dca22ac45488ad05020a2408c85bb0b72140c4da84f9142a33644f08afd059a0c846fd8185177e1dd411b8a7f100602f4287c7b70b0d140e09788ab0052011c02b88a90faa1b54822899d109212ec3728281051230ac221838914d21c442f087b10ed20c8457f8b090b9a0b342a4850f1ac61cba27cc971141202fc1a884b980860aea05fc0bf06290c863d8886e859b00a408c84bb0daa010411a4289823212ec3ea86d50eee3ab43008c6705560a9c5848afd12f634fc63d834d0b7616e47d186e512061e3c05f83151406298c1d38abd05fa152414485130b850a063ea80290daa04bc02380570f720b3425d81191012481c3ee8b0915fa212c424884d12f634fc63d834d069e16ec2dc890324be1a4450b82a5060e04bc014804700ae110c1c78c2b05ee0aec7de828113e229e45538eaf0a2e170a166c047025e1ee43ea80290daa015c1668cdf0faa1ee43bb880315fe172c2e281630faa1ddc4018afd18f62bfc63686d5064224143728d4686431f543bb880315fe31b425c83210bb63722190c7d50eee200c58089231bbe2bfc63688d71ebe37244558fb70c862bec0c8856a859b011c1be812f04de00a42218c2b059a391475985051aee3602166c047185604bc014805712a21714076816a82c7142c3df412f8052011c02b850302c60b340978389072a046436a87770fae12ec756880b0c022c2457e82ab12f634fc63d834d04ca1e5c2dc86e512060c1c3488320879f192c37443218eee22fc59c8abd05fa28b440f8519166904be24583cf059a140c01481630976011c02b826f091239ec1ea812f0ef60c8402e86d5023214543f38c2d16122bf4500897b1a7e31ec86d87970b72240c5d28691167e387a190c029008e09bc0b18321079d04be04e812e879f0b340b18029008e015c1378eff1b12251c3bb9190859b3bf4023826f071e0f3c166848b1cf61ef41fd904e879f011c615838f02c63bf41378029128e141424583219cf604be190812f02850b36014804700ae3bb43ba81630a061f5c40585030052011c94286c718b9058e77e85030052011c7628d89128e1b1c23c84f9079e) (ReplayFast.packedGroup 6 0x12c41c191f905f20a4c72a83631866049a258c383013e36f21e4c63b0cb2195c015882b070612c414a829707921a4c04f82ff0eb20ff425e87fb00b2178c2bb85330b811a4e1e4802b0c76196441583830d260bfc1fe8616879300ac2588297052618ec32c865710560e0c62888a1128221142f1860507921abe17f88f50aed1a4e02e8e68896318ec32c8657005620ac1c18b1d07930174734809e8057195c32c858f0c9a190431d86930d5e0ddc3df802b00ba023405584b11cb20f2449a44b18cae18ec32c86930d5e1efc0708e4287931ee469882a396122c1c0ec8c99026a0a8406e84b0805718ec32c86570d261abc1bb830105fe2e3c6b682c10f86228466d89350ff618cc2bb873500560f2415147bf86ee027c18082ff171e35b416087bf0f87395c1e88733005621147d885768f7f228466d89350ff6178c319857714721702357c6930f72163c3ec8809160e326458481d90d5e1934320865905422a7c3c5825d071e383c3cbc4d1126a14123c5c0d101ba4364666805f02691cbe62688088d5f1a4c356c58f0f721972349c6590c763ea4792838f0b870384245458f8196195c40980e30196195c7f188128a8f10bc73d453f80c6437a1e2d1bf0789145e36e81da878b032c07183c5021601e409a8ceb159632a44a48a4d132a31ec06580df01a6015428b863b0ca2191429f87e7095613c4201840718a242845e7453fa4de14fa28bc255021601e409a8999191a0e1c28b86dd0a7e100c21f8b9f0382262c0fc8cee8a7f25241c3851900970be4180804b097a304a28cc387052e138a28bc10b00f204d46758a4d1332377c4ca8cd90fce12ac1a784f1054a0f6441f840305fe0be483a8fbc878b032c2e98449049e0e1c4a4867f1c2a314428b8f9f14ee022405381f7097a239417c83c5052e211228bc67f21862cbc8e645158eee2032289c503177d143e07580d917750ace1d182b28a0719343208aa085670a0c46b82b3066512f61fe875905a112d604f8297060112be3b1876d0e21110e1a7845506950efe32087d9077e1f642bd86b70dde3ccc56587630eda377465c85b90b6621b408b8dfa877f1074320864d153e4524404880b10da1ecc3b18438853323341d0922885131b1408c84bb051219045d38f048513046436287d909760a241a683bf22220d3c1e7826f05321db479943cf8cae48b21dfc7870f2620242dc82b5952a2c1a14cc2ab09761f6408c8aa71bf62c648e98f3d1bba1ab2137c7771e7d00fe13785c1007e3bb43ec86c50f86122a144c6c5142a284c54a89e119322d5c2dc82331f5e240c35c845f1a8509be01f8eed0fb21b14243816b8052195c776927b091500fe08c802917ba17142e587d9007e0e3c1c4807d0ef21eec4d28b0915fa2c04500897b1a7e377c161804702d617843288ee682d70724097816b08162e920e4c4af177905ae17682eb050e0a141538e19095e2e92097c4171e0d011e2bd86cb0b7100fe5ee87d90b96171408c82690052121c3dd803f00fa1de44d28b091602011c500897b1bbe38bc211865b1876059470c80d9095e3e1a01fcbdd0b9617140148f65007e253475086af1a3500fe36a87d90232196c3ba803f00ce3f92023c4bb0ef201f43ec811916122c042e68a0112f6377c3cb880122220d3c1a68265060e43ac20b8ed92126288428989cb0ada06bc15a403f8cb612ec3f386d502321eec3ba8809240e18045848afd1602212442682bb12f634fc63d892313e21e5c13285b912062ac45538a1b0af6387c20d8bd2805300a4023803f2465015e3628cde807f011c01f812f03921ee4014805702d620343ba820381da17020b5cb07193203b46d385c481771e2c18b403f8176011c144837d1cf224ec01f85d1088500fe0238289007e0a641be80f904de02740a1403f851202ec023837d1cf224ec09781c90f7200a402b826f0d7605ac3bb880d160e3264374863b250a02742e0814302460e7c08f803f02ba163c101416b851205aa14cc2890176011c1be8e79127604bc0e487b90052015c14c84430ba20f3c3bb880d15fe31b41df4443805202ec023828906fa39e449d86c5025e07243dc80570b821dd49428c5e82d7011c0b54299805202ec023828906fa39e449d86c50532110a0b5cc2b02d5110e02380bb05120df473c893b005209bc2e0928500ae1dd4097881b03921ee4406915f16024a1c6ef8923073e050c02e8c490ada15ac055801d0a7d0a66014804700ae04bc40d881901760a241be8e7912761b140e487b90ba20f3c3bb880d15fe2c1c5e58c99238a318414c8a550b3203ac28e43cf808e02740b54299808e02ec144837d1cf224ec2e8809d025e00a402b881b10321b140e487b9143e1d7c3e8880316122bf45838a011a7e32642dd86e90a8e1d344438d4102d60a141724289825e07243dc8029008e015c3ec811910122bfc57e8b0718da34fc64c82990b82172c36283cf0dd216ec2dc91c50af60efc40c8a1f0886220c1444443896a12bc6e243bf8f72236214cc1c9025e1ee4014804700ae1f644048b0719322bf469f8aff18da04641df82c3053212d42578dc511b11066327912a85871b4416143bf808e00a436585b90af6171494286e88533072409787b90052011c02b87d910122c244bd8aff023202ec1df92850c9e24ec2e28a9f0532058c7f943bf8392))) (q (q (ReplayFast.packedGroup 6 0x1f54706880906f21eec17f82e3891e11f414f40938cae024c4098093019600ac1718e0f15a207646278b250f5a136606f916a85c7266c0498af1070e196431d895910be0b8c2018c510a32217426c42e38cb2024c4cd885f00560b8c2794af181262ac6065865701ca204a4cdc0930cae00ac3268641083a266c83384f30d6e29342f08ceb20d6204a4cdc0930cae204c32c802b0126266c53c8a7b883a448a53cc95914472e247ef499b8056241e82f8e0e91cb1f2c8ff47fb8826101c5d245138fb20d320d7c50313aa2e920d6cd6d0445024e01586570c9a19640d680930d8a1bbc5638ad1159631b42e68c4f1972068427984ef082606bc256845903e2266c3db86950b8204241174503880e4002049c1ad0056024c3ec8513101238cc3dc87830f62140c15088ab15a22b2c6278ddd23622d62281c02b01261f640d6851310121ec43c187b9101638cc28187c30ff62b445658c4f1bba1eb45ac47fb8fb206b428988090f621e0c3dc8e3314f5144e015864d0c822c245838c4f193213cc27782a10826101c22c8a228127144c04983b1035a00ac32686410cb2125c5248a4d149e31b465c8c9903e206843db87b114f5144e0d6802b0c9a190432c87b9092e29245268a4f18da32e464c81f111b2068440688090542209c2894093835a024c015864d0c822c2462784968d7f0a548da409381260dbc32c82b9035a229c015864d0c8218ec24b8a49149e31b464c81a105421bbc28186b50d862cf44608453173e0ebc4308d6d124e228417c873317a9125e27984ef0826101c22c90a103a7286c51f84be8127024c01581d311ca47b48d88a49149e31b464c81a114f5074e03b81ad0056195c3268641092e416c0e9449795162f2c0ec8ac715fe04d437785b11c65074e3db8e3323da43143e58a53050229548cf40938056195c32686410cb218ec483812506e60ae43fd8093010e0c6c0e98363075e125c1fd82510d7d1fee0a182510b8246c45248a4d179632e43fd4907824a1704483900e91a30a5414b800f0e321e6406641a9841206a4117486797ce31e20d6c02b0cae2bc40d687b1121a1bbc55887b10b82219c0db813511ae16c490448678f62219c406871f196a2342486c7b114f106b658e87a50f722bc432686410cb229ec5688acb158a07642e68c4f1bba32e463d890d035a1f54361853310161cf447e4b838e221f4428041ad8cae2d6436281ad0fa2202c39f85bb021217020d6c6c50cae1964529871115d21df440587c70fb22a6c5f38c7901f206b467685c0835b06b4009822f015e03ca5acc6570cb200ac326864116b2294c21c8ae9153e1df435b880b0fb22a6c52c80f9024a33b40db84f296b31ce43e88b5910161cfc2db85bb01661adc3114a7b8056195c32686410cb20a8437785030bc228b436186c5177e29ec39c87d102762e0c4058b0915fa0764500897b189e34fc5c880ad01e6004c00d8de716b12e4639c86570b6e1d345c88b7901e52e460158659015602c41a591b116ad2e0e3e887390f861d0439f8b590b6e2a5c0ec897b16f203cc05580b106962d5e4708b57052a3c625bcc013026a17025acc0f916ae042c2e04b5795362384807898f852e2f52079c98f01e62c944b74b1d8c9a19045e282a1153e235c5a48cb9156b2034404873b15692bc63db864d0c822f141508a9f15e22c7446b4b35852a44fa592c05f1b752c763db8b4916962a2465c8c991c662034377872116f12bc63db88d7169232e47198ae58fa22ad63e58438956335e44cb4a79958e2b2c6368cb911a21c7c40647ad909613bc3d684f294c724a4462832b11360fcc5cf848f089529860718daa91bf237c8ef83f3102128e6201841d06de02347bd4a1786364092483c7c70f6e202457f8b09160e31b46278c9911b2235c27784f30dde205c479840319b6241c4504a13863629bc178833a93ff341c8d849e188fa26ee5cf832a9337140c8cc490da36200aa3a3c76305d61d1c40548f58ec61f4c40548e5a0b600aa466c48f23c121ae3d9913690cf35e457f484b880e412240fc9bf09e1144e39d8512900312ac905402b805619642e3820301c21b823fdc7b7101247b43e887cb143e294c2cc8a5501d21472101c65900561b844fc8657040611d23eeccd30ddd1d26006811d1a751b8632c8e9f00551a4e3a48f36817316cc2dd80b90b0d163e3ea86c31e6504ee05985868057196431d8693027600ac4a08e291e9a314473a848b01c2097472e8479075e0ffc433813d0dc100ae015858f0d26196431d87b91b7224d466d881711b22d245a58cb9193244ec40482a10fa21f2c2894289960e3264707413b8276196449a828900561a4c32b87dd04063aa23eec6c500ee042467646ad8fa21f2c5df45c3a0d6170209dc58f02761a4c16cc7b91b7104ee14486930b1e196431d89411c5220446288e5505b2170c1be85051cf60ffc1fe813b0f350b6672a82d8851318ec32c802b0d261ab44a08c51108e163c32686411e9a1f5c36384bb252241143da8b5b0b9a25ec08c8289170a3fcc54f47c38ec634da3dfc80923da0b5c3d28bbe8d2718ec32c882b091200ac2c7864d0c821b0c3ea86930e6b1d8c79946939b7214ce3ea86c30f621e9421c8bc9163e2a7c1508ac518f623f46bd890287931f540848b51101100ae1e4802b0cae12c66ec808d0636) (ReplayFast.packedGroup 6 0x1a0c180454381260e4420386f315a2313c8118a2119a2037c26c90d909fb017c67844e38052266c20f8387081213f42718391080623a43798ad103b2313c8118a210bae31fc2a148e98052107c1c3840311d1266e27e84e30806266c56886f30c76038c531cf5504452746127815281130e1c28c87a318a20be404484bc933700a41c881d9189e408c40f84a309dd207e6688d2501be436446547a3870e146418045d7a216136227ed0550051138e01483912272138c82a86f30dde183c35a840312b2107c204864b1be6221c1c382ff06020a4c14b898b19ae175c2778a4918da2354453868d124e17841fe84fc8baf12745d2906c89c700a41c88403158e2b445658c6d03b2313c6ee84ef0936127425184ab144233444ac841f188e0e1c085813500ba037c06980e3177600bc01b8301052a003c27186b522f2449c2dd44e383ee093c8ba8cca87230edc1c88413082a07f440f80e509c6000c2e48a4918da23643db89590049138e1db839109c6207c07281fd0822105420983b108060dbc44b831b0bae00944ac880f0d8e1bbc5638c6d11aa0cec45382970f4630e45378463053d1e8e06285d30f4631fc77087188baf138c2eb881e912f0dbc76d8cfc903f0e440fe84e3082a104c02887b9230e46845a544e38722104420a8413076e100c33f84e3112e30ac028881f1266314435980ed09ed207e02887b7103d24461cf9234912f0e442718415082607f4201889692171c2446fd0c1165d225e41e893301c6204241ec4ad0faa13bc64a8e329023099c78b44e387221054209881083fb0e4420a841309c607f4408c949004a03945ee41fd89c60e4420a8413076e1edc408805103fa1b7440fcc4d15e107f61d883910826204420a84e30cfe100c2088c2b1812062c1d7805104b6077c3be825b01da057423181fc90230e44201841308221054271867f04b6038c072847b22ba054a3bec0890312077233ac4c502521df2271c3910822104c1db83b10806138c3db88d9169a2d245a58c4f1972326433a80e5101213bc379863b09361f1c071824f0fb20dbc7e4900f0efb049c813467590121f645c644e38722104420a8413076e100c33a805107261ee446c8b4b19321df41c980511856095c0768b75023a41e48138abb09c51df6615812116e919d61c8841508260394012895920aa0e4420a841301ca10441c383b108063b6c64d82b9070e31e42e98127166e0efe14a800e87230edc1d884030052106c20b86751cea1df4408839112960efc28280e304b9204601480930f6e322a3bece75129a09844d68ac101ca0e3a33ac029082e106c1d884030efa253433a8e5506ee141475180e304e919d63be867517ba100c014841b0efa253420b8675071e09d428283b11aae1edc3eb9209230d1df63be80288ceb00a420d84170cea1df60498eed0f6e1bcc5d891868ceb000c49a80e304da03945ae4659a37213bc27984a1082a2e9232bc5370c1e15aa326c2611cf919066ef89fb0ece2ccc17343c3880a13c21dfc25321010a260398c26836f03fc05985b8817b02c4289409381261b0c05e90670055024e05e802b077e024c32b86590c7624a414491df036e226c41b83c319d1149e0858b5118cd0f0e49481090216487c5ea8be8836f18ec32c8093077e01dc4dd83ad17ee0efc3268641036e178402f806b019e25ba144c6590d66024c1df828921d2038c10242898cb2024c7da41b7877e024c32c81b70d6617941e1926c836f19640498657219e18ec32c80931252477c1df81b700ee1adc676810902162f543ff41b78d6e19640498929017a00ac31d89bb118a06dc35991df1a021acc24d8b93247d06de049863b0cb20efc2f2926d01ca278205ec0930cae196431d8403017a24a433a928f18a102f636180bd0a4e1f5436181b700560efc32b864d0c820a246ea88fd09421fec53485e10d221bbc6768f33159604146ee85b30e7e1522144c5270faa00ac203841d0cae190432c82891012202c38e873d0efa216458b8ae88a9712ac6ea45278126032c1df8ab114c1136e617891e8787038c7da43bf933619641df88610d66024c53143bf8cb2024c4cd8657218e179432b863b005620441e186590126266c4948c5108060efc5c988130b821f643dd881e877f1964049899b1252195c31d88c511860cac1df90c723be226c2f28719106e152c1d783ef07e224443ae43bf8c761964049899b118a195c4dd83c3107a08141df881287871964049899b1252195c31d84db118a230c195889713a2226c42e86b310c21c642f283af0a4e0f0a44bc92917aa242c8ef44db8cb2024c4cd89290c76136c5ea883323be218446f44db8cb2024c4cd881117222f9c26d889725112e4632c8093133624a448f911d10c2298e87488df90221964049899b040a225e0768bf690231964049899b005618ec5c88373173a24a4408832b11be230c44b91df11362f544e84897912e298a46fc92911be2f542478be71b1a0eba5d0c91f20ba0d9442e8861059d204649483ad181e0c6426a881118a22f548964b9d8cb2024c4cd863b13c12e4632c86570126204c4cd863b172227841dfc02b0cae0efa5c8c6570b81266e32b899b0b812d6623e8b1d875e2e7c820499b8d861bbc01580930cae2b44627899b09e52bc63ea915693372b2c65c8ad1189e100c20e8813013e)) (q (ReplayFast.packedGroup 6 0x15b2153c2a71d151cce014802b00fa032c3bc87330f8e271421191e309a21f8c12e87d906fa049472989af054a338a3f1c029019600ac03e87790fc6271e8c58486938b1ccc014802b01961de44e28935138e09743ec918b1d71271e014802b00fa1de48c5848701e61bcc0a38cbb15a22b2c3d287b103b2308c63980cf146927168f18732935f108c065807d0ef2070c0e0816f04961ad46e08e1125022b2c564861f07d214ec6118923030e15b476490ad135e007c52b4733819600a4015877923110f461e88733108923ce2978a4d1972145243dc94d1d7105061b78abf17360eac21e8a7702811d768d88c95182d1a6621087751a2d1a5e5c7875c8d1f137c8e4818d208d1a363d9876b19751986462823f0655183e5d48ac70de61bbc049860f143628fc5d28ba9158e274c65c86c320da12fc5748d248bbb082405784570d1e2e2a16bc3d717520b5c22b820885af2ea46368209015e0b5a177c4ef09461724706902309e60bbc33083b7076a177463681e911b21ee402845dd81962b1c57f86f30dde192431e868d1542177416e468d8d1a1a3c46a8bc70411198606584f3204638342e484ef09460bbc5108cd11a4a30645838c991ff10bbe20180cb0dba096c499867f0b8a1c2408587d90d320bbc1d88d248bbb032c279902309de128c51083b708260ec420185c91c1a3efc59e863b03a21dac91c8f450f4a20242d486dd04b624cc34c870883a3032c279902309de128c51084130b9216f42ee83b5076e170408587d910121ee40f48997026a033c0e841e9975231b40f445dd967a2c242d48c4f09de13cc81184a3076e28822d4caff16122c1c6368c4f1932236446a90231c1a1bbc3d285a883a300a459e81d111aa0adc0d08a1519b2326452386ef204638342d4c68d118107460148a07169a25ec62784ef2046036c2518a2123d21c1401a87d911ca074224bc81701961bcc5638ad1159631b44bd8cb9056f281c46c81a10f622efc7a2880b0e82110c0e8c315069503ce0e88cf081370adc04d80930d6e03ca214ca9b201d026e15b85dd0bbe038c06580cf01c2036c0148497076a026c0ac8d2310ea269c4d580f713d22ae458a8a3718522d345a48b4b1402313c65c8c9909de1bcc1eb866108521de40318aaf1019125e026803903ea1adc68042b78d1a1bbc5688c4f056e05241da84f300510ade34686ef15a2313c0ec8ac7175222cc07785dd01c2036c15b8497164a33046e64497812622cc0778ad1189e2b1c5d485dd0bbe013427784f3092e0f5c0d88b2b1b990ade01489a109de0f5c27940f381de038c06586ef15a2313c5638c6d0bba033c07080db0d2e23541de80f309e6026c15b8875194a0562079c0e30dde2b1c63688d5077a177406780e101b600a406586ef121a2b1c6368acb1972068456881d901e62c543888c290fa21d7c79f42b781962b1c6368ad103b22b2c65c88d5077a06c467880f30b522c544058885185107d62798a4f19321bcc377860f0126293465c8a4918da2ea415b82090bda036c07180cb034221ec34688d5077a07d243dca2d1b360dec59c83a311aa23cc46042b78c1e0894347845701de033c15b8863171623cc4e388d50bb720a4516403989e6293c64c86f30dde183c5268cb9149231b45d483a1074a00e425381f50d1e0ade07180ef0196218c0d089c7139a28b459f85eb212d07d62798a4f19321bcc377860f012629245d482090bda036c6204039874a0e842798a4f19321bcc377860f0126293465c8ceb149231b45d48a4703ea08242f680db01c6033c0ac8d9b0196348c4d389ab0d1a068458a88d511ae30a4391887b08720adc5128033007204d20fac0cf149e3264377868f0de6183c5248c6d03ea271c4e68a2d167e17ac46c88d50f06176a0f4c0e3019608240f483a507ae13bc5268a4f197232640d086f30dde183c3478863138e27345168b3f0bd623542edd0a3118107a607180cb0412033c0f483a3230e0edc4b487a50f62235453e84390d2a04ec43189cd167e23043e790a311e61bbc7998acb0e7e37742d941e985ae115c0f4845f09de23545278c990de61bbc44385eb0c1e31845858c2885af27144b48b8b1a6628fc2ee868f0d2a2c2c37788d511ae30a44868ad1159622143d28439189e32e4405910309de1f4c25f41d183a2176c01486f3158e2b445658ba918da313c65c820901b6013407180cf019613bc0d084f308ae0f5c4e28a3f12d2436416b84bf082a440c32c8b8b0e221a54486496993922af466842d784120134067845707ae271451f80e30196068425f89691a4a2e948f682d70e2125a6067804d01b60edc46a88ab020a25a443149c5938a286c55ec1f5076e1a5446a41d1991a07422edc04d037600e40e183db01b6038c0678bbb157a032c0038b13138e1bcc4d78ac71596061c5d48c6d1972176c2ef820910c606841d1845f11aa30a44868885173b28d44054b938f661eec1484b919d3a17c46954b5180561bca47acccb08e60302370c7d9005201dc91788090f6e23d46ff86e0962f07646f548f591ea47b440487a5177e1edc91785bd005201dc0158cf101fa040c82146e1805216f437086f295d347b447a87110f9a140255dc929118a3e92236c71308d92ac673d88610996315a4cdc275071e1412474c6d10b710ee625583b889c7138c2a191c28d07) (ReplayFast.packedGroup 6 0x1ec3bc84a5080a13c45258a4d13f633ac65c82ed05d6367440691ed0e8e006c15680fb219900861a0801f0042032c8d892230b890d6e3eb88008683008400f807d083a032c3bc91b1149629344fd8ceb1972379c1758d9d101620343a3801b007602b43c087271a590b563c08a34854724cc8e5408ba496202a010c0cb003e022c15185c5004203c433c8b09160e313c64c900b1df10a8e151808b05aa0d04045801f01960f3c494926d249e137c1ad43cf8ef21f541e7880a86b742d45ea8fb512490d06045801f019636ac13b80f085ab03c40658277003d03c6494926d249e081426f90b517aa23744d1403d800201ec065801f0ef23424277803b007a292c4fd8ddf05ce15a42b5872d0bd236d2045c0cb003e1de404580510f7220345848c4f08ae0bbc00f80cb0fb21de43dc880d161225ec57f8a0b01e20c1c088833306960b546c140f18196007c12b87b90b7e0e642e28779101a2c24627900b0fb22c046ef897b14020d041ad814301f2320458d801102ba43ac07884031abe468a1a0c7790f7220345848c4f20161f645838c9915fa31ec69f897b14022bfc6368a0b09561b0c70e911109d63e8c2088ad3174a0b9c1998ebd0682489a2dfc01f01961de44068b0907321f644bd8aff141601740348075028603e407883071c0e0cca22bc08b08ae17122a6c2ed05d613ac14283df10e1115e065801f0ef2022c02887b9101a2c1c64c8b09189e2bfc636845711ae3fe427984ef08b2290c20284be89334724262844122dd115e00f80cb0ef21ee44068b09189e2c1c64c8aff18da387436185bf206a3af2045c08b054701ec06587790a4d03ce33f84988117022c33f82a30d4203cc22b84999266473222bc0cb003e1ee43bc880d079f2c240ec80d1189e374488b42a3811619fc12d80cb003e09dc49986dd09be47342a6818d11ea300213bc7790faa202c58480cf01b607646278dd120b103ce33f825b08f6088c11f8153031602a405290f30932003a045c07b01961de4293808a8137063411c8f13236d022e03d80cb0ef2022c3dc918b101a18f432480d10545022e045807b0196007c3bc809b244202d407986f323d233c456580ff1846036c6e940b59e7209da04dc08b00f6032c00f863b0c7a192413b839b03b2313c09a8dd109de13cc06d84050822026c05a8457161d0e6e5688b091ff2431447291ed177d09de877824f09be09dc3538f13216a06342614277849e09dc85a8161236e08f45194277849e137c111818b0985026e4eb820901b6026c6cd408b819600863bc858e803f09dc2e2802100520e6c211865b011601f406587790d8a37046538acb1592308c4918f4b112a007c2f88729077a3e3a13bc2770043022c06582cb0fb200a41cd84230cb601f43bc8e1b0cf22c245808a011bbe248c7a588951ce600841dd85ef1f1d0e6e045802900fa032c3bc89a7073626bc1e7803f0c9a081440b897d0b8a00a408c87d900fa1de401586c5244a258429c8c5d239e201c3da843919a2084e87282130391193606587d90b8a00a40159262879f022c4a083cf24da081485a88dd15610f3e014839b0b8a269c06587d90d860f3a1cdc0cb134e022c4a08029135e0e6c3fe864d1faa373c5838678944b14e421c47fd805200ac4d387fd019526be0458488934f022c4a080cb0ef2269c1be89af04ea13042a3c5470a0926be06582cb005200ac4d78247899e25041238e7a935f1f5493149a78116032c1658277809a09da2a0cbf9118a301a299c02b1e1509de045848a832703740c9408b84ee022c2e2451f8a8215aa045c0cb0a3e1f64045451f84ee171401485330846196c065851f00fa1de402684870f7214545848b0101ba07644e08a0112463c0c0e1812f215a269c0ad453384ee171428f85330f7226ba4fec477138b2f7c7d249af81961de440687f196121cce0ec92008a67147c13b887b009a09b228fc2770b8a00a429984230cb6032c03e87790e661ee428a8b09160228046ef892305d630ec2b6856b1d92224c856883f0a3e010c1f38a5513de0af2399c0290a66108c32d80cb099a09dc130807d0ef2121c39989bd165a2d247c48f9303823b24449816f108e1fc449d86dd117723d462b47f1884621243ea8e1b052227947af8a528e67108c32d807d0ef233ac65c89fd184631cc28a880b23da0bb43f880cf0f4a28d2299c533019609dc130887b0f722534014807d0ef2305c5808ddf0ada15ac8d180cb182e2c2450081d90b8a1de483580d101c2037452f8bbb0d4240bc0ed870d1d4a179c28f4533805209dc130887b129a032c03e87790f72305c5848a01025e2bf463d81d915fe31b432886450c7617148358b151646178407086a10e121ad436e87d5115623f448183e310b21c2c81b42778052032c3bc802b0e6614cc22382768a67032c03e877908463bc43628acb15924a046538c23124614e42b6801f1f761e943e58d4c84ef00a439980cb005601f43bc82770d8a1bc49408ac715a22b2c56285370a7214ec5d48c6d1382308c766856d0a6624d47548d050196389445d45338de22b1463d8acb19722b444e087d510061e943d88533087217c458f81c310b2105c47e87e3915a334213bc0290e66032c015877923161f8c49a8eb904ee121a3f1c0cb0ef201f48c58e0b0d8e2b2c026928118b2308c01e80fb202a)))) (q (q (ReplayFast.packedGroup 6 0x2c7417c871502620a7419480a302520d8a00ec023003a1a8412a802100f2040c50786dd125a1c247e38bde8207008401180cb00f2042c54985271a1204d43b58761093a373c3fd8b0711ca1c4207ec10b1a11008600e80230196006c010877501fa36ac5fb83d5041612ac3eb880b16122bf44bd8c4f1a7e13ac20a810b1bfa09945108a7f01ba040c29d85b70b761a2c09d40fd8046007412a86a10036071436e80fd185e1b8c2338ccb038e46ca07ec0cb0416088c1ce86dd04aa1a8422b81ff13163fc470b8ccb107604b407e896484171b7412a8431031613745b384c2838b032c00e802300423a145848c4f0fb2042c3ba84ab1326180427583d9038a1ee44b941c58196008c00e802104aa3a145848c4f095613ac2018223031607147528b6702c228ca0e2c01d0042032c12a89530d423b2a010c2550d42006c33f87290892409c0fb896507960584752872d127e008424a84631996063407ec1c509ed00864b2816103ee002c00d84490446062c665824507f203142ce88a10e6214c200ec0230036032c0108a2d003a36ac2488bf701fa262c430926d1252081485a88dd18ad00760108023003a1b5a010c0cb0046006c12785130eea1954909802109222fdc4c5843103161f642938c5b00ba1ad454640218eea484c32a824f12fa359c1119023201a13cc218818b09ba10545d2802104ee316c35a8ccb03ee082c29e45138196008c00d84490a2636ac5fb83d5068612ac3eb92131c1a25843b58761148e29343d48cd919d61c44885897105760cbc1a4451380361124065802302161f64289834304461ee44048aff161231b40ec897b189e193481c8b1b09e6461c6684343849e062c26e8f3914660d0c2614513821612ac90986c309de3424527856316d5115e0af85131b0d008e065801b0bb2115c03c80230eea0b5632d869908421ff42798019149629346ef8ceb19723d4c639813510161c9405682d48047006c2ec86a100462fdc49f8433183e076a011c5d90036115c12a86a10196008c5cf847b0fa602a65ef82a28047176435080231266145a011c5d90036115c12a86a101961f4c1b782231ada02a401191b303ee47dc19b82951e320d8a011c2231ada12341058023032a19e2011ca350046028a51ac36f05fd115e51a8456946f1b749154a358d4230bc3718467039e46ca22bc6a1241a29dc4b281270796058422b45d98bb2032a32bc24f221d144e4b28a7682071f641a784eb0a260f6490840fd80f2383432b84ab0fae484c4b08a47080e34243b0832f19b2040c07e80dd1f7a0d22516c07901961dd429349bf9bbe33ac65c8c73173926be1a784eb054a100c17b47d38f721f544048b0903b2313c6e880d1068b44543d6401d81961ee406887cf094612743e98103068a00744d3d149101125f63ba86552315258670687d7137d200657788d88ffb196c2108c8f09e51b5e03c80930f9e33c424e84a3012601e4065810301fa0d143fe801d0dae070a00ec09300f2104c5108cd11776007479587a519a900764058b01003a37ba3fec9bd191a32e4525880b101213cc3b587610f4a1fc63fd87108fa7024c03c8cf08f9f024c68f47cd81261b0c3ea83cf1f5e486c3b5876115a21e943888c4f0f8b13bc27984a10ff51d3e12b913c8e8f2eec4674733805200ac8a9472d84b619fc3844729889219fc3be46e3886210f41d746d78032364233cc2b902521fb232bc09309563282326cdd101a245b213bc7cd0fa61c42010c7b11975007e4ab8f9e8037007c010841f0c9a09dc00d801f0042107c065877900f613cc51e8a4b149a27ec65c82ed06622032326cd850b8909de13b85c5003e0084320c41f1b090d0e0b090b484ef007c010841f01960d0c13b454da3ae48ba1a1c07b0ef213cc5258a4d13f633ac65c82eb1b3a0d0c4054277803e032c01082770cb619048d8427780f6006c00f8021083e032c3bc864d0d3e09dc1efcb670c1109de0658779003e008420f807b003609dc7a88b09160228046278ddf05da0bac27583df094236ac86d8c3b01a20a1c5d2854d14be47ba326c655244213ca320c07b0ef2292c5268ddf19d632e42b58d9d0b5e202a304c92d239917c61ef83e305d63f44449439b91b2235c3488dc48037006c2e280cb003e00842978c4f073517be092917f09c231222dfc7b90a29006e00f80210036032a2a0c65724e21b5a00dc07b083e1de42978a4b149a27ec6758cb905da0bac6ce851523da1d1c00d803b015a433222bcea509890f3e36187d518b500f656b87c480430084065801f21aa00f401080cb003e1de44ee8929249e08149448bd511ba03ec5f383419346447437141018a6e14e442c403d807a0084065801f0b8a1de494686c500a21ee44068c5f16122c1c31e8c4f193213cc27782ad0bea104424f874e81f72f9c2a0403d804201ec00f80fb161232cc01e40fb8e66008201ec101004201ec00f803d040a4a245f38109026a33ac5268acb09e6100c6d391d115762fe201ec0cb003e1de4405880d0f0201ec25687cf1a1228f401e80fb22764402156c4a507850406010804d003e008403d8cb300421fc4065801f00420ab403d8779101a47b408087a5093e04245c181350c122e92080c0cb003e1de440687a50f7247b4156807b1a1213bc07d8101149636444fd801b003a0b9c3209258855b) (q (ReplayFast.packedGroup 6 0x50602e8cec80ff11ec58e401d80fe00a400d801d071e1714015825d01960504165821b1d9e1f644a086c30eea316a0a0c07f005200742e2802b019614f43ba91810196006c00e807f0b8a14f43ba8029005613340928cb1028114f600e807f04ba006c1c784450f2e0074065801b00fe14f43ec85c5005200ac361927b0036007403f85c50d86032c29e87d9088a00a4015825d090e36e437983cf0f4a2b1c5688ac51e562ea463689c118f6118c7d1805d18aa185c05583d519a205240e18969041114f6222838f0b8a032c266812522aa24d436187d50fba028e8fc82d480ff00742e2807f1bd2028a298cd6d05a9028e03f80a3019604f49368205251224a485a898b11ba4a3c62b43d390ba1d5449242d9a512262c93690b51252081446e8fb518ad04f604986c30faa0f3c7d7921b0ed61d845688acb158a313c6ee8c7b10961f1459187110f061e1447e83d30b6501fe065807f0146007400d82d90a6207ec79c813c8a630b6400d801d014618ec82a813d84ae30ac22481dd1b5e062c0ef926d251242d40b68301027a3fc2051c01d014617121efc035069d028e0518de907bd14ae0338ef289ff0f8c6688a1b087228fc42484be87bf028c065807f8eea007400d9183171900c640e84150cdd005e018801700fd028e00e80a30b890bbe404815fa1322c22051c0cb01461f641ef87b910122c1c64c815f0477024c379415f81960f7c051801d0fb21ee44048b0719322c24627801b04ae30ac22482ef02be1b0c4ab90cb1f3d057e12b916f09fe262c0af8d650476195c8db44ffa16a095c27a91c9031a08e46408f1302ba46da1efc0cb01460074028809307be1dac3b086f3158e2b445658c6d189e32e40d090230fe213ca231c3851f56050a1efc0932301028e00e80a30b8908de6fb8d9281fb024c4018fcd0ada1ec429c853b046d028e065801d0036028c07e87b905b2024c1ef86f3158e2b445658c6d189e32e446b81a109e613bc79584070826116466843df8126462c06542d9803600745c640fd824a23ac21440a3819600743e682d900a1007606580fd003a1dd463380a3005203f403c8b171611007600e80a30bb2098400d894d01c22b0216acd5906c503f605180290036176407e80cb0eea0ddc26682cb003a01e413082d51612076409a80e101f247e4560836309fe356216ac261185a203449d87b915810506405880d0f8e1ee457040fd86ee1334222894d1359028e00e80cb01461dd407e81411612319a0a0c1d9189e118c7df40fd8196028c3ba80fd00f20b5207ec5d902821a7c06580a3003a0f7c3ba80fc8283032c0518775003a050403c865b0d3210843fe87b10f4a13cc0a38a4b149a033c4df41418282032c0518775003a033c06d85310a7a2bfc5848b0118da07646278ddf1ba204d427784f30d560dd42048a4314aa12fc22c84550a561ab48f785390b462efc3d287948a7b036c065880d0a2e1ec452e86ab1ba214ec8f889988a63007406785d90282096c06580a30eea017429f8a430a2e2c2462784ef09e6100c20484bf08a62d9c264452b8f622c3228bc80b101a23943e887b1177d050606580a30eea007407ecc2d161207646278dd109de13cc8dc84a1082a1aac51040a3803a038400d85d9003a028c16e869f028201e424780fd093612ac9368513831e04ca0a0c93f0892050216ec0cb05ba293481184ef09e60bbc25184130ff6334451084631b9e2c1c289876b1e5609dc8ff4513901620343d8827685bb33ac65c846305ba48e43d28f2688c7442c35540a3803a038405141418e5a333c75240a38036050424782b9019603c4231836f08fa2e7c1d78d6d23ee0a5458e80a3009204a43cd4141803a032c00d814107961f5406780db09862c244728809101648e43d8876117761c445928c930f89130e0ec8c4f1ba2130a0a0c01b003a1764224867f06de225c54d812706360ae41b18141171e0bc4470414184b61ca422481dd0316132451a83ab06322e3c0ff8141053a0d8446844fb8126380a27bc48f201d130e5dd87ac88c7006c1b7845714ee049c18d8b9b08fa356a22bc36f084f123c5ac43cb86de137c2368bd51f920a7654d81c786de403c59a8abe838b32bc4004131876a07a2081c29300430dbc180401d803a122c01086a1003a00a403c82530036032c081893b0dba391456087091a361ee408587d90c761bf409887751ece1a2457f8afd1602179c6368d3f1bbe248c2a080d11ea6439c2b585b901ba155434888d682631a8428b4103803a00a403c80cb02061f5c2438d1b0f720f544048b09160225ec6ef892302621dd432d856b01ba03446fe853b1776233c8ac8a208263032c08187d7003a121c3dc880915fa31ec69f8d1b07aa0084350894d0216034406e81db0d6a3a942dd85e70a7214ec5dd8ccd164214dc54f885920ad040e0658021003a00a403c825300360ddc7228ea30eea196c24387b90a562bfc5808c6d1bbe3d4c2b580dd1f220344873853b199a0dd454f8a5511563f3c4694021803a0084245402382161cca010c01d005200ac00d80cb0042008c26880290056094c2228ebf126a462c23b84831d2e109c27285fb108a42d438a8f7c8043032c010801d005200ac27d848680430074014802b0036032c01080238eea271a010c377099a00a422284871a3611dc2418d6d065a) (ReplayFast.packedGroup 6 0x8dc3ec801d0176006c08c80290c2e10ac14684cb010603f449d899a81070a3400d80bb0c2e10ac240801d017a08dc01f80cb0fb2046475f893510c209d436286ef159637742dc85791056227435885fb01050a36146831f017a1712146c0bb0c2e0f5400e80bd003608dc01f80290196171436a84bb0fb204643778ac715a22b2c5628c6d0b9a25ec6ee8c7b1ebe43947828b8123a6241429c828c81fb196c3ba86c50dde35345658ac90f621e946ee8cb91846248c16185bb0b7214ac29c912b0e2216144b7801301f90c7e05d80290cb6032c3ba80bd003a1b5411b84bb007e1f6408c86ef1a9a2b1c5688acb158a1ec43d285cd1bba308c63d8c7704662e04295814b212a14440f18b76851b216427c8b22846f006c05d86170856131c8fc80bd07060a3416a413d803a02ec01480790c2a33ac5658b50817b007402684870177007406580bb027a02f42e287750d8a19543788c5f18b62b443da8c4f15ca3ffa05ec0cb027a1dd400e88c701761714065801b017604f405e85a3003a156c3ba86c50caa1bc45688acb1382313c6ee8c23063e13b424d85f90a563e4c11b45f9891e11f41d78d6d18561b8c28d83372529168e1c2848f08fa0ebc6b68403084230ac17f431f8d8a19543788acb18462b4462785cd13820e14247847d075e35b41ea87750f8e1f443ea8be710ce096407c839f18aa004414a851b08422b3c2958e1109da0c7c0a48821037a2b940ba8b1f10b50c7e69791fb063d156e6d580bd8176171409e801d017a032a1cbc1e5072d00261c28403084230ac131891100120a540ae9240827b02ec09e85c48aab0c24132907f066504f600e80cb027a1f6425481190d8a13bc5238a4d149e34fc65c8c990b76202c2ac86f088db1ee40abcf6b101104f60ab81930176007406585c5027a41320abc0bb02ae171220cc1e51181055e0ab87b90196007436284190bf2024c08184618ed61d8490d8ad10f96313c2aa4419803a1b140ab87b900360ece3778ac715a231b462788d909de13cc1db84a5093e349216ec0cb0ec2007436a8f2b24722c7c6688a7f10b222e429b80b8851b0e141cf809123b509de3b58f2b243233440f288ad08c247f20abc0bb02ae0074254805109de293c64c81030b89055e05d801b02ae23ac54d8867073e024414a924d171e23820abc0cb0176014409e85c482071b1404986f08177040c05d801d04ee040c06580bb0eea0074858880b101a1e0408487d10d5a10e47ff8a4d19d6034429f81348207040c51e801c8207032c05d8775003a055c08187b9101a09de06e80d1161207646278fff199a018c78141578eea01e432d842102ae29d45848b311ea615ac405880d17a61d143d2803108721ff4026916282af10840ec89c1189e04d40e082271861040e00e804d003a042406580bb0eea040c4068aff16122bf458081d9189e34fc4918dd1026a400c27784f300de127c20a8d91016602c40ab870f0f961e5416185b7115e0c7c2ad8dc51115055e00e80cb01761dd44068b09189e400c277849f15fe31b449082768207007408480cb01761dd400d87b10f4a040c252849f04ee29245258a4d124633ac65c81351016145c03787d101ee10e43888cd113da207420a828d143a42b40ab4277803a042406580bb0eea3ffc2798a7d087210543e885391442202c5848afd03b234fc09a85b70a7e161409d410381961e943d880bb0eea00744ee810909de34245238a4b149a018c0378d75124632e46c8880b0a2e02bc3e882330d961b4420c8aa0817b1dd436286551ace316c62f8fff0f961f443d884388177007405d84a9020e032c05e84ef1a1203740688a47149a018c1d9896f19b232e41329239101a202c3da8276817b007451e801d017612a408380cb05ba13bc6848a4700c601bc66c80bd1b2102ee05d8103032749b49278205251224a45f38bd50bca237488e41038206032c00e84ad09de11b452687b50f5232e40c98563977e48e48594103803a28f405dc0cb003a040c3dc80bb00f204246848135094a127c6758dcf149a2c1c27988e5101a104c10c40bb8176032c00e81030f7211b4499801b08920134408446d895a13bc5268cb92232203491c81938766064c6844103819600740818079021204d46758dcf149a2c1c472846d101a1dac3b085558e2206be0d7853d893e13ba236c0cb003a040c03c8109026a373c58388e519d6293428187b109de13cc24f8413035e33443888f2b1e1110962568d1482071094081801d0036032c02683c900ba1502212c01d0212006c2248425112e02ac06587a5020648e4256853f1a111096065801d13ba040e00d846d06de00745ea810314ee0c6c50988250535040e00e801b089211b41b7810305360a4c5cd82f7058204aa14dcbd506de2f9c212812b0636031412c8b8f1ada1c6432383ae8207006c2368bd5020502ee00e853d0175050621f8d2106022e3c14d87188177032c00e81410aaa1ee400d80bb101a20243b586ad21ae0ece068853e86472f9c61c836b06460a7a05dc7b915fe2c245838a0b18da313c64c84f309de17d4252849f1a4a0ecc1db833311a6491c0688791017515563dc84ad197e13bc31e8649149229346368cb91c3a4464934880c8a7b01e40498f0a8207040c4334141803a042436281410a7a006c2a0c36f153601fa29ec04d0039))) (q (q (ReplayFast.packedGroup 6 0x1bca123c0931f5e2b440ec8c4f01a22c941a2409b8036026c113c01501c2170204dc0150d02006c06580e701aa03c426f816b04f607ac181905d1872049c050800f02ba026c87d41eb8f72089c835899719d6373c5058a4d160e07aa113c7b9040a2bfc5848c6d189e47a427984ef080a074c22c88d6840b44ec4728b8283d70ccc27982df101905ae127868118fe11244b5916f216a19d206ac0e701961b0c00f86ef15a22b2c0ec8cb920d644ec88c90c50e21007e12780150d02032c63f844913a2007c23f401b8196006c01482cb00560dc4073848701aa1bcc5688acb03b232e40ac844523f247920acc8e5218a47b459286ab177d0356065801b01ce121c014802b05963ebc5688acb03b232e40ac8129024e003c06a844523f20a548fb4159803600a401580cb01ce3ebc5658cb915a20764165842901aa121a073c0150b8103563ea8b250d561efa00dc01b01aa03e40948127024a003c05a80e701fb01dc4ff40e7802a0dbc5ab808d0d7d02d607380b481ab006c06a80e701261bcc5688c4f236210a2073c0f101960f2c0738a49149a293c5d48c6d197232640d090c523da2e0c15086f30dde10e44e686bd153e17b42f582091a72218a073c0cb01e213bc27991e907ae074c22c80e7158e2b2c4868c6d05ae32e40d088d500322e0c2f989ab02b1039e379801505421bbc35e8ab30bda17ac4c185dc81ab006c07880cb002a02d42e080d500af024c20e80772362292c5268c8d19d632e40e18b25026a47b44728b83003203fc4b7401b802a006c0498faf15a2313c02b8129024e003c51c84f280af006c0498faf15a2313c02b91b109ed0356246900e80371b0c06587d5002a1a0404180570252049c050800f017636e43778f330f4a2b4414e8c4f003502ee8ba90fa810700540418c7f08ad020e06586c30faa337c02880b901961d8c3b6803d0f0a1e0c06586c30faa0054377808315962b146ee8c7b0b7223f448181050c3e129c53340b98b1e032a041c6c301961f543778f3315961db43b18ddd197216cc40487850079015e06586c30faa36e43778f330f4a2b44627801b085100763dc8cd4803740d425740158196006c00e80bb0052020c00a80570172035407380fd071e09d476740fd8fb2046432d877500f2185490a89951332373c66c8c8d1bbe248c58381c912ea26948e787b50e222a9c58c8ed1174a216c20d81c3077a2242073c0b900ae007400185c481ab02ec00a80b9128e015c041801d0036111406a8003071e155c4cd40d5802a02e405d801b24da4a2413985128173032c02b80bb0052007401580b90eea111a05cc0bb002a02e44978057010600a400d8445040a17641c78e7b11ba21845588f250c4e39da05cc0bb0052007401580cb0106015c3eb86c724f23d0406a816a80af02e42e280b9003602ec00a8029003a032c01586c501ce040c564892301fa015c3e38f4080af133c3ba837700ae3d0c0f5825918a9015e2018057086d07ae1bb8fe881fb032c00e80bb0052039c0818acb19721dd461640e7802a02ec12380bb002a250400d8445003a1b14014802b01961f547d78ac518f6039c24d8e55120a20dc81e40e7817600544a0801b088a02e41bb850508f2121409f8b1c81ab032c3b0876b017600a4015801d1f5e2b1463d8acb19722b444e087d50d8a020c88c85631e562c7c06a810f022a2eec0a38073037605cc0ba82271f0503560658083017600a4015801d1f5e2b2c65c91191e562c7c59d876b0ac629fc3b08ac518f6377456885cd13821f54362801523a60b0c2dc855d01aa33dc259885911fa1a4445f40d5970a40c205ec26d1c8902e600e804d01760054245405785a6224a00ac0bd0196007404187b9002a1f6402b85c4802b02f42e280bb005202e432d80cb0eea02f404187b9003a006c0818ac7159631b465c8c23100614ac3e387d5099e005407e80e701aa0d540a7cbbb0d5903f605d801b01f900563e887cb0eea00a432d81031596308c2958ac912462b442e689c10d8a100c21b8e11215a22545e98453103a2b9466883e302e6214411881bd038200540f540fd871e346c6b6836b02720bfa05cc0bd0b8a02ec00d8445017a020c3dc8029003a032c01581030d8a2b1c5688acb18da27046ee8cb90172133c49a8ea901ce035446c88d7102e03f4401876b0ec2336c67c86850bce04f408a8bbb162648e4746882f115e461c68e81bc827b16e4161828081fb229c3e383408173032c00e80bd017600a40818acb197237745638c6d0d8a020c3dc87d5100603f409e8e1d01ce03547af923914fe2eec29d80b8827b02ec00d813d019503f606580830f72007405d802902062b2c65c87d510061d843b58ac518f62b442e689c10d8a00ac24d80fd120637540b988a910aa0f7411a9239179206f40878115029e2eea09ec38f1a3611dc2418d6d163a38dc09c836b0e2a1c4c3fc40fd8196020c3dc801d017600a40818acb19721f544018ac518f63774362849b1caa240c6ea83b111520b7205ec01d009a04f405d801b017a032c04187b901fa00740148079020e0a34222893b13f90c7e31d8559246216ea146c77520e504f609e80fd817a02ec00e801b06ee03f40268f64846f19442ac8aa10b6e1e4c91c40fd805201e429940bd8196020c05d802900f200743dc83c8810702ec24480bd0196) (ReplayFast.packedGroup 6 0x542e0858f0ae215cc0b48127001505a636281091d5633b4036898880170c6c006800b1c62285c3ad8551059e178c31a83a907de3a02098c36f06363484061412d8176024c00a85c10ade15cc0988535019616743798ad1159607646ee8cb9025a05a43ec810b05ae2c9467888090b6e004c05986b70f0a3d820b4c36f040a219c029800f052a00b43018169042904b606580ab01ea1f6408582d70b6e1adc16c40f580360dbc18d80f5104a049c5f386c520c6401a061c36f0e0102ee01480150ae215cc2e081310a6a030c36286bd0d6e09fc0f48053025a003c1b78897052a02ec3718e0908f907a60658029003607a415b810b05ba0b6e05982da84ff032c014801b015609fc07c81270fb20b7a13fc0ab019600a400d827f01ea042c16fc2db05bb16dc54b8d3f189e2bf4562880b0de6222427942db8216006c00a82d916122c1c0ec897b193204d437980130c961c1431180350f260d2a16cc0cb0036202c404875f0ed21f22061c0cb00521bbc5688acb189e377406182d70cc6225a16bc7d9021616ea0f4c1e910cd0ade3ec81e914b1030e06582b701f2030c2dd87d906de049c5cd8825052e0a6a15bc0cb056e04242dd87d901eb0dbc07a8322856f09fc2dd810b06de137c655427f8fb229641b7831b104904c606587d50d8614d400d80150b8215cc0988dc11596377420085bb01f2042c1b7900f040b0a4c6794131802a170406586c30a6a04c451787d5080216ec07c810b201e07a621e8896826300542e0853501961f5436186ef1596377420085bb01f2042c1b7900f01eb0a4c5cd40cf802603d200ec0292426032a00dc0150b7a039c00e80e10035007e00a85750b39006e00f801b0911007600f848b0037032c00d801f005200ac06787d90039033e065801f005200ac00d86f3159632e4370801f005200ac09886f315a20764102801b126a11140858b250c2e033c3558861092e2272098c487003f005400f85c081b723943e1401f8036005406d801f0b7a12a4362809302063c2c64e8ad103561734303401f81b6013400d80db0952042c06587d9003e04c46d581e9065e376a0f4c01f0036197406541318196006c06d84a90fb2042c0988d091bb6004c05882dc81b707a400f80db01c2081416c41e9803e036c065801b02161f6400a87b910122c240ec8c4f04f604d427980e10d020174201824f22de46140ee41d1913610fc4228e7112fd036e06d82050036074413f81e9125249b494490b5131617943598c57118a23d40cc83ae83d3024c3798d1f09f62b1c25181f5036207a20e8cdab01b6006c53d80db0196006c27d805f00d6042c3ec801503a202c40598ddb093a0adc5848afd12f6313c69f834b09e616dc2dc87fb0c321d3482842b78036042c06587d9002a319c47288090f622bac3a0873f06962bcc2db42b598ce0ad42db41d1812613f46c840db802a1a0410282d701b624a49369289216a262c2f286b30cc2315a06dc1d10036042c06587d905b61adc35e801501b6033c16f84ef1a12347c5248a47149a01845598c6d19b232e45dd85eb056d0b7e251849d03ea10443078ba50bba2cfc574837b0b510746065801b02161f6400a82df094612740fa8d25076a07a44cb8a49151e2b1c57f813516f20a8463388e51012033c0e887b114fe2b542c385b685bf342400980cf05bb00542778d09148e1c1466c83de85af0814169c223055b10d41a14205802a170400d80cb002a16f4102802382161b0c3eb80290056008c0e583cf1f5e01ac38e8acb1bba16ec14ecadf0b71081600a85bd20aa006a0f5c4451055006e00a801b0b79064e3dc89ce8037006c07341598cd247aa05ac3770982141200dc01b009a006c05a80290056432405a8377003600a40158f0b00ba42aa05ac0150b82006c02680b50196006c0818ad103b207ac0ac827b032507ae05a801b01263c2c03b805d06de01fe246807e82b3024c65f40d5895a1b1c64e40b58036013400d80b50326035400d86c50196056410286ee82b3035400d86c50f720eca06ac01b01aa36ac098c6c5019604c466f86c5186e05620e9c0b30b69056606586c501e22b9466e91ec82631b1406587b10f4a04c40ac8439177e03c453f8a47149e34fc64c8e350bea04ea0acc735019504c606587b10d8a2b9461b80f1855a13bc8f48ffa81ab005463f8540816b042406584ad0faa44348ee83390c42100200dc015003616f200fc0150b79006e073801f005200ac06582cb00361f1c00e801f005200ac06582cb090e02d43798ad11596076465c8158816b0dc4266801523f249ac4a2808c803f00542e080cb003e006c3e3801505a6089c06a80f102d61ee40f588091612313c27991e909de101422a81d2803f00542e0801b003e02d447580838126389a00fc01f01263ebc5688c4f0f5a007c0498faf15a2076459280150d56241c1b7848d057211ec1118b9f163a35b4046812705a9007e36180cb00361f1c041801f0dde428c563809b0942129c0fa81311a49007e36180cb00361f1c00f86ef01372b445658c4f197240d4280401b81ce006c065809b059600a4015829c840b2b4456581d9197241ac10241cb8faa072a04dc01b0136039c169c0930196091c078829d93c609ee3dc809301a22c9406e8bbb04e732ec3798ac7159631b465c88d910121c7c356426d978a)) (q (ReplayFast.packedGroup 6 0x2c3e3801b005a2f5436180610032443425680b10c7e192c0218a9716b638d40db86b90f0a188a016c36f002a0a5c5cd833b011a3ff200cc0cb00161f1c00d801518fe0064040802d0ebe1da41b780cb00361bbc5638ad1159631b46278cb9034213cc38884030cb2263c18040818016006400a8c7f06de1ad43618bd5052e081417d8abf06c21312016cf330195006600a8c7f091e11f41d786e31ada28d2009cecd0031002e00a85c10196006c01686c50212002c3bb8d99005202c431f864b00862b44584880b01ea47b451e400b805a1b1400580cb0036040c5658ddd15a2076404980b1070604246be804d164a004c6c880b30b721f648fc8d13086e2dba005c02d02121b14065801b005202c431f800b00861f6454b8ad10b76020471a40b18196042400d86f1147a2b445658c4f0086377465c80ad0bbe2394540813b11d21f4406280b08017005463f8029005a1b1400580cb003618ec31f804316b6033c43f85770a46016406487d5095a2412067c02d002a1b14014801b0c7e010c5848ad10c96032c63f880b185a03d402c871b01930a6c43340438196042400d81d9189e013409a8a3d015a29a43778acb1972010c472875f018b1da438840438196005479980430fa200dc2a440ada00600e405640b181961bbc3888acb0f6231c2056c53d1749010e0658ddd197216d428b80b3131a033a016c0cb003600b43bb80ad0fb2042c6338b69161201dc02140ad819600b400d8777015a024c1e784df018a01dc00d842301961ddc0ec8a01189e04d417580f9054a07a41b540ad8192006c014841f01961ddc8a680b1015a0312058c0cb0fa21adc35e86c3003600a420f87770c962a7c5158ae5163202b45848b31101a1c8c058888d13f6216c52583e3186903d606586ad05422a82064c02903ea1bba058c7270e46223442d83e705c902b600d804394a200a2016c02d0126010c035c9e3015a01ac35e80cb0176042c00d8015164a2de40648acb1972319c3af87691bf62394244406b8216032c3ec809300363cfc378921b18b21da4565806b1bba0a72056c09313c6032c04980ad0d6e02ec08587d9002a2c945bc80c91596377465c80b10b6d032635e801b224a121a05dc0930176031656886f28177418400d40b181660b62056c2d71b2a1bc2021c02d015a010c3618060815b0dbc00a91f9099a344c12c843722a10186831801a80870dbc26f8fc9005a005407a808d001e016414a80ad201d00b6016803d807a018456880430103167c37740438196006c3ec803d00c22c244048ad1152e02043b4875f021600542dc86bd0d6e010c8348a9e8087299421c85490f0e00dc021813504fa0d2a01ec0cb0fb200f405886bd0d6e0b6a058c0cb145e0b5a030c0cb0fb200a400d8015189e403408581d912f6018409a40818216032c3ec8029003600542938c6716122bf44bd8c4f1a7e40340098061007a16ec34580b30e0a00d41a584430f2602fc7b1813a80c3004c01b8705010202c44c2834b13de31a2016c36f002a31fc0148059201e049c094800f0a4a0a54016851b1c12057202cc36f0409002e00a85c100b202ec00d800b0af214d43628109025a16d40148a51152d0166065801b0a6a002c2bc80bb0eee05a40628093084601dc1e781d512f20dc4065801b0a6a15e43bb816909be075402c8061180a38c438b8ba280b3137c00d80cb06a601643ad82cf0aa20ff41fd862d0ffe093449388750192230c2c641698fb2042c15a40c58196006c05d87770052107c0b4800b018a05b410a805300c2154438b8b7e80c315e429a86330c5a30143ce8061124d08561b681d586363d1a0b6c35300b21d6c1678551075a0ea40c5862d098a09340648200818b002c065801b01761ddc014841f02d203141b583650f422dfa0b4c49b1cd6137a062c0150ae215cc02c875b059e15441d683ef1cbe178c4e8816d17363dca05dc0150b8202ec062812d801615e429a86c502123f0408140c5802a15cc05d8093001615e429a80cb018a1f6408585b71a7e2b1437940c586de08148078053018a003c14a80ad9ae60bea030c0cb0d861f5451785b2807b032c014801b002a1f6408585b7152e34fc0ec897b189e2bf409a900d18ce2024009875f0ed2018401e8787069600d404082bb13de2612030c01b201a032c3d290230e222e9401cc41509e50066632885a801700542b7859d019604b400a85c100361ddc0058039012601dc21186f3197633c40568ad1159604144e08a011972070c176880b00321c9c0a74039819600542e0801b0eee14d401c87d90216149c6338f3300da018457e8b070d7a34fc64c85b7224a3b7201cc0290196006c3bb80150b82163c29a816909be00e402981f50dde1ad40ea8875124a18cc3ab855083ab137c0ea86330ffe236c49341f59c42006a0b4c6c50212369c0b48acb1bba074a01cc01b0052107c06587770b1e137c10a8e31063209fc15b852f0072293452781f5197232648de85170542355215bc1d50d4a1b7c347427f9e261a9c1e3421580b21d6c2a882cf0bc61b7c1d6868e8017032c00d812d0eee00542e0858f0016024c03b842317fa1bcc18d8ad112f2313c0f4d1b106e1002e05580cb025a00542e0801b0eee002c3ec852718ce3ccc0368061160e1af435b896f193241a42f0400b8156032c00d812d0eee) (ReplayFast.packedGroup 6 0x2547e481c6818b14b40054095801602e401385d3014e210c02e836f126e203c80780f91fee049c7a48295012a1cdc111833b0cb60f5418e85e50e32183439c82c70a6a031400585950b2e35442db40c5801603142b380c914d9031600585930b6e37246368a8e8177029c01382b900ba0dbc3e3900f1f92205407c8ff7024e3d240e3893712920a5404a87db0fc2196c210884304460cec39b83d5063a179438c82c70a6a02ec3b78711018a033406584ec819b128447b88f1174a20744478923168e234a065c00b149203266368b98818b002c2ca85970ace29d45358c4f1a7e13b447d85b4817715ac53a8c23189e2cb427688f71125009e1b78293104a0c6c18e8dc3079a0f0438c8737066a009c5b640b98016174c02c836f011a2054030894e811b0dbc2a982971ffa0cea030c2b906de403c7e481c71fee0a54111830107de0bea021cae50a89007692a852e803737744e9401590923f2a005c0150b7a002c3628061011a039a005c0cb0016007400d877700c2024c211918b079e010c16587d904de202c35e86b716122c045838a011246326444a889317662a8414c8b210e160a1c88d885a80870074021801a80c3006c00e80290087107c065800b0eee00542798a4d19d632e489d90c5239e170c38840238782113200ec015003a170200fcde30b71007600e801f0d8a023200fc01d009a007436286ef003a042436280290196002c00d801515a22b2c0ec85cd1bba32e40688135216203743828037006643c42dd85b5045e127c3568e9b139607ca00ec0150b82002c07080cb003a006c06280610046023435a86bd0d6e010c36187d901ea007c05c85e70d0e18ac31480bb0b1a2dfc0fb8fc3049902ee3cc879d1f86249a05cc0cb0016006c54f8e6f1bae1e2a021c01d011a1ad40308023018a010c00f408d8196002c049801b1b822b4456581d9197203740688b2521622eec356921b1782316a021c0cb0016007405c80610046023402180bb059501ae0498d0e8087032c00d800b0172031407a80430f8e094c06486870c5618a403540c98bfa0c942c6408d89be0074049801b0e2e1fd406487a10c5221cc6b68365122a0dda021c0cb0016010c00d4061803a024c02e8e03002a02340fb805d003a032c0058093003602e426f812700c21ee41658421211607040b7824d0d6a418a030c015011a049c065801b0016007405c84df03ee02ac02e809300c21ad462f8d7d243603743af8769020a1f2c69640618196024c00d8249049a094c0b78421038226f46468ceb19722b2409a88090b623702011c01d0196002c00a80610a42149429180cd0fb2033c01190b501ea1794094871910d218e40cc8bf68253032c38b848b073a3bec09482c517ed04a625e82d107f618e207ac0cb0016024c00d87b91ece486c5848b070d7a076464c80dd01a22c9488f4023848e008a067c0150add033600a80610a46149429080cb0016007405c84df17aa033c2cd85e501ea003c09381f7019a18bc34b871881eb0b040948196819b049c0fb83270199010e2108042819f00542b78061803a031400a80610aed0316065800b0126006c5b086d90de61da45688acb03b232e406e80d1164a053c40440618a6a007403091330216032c3ec800b003605a42db875f0ed22a5c69f81d915fa03740688b251e5234b2030c0cb001600742ce80b909be031436f86350c6603242c68b7f00c103263fa879d124d031606280c9019e1d4c2a8800d0b19033e26f8c0481930b045c78550818b1c5c3fa87a10aa20b040948e308173024c123928b039501ae36f84df0036032c3ff892710ea068c464406183ee0932021cce704f5007600a85c10016038402180cb0fb20074014800b073a01ac05c806080d7032c0058029080610c42798bf7149a32e47b34061802a31fc127896b1316010c014801b019627443be82ff03be11a423f84bd02c221d485a8c56803b010c01481fb008600a4255801b003a222443f84f11b8e0ee2021c043044e002a021c0e70086018405c8c9f00d502e600a866a80c3002c065802900360184021875f0ed2072c7d787a915a21c446278658810312845d240438036032c0308769001618ec31f864b0102038426f80cb0016005463f804300d61ad435b8a4d01622a7c65c80a315ca2d84404408180c2006c44480290d86419a030c0cb0016018404083cf018a316a040c00b019601844058b09189e18ec05c80e100d7005463f802900861ad403540618196002c3ea80610102031635a80e109be032c005801518fe1b64051866b0163093c4b5867481471b8c0fc81cf236d020606587d50016038400a866b00850186065800b0052005463f801b0c7618fc32580610d6a1adc54f8ae521622c2462780e100d7093c4b586630ce9018631d80cb0faa002c07080438052005463f824f12d6010c093812922ca409a021c24f09be09fc26290852169006620f8b02801700640058029005601ac073400b803200a4015800b0f8e032c00d80430eee0fdc00c80290036108c06587770056002c3e380e700ee09bc4058b690d7a1adc5848b0101fe04144e089230382070c44983e9172d010e0738043003230ca021c0191eb613348fc8371002a028c093808d146900f65288b088033039c00587c70196006c00c8777005b107c8a64019803202ec01e40198196))))) (q (q (q (ReplayFast.packedGroup 6 0x121600c802908d6028c8a4832e814710d412d867d00b231fc00c87d90faa137c07281531e3e028a21ac343003200a423581cf19761bcc5638ad118da313c46c888509e50d0e00c846b0052073c1a1880d15fe2c246368c4f11b2221c2794343805222244418cb6866f2cfc15f91d3039e177c36885bb046a1f4424f90dd0e210afe3e582470b6d04c60e78a971a7e313c57e81308563073c6758dcf149a2c1c09841c7839e2b445658c4f197204c60568434816309bc36488ab038e2a8a051cb2f18fe054c26986dd014602c202cc059014303141ce406186860ac415b4059803211ac0e788f280330314072848718360314072801908d6016403080a112aa2e24651849b102a154c14b81ad170d01867108e0e80b3006423583b916e5013e0278d7e803303940cc8c1b018a006403086c50dde2b44627852f00b202662468be680b31fcc02c8099057e088a02cc7f317120164433812b0582417419b8b86825704ac1118d6d026102865c48c7f044635b472d406180321fcc23584df01421234111806101320afa050c0191c46137c04b848509be093c111818b159a0a8204bc09701423fdc2704485a16a058423fc2a10445006623583b9003211e625486c51a010a86127866b1a51006623583b9021600641508ca31a0213c463f86bd148e29345278cd919d6326409a86f3089a41b406980df0c76281c4b78153006a114c3c642a188d60ee4251849d09e629245278c6d19321bcc150844d0c7e37145f740198216006468084f1237a1af435b8a4d0c9633ac23c40198216128c24e801919d60b7c59d8cd1103a14bc5248a4f18da32641508de088f30b7c54f446b81ca03146d54153849e1b8c0a944578126070222ace2b041e0c1c7a28e648803100410783070d5a3992226c2a11aaa1bca223cc99047510d640688090ebe1da43e5871088530e8425f441ba16a4722200c80d10121da435643f786ca0c6437143e3925a472a1efc41f22923d421a5c42119cd0c1e10781ff177d05463b89108829b07244b881c3038205c40b982bb174a0d2c0a8814d060e34721ebc14b0ca6070a1e7c3ab08990f2e37986ef0c7e192c35b8ff487931d7c3b48bbe801f0dbc171800f05f50f1614b83c4878f42c455a8ffe878b0b8c17d400b8d1a002a1c8c391001507f60fe800a877b150c00543b989c6002a1dac86b00150ece41e800a873b470c005438b9726002a1c1c4d900150dee287800a86ef207c005436199c2002a0b1c16300150d66578800a808f011c00542898512002a0b2c16500150d5e819800a86a721b400543459476002a1a1cd4100150d061c5800a867342dc005432f9c66002a193d17900150c968ca800a861b35ac00542f59452002a16fc8cb00150b765cc800a85b7475400542d99756002a16bcae700150b568be800a859f456c00542c796ea002a162c5d100150ade50f800a856b228c005429d92ba002a14dcc4700150a362c9800a84ff1424005427d8b22002a13dc595001509be2bd800a81b3036400540d781ae002a130c5810015094e2bf800a81a7034c005424d8a16002a123c57d001503ae075800a81d303a400540df81be002a113c50d001503b6076800a842b1f04005420f8f66002a105c7ab001508163d7800a83ff1e9c00541fb8f76002a0fac599001507a65f1800a83ab2df400541cf8f6e002a0e6c25b0492092c3c4818b03fd071e3648695120506de63d861d07c103d607a920c834711ac37140e3891a0ae202dc00b00b6038c0cccfe30015065e4a681da80b7002c2e9805a832b10cc5fb4169825a05a20b6c2ad17ed05a65688ede829f101c20987fb19a21c445028539017e16da09dc6a3015104b60058c4f03b2175c7df405b8016175402d412983f21b8a093c20b04450396071800a80b7002c072805a81a3082c5fb405b8016298402d80d1078903d636e825b0dc607e470b8ccb165e07348e640d1818a0342073c34d069e0c3490140e18016142c2848a1881bb002c2ca8dc881a3002c07180d100b6096c23d86e30216088c105818b213a2d9c6e581dc81a3247402dc00b01ca016a067c2ff1ada2fda066c5d30015032e57a86f08193175400540c581ca002a007c36f05260a5400782b91fee406202dc05b0175003e6b682b906de0a5c14a8ff7201e0d8c5ea831b063a003c3fc40bb94c2002a02dc05b012b133404a836f0c2e35b421582d4812b0dbc7fb829508ea0cec21b835705f1016e00580950f6e02ec3e3880916120764627805b05720dbc33180c500160dbc03c813501c603e4298822280b70dbc412835916c5003e0078753032a38f417a805a818b225c76d812706360d8c19d8d6d171e234423383ae81770dbc06280c905262094102843f06360c7474c82f9079a1c641608dad017503261b782b9201e3f247fb81c7052a0cec111835708660be2062c00b012a1edc1b780c5104a081418d869914ed031600580950f6e403c03080f900ba0a3204ac00b0ba602541b7848f057211f41d78d6d1c9e0c6c4a18815193602341ae83f1014e36ac75290468173002c2be88a91559025600585d3012a253c1308f5c812b002c05c80270ba6029c75282b906de02544a488150aa60a5c55f820e812b002c05c80270ba6029c062836f108602ec2a98095102902ee14b8736812b002c05c80270ba602ec15c836f101e) (q (ReplayFast.packedGroup 6 0x469a0b4c23f18a103ee33f89331c2a229407d412d85fa10e45018cd1062a05cc0f1822c82570dbc0d682f8815324943598b2f0151041e066801880c701b400c821100c503764da82d680c70314031406f844e15a2031c06f00c60e7420f801900f62a4a053c2550ce6058405391c0812f3a948e4406f80c60e74036809700de24da04bc063073a01b4511806f883e00643bd807b19d213cc06f810514960e0c0b5406380c6016e02d801880c7037400c806300f6041c05084a90925018e06e806d0032018c0b48eec80c7031404b80e51b5604ac07280df01a603742548107003204b42778a971492291c5268d7519b233ac8858d35199a25bc4d8806302fa2fac3038185058601bc3f2845b068d05f636586d10bc207a40c2864f241e4252031c3a1074a018a04bc06d01ba000c1c380e51ec9018e06e84a901ca031406f80d3020e006403180970a7e33345238a07144227246ba8cd90f1a0f94303822d0d9607ca0a9cb33057503760a9802901ba107c00c807b021233a20b5c9fb13ee27ac17690e307761caa06ec06d018a2e24072815301ba088c24684311ada0cd449840dd82a600a425680c501ca36ac27781530052034c06f80e502121b540b584ad1492291c6368d751a7e31ec6f682331f4e0374666896f14e2272416b83a31c3a07ca06ec6d50212006429d817d01ba16d20b5c4ad074a102442684ed148e35d463d823302f624044558cf481ff03842b6406f803201bc03185df0a6e03fc67a4153814204ae00c8079069634d207ec37f099e1fcc2828d1b0906121c1f983ef1262247c3cf847081e3362405e40c9925a1b7412d824b039a06343c48166813707e40a940978032018c6668ffe80ff2074668406d8192006202fc775039e1092027c249009e332a02bc837113501362478c11075d00de2548d5c805f08bc6a98234803303140728dab01ca031406f80d3003200bc01b895900aa0134085805f0772028402b847905a5017e01b8c1a80af024c3798cf115a2017c6278ccd204613c42518cd0809b006401780c514f200de01780e5018a006401b805700da01fc04b82d3006e01b402b807f012e073c00c8107009a2b445a685f50dde1bcc3608ab30bd6236204bc093193e025a03fc0290dc200ac658406d80ae00dc0e7802f01ca031406980190cf6028408587d900da202412a82a316122cbc0ec807722ea2ffc5f081f90ae608fc4e8407780ee04d202bc037039e00bc07280c501be034c00c807f01421f644048b0903b225ec627805705a6025e1de84f280ff006401b81cf005e039406280df01a619ec49981eb0fb2202458481d912f6313c02b86dd04aa1c2434e8b2f0d6607446284057821612a469a9023069e13c401a839107b22c3a01bc02f01ca031400c803700fe121c04d84df00ae1a0412790ef012e45bc0ef8d9f0835026e0848da7009a2b4203fc037005e039406280d3003219ec499807f00da137c36e825508aa1c2459786b31912303c628406d9266042404d804d161247b419786ad00da20442018ce8809b0764627804c8137042407e407f86e23a8a026c2df01e100de0e7802f01ca006403f804d02d6024c3798ad103b200dc139404d818a039403f836f02121b146d38ced15a20174627804d035a0bfa03fc019005e039433d807f04aa0a8c5228b2e80ff0314072802f003219ec499836f0212026c5268ceb026a0174937807e81370314072802f003219ec4998435090d01fe66d8c510d6604aa026c663090d00be07280c5009a00bc60d83b916e60662017c04d01ca031400c846b183601fc7078ad103b2313c01786810136093c8778267012e0ae48ba8e9484cf11ec4e8409b9c1e2b4462786c31d560e0c81d407f809a03145c4801901ca026c63f807e8137013460d8e0f15a2313c0ec80e5005e11aa026c019039e028404d80030fae12ac4048b0903b2313c0268f7909e2408c0fe840506ed01360e780a101361f5c4048b071932000c07280c50032099c33d8255009a112463f917503b9099e00c89570de618ec0498c7f049e3e7a04dc0a104ce0ecc70787d501350ece050826712ae031400c836f009a1a042248c7f166e336c62882ff07a20ff43ac8adc84cf028407280c5003219ec0268267076645d422a84d3057208fc74a445584ce19ec04b847b047e11520e9cba519a21c44572848480db01b47cb40ff81fe074a24bc2b906de0b8c606448583fe2022235c0191296412c1bf8eb088ab27448b781df09a63a946cf91c8886b198c531412b97ae04ac35743378e762baa158c029039e00ac0e541318d222302095c60507a102b62158f7e8147325422a40599de21b146cb401981ca00640cc404d8faa0cbc58481d9189e00be01b87ac803300bc2108019009a00bc2109148809b10046738037964a0e0a017c0a3003200a402c8c7f08d6073c08481c7056204c409a8da7009a034c06f867d04ce25ac382802f006e00cc8e982bf0256203457f8b09179631b42e68c4f015a297c19b88d91032206c28e85e1068709bc0fa412b818a01340e7875f0ed21c440568a4d197220243e387d90256219a051c0e5003200a423581cf01462034580892315fe31b421a825b0cfa0d0c02c8c7f02a6114c46c8819103a12144a98f5f002a224c20181df0cce1d42242c0c5024d028e242801908d6073c44280a30e5d) (ReplayFast.packedGroup 6 0x17c3ea8135080e104c0db810702ee02ac62a41b78faa1b540e7880315fe2c245808c6d0b9a377c46b8f9d115a28840bc8199a1ce42840c3c27f02fb19442b6417980e6019c5dd41778006100c029803500a2073c256805f06e6041c17f830101560b041df413580061f5436a8053006a014425681cf09da29245238a4b149a31b46ba8c8d19723d7c46c8f9d10063cac3b0876b16221c4474680e912de019c2c1410b84fe20ba083c003006a01440298413080e073c0838b5318da3d7c46b8f2b0fc5041e001876b0ec200d402880530826101c25681cf020e1b34369810b0ff622b40f288ff11ae3cdc5a6814b13ae0822085cb230e2221644b141078ec2014c256907104ed017e20e877911dd00d60298035020e02a476f8ad1189e3834001803500a6017c08380a91dbe2b44627810b194605e4276410b8006017c01a8053020e02a476f8ac912462b1c6368655094e128409a8177021605e620f8b8c8217037414d8afb0216224a0bbc0030ef62e3209ac03520ca014a085c4ff04163722084c1cf12c1041e01a80e5839e36e201ac00317ba014c01a84ab039e1f5c02d8775100a2bfc5848afd18da313c80681b71b9100d6001803500be097c1b9812500b62f740a1805d0eea073c3ea880315fa2c246278aff18da014c07280030eea073c3ea88031602248c6ef8b0913822bf402f8053093617bc210865b01a614ac0e0803116e104163ba9212806b000c5ee803500a6016c0e787750faa200c57f8b0915fa31b462780e5836e13b42048dc8806b00d406fc00317b900d602984a1094e016c0e787750faa200c57f8afd160231b46ef89231c3a3e4414d8f5f11b20b746e48afb184a3edc40e888712ea15945558035044e0b52062c69900b502a6001881280bf014c7c6805e814f108404ac0931939017e0018bdd00a6017c02d4053890e000c0298389014e097404a8ec31296073c001838904ba3b0c4a580290406072a04ac003014e014c01482030152204c76f8acb158a2b246ee8c2318f6248c04a80c5051201b406e86c30a560b6206ec1fd22b1034e1f090e703562c12062c003012a014c01480a70152204c76f8ac718da0a6c5628c7b1596377456889c11752080c3b286c30fce3e8c062820b05ae10e44da89cd01a6037442684b71ba9037666881fd02922dea069c7e718f63e8c2ef81b707c2218c25b8177028e052416c40c59a160b740bc83e0812b000c0298029014e02a44098edf1592248c5658c2315a227045638c6d04060254062842300fa2c14449856b08ae21344248041030e037416e40c580061334092825d1582203c57040958ef60252054c003014e097402980290406073c4a886f304da2b0456488a91156108c3bb90ec814f014c77681cf10c9014e243800300a62f72052c6452429014e014805300b601dc050c7750cb6073c3ea807b90062bfc57e8b0118da377c491829b11b2235c7af8e1d1f2222b4939899d1f6e103c5a1856b03560f82029c1cf005201ec029805b0fae12ec050877900fa48bc7568aff161231b450088d911ae0a9c45680d701d22eec51083910776386a050c00300f6016c1c48275129a2bb402984bb0fae00a40e784450c2e11d424086d502320f541fa83f90112200c57f8b0915fa32e463685cd1a7e31ec05888d9046a439416191d30cda14e48d388290d2502262728c5105f219c41e8407b800600a42e587d5039e196c3ba880315fe2c046368ddf1246235c7af8e1d0a560a2445680d70e8e49ca03bc00304ea0e244a68ec280db103c772406381ae2eea02dc0030b95014e001827510f5000e0838002804b0eac76040198722240c48288ad07ba3492001c0c500060284031801900b601b44a480a900ee096c33f80e522ea029c6d58ea50e5a014c255802500f60224275840303ba28cc052820d1a7a0912044c0df01a61f9c05084ab021629245238c6d19b244441a7808912de0aac45682d711ad01ee07283d50445014e001806300ee19fc12d80e500da252405386db22ea04d400c898b12fe2f8404b87ef00a6153a03bc0a900c601b44a480a100b6006403d8003083a039412a810b00ee33ac52684e915b6126c08482a3165e1acc6288c0f191236aa054c06300da000c054825b0cfe03948ba80a7026a3a9415c84c519963fdc0fc90fe815303946d5806d01ca02a40318949020a016a054c00304aa018c4a486dd0fe6137c054410581be034c050841d003201ec03184c3236201546748b4d1496293408289fb070625bc4f5817d1bce0a4414e8d4a82fb1d9c3b9817d210e1c420bec7670ee60c3209ac4411d2904260318bde80b7000c02d40799f6a01e438440cd9f6a2fdc2198c128007031400140bb98a2217434140799dd620d46f2889e806f07ec60b4003817600dc03c806300da000c80480a1003201ec51183b912d9022606983a71442280c8838382806f039401b8063000601e4036900921de204201bc0a10006107400c807b021200dc03c806d00c62e243f980032012205203cc0030142006403d8f8080070064066806300f2112403689490cfe000c044817c80f30064066801900f204240368063070e02844a4800302fa12a409a899519b2205405083870f8e335c1a78297054a182c17c417d80c62524511400380c601b44a48387000620540728063044610cc64d416b8a72))) (q (q (ReplayFast.packedGroup 6 0x34c07880530212038c004802b0faa064c092867f04e2126c04b869d02c2073416990830931042600487b90056305c57e8c7b1a7e2c2462787d5095a1b5427589031bee104420288ad064a14ec08a85ba81e300243dc802b007a305a071c0090f7200ac60b8b011bbe2c246278a0115fe31b43bc87d5083a01f470d84eb05d6439c0978287094e235c1578fe08033006406f40a19ada0d8a00cc0a104e21f54004802b065e2bf463d8b09189e2bfc63687b911b20ddc139830d0daa13ac482887d0031028606980e3024a1f54004802b065e2bfc63687b911b2205c050805304d60224042826303ee039424d819281cb34ec3f6824908660ffc37c86f7113d038e004802b0faa41ea069c0a901ca016a03dd05b065d01b64c8811a8057002403680e31dda093c0f5807b0056252c1b480ed1a3501ee07180a8805701b4361802900561ba456489231596308c5638c6d158a01ec00487b90ef6034a071c2b100db037c03d802900121ee43ea832f15fe2c245808c6d1402377c03680d900b61de403e82a7025e235c03e90e7115a42841928651234501b600481e300b6038c014807b00fa1f54004832f1602377c3bc90e712461ee432d806d12e5038e0768ea280f700a400487b904ee01ec361802b0dd22b1c5658ac518da377463d80e31dda093c05480f111b2205c084844502fe252c103889d19f2239a084c0090f72235c45488d91c3a1f9c3618355103a206c0758fb718ee16ec25b811705b103c613b807b0d8600a401586e91596038c776824f0152308c5638c6d001204940768e4512960b1c02e897505e9038e158807b81be01ec13b80290012016c050894d01da39fa03dc277005200243dc8053007e03c4751805b0faa196c3ba807a81a7034c0368dc880d7043c2dc405381da002201ac2271775009e13b8ef51a350026029803500a2009c20e806b0011009e08480e3006a0144004809300a61b0c7078ad115962b146278c2318f6009425587e7133e152c2768fa30ff62c8c013805d013e069c39e817c834f101c0db8859049a187c2b3402780a600d402880091c1e2b4462780e30212009425584ed080e104c3618ac518f61f9c7d18a211396100c4cf88ab159637745638ba903e60bfc152838d041602a44318147034e06c416c811712bd00960f983030572009c0124303824a07cc18182630636260461c4303824a07cc012808d201d05f629c8fcc816702cc0fa4109806a01440048093197e014a071c03500a2014c00481cf012609b43798acb197220244788d1e817324141a7874b234d002600480de8163325c197405f8582050c07c82d5052a26ba004c0090212014a004c0df053a00d40288053039e017c12f812500b602c40a187d500ba002420e877906ae2bfc5848afd160231b45008c4f1bbe0bac87382a509d6126c253826906c60c0c18e80b90ff21ce446b88ab01c6059457b817c855f20fc157817d8ca24282071c0e102fa2f22004c12501c60242001c0030011005e0018016871f000c2d1438d8006118a1c4c0030e9d0e1e00184b4870b000c3a443838006266a1c0c003122100fe001803e80a3000c028437f80061ef21bec0031a050de600184f486ef000c91a4373800649321b8c0032355021e001808686df000c8aa434b800635821a3c00311310cd6001917e826f000c09b430d80063cc216fc0031d510b5e0018e5c8247000c0914271800609c2090c00302410b560018c8084bf000c12f426b800609aa169c00318910b060018384853b000c1b9427780060e3a042c00301090276001809c813f000c04f4275800630f209cc003027104fe001813e84af000c12b427380062e32134c0031b41099e0018c2a84c7000c62a425d80060de212dc00307250956001838884a3000c13a424f80060972108c003073d083600182628417000c1284203800609a20fec003070107ce001838c83d7000c1ca41e380060df2092c003024907660018c7483a3000c60a41cd8006139a0e5c0031a9106660018c42823f000c08f411d8006047208dc003023505de0018bda811f000c04741438006050a09ac0031e4502c6001805b006a014402980b1083a45241ab40b18006014c01a81cf00be01443ea825f00b60494044805d18aa02ac048849b05720ec421f83cd026a101c0bb880315fe2bf45808cb9175231b463d8ddf0162235c87388ad1f5a42820bbc003039e00d402880530ec21dac0db88d7168231ec47f884711421c0c44e41358006014c01a8051039e13b45248a4b149a31b46468cb911b23d7c93f8df5100502460018c5506360dcc1b182f11e4502260018c6a80bf000c0e7803500a2014c256805f04d6016c36a87d5026a10742038413020e0174044880315fa2c0463d8ddf0332240a044c00300a6017c01a805104d6016c09a841d020e04e462a831b0122104c20187d50daa073c1b987610ed604ac1788363044611ec1fc80890e061bfc45088170dce085c0f0817711a606de45488ad0fe105de001803500a2014c2568b4d1682173463d8231120a240c45691a6826b1f5402984ad0a9a000c3ea86d5006a014402984ad039e041c62a80ab09da291c5268d7518f632e448290af1206200c91c8f2b115622b43b089cb163e07cc11881731a31041e001837302860e7c14a81ad2499017e001803500a2014c25681cf00b6) (ReplayFast.packedGroup 6 0x3e4c0dc864502e62162086c10d1f3505f604980d4814f00640078421022603b405386c700b5044e3ba835a80030d34089879108ba00040028b44814f003c00c87d7097630c45268cb9148e31ec66c8d7508422d54046904512062134053411b841e21ba089c34f069a0aec3c89256814f003c3eb801909760d6c1a987690e2225c450482bb069e0d24086845d062900660048277003205f406f40198236003c3eb80190d8e0d8405a408d82263902015c0050819006613b8009128e00ac05a8557001e02d40fd80290fae12ec00486d50232202490382130dea2c2457e8849109a17344bd8c7b046a2e14132890302e222fc15d89f31671003e12e80a7001e099c0ec400f8012003c12e801902fa07bc053808d0572049436180930de22b445628c4f18f605fc105818106c606dc1b587c7175a154c481846f114e09243f686310d5230c48b941b784ba05f40f782b9024a06041b1820b011a09a45d6846f04921fb43188ce48303082c15c81251ada0ebc0fc824282ff0064004825d001e05f40f780a701da0236092900f02fe098c04640a78012029c0c081b70892069a0dbc00f014e0604054800904ba00640be84ad0d8619543788ad1189e13b420181a784ce097406741818012097400c800f02fa12b4361810315a22b146278c7b030224f427684031cc21f1c2a98905108e2fc20c0c01902062b44627800904ba003c0be84ad1861029e0768009001e097400c817d03de029c0bfc25d023e0c6c4c0847d053e29ba053c019001e1b0c004825d02fa12b43778ad102fe029c62790f5112d05fe12e8e611302154c13183c482fb3bb40bbc24f1fad04f62238b0682370024245400f801e00643ea86c306c1003e00c800f00120974162809f084d003e0078015801236aa007c0b50032002400786c30dde2b1463d8acb19722b4462785cd0faa12b46518dd51f4e1b94276884d11021054401820f03fe0c1c00a89b303ca2e54656410b84de387a05ac0090911006600c80de806b325c1ac4019801202d401a83591612313c00c84ee81c70ccc048c0eb051d01ae129806a806b037c0048035001f123c0074035812200243ea810b127e014405a80190daa13bc4ee8a4718f6123c48289031b56211c0718403080e104c628863b0069042e004848f021500d63b0876b006a216458c8a1b116e2a9a01ac7610ed61f5436a801f04ba14dc0ba80ef08a6079445b8b1d046248e402e89df1bba308c1618567022a00d2077c1750a6e007c6688a21087205e412385b3152e27042e681bb01de08c2078c5370c8a05d431240e38daa1f542768a47149629346ba8d3f18f632346ef8cb9120a240c36a87d5003e038c401811b01e214e4097c27b0b6503c60ff820f0faa1b5400f8307154e05e458c927f10b22a841d083a501e1046e873885302f20c1a071c6d50faa1dac3b080e324fe04f408a811b1f2607040ba88b48237184c2ac82810b65042e004825d013e2d62048c009091e00246d5805b0012003c36a87d5016a006412e801f012209c4133810b071e13b2085c6d50faa007c0488775001229245238a4d175235d463d8cb916aa24144818803109a083c0ff82fd1672042c45f83a303ca03a46d282088217079c0bb814281231dd43ea84210cb613b40488a4b149a21246468ddf19723e4c295880317760c1a084c15d070103c613781e70daa007c0bc8b85046204548d38bbb0a72089c6a785b2803f094c7ce810f003d03960bc8ee9137a308c29582891775038e2ae81790b66034e123923881232ca4449400f824a0ae4048800e816b09741288947005630bc05a401981be126c004825d005612b4186801901a624fc12f825d01da09cc35181db1d4a20d4163808504c607dc07240d38012097424d802b095a034c210827281a7002412e849b005612b402d877500320d6458089231bbe2bf469f87d504be0c34069408181021782069c25d01b203ac163837700ba196c2b688930a560a3447c806d0b7100ae12889470a0a10ac73d40198912126c18684ad04be024404440098056006425590a30011025e04e8403083e1a040ef815d05aa050c1cc80a880a71d9421c4009803200243dc8097149a32e402940978056383400c4053990a037a00cc02b0032428c00c80d30056025c7c681250106126c029808f03b20b140fe408f84ae0b4c04781f706fa40a41244097812e09cc07180f1012e0064361800900561ee43778ac715a231b42e68c4f11ae13b445683911a4a0f6c11a80f901da08341bb40f180321b0c06980090f7219543748ac7158a31b463d88d711b20d548578fa710360b745df8bc907c206041bd40e3812e0974015830d095a0e2204bc0190d86034c004802b0f72024c377826d158e2b445658ac9115222ac4568c6d189e308c49188d9012e038c27683910ff6101c5108b1501b20dec0bc853b0a56159c390810a81c7038c00487b900560064049826d11521b0c3778ac71596377456889c1141622b412e849b094e23c4076820b01e2100c1c88df7011233441318a0503ee0e1418b8d6d18c60cca078c20b024a0974163805d04c6115c0fb8fe681c700243dc802b0032024c13688ab0d861bbc5688c4f0b9a22b425684ed0722101c51080ed01b203ac1bd811515b1025e0498ca30842129c7ca876505b9006600c80de8103129c04040198032)) (q (ReplayFast.packedGroup 6 0x13b4204808f03ca22cc10480e901ae366c3688da4811f0ddc07c80818586011c6e24077893e12942a280e901ae0ddc4d08ccd01f2082429d82250b75003e0e788d9103a1dd4210865b09da2ebc25280d7001d01d60e78c1c80df17245268cb9065d00ee000803b127601bc03b86dd01da065c68d86fb085e3d52037c06f04aa078c076803e80df000401d893b04a238bc076800115da10ec41c403b8076122c076848880db000413b8ece8077000449d8251005200ec36e84d10396037c02d81cf0eea200c57f8b09160228046ef8923051214ac06e806100da108c03e90ad11262f4c8738975054e386c423885b18ae2c644f388a714562a9c00380d5052101b600084d10dba24ec1288029070610dc215846708d21bb413a4061800213441b7812504960f041f88ff08077037c000893b04a200a40e7805b0cb61dd44018b011bbe248c295803b007e02f4211807d12ea346c1ea8c831f660af44b88b22807700a43ba865b039e200c5808ddf0a560a2457e8d3f15fe00ec08c80470586035c4b78be503d242542f0403b800200a432d81cf0eea200c580892303c6133c28284031126211c6ef852b05122bf469f8b0913822bfc63688d7114e315c35a806b000e2c6401d807d1d9a469201dc001006b03b45ae40158666081410a837b177d000600a803b0002428a004c5370c7a15aa000c06d000203b401a8257002a0c3424d803b014e00246d7808f0fda427c0374001802a00ec3618061000101be88981dc80db005401d86c3014e00040288061812636c201dc035014e002449f803b0d6a0184028872d01da1a8a030c0610002005406f87d500b61de44058b09189e3de2030c03b0d6a00d412f8015014e00240e880610cfe06348a24061822600ec36786c90002005406f87d500b61de44058b011bbe107470d807d030e0a0c040403b8002005400480a701be1f5402d877910162c046ef8afd18f634fc5848c4f127e00ec4828903108e01847bc867f00de01b459e8b2100ea04f408540758b6614e41e1885880df037c3ea800100b61de44058afd18f600ec4828b011bbe34fc29b861310a616cc8d18a7304a6091c113824d1a59018605380df0faa000400a805b0ef2202c01d8b09189e3de4028403b8002005401a80a701be1f5402d877910162c046ef8afd1a7e2c2462784ab094e1284089803b00c240ec036c0df00b61de455b837b00d214ec8d1856904fe197a030cddf0a6e16ec2d9825300c201b403a806e80c314dc6ef8069051a15a201dc77910162c046ef8afd1a7e2c24500841d1c3601f40c382eb050a0a1c14190e700c233442dc85b313ea00ec29c82bc8227005400080a701be1f5402d877910162c2462791b100a100d600a8f8d01be0054053811300a212b401a413d88a605a2089c0df002a000420e84ad0faa482c3bc805a820b093c12a8ec28203078c26082511282151a05bc0f90285029e00080a7016e190400a40a7814e02a2072c1d7039a0b4a06ac30b04c21e5205bc0a701bd02d60fd8698814f00541ef8000802b002424580ed0169003e0728a2080030024000801501be1b0c12d817720a6003a020c20b0332057416a83888003005400780090082035482a800f0012005402080d50002057c1ac4001801236ac0208051002a002402d800f01aa12ac3eb80010d921b3c27792131492293462787610ed62ea465c8353020a03844e48b11153e19440a58a3110c60e8c4164001801e002400a804101aa12ac3eb84ef2426291c52687610ed6336463d8cb9133e0d4c082871116762c7c4b880b7074a11740538000816f1f5c2558905133e002405b88bf0742177c42c40b780a212ac3eb8009133e24140808a47149a336469f8cb9190a0d4c4058105041e1d8459d8cd105fa042c1f38a03016e16e2080c7d7095624144cf800909e2212c3fd8cd1167e2c8c085810515fa34fc08085b2820b0d4c92840d584ee0b5a05cc43117ed029e1a481170575010600787d7014e07ec4048b09189e00540048e0d005209dc127821b0082251a053c00f014e00a425590a3001e029c0828028814f003c05a84ab0226328c02d404183f604f4404401984ae099c0c681a30ccd00560078019002a01040aa800f002a029c08c86d50fce006402084bb01be024c06a86f108262b4456285cd12f631ec3038b1b0171029e00c800f002a029c36a80df0caa426a0aac00902aa037a020c0091b5600540b580df0d8e014400c800f0fce01020b5c0a70012005400c800f02fa1b1c04986f115a22b2c56285cd1bba31ec0bf893d00aa1f9c08c91690c0e152c4cf85bb08be05aa0bfc01902fa1b1c04986f115a2313c00784bb186105f600a80de814f00540544041823212ec00486ef15a22b2c56285cd1bba31ec30390e5170a2e042dd86e5208a240c1f48041030a3e8470f4017802e15aa00ac00f0fae00540fd82ef0031005605380148227108408940a7801e1f5c00c810d0daa029c0288019001e1f5c25d817d020b041402d417d9e5e46347998ac511022d3a086c1fb02ad029e36a8019001e12ec3e78009014e24fc0078019021a100c0be8847182505f63eb84bb120a314c5ad410d8032003c3eb84bb09e2291c6ba8c7b011a4114086835b0032003c0be84bb09e2293465c8a4b191a029c39e805b0ed632141a9830708722c7c0bc8bbb028e) (ReplayFast.packedGroup 6 0x219a016c25d04c604e4016408986360d8c179808881372f9c045c3cd01132f7c66d40758da203ba01ec1bb041205c40748d2e805b0c6c1b182f10269001e074837512de333458585451d1a20a410485e104420b0a001c0df00b6000c3bd802c80070004003892d00b6000c01d825b04ba0b043ba81fb100e2bfc5848b011416313c6ef89230136097c36e803d0d460f8c31d80d108420a24295866f1126211c06c900d09d625bc666849b093a334462b892507762084461833d06661ce4513403d807a000a003c0df000202f405580070dba097c01d805b000601d40458399011e45d45b381d7026e03941a58b2e80eb000401d8003017a01d45848c4f083e02ac00386dd04be016c26f8125053a092c124816f03ee03ac2758089098a063416983c102cd02f605580070076016c001825b04ba0b040e78775100a2c245808c4f1bbe248c06c80bd04ce198c90640bd800240343ba84210cb60a242758031093a2e946688a21164633340bc851f1f6502ae06f805b0076000c01e877b083e073c03a8aff161231b45008c4f0536235c46c84eb08b220740558399201a33444f480e901ae333414891ae815703b414e403d81da0b02003c03b00b6000c003841f007a07cc0fe84a909d62924523816319b203ac71f403d807600f4003409b8076000c12d825d021a0b0204cc51d03e9001e01d80030582096c236825c8007000401d8007125a24dc0e7805b0eea200c5848c4f0a5e000a047c001146e057416a408b883e1dd40e788031612313c500808f00fa036415390eb093a13aa044c0010eea073c4018b011246107c8568ddf1612270432d807d0062320c0df883f0be2056c7ba8fb28007000402d800304be001c49b892d00760224045809904ce0e2416a86ff0e06026c1b840998eea073c4018b011246377c5848c4f0842026406c900d09d6127405e409988421dd40e788031602248c6ef8b09189e4034275849d017a02ac13180f70285022e0008007126e00ec044805b125a073c00180ed0d32099c07b838881130004003893700b61dd449681cf10062c244e080030076000426f82730cb6108436e825f024a092c0b781c100ba0222001c001000e24b4001893680bf00040a1805d05a60bac18d82a501320d8a003c00701bd006600088ba800f000402f811304be1b7402d803b0116006435183e30c762d9c000877510162c044918ddf1612280421082890a5619bc449800700fa386c15382eb02ca20fc0c38fb307762a9441840078eea202c5848c4f0e0e00046d588470eea202c57e8d3f1612313c4928c5711860cf439c87130eaa2fdc248900d09d60364196849d000e2eec1f88b191442092c42d8823104203e430d82b4803300ec02f811300b6497400c81210002097c36e869b238e04e45b386091806063433388f5018230441e74121883e1dd44058b09189e1c1a00cc0ed0076017c089805b01164974133801901ef0474090907705a90066000825f0dba1a6c00c85e48193098c044408b8002017c089812709be1b7412f812500b61dd4125816f0076032404580f6824f000436e825f09be0494125869b230903de20f865b1a890326000812509be03dc13380c881ef097c05a848f01ee0222089c0df02261ddc016c02d0075044e06f805b022600ec25487750335044e02d805f0076044c92e812397ee10c40d3411380b61dd401d880b1612313c089901b04e1044e02d877510162c24627805f022603b407ac26701ea10f46bb4113a03600ea07ac00101ee2f9c0a18211052a0b8c07a83f705ed042e4e989bd037a087410440f780022f9c131813906360b8c1b140f586ba0cea06ec14304220a5418082fb1ada113a037c1fb134d017e02f806f01bd035600086dd04be332c0fc8c88811f000403a8b011246377c5848a010eee107c32d807d1c360a240b280311d4e3c4414888411f6501be01d803d807a01d202fc0df00de00ec02f808f00b60b3c5848b01189e377c49180d9201a03b406a84eb08061084133920c81ab000424d849d017a099c07a40bd8eea196c144852b00622c3a047c0010dba097c26f8125049203b40fb8263058d017e00081cf00de1b7401d805b0eea200c57f8b09160231b4627892300be023c210865b09d6224c24d8847014f3b5462b408f8002049a02fc03b00de097c02d8775039e200c5808923011e2c24627897b15fe31b446b88a709e6100c2108267014e126c02f40a780021b7412f887706fd023e000825f0dba137c09282730492108432d8893108e249462b87f508e62322037c00301bd01ae32d8c8709da292452580e901ae31b464688d71dd222cc4b3401d80020d9448f83191191000e01d800300b6073c3bd801c8007000c06f400f91b2235c40d919a800700ec03780df00b600ec0078002802f35dc24a400f839e1dd44018b011bbe2bf469f8b09189e2bfc636926100721a648018fff093e28844c3800f11b237141bd8115008d003e3ba86430a6e0b0c00b8a72800700ec02d800f000601ac040c26b04ce0ddc08483810246490a035c1cf0eea200c5848c4f175e2c0449190ad1bbe2bf469f89c10cb614ac018828900d613b203bccd1199a043c040406b894a15145108ccd01ee01ac0ad82290379003e0e7803b0eea200c57e8d3f1612313c2e68aff18da2ea47c888d911ae2074007827100ee)))) (q (q (q (ReplayFast.packedGroup 6 0x226a03ac00117be24cc02688c300ea0004492889b106620dc41a8719075e17943a983f10c7101d60008916809f000c0008bdf009711f4195400781be0004003825f0006012c224867f01e6099c622404b8002001c12f800300ea04ec001800700ea012c0fd880915fe31b4027809081432cbc46b88a71801013e00086dd04be24cc5cf84d703f2013c05340918006001c03a8bdf0002097c49988df054501d6076804b800e000c025809124de000403a82c104be1b74499838d010a098c09c81f7049209144c584dd052602ec332819e8097087c00080a5014201d416089330095029600086dd1266230c247898b119a315a050c0010dba24cc14b82930e32262c0c7885d18ad02460008003126600ec003807504be016c36e81cf0142202424d849d09462bfc5848b01175231b46278ddf11b2235c27983b7114e33444d48c5710ba013c19e81e10efe082479580e901ae06d42958ccc80eb000416086dd04be24cc092814304c6173c5cf89c4803f00043fa842c800f037c001801f000e00ae000826b126611240484007803e00ec00384a90056064c351800304d6016c03a811903f613a45238a4b149a336469f8c8d197203641328047100e48e43b0876b063e05e40a6871080eb000400f826b000624cc2018075012319fc133916f1dd6242a03ac02b0076001c02d84a90826101c03a8a0b023207ec06c8091060a07241998a1519b203ac54a8afd100e1d843b5828f13ca294c1ba853b057d02460fd84a90826101c06c81190ff6334451089e902f2024479589a5014a2bf45808d3f1bbe011c0c385e0812307ec38680910aa901d608c81fb14222bfc0e482650432201a015c007003e00ec25480b11b55007e00f803b03f6055c003401f800200ec00384a90006028400f867b13c1007e0018007007612a4050801f00a212a408c8075041e07fc01583a5074613a45248a47017a34fc05f402b80ea014408c84a909d2291c5258d7519b234fc646834d069e011c161802b017f14e413d85b6805707fc1078307025a2a9c55083a113e2194401582ba80eb046402884a900ea0e941d181e509d2291c5258a4d1aea336469f8c8d197208b41a680470586201c0b882370ec23e4c0734075895201d48eb89a480eb014425484e90ed604645238a4b19b234fc646834d008e0b0c11b8f9300ea035c5a2407582320afc188855d1dd1007e01d800300a2101c20980070952028403a820f03fe02fc6688f2b003d02fe08c8407082612a40f280cd017a14e413d85b7152e2a442e6897b1bbe4394116834f17b21b4436580be817b000408c8bbf08722c4458f882d10ae034c54b8a911bba173405e834505164392069cbbf008e0b0c1a080e101e1033608c89db142229b454780cd045a0d3c5ec8047058602fe0b881ab03d22cca00fc0010232014420984a90ff62cfc58a8711117a20b429c80d30826101c6688a0514420464254810b152e2a446ee897b1bbe0d141a6801f017e1b2c87b410b808e0b0c2db8aa104fa03c632881b281a72844547814f069901d600381190076000c0288407082612a403a89a515fe2c2457e8b01175217344bd8d3f1bbe0d3c02382c301a6007c2f081e517b225c41168171035607a40a940d38ca2052c2958289202d01d600080070076000c02884a90142034c03a40cd93b62844116834d088605c41878c7c80eb1dac3b08119080e104c25487fb19a21c444fa8247019a2f2c3b587610ff61c441238413080e288408c84a903ea03a406b827f17760d0403a8a970d96173404640cd94222a3c1a784b90b6d0286058803a800f00040018933000e028406640ef8d462f7c3848eeb106a2d7a00fc40708261fec51085e10da2439c00f817881a7114c5ef89ba80eb101c20987fb0bc2191403a40a18006001c04dc0ed0117087c016c0ab04ba04d41318300800f00ec1978b09189e13cc000808b00b6001c00189330076100c1c88811065e2c2462781af0a06064c59f849f144200041978afd1a7e2bfc63681cf11ae00b41bd408b81da001e000825d000e09ac083826302720c6c246822317ce0282016c1150a760afc02388c0800f00ec001805b00a200b400380d7039e200c5848c4f09da12945d78aff18da23645808ddf13822ea465c808b00e6019c0bc8ccd144220a40a482090216079c3228a9e811712940448caf028e03dc2a2824d06250226104821d0371001e00080031266001c5f3843f0115001e00080ab0006016c016803b00a2073c12e893301122ebc27680ef06020bec5cf82a508d2026c0038b4d1692270454480d70ed61d84078856102f2034c0fa40f19dd2191406b927f1dd20adc2af81f4800f12943b58761039e236446b88171136211c07b80d7000e01cc033856102f2333491c8a21048e22bc41481f5153e2a1c05ec6d101e1001e05e89b9137a26dc5d48ddd0412079c10e822112be001a07bc8d9195e491474640bda4fe3ba43228559017a0a045418d3f0b6608ac2db40ef815604d4131408980b61dac3b080ab00a2073c12e8a4914962f2c6368c8d11b2235c40b808906022e7c22980c10ac207d406b878f01a305e491c40c1a4fe02f406b8ee8817b19142af828103e9026e000867102650226000825d1266098c09c8088805b000420180ab000609744998301013600b2055c001052a0a5c149821117aa) (ReplayFast.packedGroup 6 0x10a018c029059e2bfc6368403082a102400b845319a200ae1aa8ae4802f099c12e80170051007600d80070056379400e402b8036001c015805b0ef2000c3e887cb005200340fd803715fe2c245808a0b189e00c4275849f009a0a1c12680d906662aa418b8827140a1512026c49f087200ee2a28283066603647dc4031801a07ec0038029003600ac02d803715fe03ac5808ddf16122804636877900061f443e58405032200c4143824d01b20b9c4388568806306440148411177e294c585837b0a76468c2b485e911c50076000800701f5006e076800d801a36ac003805100520a740068081083e09c402d877500060ce45848a0100be084409c801d0c76006a00ec15d04e2470200dc3391602248c5848c4f083e00c4275400d8002000c00387d10f96014402d87750052003420f801b003a083c1838aa705fa294c21c8b1916722c2c0108a471496377c491803b0c86193c55082b70d96079c54e88bd074a0e8c42d91428077468c02b402180721514278401d982e2c2462780290a5e014200dc52f192a0ce2006c29d000e09c407a81cf0002001c133802900060a743e887cb00a209c402d87750f8e003420184310dc610f426a83190286030c07c8211171e00442348e470df21c0c493884710e6183431b81d7028a035c00e864f0036206414d8bcd1119006e5df82b717762a8429d86cb03ce16d400d8208803b1dd44498b27166231b4627804d09d9003613380ab0041001e0008003000e097c36e800d12761f64030400d80061f6400080070dba000c3e384df001a108400e805b0eea196c01d81fb059e2bfc5808c6d1246224c4238925124e3b54496403b80021b74092825f09be092c00187c7053a0dac1fd8222803b001c006801d03f6031200ec001000e1b7412f84df024a092400187c7053a331c8448c38801b000436e825f09be0494125824900061f1c49989a9124a11cc3598d7f17be179400682a304021a72003c00100061f1c00e826b000e24ec3ec8001099e078c28284871a3611dc1f783f32009001e02d8007016a001c02d80030fa200ec18386988077001c210803b17f50136021829b15c9010e769854480770074003805b0cb61dd400187d10f9610846ef89230a560a245dd810f008602bc01d404380b6000c6d5803197a600c4021403b89da291c6ba822d046605d436585ab01c2159200ec001000e000c3e3803b009a094449d87d9099e078c28283c108a20eb41f783f31dae096448f879f06520074244404d8006001c01d8423236229245238a4b149a2ea46ba8c8d19720ed42008ae5009a15140a4805700ca0222026c04d00af03a4031404d88460454032817107ae31941458234807703b400080030fb200ec128893b1eb900ee00187d900760134027c09f01560b8c1b9404d800e196c3ba842100061f44026830709e6292c6468ddf1f2614ac031404d8d32001a01dc0070006016c0e784210eea196c5e88819103a1ab4572854500d6035c0bc40078002000c49980070fb2016c16f803b009a416c01b404d800200ec499800700061f6416f805b1b56073c3ae403b800224cc00380030fb20b7c02d87d10f9609ac3e3803b01de00040fd804d18da2f2c46b804f03aa2c2462781af09de2cfc388849f049a0d0c460404f83f6013463688d714161dac91c8a530e2227940d78a4b149a323465c804f038a03641bd81790b05013e20987fb08ba038a01dc00104ba041c1318139091a0c8a003c05b0076001c00187d902021f443e5807d0ef210748d88c911492292c5268ba9191a27ec65c927f05da305c1da83070e222a844f681e7041203a40a4838a809b292457f81af101a1dac388403b800e000c3ec809a800f000449980030f8e1f64003803b04a2133c0f1850513f211a42328ba0807700043e581cf236229245268ba918da32e446c88d7076a2b9459d8b111d1a08240f38418800f000400187d91266001c26784450705001e00080030f96073c499805b17be013477585e7000e00ec2798a4d1972035c068880c8077019c0398413080e06c469780d7138633342a240078fa2073c00384f31492292c5268bcb18da323465c88d911ae20340f8882707460302003c0010fa21f2c3ec81cf0f8e100c20984070076203457f8b0118da377c46b90e7000e22cc8ce826f17522f2c636820903ea093407b404d80022f7c00187d900b61f443e589330f8e00040e7804d101a1dac38881af149231b446c88d7102e229c66d89a309aa2e7a026c001039e2bfc5848c6d189e235c4bb84ee807700040e78f2b2252336c6688861187d001e00090e7030e001c07085690b4216ac2d781f515162a244eb85cd169206a48ce88d6800f439c07f400381be000401d825f000624cc00380f3009a023c3518b2f1842063435984411316035201dc0df0002000c003867f04e224cc026803b0d4601e201dc0010006001c02881fb007620245848c4f15fe31b4026819309e6126c20180a10002000c33f827100a224cc01d87091dd605841f5907c809b000c003804b81da0142003c03b000e10740378001009e00ec003807b000624cc0268bdf1236244c48c84db00950136000804f0076001c03d8003126601d40258c0f07da0134225890f00ad012e000804a80eb000c5ef404f8076001c03d8003009e303c0008bdf126601d47758835119a)) (q (ReplayFast.packedGroup 6 0x73c66a40258002003413b800b09a2093c092802500423bbc4848026804b002c00680250002049413b84d112721fcc1b78c3908ca10da012c00b001a03b4000812509a2010c570401f8b760c9c512400d8006344401286b5003e003402a802f015200f4000825b001625640f78fb5131600ac62b88c5173d00f6001805501261bcc5638ad1159631b46278c2313aa13cc81184070ff6288458a803c80ab000c049803f83f636ca012c0030002024c006801f004a00bc05486f1158e2b445658c6d189e308c4ea84f309de100c203849d1a662884585803d1f6a00aa01ec0010006100c4ac80930f72236440b8ac313b20dec342852b0bce35a2017c0ed003d009600181fb2439007e0018093003e1adc35e803d0de62b1c5688ba9189e00044ac800d00aa0094219802f044500960008024805f00340058403173e13b422984a3174a00ba01ec003003e1af435b800d001600f4001820b058a027c937838c807b000c00580931a3e1bcc24e84a3158e2b445d48c4f09e6104c3fd802f807a177200fc001003e003401780258f4604e4012402f8006024c065402580022564160800b0a321e8c17c808504c604fc25e8c51113a17ec2f290b50c560914063833a803f000c049800d0fb2486c3788acb197237745688c4f041e316c27984ef0826101c24e81d30e7e04ba006c00b001a1ad401080ed003d0086000812509be082c12481f701910036001800d0126368a00fc00300020974005812509be0094055801f058a027c1808141173e49bc55f8496801b100c12e800b024a00b40068047013e0b1a006c00110bd002e001800d1dda002c36290628017000c00580210d8a0034776841d09520252005c00300421b14005402b8002096c4ac884f1139002e0018119001a3bb400584a901261bac56885cd12f6313c11a808d181605cc06c80eb24ee424c7bb4021800200344ac8001001a1fcc0fe8814801b002c006800303f61972006c0030056002c0fd809319860034010820300da00fc023800304762b2c65c800b03f6200c001802b04762b1c636800b03f60a6c46c86ad103600ba023c2c5000500fe001802b001a0084101806d04762b1c636800b03f61dd43b4809f007e0f247c8802f8006272c52e86c504762b442e68ac71796002c0fd80d901d60dec28e811502e207d474d802e807f000c015800d0042080c0f187cb048e02dc02c402b801a00ac010803e807b052c2f0402b8002003449a82df004303b4005401381da006a006c00d084234340818002801b003482f8012801b000c010800b01da07ec049800d0056000c362921b0fb2065412e809f019d00ae00181fb0de62b1c5658c6d197223640d088090e3e0cda010c003001600760fd80931975004e11d8002801b000c00581fb01261b14081846118bd002e00684890006002c049800d1dda073c3798ac715a22b2c5648bcb138232e4491802108461ddc7648893112a00f44018743103600ac00e86ad15ca297458f801300e22eec28e80b28027000c00084230126004a00ec0010006024c3798ac9124636dc21188951596308c56889c1158a01f400e82890ada319476681c312b62e4467f86bb04c222cc54e402b80063bb40e780930de62b2c65c877710062b24491842315a2270401e8ec900ae1ab2010c003001a3bb40e7865d000600340058eed01261bcc0108255159632e45638c6d039e00ac40187c70b8e00040ac402b8006006c77680930de62b2c65c8ad1138200ac01e805701b500f6001809300ca49d2015c00300363bb404986f3159632e456889c1158e31b45d481cf0816105c17081c5007900865658cb906710076001823b1592248c5658c2315a22704049807d0ef63b340e190ad051236dc693400d8006020c005c00b001a1222005c01d001a36ac001800d0116108404982790de62b445658c4f197200ac02387751c2632ec010800b101607fc3a18438808f0004018c92b144500ae04f82c1091e0372006c031001a00ac01f400d800600c4006805b1dda1f6400080031dda024c3798acb1972377456885cd039e0c84401875f02321b14193804721ca10e459d88c104d9016e00184a9194500c6001800d012600ac0188eec8087000400182c117aa0b147ad83868063000c0e78cbb0eea3d6c258402b80063444006401b8002080c717400d80060034049801d1dda1bcc5638c6d0035007600180931c01006e0008445126a073c1af800115c50036055800d24de04aa006c003000202ac1608093001a133c7768935088a073c30b826d10c202b471d8d6f114e315c318819c801b000442f800304f202ac16082c5013e38240a1400791822ce42ed83a68007037c00187d9003603b40008007001a1b7413884df024a092420d84c503ee07e433982d30782132200dc001001a1b74003827109be0494125824900060a7466382d3068d003600187d9000e00a400681fb00360074015805b0eea0b3c5848b011402313c091841f00620a1c1268151155201a44108bf709d60f5424f803b81b20c92018c01d000e00a4001800d003600ac02d8123083e0b3c5848c4f15fe282c3e887cb03f62b94275849f007500ae0038029003a00340fd80030062107c28a8aff161231b4627802a806f2b940214031801a001c014801d03f609c4001805b059e2bfc5848c6d189e00c4015c4eb0056) (ReplayFast.packedGroup 6 0xc000800b00221ee40198c6d11ae00c435b803509e6291c5278cd919323fe459e8a21248e128c78640358016000c004801101b200c435e8191080a0c94510853b055226cc7fc8183008a2b42019c00b00062924563900b204613cc7fc8391144100c6001800b000200443dc90670dde0e442028ac715a22b2c6368c4f1bba036446b9023064a2e9429d8117167e16d4193813080570004004802300320ab400e800712b20834133844904b645bc5f982ff216a062416883d304820e22014c0030d8a0074001913500150096000800716c9008e0768010803b000400380248023002400580030022001c05480511dbe2b4462784f30006002402880a91dbe2b44627801d08060024133825707190076297800a802300240288007005600440548dab001208340058009000600745688c4f1ede099c2e686c50c0e05bc8b484a902322b2c6118ddd158e31b414d84ed003e100c018819903ba117c0f68fd911aa18345f64011805636ac00480030016000402880070056083405486550fe6007456489231596308c6ee8ad1189e2b1c63686c503e600a401180110066107c3bd91a31b6e3e145d78893112a12942a2807715f23db43a187e8806702ac0d6837280570024001800b00a200745658c231bba2b4462785cd0d8a001c01581190952181c87280a909da00c6001800b0012195419384150812334451089b3005a007c126856d0aca00cc29b8184803f0c9c893801e805b1dbc029402b800200745688c4f000e00c4005800900a214bc004800b03e602ac016843d157d00a6004800b00a2099c169841f023e0c6c80884ec80470a741088142800f002c00180230fb200a40fd8809160e32645848c4f0796001a011c0010012002c0158257008e027400384df024a00d400c841b054219dc0ef802306ed00d607680288057002c01481fb000e00745688acb189e32e41e340298006002c0238007005200ac01a8b09160e313c64c83ca806b000c00587d9000e100408d880b089a1d7c5688c4f0072403481181d28057002404e83348053002c0148047003a2b44627802b0b92013a015c00b0a5e001a014c02900560024023809d003211fa015c00b000e071c00e40298012000c0058047013a001c014802b089a00d40518fbe806b002419a402b8016073c023800715a22b2c6278cb90a5e23b400482c104ae027409281428053073c003801d158e2b2c6368cb911b200ac4018883005100ae0058003000e073c00e8ac718da236440e829b15a2313c5d488750fa21f2c01b871109da10241cb8ba48053002c00381cf003a2b1c63688d9103a0a6c7c88ac912462b446278bcb008e1d7c442887909da2ebc25285451bf2296c07482470131009e0048019039a0b4c1068daf01722fca00dc6e303f2332a00cc00902c20062006c00121c1001e004800b0006011c340809d0036003402881fb00520074013802b0fb20e644048aff16122bf45058bcb18da313c69f88d9058e03e401a86b70d7a001a01ac00300121ba42dc85bb0bd609bc3088ab2805700240008681013a083426f81250056106c36f816122de075c11f8189047a46dc2ff84650aee00042a887f70eb60db2013c009041a36bc013801903ad001e00580090002083404b809d11ae236480584eb093a0b1c16a815d000e00be123830903ea141c0d2402b8002002410684df024a1262014c009001600040238681013a006c006820d00a207ec5638ad11596282c6368c4f1972202489d90c50fb21f2c5728a410052137c092841b0bce009c8b78403047e07c42758453085100a60048051001601342774027801205842f1820d1b5e1aa4072401d9b4e000a009c00323461ba435b86bd002603640f4401b80160024001800d041a01440fd8267089245bc023868103be0064362801b0fb2046425482c880370024106810880330024000815d216a0b5491540138aca167c0fa400d8012012a005c0290013000c000800b0036134412780930012007449c81eb0a0a122c68d847707e6003437486b505d2315c3f588c8801b000400980090036002c127801d1272122c24387b9001a02a43bd807d01fa108c5638ad118da280406c80eb11ae3e1c458903e8013000c00080930016006c268801d03d6093c49c8505001a004c1e0845107e60fc400c86b50dd62b2c6118ad113820f5421180a900fa1dec00489750a56115c7088a8510b5007600180130036003400580930eee1bcc5658cb918ce0b2c2df80010006011c0098093001a1ddc379801b159632e416d800b09a2093c09282cb039e200c66380870285004e00180010026006c49a80a90126002c082803f0002006c0058935049e04940f1836f06d227e423380268027000400d800b126a041400e81eb0025009e000800b0036093c26887ed1a7601240a1401d8002006c0058935020a000c00687790039005619f8014804b07f42c4401b8006020c006c0010006002c006824f00da09dc0498025004e006c7cc81cf00562bfc5838a0b18da326437486b50d7a00bc01a82d50022000c00088d90536235c2c5881d10362a8459e89eb051e0ccc1829246806b000413b84d1049e09240fb8263028500be0068027090d00ae000800b001a093c03680271f32073c4768024804f0004005800d049e009c49c8034804f000c012800b001a093c03680930fb2))) (q (q (ReplayFast.packedGroup 5 0x4a00fc0030016005c00e800f0ef6107c00886550dd22b1c5688acb141628046278ddd1846403427591a30042085400a828315a63344088801e802b0b941558014804303645698333067e0b9200cc00b0006007432a800f0ef62b2c61191a30022005c5688c4f201a2b244918db70075005e001800f003a195400d80190d6a1ba400580010022006c26f80070fe607f4092836b054a0074007877b083e005a00dc00300160074007841f0caa1b146d140198002002409280070fe607f426f836b1872008c1068011098a092412583a908de06241a8401795a22804175805d058d003e0058003003a195400b8e010012003c22986e3000e096c1338023041a00645f9818b1b0e0eba007c0030016005c00d8011000e096c011800f0f7207bc89c80010012099c1068024801f000c00786bd0041006e004800704b603e408c8388801f000c00580010012001c12d82670046083401086b50d8a003c0f78daf1316006c1bc400f8012000c005800100421adc3628017000e096c133801d0caa009c0078b4d168e313c491900d1b8a00a444a90d3005a2c7a014c00b0012000c003825b071204740118019003a08340208a99031a08e42fb8216801f0004007402780460064008801d0fbe0c240138dc511b22d345a48a0d151200bc16a82c6804f002c251836720190086001800b0002002400b800704b6099c00e8655004608343748ad1189e172401081ef004b009c6d7898b0d520de40948e168043002c001801d002219543748ad1189e40345658ddd158e31b41aa88d9003e01fa00bc0030012008c019801d0caa00843748ac912462b2c6ee8ac718da00ac1068011005214dc01280350062114c3718016806b091c7b685b28067002413940318006000400585df0caa236446b881d11822ce459d83a7005a102416640298006002c004801d0caa00843748ad10b9a099c011820d04e60ddc08480f90052114c24f86e3046a05bc5f94029800600ac010801d0caa00443748029158e2b2c1378bcb18da37742da81f50b7214ec29c824d06f62efc7b680248057000400380110f722d92010c00300461ad4362802080530024001800b003a19543748acb1bba2b442e68ac718da00a429d85b504e605ec1cd80248053000c004801d0caa1ba456885cd0046004406c80eb04e633d466691f31e3608ba00ec01d004600a401580330062001c0544033801200040b64031800600443dc80310d6e1af40198bcb01b200d408b85a703d207d201ac0030016004401886b70d7a00cc5058c6d0f72236401b88d7179600d424e83051162376c3f285a501c207d201bc0010f720acc41491ba806b) (ReplayFast.packedGroup 3 0xa41028215000a291c5258cd913f6377c4918893112a0a6413f85650a7216ac2d685290019001600480030016004410a82050036005c00e800f0ef6107c32a8023041a4034275849b049603e40028a75152e2cc4449800d0fca14e42db827d0ac900160058017003a003c3bd841f0022280400a8005004d00560058a01141a005c00e800f0ef6107c0088331002900a60098c4f0041004e001801d001e1dec32a801114ea2a2c009402180160044007801d083e13ac00b900d0ef6283450080d90042009e0348f86804b000c005801f0d7a1adc00b801d001e1dec20f80110caa1ee45e88dc5201a29245258bcb1bbe)) (q (ReplayFast.packedGroup 2 0x3c3bd841f0022195400283a5093a13ac5258a4f189e27ec6ef89231932004c44988950dd21ee410282150d6e1af414c800d04fe3f72002c0030012006c011801f0d6a1af400a8ad10032313c6d780050041005600180090002002c00f86bd0d6e1ad400d8017003a003c3bd841f0022195401180251b5e) (ReplayFast.packedGroup 0 0x380a90016000c0008017003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok697822 : (runProg 6 (evenMask 217) (s697822,get4 s697822 0) p697822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h6 h16 h24 h39 h40 h46 h64 h94 h104 h109 h116 h118
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u103 := (R u39 Z1977 39)
  have u41 := Z2083
  have u105 := Z2084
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
  have good : Claims4 f s697822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2841,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3515,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,Z1392,(R u105 Z2149 105)⟩,⟨⟨Z165,Z3061,Z165,Z165⟩,⟨Z883,Z3670,Z883,Z883⟩,(R u94 Z1537 94),Z2269⟩,⟨⟨Z305,(R Z3234 u64 64),Z305,Z305⟩,⟨(R Z1041 u116 116),Z3828,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u94 Z1647 94),(R u104 Z2476 104)⟩,⟨⟨Z532,Z3343,Z532,Z532⟩,Z1237,Z1880,(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2961,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z738,Z3560,Z738,Z738⟩,Z1413,(R u41 Z2185 41)⟩,⟨⟨Z187,(R Z3102 u116 116),Z187,Z187⟩,⟨(R Z933 u81 81),Z3704,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1557,Z2370⟩,⟨⟨Z331,Z3260,Z331,Z331⟩,⟨Z1078,Z3856,Z1078,Z1078⟩,Z1749,(R u49 Z2525 49)⟩,⟨⟨(R Z564 u73 73),Z3412,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1256 25),(R u39 Z1989 39),(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z2994 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z767,Z3610,Z767,Z767⟩,Z1436,Z2230⟩,⟨⟨(R u65 Z231 65),(R Z3131 u57 57),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z968,Z3752,Z968,Z968⟩,Z1581,Z2389⟩,⟨⟨(R u104 Z398 104),Z3303,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1160,Z3873,Z1160,Z1160⟩,Z1775,(R u49 Z2579 49)⟩,⟨⟨(R Z590 u16 16),Z3439,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u94 (R u89 Z1315 89) 94),(R u104 Z2069 104),Z2753⟩⟩,⟨⟨⟨Z147,Z3032,Z147,Z147⟩,⟨Z813,Z3644,Z813,Z813⟩,(R Z1471 u30 30),Z2247⟩,⟨⟨(R u6 Z261 6),(R u94 Z3200 94),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1009,Z3778,Z1009,Z1009⟩,Z1601,(R (R Z2429 u103 103) u109 109)⟩,⟨⟨Z498,Z3320,Z498,Z498⟩,⟨Z1193,Z3897,Z1193,Z1193⟩,Z1834,Z2634⟩,⟨⟨Z618,Z3465,Z618,Z618⟩,(R u25 Z1353 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R u39 Z2804 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z3525,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,Z1401,(R u105 Z2153 105)⟩,⟨⟨Z175,Z3072,Z175,Z175⟩,⟨Z897,Z3675,Z897,Z897⟩,(R u94 Z1541 94),Z2273⟩,⟨⟨(R u39 Z309 39),Z3245,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1046,Z3832,Z1046,Z1046⟩,Z1723,Z2484⟩,⟨⟨Z543,Z3372,Z543,Z543⟩,Z1241,Z1907,(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2965,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z743,Z3569,Z743,Z743⟩,Z1418,(R u105 Z2199 105)⟩,⟨⟨Z193,Z3107,Z193,Z193⟩,⟨Z942,Z3712,Z942,Z942⟩,Z1561,Z2374⟩,⟨⟨Z343,Z3291,Z343,Z343⟩,⟨(R Z1093 u81 81),Z3860,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1755,(R u49 Z2530 49)⟩,⟨⟨Z569,Z3418,Z569,Z569⟩,(R u89 Z1272 89),(R u39 Z1993 39),Z2738⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3004,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z774,Z3615,Z774,Z774⟩,Z1440,Z2234⟩,⟨⟨(R u65 Z238 65),(R (R Z3156 u109 109) u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z972,Z3760,Z972,Z972⟩,Z1585,(R u39 Z2396 39)⟩,⟨⟨Z471,Z3307,Z471,Z471⟩,⟨(R Z1170 u24 24),Z3877,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1789 u33 33),(R u49 Z2589 49)⟩,⟨⟨Z599,Z3446,Z599,Z599⟩,(R u94 (R u89 Z1319 89) 94),(R u104 Z2073 104),Z2789⟩⟩,⟨⟨⟨Z151,Z3042,Z151,Z151⟩,⟨Z817,Z3651,Z817,Z817⟩,(R u94 (R u89 Z1480 89) 94),Z2257⟩,⟨⟨(R u6 Z265 6),Z3222,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨Z1013,Z3793,Z1013,Z1013⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨⟨(R Z508 u73 73),Z3324,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1198,Z3903,Z1198,Z1198⟩,(R Z1841 u40 40),Z2639⟩,⟨⟨Z628,Z3493,Z628,Z628⟩,(R u25 Z1357 25),(R u41 Z2119 41),Z2809⟩⟩⟩,⟨⟨⟨⟨Z35,(R u104 Z2876 104),Z35,Z35⟩,⟨(R u94 Z709 94),Z3538,(R u94 Z709 94),(R u94 Z709 94)⟩,Z1405,(R u41 Z2172 41)⟩,⟨⟨Z179,Z3076,Z179,Z179⟩,⟨(R Z908 u17 17),Z3683,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u94 Z1545 94),(R u41 Z2293 41)⟩,⟨⟨(R u39 Z316 39),Z3251,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1058,Z3847,Z1058,Z1058⟩,Z1727,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z547,Z3385,Z547,Z547⟩,Z1245,Z1930,(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2971 u57 57),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z747 u16 16),Z3578,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1428,(R u105 Z2209 105)⟩,⟨⟨(R u6 (R u1 Z200 1) 6),Z3114,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z946,Z3719,Z946,Z946⟩,Z1568,(R Z2378 u109 109)⟩,⟨⟨Z353,Z3295,Z353,Z353⟩,⟨(R u6 Z1114 6),Z3864,(R u6 Z1114 6),(R u6 Z1114 6)⟩,(R Z1762 u97 97),(R u113 Z2556 113)⟩,⟨⟨Z579,Z3427,Z579,Z579⟩,Z1288,(R u39 Z1997 39),Z2745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3009,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z805,Z3619,Z805,Z805⟩,Z1444,Z2238⟩,⟨⟨(R u6 Z250 6),(R (R Z3179 u46 46) u64 64),(R u6 Z250 6),(R u6 Z250 6)⟩,⟨(R Z988 u81 81),Z3764,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1589,(R u39 Z2400 39)⟩,⟨⟨Z475,Z3311,Z475,Z475⟩,⟨Z1174,Z3881,Z1174,Z1174⟩,(R (R Z1817 u97 97) u103 103),(R u113 Z2612 113)⟩,⟨⟨Z606,Z3452,Z606,Z606⟩,(R u89 Z1323 89),(R u104 (R Z2077 u103 103) 104),(R u39 Z2793 39)⟩⟩,⟨⟨⟨Z155,(R Z3046 u121 121),Z155,Z155⟩,⟨Z821,Z3656,Z821,Z821⟩,(R u89 Z1491 89),Z2261⟩,⟨⟨(R u6 Z269 6),Z3226,(R u6 Z269 6),(R u6 Z269 6)⟩,⟨Z1018,Z3806,Z1018,Z1018⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z517,Z3328,Z517,Z517⟩,⟨Z1229,Z3910,Z1229,Z1229⟩,(R u104 Z1849 104),Z2643⟩,⟨⟨(R Z640 u9 9),Z3500,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u89 Z1370 89),(R u41 Z2126 41),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2957,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z724,Z3553,Z724,Z724⟩,Z1409,(R u41 Z2181 41)⟩,⟨⟨Z183,Z3094,Z183,Z183⟩,⟨Z923,Z3697,Z923,Z923⟩,(R u94 Z1551 94),Z2366⟩,⟨⟨(R u39 Z320 39),Z3256,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1070,Z3852,Z1070,Z1070⟩,Z1732,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z557,Z3394,Z557,Z557⟩,Z1249,(R (R Z1945 u40 40) u46 46),(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2986,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z761,Z3587,Z761,Z761⟩,Z1432,Z2221⟩,⟨⟨(R u1 Z207 1),Z3121,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z957 u17 17),Z3732,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1572,Z2385⟩,⟨⟨(R u104 Z386 104),Z3299,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u94 Z1132 94),Z3869,(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u39 Z1771 39),Z2575⟩,⟨⟨(R Z586 u16 16),Z3433,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1296 25),(R (R u39 Z2001 39) u40 40),Z2749⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3023 u57 57),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z809,Z3635,Z809,Z809⟩,(R u25 Z1460 25),Z2242⟩,⟨⟨(R u6 Z257 6),(R (R (R Z3184 u30 30) u46 46) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z997,Z3771,Z997,Z997⟩,Z1596,Z2414⟩,⟨⟨(R Z483 u9 9),Z3316,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1187,Z3885,Z1187,Z1187⟩,Z1826,(R u113 Z2616 113)⟩,⟨⟨Z614,Z3460,Z614,Z614⟩,(R u25 Z1343 25),(R u104 (R Z2081 u103 103) 104),(R u39 Z2797 39)⟩⟩,⟨⟨⟨Z159,Z3054,Z159,Z159⟩,⟨Z826,Z3663,Z826,Z826⟩,(R u94 Z1530 94),Z2265⟩,⟨⟨Z300,Z3230,Z300,Z300⟩,⟨(R Z1037 u116 116),Z3822,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u94 Z1636 94),(R u104 Z2469 104)⟩,⟨⟨Z522,Z3337,Z522,Z522⟩,⟨Z1233,Z3916,Z1233,Z1233⟩,Z1871,Z2647⟩,⟨⟨Z647,Z3506,Z647,Z647⟩,(R u89 Z1380 89),(R u105 Z2145 105),(R Z2834 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2861 u40 40) u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z670 u73 73) u109 109),Z3521,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,Z1394,(R u105 Z2150 105)⟩,⟨⟨Z172,Z3066,Z172,Z172⟩,⟨Z894,Z3671,Z894,Z894⟩,(R u94 Z1538 94),Z2270⟩,⟨⟨Z306,(R Z3235 u64 64),Z306,Z306⟩,⟨Z1042,Z3829,Z1042,Z1042⟩,(R u94 Z1648 94),(R u104 Z2478 104)⟩,⟨⟨(R Z535 u9 9),Z3349,(R Z535 u9 9),(R Z535 u9 9)⟩,Z1238,(R u39 Z1885 39),(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2962,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z739,Z3561,Z739,Z739⟩,Z1414,(R u41 Z2186 41)⟩,⟨⟨Z189,(R Z3103 u116 116),Z189,Z189⟩,⟨(R Z934 u81 81),Z3706,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1558,Z2371⟩,⟨⟨Z332,Z3261,Z332,Z332⟩,⟨Z1082,Z3857,Z1082,Z1082⟩,Z1750,(R u49 Z2527 49)⟩,⟨⟨Z565,Z3413,Z565,Z565⟩,(R u25 Z1257 25),(R u39 Z1990 39),(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2995 u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z771,Z3611,Z771,Z771⟩,Z1437,Z2231⟩,⟨⟨(R u65 Z232 65),Z3133,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z969,Z3756,Z969,Z969⟩,Z1582,(R u39 Z2390 39)⟩,⟨⟨(R Z400 u70 70),Z3304,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1167,Z3874,Z1167,Z1167⟩,(R u39 Z1782 39),(R u49 Z2586 49)⟩,⟨⟨(R Z591 u16 16),Z3441,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u89 Z1316 89),(R u104 Z2070 104),Z2754⟩⟩,⟨⟨⟨Z148,Z3033,Z148,Z148⟩,⟨Z814,Z3645,Z814,Z814⟩,(R u94 (R u89 Z1474 89) 94),Z2254⟩,⟨⟨(R u6 Z262 6),(R u94 Z3203 94),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1010 u24 24),Z3784,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1602,(R (R Z2430 u103 103) u109 109)⟩,⟨⟨Z499,Z3321,Z499,Z499⟩,⟨Z1195,Z3898,Z1195,Z1195⟩,Z1838,Z2635⟩,⟨⟨Z620,Z3467,Z620,Z620⟩,(R u25 Z1354 25),(R u105 Z2101 105),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z703 94),Z3528,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1402,Z2169⟩,⟨⟨Z176,(R Z3073 u64 64),Z176,Z176⟩,⟨Z898,Z3679,Z898,Z898⟩,(R u94 Z1542 94),(R u41 Z2287 41)⟩,⟨⟨(R u39 Z310 39),Z3248,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1052,Z3842,Z1052,Z1052⟩,Z1724,(R u49 Z2490 49)⟩,⟨⟨Z544,Z3375,Z544,Z544⟩,Z1242,(R (R (R Z1918 u97 97) u103 103) u109 109),(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2966,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z744,Z3570,Z744,Z744⟩,Z1425,(R u105 Z2200 105)⟩,⟨⟨Z194,Z3108,Z194,Z194⟩,⟨Z943,Z3713,Z943,Z943⟩,Z1562,Z2375⟩,⟨⟨(R Z348 u103 103),Z3292,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1094 u81 81),Z3861,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1757,(R u49 Z2531 49)⟩,⟨⟨Z573,Z3420,Z573,Z573⟩,(R u89 Z1273 89),(R u39 Z1994 39),Z2742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3005,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z775,Z3616,Z775,Z775⟩,Z1441,Z2235⟩,⟨⟨(R u65 Z239 65),(R (R Z3157 u109 109) u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z980,Z3761,Z980,Z980⟩,Z1586,(R u39 Z2397 39)⟩,⟨⟨Z472,Z3308,Z472,Z472⟩,⟨(R Z1171 u24 24),Z3878,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1799,(R u49 Z2590 49)⟩,⟨⟨Z600,Z3447,Z600,Z600⟩,(R u94 (R u89 Z1320 89) 94),(R u104 Z2074 104),(R u39 Z2790 39)⟩⟩,⟨⟨⟨Z152,Z3043,Z152,Z152⟩,⟨Z818,Z3652,Z818,Z818⟩,(R u89 Z1485 89),Z2258⟩,⟨⟨(R u6 Z266 6),Z3223,(R u6 Z266 6),(R u6 Z266 6)⟩,⟨(R Z1014 u24 24),Z3794,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨⟨(R Z509 u73 73),Z3325,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1199,Z3904,Z1199,Z1199⟩,(R Z1843 u40 40),Z2640⟩,⟨⟨Z633,Z3495,Z633,Z633⟩,Z1366,(R u41 Z2120 41),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u104 Z2886 104),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u94 Z713 94),Z3540,(R u94 Z713 94),(R u94 Z713 94)⟩,Z1406,(R u41 Z2173 41)⟩,⟨⟨Z180,(R Z3077 u64 64),Z180,Z180⟩,⟨Z920,Z3684,Z920,Z920⟩,(R u94 Z1546 94),(R u41 Z2294 41)⟩,⟨⟨Z317,Z3253,Z317,Z317⟩,⟨(R Z1065 u17 17),Z3848,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1728,(R u113 Z2506 113)⟩,⟨⟨Z548,Z3388,Z548,Z548⟩,Z1246,(R u6 Z1931 6),(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2983,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z748 u16 16),Z3581,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1429,(R u105 Z2210 105)⟩,⟨⟨(R u6 (R u1 Z201 1) 6),Z3115,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨Z953,Z3726,Z953,Z953⟩,Z1569,(R Z2379 u109 109)⟩,⟨⟨(R u6 Z354 6),Z3296,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R (R Z1117 u24 24) u30 30),Z3866,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R Z1763 u97 97),(R u113 Z2557 113)⟩,⟨⟨Z580,Z3428,Z580,Z580⟩,(R u25 Z1290 25),(R (R u39 Z1998 39) u40 40),Z2746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3016,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z806,Z3620,Z806,Z806⟩,Z1447,Z2239⟩,⟨⟨(R u6 Z251 6),(R (R Z3180 u30 30) u64 64),(R u6 Z251 6),(R u6 Z251 6)⟩,⟨Z989,Z3765,Z989,Z989⟩,Z1593,Z2401⟩,⟨⟨Z478,Z3312,Z478,Z478⟩,⟨Z1180,Z3882,Z1180,Z1180⟩,Z1818,(R u113 Z2613 113)⟩,⟨⟨Z608,Z3455,Z608,Z608⟩,(R u89 Z1324 89),(R u104 (R Z2078 u103 103) 104),Z2794⟩⟩,⟨⟨⟨Z156,(R Z3049 u121 121),Z156,Z156⟩,⟨Z822,Z3658,Z822,Z822⟩,(R u89 Z1492 89),Z2262⟩,⟨⟨(R u6 Z270 6),Z3227,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨Z1023,Z3810,Z1023,Z1023⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z518,Z3331,Z518,Z518⟩,⟨Z1230,Z3911,Z1230,Z1230⟩,(R u104 Z1851 104),Z2644⟩,⟨⟨(R Z643 u9 9),Z3501,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1371 89),(R u41 Z2127 41),Z2822⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2958,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z735,Z3555,Z735,Z735⟩,Z1410,(R u41 Z2182 41)⟩,⟨⟨Z184,(R Z3099 u116 116),Z184,Z184⟩,⟨Z924,Z3699,Z924,Z924⟩,Z1553,Z2367⟩,⟨⟨Z321,Z3257,Z321,Z321⟩,⟨Z1071,Z3853,Z1071,Z1071⟩,(R Z1735 u33 33),Z2522⟩,⟨⟨Z558,Z3395,Z558,Z558⟩,Z1250,(R u104 Z1951 104),(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2987,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z762,Z3591,Z762,Z762⟩,Z1433,Z2223⟩,⟨⟨(R u1 Z211 1),Z3125,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z960 u17 17),Z3733,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1573,Z2386⟩,⟨⟨(R u104 Z388 104),Z3300,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R (R Z1144 u70 70) u118 118),Z3870,(R (R Z1144 u70 70) u118 118),(R (R Z1144 u70 70) u118 118)⟩,(R u39 Z1772 39),(R u49 Z2576 49)⟩,⟨⟨(R Z587 u16 16),Z3434,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1297 25),(R (R u39 Z2002 39) u40 40),Z2750⟩⟩,⟨⟨⟨Z139,(R Z3025 u57 57),Z139,Z139⟩,⟨Z810,Z3637,Z810,Z810⟩,(R u25 Z1464 25),Z2243⟩,⟨⟨(R u6 Z258 6),Z3187,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z999,Z3773,Z999,Z999⟩,Z1597,Z2415⟩,⟨⟨(R Z484 u9 9),Z3317,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1189,Z3886,Z1189,Z1189⟩,Z1827,(R u113 Z2617 113)⟩,⟨⟨Z615,Z3462,Z615,Z615⟩,(R u25 Z1344 25),(R u41 Z2085 41),(R u39 Z2801 39)⟩⟩,⟨⟨⟨Z160,Z3055,Z160,Z160⟩,⟨Z827,Z3665,Z827,Z827⟩,(R u94 Z1534 94),Z2266⟩,⟨⟨Z302,Z3231,Z302,Z302⟩,⟨(R Z1038 u116 116),Z3823,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1641,(R u104 Z2472 104)⟩,⟨⟨Z529,Z3339,Z529,Z529⟩,Z1234,(R u39 Z1873 39),Z2648⟩,⟨⟨Z652,Z3510,Z652,Z652⟩,(R u89 Z1381 89),(R u105 Z2146 105),(R Z2836 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z2862 u24 24) u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z671,Z3522,Z671,Z671⟩,Z1399,(R u105 Z2151 105)⟩,⟨⟨Z173,Z3067,Z173,Z173⟩,⟨Z895,Z3672,Z895,Z895⟩,(R u94 Z1539 94),Z2271⟩,⟨⟨(R u39 Z307 39),(R Z3236 u64 64),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1044,Z3830,Z1044,Z1044⟩,Z1657,(R u104 Z2479 104)⟩,⟨⟨(R Z536 u9 9),Z3351,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1239,(R u39 Z1886 39),(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2963,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z740,Z3564,Z740,Z740⟩,Z1415,Z2195⟩,⟨⟨Z190,(R Z3104 u116 116),Z190,Z190⟩,⟨Z936,Z3708,Z936,Z936⟩,Z1559,Z2372⟩,⟨⟨Z334,Z3262,Z334,Z334⟩,⟨Z1083,Z3858,Z1083,Z1083⟩,Z1751,(R u49 Z2528 49)⟩,⟨⟨Z567,Z3415,Z567,Z567⟩,(R u25 Z1261 25),(R u39 Z1991 39),Z2736⟩⟩,⟨⟨⟨Z113,(R Z2997 u121 121),Z113,Z113⟩,⟨Z772,Z3613,Z772,Z772⟩,Z1438,Z2232⟩,⟨⟨(R u65 Z233 65),Z3135,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z970,Z3758,Z970,Z970⟩,Z1583,(R u39 Z2391 39)⟩,⟨⟨Z459,Z3305,Z459,Z459⟩,⟨Z1168,Z3875,Z1168,Z1168⟩,(R u39 Z1783 39),(R u49 Z2587 49)⟩,⟨⟨Z593,Z3443,Z593,Z593⟩,(R u89 Z1317 89),(R u104 Z2071 104),Z2759⟩⟩,⟨⟨⟨Z149,Z3034,Z149,Z149⟩,⟨Z815,Z3647,Z815,Z815⟩,(R u94 (R u89 Z1478 89) 94),Z2255⟩,⟨⟨(R u6 Z263 6),(R Z3205 u118 118),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1011 u24 24),Z3787,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1605,(R (R Z2434 u103 103) u109 109)⟩,⟨⟨Z500,Z3322,Z500,Z500⟩,⟨Z1196,Z3901,Z1196,Z1196⟩,(R Z1839 u40 40),Z2636⟩,⟨⟨Z621,Z3488,Z621,Z621⟩,(R u25 Z1355 25),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),(R u39 Z2806 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2866 u24 24) u40 40) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z704,Z3534,Z704,Z704⟩,Z1403,Z2170⟩,⟨⟨Z177,(R Z3074 u64 64),Z177,Z177⟩,⟨(R Z906 u17 17),Z3680,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u94 Z1543 94),(R u41 Z2288 41)⟩,⟨⟨Z314,Z3249,Z314,Z314⟩,⟨Z1056,Z3843,Z1056,Z1056⟩,Z1725,(R u49 Z2491 49)⟩,⟨⟨Z545,Z3378,Z545,Z545⟩,Z1243,(R (R (R Z1923 u97 97) u103 103) u109 109),(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z2968 u57 57),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z745 u16 16),Z3572,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1426,(R u105 Z2207 105)⟩,⟨⟨(R u6 (R u1 Z195 1) 6),Z3109,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z944,Z3715,Z944,Z944⟩,Z1563,(R Z2376 u109 109)⟩,⟨⟨(R Z349 u103 103),Z3293,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1095,Z3862,Z1095,Z1095⟩,(R Z1760 u97 97),(R u49 Z2532 49)⟩,⟨⟨Z574,Z3422,Z574,Z574⟩,(R u89 Z1277 89),(R u39 Z1995 39),Z2743⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3006,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z776,Z3617,Z776,Z776⟩,Z1442,Z2236⟩,⟨⟨(R Z244 u70 70),Z3158,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z985 u81 81),Z3762,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1587,Z2398⟩,⟨⟨Z473,Z3309,Z473,Z473⟩,⟨(R Z1172 u24 24),Z3879,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R Z1813 u97 97) u103 103),(R u49 Z2591 49)⟩,⟨⟨Z601,Z3449,Z601,Z601⟩,(R u94 (R u89 Z1321 89) 94),(R u104 Z2075 104),Z2791⟩⟩,⟨⟨⟨Z153,Z3044,Z153,Z153⟩,⟨Z819,Z3653,Z819,Z819⟩,(R u89 Z1486 89),Z2259⟩,⟨⟨(R u6 Z267 6),Z3224,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R Z1015 u24 24),Z3801,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨⟨(R Z510 u73 73),Z3326,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1200,Z3907,Z1200,Z1200⟩,(R Z1844 u40 40),Z2641⟩,⟨⟨Z634,Z3496,Z634,Z634⟩,(R u89 Z1368 89),(R u41 Z2121 41),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z2888 u116 116) u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z716 94),Z3542,(R u94 Z716 94),(R u94 Z716 94)⟩,Z1407,(R u41 Z2174 41)⟩,⟨⟨Z181,(R Z3078 u64 64),Z181,Z181⟩,⟨Z921,Z3686,Z921,Z921⟩,(R u94 Z1548 94),(R u41 Z2295 41)⟩,⟨⟨(R u39 Z318 39),Z3254,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1067 u17 17),Z3849,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1729,(R u113 Z2507 113)⟩,⟨⟨Z555,Z3392,Z555,Z555⟩,Z1247,(R u6 Z1934 6),Z2705⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z749 u16 16),Z3582,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1430,(R u105 Z2211 105)⟩,⟨⟨(R u1 Z205 1),Z3119,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z955,Z3729,Z955,Z955⟩,Z1570,Z2382⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3297,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u94 Z1123 94),Z3867,(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z1765,(R u113 Z2558 113)⟩,⟨⟨Z581,Z3430,Z581,Z581⟩,(R u25 Z1291 25),(R (R u39 Z1999 39) u40 40),Z2747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3018,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z807,Z3632,Z807,Z807⟩,(R u25 Z1458 25),Z2240⟩,⟨⟨(R u6 Z255 6),(R (R (R Z3181 u30 30) u46 46) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z991,Z3767,Z991,Z991⟩,Z1594,(R u39 Z2402 39)⟩,⟨⟨(R Z480 u9 9),Z3313,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1185,Z3883,Z1185,Z1185⟩,Z1820,(R u113 Z2614 113)⟩,⟨⟨Z612,Z3456,Z612,Z612⟩,Z1341,(R u104 (R Z2079 u103 103) 104),(R u39 Z2795 39)⟩⟩,⟨⟨⟨Z157,(R Z3051 u121 121),Z157,Z157⟩,⟨Z823,Z3660,Z823,Z823⟩,(R u94 Z1528 94),Z2263⟩,⟨⟨(R u6 Z272 6),Z3228,(R u6 Z272 6),(R u6 Z272 6)⟩,⟨Z1029,Z3813,Z1029,Z1029⟩,(R u94 Z1634 94),Z2464⟩,⟨⟨Z519,Z3333,Z519,Z519⟩,⟨Z1231,Z3914,Z1231,Z1231⟩,(R u104 Z1855 104),Z2645⟩,⟨⟨(R Z644 u9 9),Z3503,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1378 89),(R Z2143 u46 46),Z2828⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2959,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z736,Z3557,Z736,Z736⟩,Z1411,(R u41 Z2183 41)⟩,⟨⟨Z185,(R Z3100 u116 116),Z185,Z185⟩,⟨Z925,Z3701,Z925,Z925⟩,Z1555,Z2368⟩,⟨⟨Z328,Z3258,Z328,Z328⟩,⟨Z1072,Z3854,Z1072,Z1072⟩,(R Z1736 u33 33),(R u49 Z2523 49)⟩,⟨⟨(R Z560 u73 73),Z3397,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1251,(R (R Z1975 u70 70) u118 118),(R u113 Z2724 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2988,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z763,Z3595,Z763,Z763⟩,Z1434,Z2228⟩,⟨⟨(R u1 Z212 1),(R Z3127 u57 57),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z962 u17 17),Z3735,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1575,(R u39 Z2387 39)⟩,⟨⟨(R u104 Z389 104),Z3301,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1148,Z3871,Z1148,Z1148⟩,Z1773,(R u49 Z2577 49)⟩,⟨⟨(R Z588 u16 16),Z3436,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u25 Z1298 25),(R u104 Z2067 104),Z2751⟩⟩,⟨⟨⟨Z141,Z3030,Z141,Z141⟩,⟨Z811,Z3639,Z811,Z811⟩,(R u25 Z1465 25),Z2245⟩,⟨⟨(R u6 Z259 6),(R u94 Z3191 94),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1003,Z3774,Z1003,Z1003⟩,Z1598,Z2418⟩,⟨⟨Z496,Z3318,Z496,Z496⟩,⟨Z1190,Z3893,Z1190,Z1190⟩,Z1828,(R Z2626 u116 116)⟩,⟨⟨Z616,Z3463,Z616,Z616⟩,(R u25 Z1345 25),(R u41 Z2086 41),Z2802⟩⟩,⟨⟨⟨Z161,Z3056,Z161,Z161⟩,⟨Z828,Z3666,Z828,Z828⟩,(R u94 Z1535 94),Z2267⟩,⟨⟨Z303,(R Z3232 u64 64),Z303,Z303⟩,⟨(R Z1039 u116 116),Z3826,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u94 Z1644 94),Z2473⟩,⟨⟨Z530,Z3340,Z530,Z530⟩,Z1235,(R u39 Z1874 39),Z2652⟩,⟨⟨Z658,Z3512,Z658,Z658⟩,(R u89 Z1382 89),(R u105 Z2147 105),(R Z2839 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z2863 u24 24) u40 40),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u6 Z676 6),Z3524,(R u6 Z676 6),(R u6 Z676 6)⟩,Z1400,(R u105 Z2152 105)⟩,⟨⟨Z174,Z3068,Z174,Z174⟩,⟨Z896,Z3674,Z896,Z896⟩,(R u94 Z1540 94),Z2272⟩,⟨⟨Z308,Z3242,Z308,Z308⟩,⟨Z1045,Z3831,Z1045,Z1045⟩,Z1712,(R u104 Z2481 104)⟩,⟨⟨(R Z538 u9 9),Z3355,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1240,(R Z1896 u33 33),(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2964,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z741,Z3568,Z741,Z741⟩,Z1417,(R u105 Z2197 105)⟩,⟨⟨Z192,Z3105,Z192,Z192⟩,⟨Z941,Z3710,Z941,Z941⟩,Z1560,Z2373⟩,⟨⟨Z340,Z3263,Z340,Z340⟩,⟨Z1084,Z3859,Z1084,Z1084⟩,Z1752,(R u49 Z2529 49)⟩,⟨⟨Z568,Z3417,Z568,Z568⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u39 Z1992 39),Z2737⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2999,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z773,Z3614,Z773,Z773⟩,Z1439,Z2233⟩,⟨⟨(R u65 Z237 65),Z3146,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z971,Z3759,Z971,Z971⟩,Z1584,Z2392⟩,⟨⟨Z470,Z3306,Z470,Z470⟩,⟨(R Z1169 u24 24),Z3876,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u39 Z1784 39),(R u49 Z2588 49)⟩,⟨⟨Z594,Z3445,Z594,Z594⟩,(R u89 Z1318 89),(R u104 Z2072 104),Z2787⟩⟩,⟨⟨⟨Z150,Z3035,Z150,Z150⟩,⟨Z816,Z3649,Z816,Z816⟩,(R u94 (R u89 Z1479 89) 94),Z2256⟩,⟨⟨(R u6 Z264 6),Z3211,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R Z1012 u24 24),Z3789,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1606,Z2435⟩,⟨⟨Z501,Z3323,Z501,Z501⟩,⟨Z1197,Z3902,Z1197,Z1197⟩,(R Z1840 u40 40),Z2638⟩,⟨⟨Z622,Z3489,Z622,Z622⟩,(R u25 Z1356 25),Z2117,(R u39 Z2807 39)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u104 Z2874 104),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u94 Z707 94),Z3536,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1404,(R u41 Z2171 41)⟩,⟨⟨Z178,(R Z3075 u64 64),Z178,Z178⟩,⟨(R Z907 u17 17),Z3682,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u94 Z1544 94),(R u41 Z2289 41)⟩,⟨⟨(R u39 Z315 39),Z3250,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1057,Z3845,Z1057,Z1057⟩,Z1726,(R u49 Z2495 49)⟩,⟨⟨Z546,Z3380,Z546,Z546⟩,Z1244,Z1924,(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z88,(R Z2970 u57 57),Z88,Z88⟩,⟨(R Z746 u16 16),Z3575,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1427,(R u105 Z2208 105)⟩,⟨⟨(R u6 (R u1 Z199 1) 6),Z3113,(R u6 (R u1 Z199 1) 6),(R u6 (R u1 Z199 1) 6)⟩,⟨Z945,Z3716,Z945,Z945⟩,Z1567,(R Z2377 u109 109)⟩,⟨⟨(R Z352 u103 103),Z3294,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u6 Z1105 6),Z3863,(R u6 Z1105 6),(R u6 Z1105 6)⟩,(R Z1761 u97 97),Z2548⟩,⟨⟨Z575,Z3424,Z575,Z575⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u39 Z1996 39),Z2744⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3007,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z804,Z3618,Z804,Z804⟩,Z1443,Z2237⟩,⟨⟨(R u6 Z249 6),Z3163,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨(R Z986 u81 81),Z3763,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1588,(R u39 Z2399 39)⟩,⟨⟨Z474,Z3310,Z474,Z474⟩,⟨(R Z1173 u24 24),Z3880,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (R Z1814 u97 97) u103 103),Z2600⟩,⟨⟨Z603,Z3451,Z603,Z603⟩,(R u89 Z1322 89),(R u104 Z2076 104),Z2792⟩⟩,⟨⟨⟨Z154,Z3045,Z154,Z154⟩,⟨Z820,Z3654,Z820,Z820⟩,(R u89 Z1490 89),Z2260⟩,⟨⟨(R u6 Z268 6),Z3225,(R u6 Z268 6),(R u6 Z268 6)⟩,⟨Z1017,Z3803,Z1017,Z1017⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z512,Z3327,Z512,Z512⟩,⟨Z1228,Z3908,Z1228,Z1228⟩,(R u104 Z1845 104),Z2642⟩,⟨⟨(R Z639 u9 9),Z3498,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u89 Z1369 89),(R u41 Z2125 41),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2946,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z719 u70 70),Z3543,(R Z719 u70 70),(R Z719 u70 70)⟩,Z1408,Z2177⟩,⟨⟨Z182,Z3082,Z182,Z182⟩,⟨Z922,Z3688,Z922,Z922⟩,(R u94 Z1549 94),(R Z2300 u46 46)⟩,⟨⟨(R u39 Z319 39),Z3255,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R Z1068 u17 17),Z3850,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1731,(R u113 Z2511 113)⟩,⟨⟨Z556,Z3393,Z556,Z556⟩,Z1248,(R u6 Z1943 6),(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2985,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z750,Z3586,Z750,Z750⟩,Z1431,(R u105 Z2212 105)⟩,⟨⟨(R u1 Z206 1),Z3120,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z956,Z3730,Z956,Z956⟩,Z1571,(R u39 Z2384 39)⟩,⟨⟨Z385,Z3298,Z385,Z385⟩,⟨(R u94 Z1126 94),Z3868,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R u39 Z1770 39),(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z585,Z3432,Z585,Z585⟩,(R u25 Z1292 25),(R (R u39 Z2000 39) u40 40),Z2748⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3021 u57 57),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z808,Z3633,Z808,Z808⟩,(R u25 Z1459 25),Z2241⟩,⟨⟨(R u6 Z256 6),(R (R (R Z3182 u30 30) u46 46) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z992,Z3769,Z992,Z992⟩,Z1595,Z2405⟩,⟨⟨(R Z481 u9 9),Z3314,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1186,Z3884,Z1186,Z1186⟩,Z1822,(R u113 Z2615 113)⟩,⟨⟨Z613,Z3458,Z613,Z613⟩,(R u25 Z1342 25),(R u104 (R Z2080 u103 103) 104),Z2796⟩⟩,⟨⟨⟨Z158,Z3052,Z158,Z158⟩,⟨Z825,Z3661,Z825,Z825⟩,(R u94 Z1529 94),Z2264⟩,⟨⟨(R u6 Z273 6),Z3229,(R u6 Z273 6),(R u6 Z273 6)⟩,⟨Z1036,Z3814,Z1036,Z1036⟩,(R u94 Z1635 94),(R u104 Z2466 104)⟩,⟨⟨Z521,Z3335,Z521,Z521⟩,⟨Z1232,Z3915,Z1232,Z1232⟩,(R Z1868 u116 116),Z2646⟩,⟨⟨Z646,Z3505,Z646,Z646⟩,(R u89 Z1379 89),(R u105 Z2144 105),Z2831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2960,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z737,Z3559,Z737,Z737⟩,Z1412,(R u41 Z2184 41)⟩,⟨⟨Z186,Z3101,Z186,Z186⟩,⟨Z928,Z3703,Z928,Z928⟩,Z1556,Z2369⟩,⟨⟨Z329,Z3259,Z329,Z329⟩,⟨Z1076,Z3855,Z1076,Z1076⟩,(R Z1737 u33 33),(R u49 Z2524 49)⟩,⟨⟨(R Z562 u73 73),Z3399,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1253,(R u39 Z1988 39),(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2991,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z766,Z3608,Z766,Z766⟩,Z1435,Z2229⟩,⟨⟨(R u1 Z213 1),(R Z3130 u57 57),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z967,Z3738,Z967,Z967⟩,Z1579,Z2388⟩,⟨⟨(R u104 Z397 104),Z3302,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1159,Z3872,Z1159,Z1159⟩,Z1774,(R u49 Z2578 49)⟩,⟨⟨Z589,Z3437,Z589,Z589⟩,(R Z1314 u30 30),(R u104 Z2068 104),Z2752⟩⟩,⟨⟨⟨Z146,Z3031,Z146,Z146⟩,⟨Z812,Z3641,Z812,Z812⟩,(R u25 Z1466 25),Z2246⟩,⟨⟨(R u6 Z260 6),(R u94 Z3194 94),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1004,Z3776,Z1004,Z1004⟩,Z1599,Z2427⟩,⟨⟨Z497,Z3319,Z497,Z497⟩,⟨Z1192,Z3896,Z1192,Z1192⟩,Z1832,Z2633⟩,⟨⟨Z617,Z3464,Z617,Z617⟩,(R u25 Z1352 25),(R u41 Z2090 41),(R u39 Z2803 39)⟩⟩,⟨⟨⟨Z162,Z3060,Z162,Z162⟩,⟨Z829,Z3668,Z829,Z829⟩,(R u94 Z1536 94),Z2268⟩,⟨⟨(R u39 Z304 39),(R Z3233 u64 64),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R Z1040 u116 116),Z3827,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u94 Z1645 94),(R u104 Z2475 104)⟩,⟨⟨Z531,Z3341,Z531,Z531⟩,Z1236,(R u39 Z1875 39),Z2681⟩,⟨⟨(R (R Z666 u73 73) u109 109),Z3514,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u89 Z1383 89),(R u105 Z2148 105),Z2840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p697822 ok697822)
