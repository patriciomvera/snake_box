import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 59930564993069) (lf 57349) (lf 57349)) (node (lf 102814874558603) (lf 3391773) (lf 102814874558603) (lf 102814874558603)) (lf 66524279021593) (lf 16443416773)) (node (node (lf 1138699) (lf 1153054011731607728) (lf 1138699) (lf 1138699)) (node (lf 55528088969221) (lf 3260743) (lf 55528088969221) (lf 55528088969221)) (lf 55530505183301) (lf 9150562459341049888920)) (node (node (lf 17043571204103) (lf 140204713140411) (lf 17043571204103) (lf 17043571204103)) (node (lf 10994736881380184383498) (lf 3244397) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 50032947060747) (lf 69825498701911)) (node (node (lf 86321931657349) (lf 141304224686305) (lf 86321931657349) (lf 86321931657349)) (lf 1080961229026328744) (lf 114912858300559) (lf 1876133))) (node (node (node (lf 9463472261) (lf 69826572574823) (lf 9463472261) (lf 9463472261)) (node (lf 10478164980977407000588) (lf 3375401) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8254873627) (lf 14967054551)) (node (node (lf 13624270987) (lf 139104664330421) (lf 13624270987) (lf 13624270987)) (node (lf 25841275035655) (lf 3359055) (lf 25841275035655) (lf 25841275035655)) (lf 1630279) (lf 16846135515)) (node (node (lf 87420906365063) (lf 8389501021) (lf 87420906365063) (lf 87420906365063)) (node (lf 59926403915789) (lf 3277173) (lf 59926403915789) (lf 59926403915789)) (lf 1679437) (lf 123710025162959)) (node (node (lf 30238247673863) (lf 3326211) (lf 30238247673863) (lf 30238247673863)) (lf 434197) (lf 123709085573325) (lf 16040911047))) (node (node (node (lf 4765048839) (lf 132507192090831) (lf 4765048839) (lf 4765048839)) (node (lf 10551960982613777399830) (lf 3162419) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1024045) (lf 48934106505241)) (node (node (lf 42334217707533) (lf 140204310323383) (lf 42334217707533) (lf 42334217707533)) (node (lf 1035927981531660455) (lf 3227993) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 127007486173319) (lf 68725987057749)) (node (node (lf 7600842271574514024582) (lf 14093884496544902529086) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11142112669538808283150) (lf 3219847) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 114912724082885) (lf 53332690051161)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (lf 7986421815) (lf 123709085524113) (lf 16712081609))) (node (node (node (lf 110511187370119) (lf 9372026984762366017710) (lf 110511187370119) (lf 110511187370119)) (node (lf 15100797073) (lf 3244351) (lf 15100797073) (lf 15100797073)) (lf 69823216672815) (lf 123709622509721)) (node (node (lf 95118293082253) (lf 16712130745) (lf 95118293082253) (lf 95118293082253)) (node (lf 11342766217) (lf 3408225) (lf 11342766217) (lf 11342766217)) (lf 119311039013063) (lf 123709890928797)) (node (node (lf 11879456905) (lf 140204578824383) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 1294366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 61029271330891) (lf 876647)) (node (node (lf 14563877001) (lf 3162391) (lf 14563877001) (lf 14563877001)) (lf 1515577) (lf 6241853525) (lf 7449960523)))) (node (node (node (node (lf 1106053) (lf 68727060930637) (lf 1106053) (lf 1106053)) (node (lf 981886983818403978) (lf 3473695) (lf 981886983818403978) (lf 981886983818403978)) (lf 136901614297241) (lf 1761367)) (node (node (lf 5033271307) (lf 68727597867061) (lf 5033271307) (lf 5033271307)) (node (lf 99517413531813) (lf 3408201) (lf 99517413531813) (lf 99517413531813)) (lf 11953940565911115702276) (lf 6241869899)) (node (node (lf 43432789811215) (lf 140204578791643) (lf 43432789811215) (lf 43432789811215)) (node (lf 129205167038635) (lf 3260783) (lf 129205167038635) (lf 129205167038635)) (lf 12175328519691929477130) (lf 69825498701855)) (node (node (lf 117108257235077) (lf 1157564758855909600) (lf 117108257235077) (lf 117108257235077)) (lf 483381) (lf 113813078204559) (lf 1892455))) (node (node (node (lf 11074117765) (lf 69826572574767) (lf 11074117765) (lf 11074117765)) (node (lf 14832345229) (lf 3522857) (lf 14832345229) (lf 14832345229)) (lf 12550758555) (lf 14967038151)) (node (node (lf 7453250302387237781643) (lf 69827109511271) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239724199943) (lf 3490127) (lf 30239724199943) (lf 30239724199943)) (lf 47833655336967) (lf 14967070875)) (node (node (lf 113810124972175) (lf 139105067245789) (lf 113810124972175) (lf 113810124972175)) (node (lf 95119232770189) (lf 3228023) (lf 95119232770189) (lf 95119232770189)) (lf 51132458688525) (lf 123710025097375)) (node (node (lf 47830836371463) (lf 3424517) (lf 47830836371463) (lf 47830836371463)) (lf 7852171285) (lf 132505178595529) (lf 16712081639))) (node (node (node (lf 11208302727) (lf 132507192058031) (lf 11208302727) (lf 11208302727)) (node (lf 12819095707) (lf 3309875) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 53332287332377)) (node (node (lf 81000834017446539126980612) (lf 2039929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1333096278779019300) (lf 3440987) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 1035945575865442438) (lf 68725987057693)) (node (node (lf 149534722342924) (lf 115457101795695841518534718) (lf 149534722342924) (lf 149534722342924)) (node (lf 11142328850567594819598) (lf 3342715) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 121509793849485) (lf 193520556818524)) (node (node (lf 1261038683667218452) (lf 3375377) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 3691307031) (lf 8265082710607389065360) (lf 1117024664420122824))) (node (node (node (lf 110510650499205) (lf 202317723713644) (lf 110510650499205) (lf 110510650499205)) (node (lf 15100747921) (lf 3375425) (lf 15100747921) (lf 15100747921)) (lf 140200551866543) (lf 123709622493385)) (node (node (lf 112710479093893) (lf 16712114361) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416524453) (lf 3514795) (lf 12416524453) (lf 12416524453)) (lf 13490512009) (lf 139103053717709)) (node (node (lf 1220629) (lf 9445881521099733975230) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 1638472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 52232104501263) (lf 1925351)) (node (node (lf 32437673631771) (lf 3293463) (lf 32437673631771) (lf 32437673631771)) (lf 31339772715033) (lf 7852499029) (lf 7181262891)))) (node (node (node (node (lf 1089541) (lf 59930162339885) (lf 1089541) (lf 1089541)) (node (lf 1946378261) (lf 3260709) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 5973401623)) (node (node (lf 5033517067) (lf 13724918087123332661300) (lf 5033517067) (lf 5033517067)) (node (lf 99517413499013) (lf 3539273) (lf 99517413499013) (lf 99517413499013)) (lf 117111478853765) (lf 8255168603)) (node (node (lf 25840603750407) (lf 1135045110511911098) (lf 25840603750407) (lf 25840603750407)) (node (lf 1053944578930204810) (lf 3408241) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 113813212455051) (lf 69825364418639)) (node (node (lf 810733705035423876) (lf 3195139) (lf 810733705035423876) (lf 810733705035423876)) (lf 1532085) (lf 131406606491847) (lf 7986798663))) (node (node (node (lf 13221798021) (lf 61030076637231) (lf 13221798021) (lf 13221798021)) (node (lf 52228882915351) (lf 3309867) (lf 52228882915351) (lf 52228882915351)) (lf 483373) (lf 14430036119)) (node (node (lf 42332338626571) (lf 69826975031351) (lf 42332338626571) (lf 42332338626571)) (node (lf 10847144912193109417990) (lf 3227987) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 118211393167559) (lf 9224371956933029609626)) (node (node (lf 113811198697611) (lf 139105000128732) (lf 113811198697611) (lf 113811198697611)) (node (lf 96768634470540) (lf 3342711) (lf 96768634470540) (lf 96768634470540)) (lf 59928551661581) (lf 140202699612319)) (node (node (lf 87421443301511) (lf 3547567) (lf 87421443301511) (lf 87421443301511)) (lf 12148056213) (lf 132505178595473) (lf 16711999657))) (node (node (node (lf 13355835527) (lf 140203773485263) (lf 13355835527) (lf 13355835527)) (node (lf 12819095695) (lf 3211577) (lf 12819095695) (lf 12819095695)) (lf 4228309039) (lf 66526963769417)) (node (node (lf 95117487743115) (lf 13872496543863466033208) (lf 95117487743115) (lf 95117487743115)) (node (lf 162731479343142) (lf 3277149) (lf 162731479343142) (lf 162731479343142)) (lf 1477229061188665412) (lf 123709890977997)) (node (node (lf 9731956877) (lf 141304358985919) (lf 9731956877) (lf 9731956877)) (node (lf 131403519221931) (lf 3359103) (lf 131403519221931) (lf 131403519221931)) (lf 990906280989769924) (lf 15101321425)) (node (node (lf 1261056277933662230) (lf 3490065) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 12819308727) (lf 745557) (lf 1117024664419893416))) (node (node (node (lf 92919001391241) (lf 24696987758) (lf 92919001391241) (lf 92919001391241)) (node (lf 123155906789520) (lf 3506497) (lf 123155906789520) (lf 123155906789520)) (lf 140200551833759) (lf 119311307448473)) (node (node (lf 7526974222789667537028) (lf 69827377979483) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6789194545579406164104) (lf 3228003) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13490495625) (lf 9298167940976811344076)) (node (node (lf 29138736029701) (lf 141304359002361) (lf 29138736029701) (lf 29138736029701)) (node (lf 97318524493969) (lf 1966192) (lf 97318524493969) (lf 97318524493969)) (lf 12322848423038629232654) (lf 7315693637)) (node (node (lf 50031738740763) (lf 3490073) (lf 50031738740763) (lf 50031738740763)) (lf 3825639449) (lf 7852433429) (lf 16846250187)))) (node (node (node (node (lf 2483200005) (lf 1957999) (lf 2483200005) (lf 2483200005)) (node (lf 1946329101) (lf 3211559) (lf 1946329101) (lf 1946329101)) (lf 483355) (lf 7986667591)) (node (node (lf 11476770955) (lf 139104933028021) (lf 11476770955) (lf 11476770955)) (node (lf 1026919682362613892) (lf 3342667) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 125907840311429) (lf 8255135771)) (node (node (lf 81605370723245044522893318) (lf 8389615725) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3020251149) (lf 3506545) (lf 3020251149) (lf 3020251149)) (lf 129207314800843) (lf 105785658223678075989245982)) (node (node (lf 1237015) (lf 3260675) (lf 1237015) (lf 1237015)) (lf 466997) (lf 8781650092566125297806) (lf 2023655))) (node (node (node (lf 2617368583) (lf 69826438094895) (lf 2617368583) (lf 2617368583)) (node (lf 52231030431767) (lf 3440943) (lf 52231030431767) (lf 52231030431767)) (lf 434221) (lf 53332287348809)) (node (node (lf 24740152582149) (lf 140204444672215) (lf 24740152582149) (lf 24740152582149)) (node (lf 100616656707719) (lf 3391829) (lf 100616656707719) (lf 100616656707719)) (lf 118210990497927) (lf 53332555816989)) (node (node (lf 113811198828687) (lf 69826975227967) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770711055) (lf 3506553) (lf 34637770711055) (lf 34637770711055)) (lf 12249124496039062568972) (lf 140202699514015)) (node (node (lf 118209782161559) (lf 3391755) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 132506252353741) (lf 16175112361))) (node (node (node (lf 84122371432583) (lf 140203773452463) (lf 84122371432583) (lf 84122371432583)) (node (lf 10671595665) (lf 3244349) (lf 10671595665) (lf 10671595665)) (lf 8523341871) (lf 103972048137830297584173080)) (node (node (lf 112711552835723) (lf 16712130805) (lf 112711552835723) (lf 112711552835723)) (node (lf 92919941079177) (lf 3293535) (lf 92919941079177) (lf 92919941079177)) (lf 180325813133380) (lf 121510733389981)) (node (node (lf 14026940559) (lf 141304358756543) (lf 14026940559) (lf 14026940559)) (node (lf 96218744414351) (lf 3539327) (lf 96218744414351) (lf 96218744414351)) (lf 990904631520952460) (lf 17248821457)) (node (node (lf 10268876937) (lf 3227925) (lf 10268876937) (lf 10268876937)) (lf 16577454263) (lf 1794261) (lf 8255283307))) (node (node (node (lf 6198790635083801870468) (lf 16175194289) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741763391493) (lf 3260741) (lf 24741763391493) (lf 24741763391493)) (lf 516153) (lf 136904298930329)) (node (node (lf 1171471) (lf 13946297033705294348346) (lf 1171471) (lf 1171471)) (node (lf 58827026571307) (lf 3391845) (lf 58827026571307) (lf 58827026571307)) (lf 50033081294923) (lf 53332690034767)) (node (node (lf 10182981046451145187332) (lf 141304358969569) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 132503030833321) (lf 100949364644899552838074382) (lf 6778560549)) (node (node (lf 10404369013426501148682) (lf 3244315) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 66524279119897) (lf 16443449557) (lf 68727060930667))))) (node (node (node (node (node (lf 90117) (lf 68727060930661) (lf 90117) (lf 90117)) (node (lf 120407060603019) (lf 3359007) (lf 120407060603019) (lf 120407060603019)) (lf 94300641405253634983526424) (lf 14295802005)) (node (node (lf 1006739467) (lf 2007157) (lf 1006739467) (lf 1006739467)) (node (lf 55528894275589) (lf 3293511) (lf 55528894275589) (lf 55528894275589)) (lf 42336097181701) (lf 9150593986187708924056)) (node (node (lf 25839664226311) (lf 139105067163867) (lf 25839664226311) (lf 25839664226311)) (node (lf 102816082665643) (lf 3260781) (lf 102816082665643) (lf 102816082665643)) (lf 58829040082955) (lf 53332690001951)) (node (node (lf 99516339658901) (lf 141303956250849) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026295952) (lf 131405666967751) (lf 16443547845))) (node (node (node (lf 11074084997) (lf 62129856897103) (lf 11074084997) (lf 11074084997)) (node (lf 10537361549) (lf 3424553) (lf 10537361549) (lf 10537361549)) (lf 12819325099) (lf 14564384967)) (node (node (lf 11476885643) (lf 1117027413064843444) (lf 11476885643) (lf 11476885643)) (node (lf 56628003282983) (lf 3408207) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 14832853147)) (node (node (lf 96216999387271) (lf 14020088513050675347548) (lf 96216999387271) (lf 96216999387271)) (node (lf 7315234829) (lf 3309941) (lf 7315234829) (lf 7315234829)) (lf 51132458688581) (lf 140202833862871)) (node (node (lf 47830433718279) (lf 3350935) (lf 47830433718279) (lf 47830433718279)) (lf 958517) (lf 132505178595533) (lf 16577781959))) (node (node (node (lf 9666409167489918418951) (lf 132507192090799) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 10551960982613777399822) (lf 3195187) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1024029) (lf 66526426882073)) (node (node (lf 42333143932933) (lf 1144050661371723990) (lf 42333143932933) (lf 42333143932933)) (node (lf 1035927981128999046) (lf 3342681) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1035945575865450695) (lf 53332555767837)) (node (node (lf 1187857) (lf 14093884496544902398014) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594852390) (lf 3244411) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 121510062301387) (lf 1585320401457348696)) (node (node (lf 31337759301653) (lf 3211535) (lf 31337759301653) (lf 31337759301653)) (lf 4228309031) (lf 132505178546321) (lf 16712081577))) (node (node (node (lf 110512261111943) (lf 8855513644349823500462) (lf 110512261111943) (lf 110512261111943)) (node (lf 10537345169) (lf 3309887) (lf 10537345169) (lf 10537345169)) (lf 69823216607263) (lf 136903762043081)) (node (node (lf 112710479126669) (lf 17249018101) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716705222821) (lf 3440993) (lf 101716705222821) (lf 101716705222821)) (lf 14027399367) (lf 139103322218701)) (node (node (lf 14026940553) (lf 140204578693311) (lf 14026940553) (lf 14026940553)) (node (lf 8781442908838841073806) (lf 1376296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 52232104534031) (lf 194620672491620)) (node (node (lf 7969822186296669536392) (lf 3211543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655849) (lf 5973385285) (lf 7449960491)))) (node (node (node (node (lf 1138821) (lf 68727060930605) (lf 1138821) (lf 1138821)) (node (lf 981886983952621706) (lf 3490079) (lf 981886983952621706) (lf 981886983952621706)) (lf 101716973658265) (lf 6376071255)) (node (node (lf 1812062219) (lf 66528306045013) (lf 1812062219) (lf 1812062219)) (node (lf 95119098552453) (lf 3424585) (lf 95119098552453) (lf 95119098552453)) (lf 117111747322053) (lf 8255152219)) (node (node (lf 43433863553039) (lf 140204578791611) (lf 43433863553039) (lf 43433863553039)) (node (lf 129204227498123) (lf 3285391) (lf 129204227498123) (lf 129204227498123)) (lf 12175328519692063694858) (lf 69825364451407)) (node (node (lf 117110136316053) (lf 1157563659344281824) (lf 117110136316053) (lf 117110136316053)) (lf 483383) (lf 131406606491851) (lf 7986864231))) (node (node (node (lf 13221601413) (lf 62129856700463) (lf 13221601413) (lf 13221601413)) (node (lf 990878240020267148) (lf 3195179) (lf 990878240020267148) (lf 990878240020267148)) (lf 16845856939) (lf 16577716439)) (node (node (lf 1155085) (lf 69827109511255) (lf 1155085) (lf 1155085)) (node (lf 56628540203047) (lf 3539279) (lf 56628540203047) (lf 56628540203047)) (lf 56629748359175) (lf 16846119115)) (node (node (lf 113811198713999) (lf 140754468946164) (lf 113811198713999) (lf 113811198713999)) (node (lf 792728653582860428) (lf 3252619) (lf 792728653582860428) (lf 792728653582860428)) (lf 59928551710733) (lf 140202833862815)) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (lf 12416622757) (lf 114912858284177) (lf 16175128777))) (node (node (node (lf 13355786375) (lf 140203907735759) (lf 13355786375) (lf 13355786375)) (node (lf 14966579355) (lf 3326259) (lf 14966579355) (lf 14966579355)) (lf 4228341807) (lf 66526426865737)) (node (node (lf 81000834017453136196747268) (lf 66528440164409) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1333096278779019300) (lf 3178845) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 1646665) (lf 51132995575837)) (node (node (lf 149534722342924) (lf 141304358985975) (lf 149534722342924) (lf 149534722342924)) (node (lf 97318524510375) (lf 3391869) (lf 97318524510375) (lf 97318524510375)) (lf 114912724033677) (lf 193520556818520)) (node (node (lf 1261056275853262868) (lf 3408145) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 7986405415) (lf 8855446076609906933904) (lf 1117024664420122792))) (node (node (node (lf 92919001325701) (lf 202317723713644) (lf 92919001325701) (lf 92919001325701)) (node (lf 86871888822416) (lf 3408193) (lf 86871888822416) (lf 86871888822416)) (lf 140200551866527) (lf 136904298930389)) (node (node (lf 112711552835717) (lf 9445854497302812229816) (lf 112711552835717) (lf 112711552835717)) (node (lf 11342749833) (lf 3539297) (lf 11342749833) (lf 11342749833)) (lf 119311039013061) (lf 121510330736797)) (node (node (lf 15944596496389) (lf 9445881521099197104318) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318524526761) (lf 1671244) (lf 97318524526761) (lf 97318524526761)) (lf 61028197523471) (lf 15705358564)) (node (node (lf 50029859676187) (lf 3326231) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136297) (lf 6241820693) (lf 16846282987)))) (node (node (node (node (lf 1409392645) (lf 68726792233005) (lf 1409392645) (lf 1409392645)) (node (lf 51129237069845) (lf 3309861) (lf 51129237069845) (lf 51129237069845)) (lf 1531963) (lf 6376054855)) (node (node (lf 80396297311661228071944203) (lf 13724936101521842143284) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 125906229502117) (lf 3244363) (lf 125906229502117) (lf 125906229502117)) (lf 125907571875973) (lf 6376087579)) (node (node (lf 43432789794823) (lf 1144052309766652090) (lf 43432789794823) (lf 43432789794823)) (node (lf 1053944579064422538) (lf 3441009) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 129207314784459) (lf 52232641437727)) (node (node (lf 954862087519273109) (lf 3219847) (lf 954862087519273109) (lf 954862087519273109)) (lf 1532087) (lf 8781650092566125297862) (lf 7986798631))) (node (node (node (lf 7231862348606289805445) (lf 69826438291535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 52228882915343) (lf 3326251) (lf 52228882915343) (lf 52228882915343)) (lf 483357) (lf 16577650839)) (node (node (lf 42333143932939) (lf 13798705064517816729654) (lf 42333143932939) (lf 42333143932939)) (node (lf 100617059377319) (lf 3277139) (lf 100617059377319) (lf 100617059377319)) (lf 127007486189767) (lf 1810525)) (node (node (lf 96217938911367) (lf 140754468896988) (lf 96217938911367) (lf 96217938911367)) (node (lf 95119165653132) (lf 3424633) (lf 95119165653132) (lf 95119165653132)) (lf 59929625468941) (lf 140202699579599)) (node (node (lf 100615985504407) (lf 3383707) (lf 100615985504407) (lf 100615985504407)) (lf 16443154597) (lf 123709085556937) (lf 15503794345))) (node (node (node (lf 13355901063) (lf 140203773485231) (lf 13355901063) (lf 13355901063)) (node (lf 14966841503) (lf 3277113) (lf 14966841503) (lf 14966841503)) (lf 4228309023) (lf 53332287234073)) (node (node (lf 112709673787531) (lf 13872496543863466033208) (lf 112709673787531) (lf 112709673787531)) (node (lf 162731479343140) (lf 3293533) (lf 162731479343140) (lf 162731479343140)) (lf 180324806475844) (lf 139103322218715)) (node (node (lf 114908697059469) (lf 141304358953199) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524477583) (lf 3383707) (lf 97318524477583) (lf 97318524477583)) (lf 8117504253868195217548) (lf 15101305049)) (node (node (lf 1261056277933662228) (lf 3522833) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 12416639143) (lf 745559) (lf 1117024664285675688))) (node (node (node (lf 110511187435657) (lf 24696987756) (lf 110511187435657) (lf 110511187435657)) (node (lf 123155906756752) (lf 3522881) (lf 123155906756752) (lf 123155906756752)) (lf 140200551768223) (lf 136903762026649)) (node (node (lf 7527046286980976582794) (lf 69827377979451) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1400875) (lf 3260771) (lf 1400875) (lf 1400875)) (lf 14027399305) (lf 8265136760400524181660)) (node (node (lf 46730922074117) (lf 141304359002353) (lf 46730922074117) (lf 46730922074117)) (node (lf 132503030849705) (lf 2031736) (lf 132503030849705) (lf 132503030849705)) (lf 12322920480632667160590) (lf 7315693605)) (node (node (lf 50031738707979) (lf 3522841) (lf 50031738707979) (lf 50031738707979)) (lf 8120639541) (lf 102762974726248130400518164) (lf 16846250155)))) (node (node (node (node (lf 4630683653) (lf 69826572574827) (lf 4630683653) (lf 4630683653)) (node (lf 51129237020685) (lf 3260711) (lf 51129237020685) (lf 51129237020685)) (lf 1007675) (lf 5839052823)) (node (node (lf 13624254603) (lf 136905641074869) (lf 13624254603) (lf 13624254603)) (node (lf 1026919682631049348) (lf 3391821) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1026932878649892996) (lf 104576584825608357357895706)) (node (node (lf 87420906365067) (lf 68727329366109) (lf 87420906365067) (lf 87420906365067)) (node (lf 7315234859) (lf 3539313) (lf 7315234859) (lf 7315234859)) (lf 981897982156300426) (lf 123710025195727)) (node (node (lf 17044108140551) (lf 3285391) (lf 17044108140551) (lf 17044108140551)) (lf 3825639461) (lf 8781650092566125265038) (lf 1892551))) (node (node (node (lf 4764852231) (lf 110621361578709332567834670) (lf 4764852231) (lf 4764852231)) (node (lf 52231030431759) (lf 3457327) (lf 52231030431759) (lf 52231030431759)) (lf 434205) (lf 66526963769431)) (node (node (lf 42332338626565) (lf 140204444672183) (lf 42332338626565) (lf 42332338626565)) (node (lf 100617059360903) (lf 3473749) (lf 100617059360903) (lf 100617059360903)) (lf 127007083520135) (lf 51133398229021)) (node (node (lf 6420178585566483398790) (lf 69826975096895) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61027123585063) (lf 3539321) (lf 61027123585063) (lf 61027123585063)) (lf 12249124504285601153036) (lf 8265145767599913156766)) (node (node (lf 100615985488007) (lf 3457291) (lf 100615985488007) (lf 100615985488007)) (lf 4228325431) (lf 123709085556881) (lf 16711983305))) (node (node (node (lf 92918464454791) (lf 131407143362735) (lf 92918464454791) (lf 92918464454791)) (node (lf 15100797085) (lf 3309885) (lf 15100797085) (lf 15100797085)) (lf 8523341855) (lf 103972048106303450790821912)) (node (node (lf 86321394720901) (lf 136905775554777) (lf 86321394720901) (lf 86321394720901)) (node (lf 11342766245) (lf 3318163) (lf 11342766245) (lf 11342766245)) (lf 114912455614661) (lf 139103053766813)) (node (node (lf 9731940489) (lf 140204578889951) (lf 9731940489) (lf 9731940489)) (node (lf 131403384971431) (lf 1179664) (lf 131403384971431) (lf 131403384971431)) (lf 990906280989720716) (lf 9445746397716005191888)) (node (node (lf 12416393365) (lf 3277077) (lf 12416393365) (lf 12416393365)) (lf 12282290327) (lf 1794263) (lf 7315742795))) (node (node (node (lf 7379454317793297612932) (lf 17248952529) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 55528357437477) (lf 3293509) (lf 55528357437477) (lf 55528357437477)) (lf 21475344440) (lf 136903761928345)) (node (node (lf 17043571204107) (lf 13946306040904549089338) (lf 17043571204107) (lf 17043571204107)) (node (lf 32438747488267) (lf 3424613) (lf 32438747488267) (lf 32438747488267)) (lf 58829174317131) (lf 69825498701915)) (node (node (lf 10182981059645553180693) (lf 141304358904033) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 132503030833297) (lf 114912858300615) (lf 13134604257418382180388)) (node (node (lf 87421711769739) (lf 3277083) (lf 87421711769739) (lf 87421711769739)) (lf 3825541145) (lf 14832804037) (lf 62129722712141))))) (node (node (node (node (node (lf 90119) (lf 62129722662989) (lf 90119) (lf 90119)) (node (lf 102815008776331) (lf 3408159) (lf 102815008776331) (lf 102815008776331)) (lf 101717107875993) (lf 16443416725)) (node (node (lf 1812045835) (lf 68727597867109) (lf 1812045835) (lf 1812045835)) (node (lf 10773348927599370633253) (lf 3342663) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 55531042021381) (lf 1794139)) (node (node (lf 43431850270727) (lf 139105067163835) (lf 43431850270727) (lf 43431850270727)) (node (lf 96218878664843) (lf 3211631) (lf 96218878664843) (lf 96218878664843)) (lf 58829979607051) (lf 69825498701903)) (node (node (lf 117108525703317) (lf 1157564759124410608) (lf 117108525703317) (lf 117108525703317)) (lf 1080961228892078224) (lf 122609439695047) (lf 16443547813))) (node (node (node (lf 13221568645) (lf 62129856897071) (lf 13221568645) (lf 13221568645)) (node (lf 14832345243) (lf 3457321) (lf 14832345243) (lf 14832345243)) (lf 12819325083) (lf 16577667287)) (node (node (lf 13624369291) (lf 1135041811574325428) (lf 13624369291) (lf 13624369291)) (node (lf 30239321546759) (lf 3440975) (lf 30239321546759) (lf 30239321546759)) (lf 56630151028807) (lf 14967070923)) (node (node (lf 113809185431687) (lf 141304224768245) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318390292645) (lf 3342709) (lf 97318390292645) (lf 97318390292645)) (lf 59928551710789) (lf 123710025162911)) (node (node (lf 47832447000599) (lf 3391749) (lf 47832447000599) (lf 47832447000599)) (lf 3557072917) (lf 114912858316945) (lf 16577781927))) (node (node (node (lf 9597689991) (lf 140203907735783) (lf 9597689991) (lf 9597689991)) (node (lf 10551960982613777367054) (lf 3227955) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 3557138461) (lf 53332287332425)) (node (node (lf 42334217674757) (lf 1144050661371723958) (lf 42334217674757) (lf 42334217674757)) (node (lf 1035927981531652230) (lf 3359067) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1035941177416278150) (lf 68725987057741)) (node (node (lf 149534722342924) (lf 14093884496544365527102) (lf 149534722342924) (lf 149534722342924)) (node (lf 11142328842320922066958) (lf 3277179) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 121509793849541) (lf 1585320401457348696)) (node (node (lf 48929945346069) (lf 3293455) (lf 48929945346069) (lf 48929945346069)) (lf 4228309015) (lf 132506252353681) (lf 16174882985))) (node (node (node (lf 84122371432581) (lf 9372022478413690945710) (lf 84122371432581) (lf 84122371432581)) (node (lf 15100780697) (lf 3326271) (lf 15100780697) (lf 15100780697)) (lf 96114251522628260181950494) (lf 119311441666201)) (node (node (lf 112711552868493) (lf 141303956283609) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121808009) (lf 3473761) (lf 97318121808009) (lf 97318121808009)) (lf 114912455614601) (lf 123709890863261)) (node (node (lf 14027202705) (lf 9445881521099734106334) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651726) (lf 1409068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 61028197556239) (lf 1892581)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (lf 3825655833) (lf 5973385237) (lf 8255266891)))) (node (node (node (node (lf 1138823) (lf 62129722466349) (lf 1138823) (lf 1138823)) (node (lf 1286173) (lf 3522847) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 5973401671)) (node (node (lf 2885902347) (lf 13724936103172250566708) (lf 2885902347) (lf 2885902347)) (node (lf 125905692598437) (lf 3457353) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 6241869851)) (node (node (lf 25840603750411) (lf 140204578660539) (lf 25840603750411) (lf 25840603750411)) (node (lf 129205167055019) (lf 3342703) (lf 129205167055019) (lf 129205167055019)) (lf 120410416455883) (lf 52232909873183)) (node (node (lf 99516339626117) (lf 3162371) (lf 99516339626117) (lf 99516339626117)) (lf 168229171806260) (lf 122609439694991) (lf 7449927751))) (node (node (node (lf 11074183301) (lf 69826438324303) (lf 11074183301) (lf 11074183301)) (node (lf 1302559) (lf 3244331) (lf 1302559) (lf 1302559)) (lf 16845856923) (lf 14967038103)) (node (node (lf 15944059559947) (lf 69827109511223) (lf 15944059559947) (lf 15944059559947)) (node (lf 56628003266567) (lf 3162451) (lf 56628003266567) (lf 56628003266567)) (lf 12027736550504451858438) (lf 14698504347)) (node (node (lf 96217938911371) (lf 1153060609606975708) (lf 96217938911371) (lf 96217938911371)) (node (lf 96768634470564) (lf 3277175) (lf 96768634470564) (lf 96768634470564)) (lf 59929625468997) (lf 140202699612367)) (node (node (lf 10256777044238889312262) (lf 3482023) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 12416622741) (lf 132506252353743) (lf 16175128745))) (node (node (node (lf 10134610055) (lf 140203907735727) (lf 10134610055) (lf 10134610055)) (node (lf 10671546511) (lf 3424567) (lf 10671546511) (lf 10671546511)) (lf 4228341791) (lf 48933972287513)) (node (node (lf 81000834017453136398098436) (lf 1693419988264583256) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 162730472685604) (lf 3195229) (lf 162730472685604) (lf 162730472685604)) (lf 48933166964805) (lf 68725718491165)) (node (node (lf 18253750286) (lf 141304358985967) (lf 18253750286) (lf 18253750286)) (node (lf 105015240155307) (lf 3416479) (lf 105015240155307) (lf 105015240155307)) (lf 121510062301325) (lf 193520556802136)) (node (node (lf 10330573028832560988180) (lf 3440913) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 7986405399) (lf 8855446076609772716176) (lf 1080990369708572840))) (node (node (node (lf 110511187370117) (lf 202317723713644) (lf 110511187370117) (lf 110511187370117)) (node (lf 1008893188419813520) (lf 3440961) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 105015642808479) (lf 123709622493337)) (node (node (lf 112711552966797) (lf 2056315) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589993) (lf 3162467) (lf 12416589993) (lf 12416589993)) (lf 14027399365) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 9445881518900173848766) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526737) (lf 1687630) (lf 97318524526737) (lf 97318524526737)) (lf 61029271330831) (lf 1876069)) (node (node (lf 32437673615371) (lf 3424537) (lf 32437673615371) (lf 32437673615371)) (lf 66524279136281) (lf 7852433477) (lf 16040943819)))) (node (node (node (node (lf 2483134469) (lf 110016824881924623630630956) (lf 2483134469) (lf 2483134469)) (node (lf 1946378253) (lf 3326245) (lf 1946378253) (lf 1946378253)) (lf 516155) (lf 7986733143)) (node (node (lf 9597722763) (lf 139104933028069) (lf 9597722763) (lf 9597722763)) (node (lf 125905692565637) (lf 3260747) (lf 125905692565637) (lf 125905692565637)) (lf 125908377247941) (lf 8255135819)) (node (node (lf 43433863536647) (lf 2072701) (lf 43433863536647) (lf 43433863536647)) (node (lf 1417261) (lf 3457393) (lf 1417261) (lf 1417261)) (lf 120410282221707) (lf 69825364418591)) (node (node (lf 954862087250813060) (lf 3227907) (lf 954862087250813060) (lf 954862087250813060)) (lf 12483739828) (lf 8191291231262545068174) (lf 6912794663))) (node (node (node (lf 1105927) (lf 69826438291503) (lf 1105927) (lf 1105927)) (node (lf 34636696838159) (lf 3359023) (lf 34636696838159) (lf 34636696838159)) (lf 1024059) (lf 9076798002144061472918)) (node (node (lf 42334217674763) (lf 13798732086115580952630) (lf 42334217674763) (lf 42334217674763)) (node (lf 96218610196615) (lf 3293523) (lf 96218610196615) (lf 96218610196615)) (lf 113812943986823) (lf 53332555817037)) (node (node (lf 113810124955783) (lf 2089087) (lf 113810124955783) (lf 113810124955783)) (node (lf 96768634421388) (lf 3449251) (lf 96768634421388) (lf 96768634421388)) (lf 12249124504285601153092) (lf 122609976598687)) (node (node (lf 100615582834823) (lf 3424519) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 132505178579145) (lf 16712081637))) (node (node (node (lf 13356032135) (lf 131407411798191) (lf 13356032135) (lf 13356032135)) (node (lf 8191210140077751713934) (lf 3326265) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8523341879) (lf 66526963769369)) (node (node (lf 95118293049483) (lf 1693419988264353848) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318121824421) (lf 3342685) (lf 97318121824421) (lf 97318121824421)) (lf 1477229061188665412) (lf 123709890977949)) (node (node (lf 9731956873) (lf 141304358953151) (lf 9731956873) (lf 9731956873)) (node (lf 105015240155279) (lf 3473791) (lf 105015240155279) (lf 105015240155279)) (lf 936861435992506508) (lf 15101305041)) (node (node (lf 10268893333) (lf 3178773) (lf 10268893333) (lf 10268893333)) (lf 12819292327) (lf 185823505596500) (lf 1925227))) (node (node (node (lf 110512261177481) (lf 17248952559) (lf 110512261177481) (lf 110512261177481)) (node (lf 1351717) (lf 3547567) (lf 1351717) (lf 1351717)) (lf 860289795624386718) (lf 136904298930377)) (node (node (lf 7527046286980775231620) (lf 69827243630683) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 32438747504683) (lf 3309923) (lf 32438747504683) (lf 32438747504683)) (lf 7969930299079227113608) (lf 9298167940976811344028)) (node (node (lf 46731190509573) (lf 141304359002337) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030849681) (lf 2064508) (lf 132503030849681) (lf 132503030849681)) (lf 12322920488879339945998) (lf 7852564549)) (node (node (lf 10404224882845128286218) (lf 3162395) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 31339638497305) (lf 14832836821) (lf 15772246187)))) (node (node (node (node (lf 4630814725) (lf 62129856929871) (lf 4630814725) (lf 4630814725)) (node (lf 6241361941) (lf 3309863) (lf 6241361941) (lf 6241361941)) (lf 4228341787) (lf 7986667543)) (node (node (lf 10403045515) (lf 139104664461525) (lf 10403045515) (lf 10403045515)) (node (lf 1368103) (lf 3490125) (lf 1368103) (lf 1368103)) (lf 1026937276696404100) (lf 14967087323)) (node (node (lf 96216999387275) (lf 8389566573) (lf 96216999387275) (lf 96216999387275)) (node (lf 3020201997) (lf 3178869) (lf 3020201997) (lf 3020201997)) (lf 1053962173263995018) (lf 140202833862875)) (node (node (lf 30238650343447) (lf 3293443) (lf 30238650343447) (lf 30238650343447)) (lf 3825639445) (lf 8781650092016033906830) (lf 1892519))) (node (node (node (lf 2617434119) (lf 110621361574202983892762670) (lf 2617434119) (lf 2617434119)) (node (lf 10551816850382935736334) (lf 3506479) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1024053) (lf 53332287348761)) (node (node (lf 24740957921293) (lf 136905775308983) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875364007) (lf 3424599) (lf 127005875364007) (lf 127005875364007)) (lf 127008023109831) (lf 68725718605853)) (node (node (lf 7600770206283894702214) (lf 69826438225983) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026049777679) (lf 3187075) (lf 61026049777679) (lf 61026049777679)) (lf 100344827939107644646129676) (lf 9371954918371161194654)) (node (node (lf 118208171532423) (lf 3178765) (lf 118208171532423) (lf 118208171532423)) (lf 3825655847) (lf 132505178579089) (lf 16711983273))) (node (node (node (lf 110510650499207) (lf 140203773255855) (lf 110510650499207) (lf 110510650499207)) (node (lf 10671562897) (lf 3326269) (lf 10671562897) (lf 10671562897)) (lf 34638576082975) (lf 123709622509769)) (node (node (lf 95117487743109) (lf 136905775554745) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879653543) (lf 3342687) (lf 11879653543) (lf 11879653543)) (lf 13490512069) (lf 123709890928845)) (node (node (lf 11879456909) (lf 140204578889919) (lf 11879456909) (lf 11879456909)) (node (lf 131403384971407) (lf 1245208) (lf 131403384971407) (lf 131403384971407)) (lf 1695823) (lf 843877)) (node (node (lf 14563877013) (lf 3293461) (lf 14563877013) (lf 14563877013)) (lf 16577388711) (lf 14631485652) (lf 7315742763))) (node (node (node (lf 7379454317793767399558) (lf 17248952497) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 29139809902597) (lf 3342661) (lf 29139809902597) (lf 29139809902597)) (lf 1613893) (lf 9150593986187843240136)) (node (node (lf 25839664226315) (lf 140204713140459) (lf 25839664226315) (lf 25839664226315)) (node (lf 58827026554891) (lf 3506533) (lf 58827026554891) (lf 58827026554891)) (lf 43435877294091) (lf 53332690034719)) (node (node (lf 10182981059645284720644) (lf 141304224751857) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 132503030800529) (lf 122609573945547) (lf 2007269)) (node (node (lf 102815008792731) (lf 3293467) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 16443482325) (lf 62129722712109))))) (node (node (node (node (node (lf 141837671120900) (lf 62129722662957) (lf 141837671120900) (lf 141837671120900)) (node (lf 981871590655615114) (lf 3440927) (lf 981871590655615114) (lf 981871590655615114)) (lf 136901614297257) (lf 9003002018649834291348)) (node (node (lf 2885787659) (lf 68727597867093) (lf 2885787659) (lf 2885787659)) (node (lf 10773348927599370608644) (lf 3375433) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 11953940565910847266820) (lf 6376104027)) (node (node (lf 25840603766799) (lf 139105067032763) (lf 25840603766799) (lf 25840603766799)) (node (lf 129204361732267) (lf 3244399) (lf 129204361732267) (lf 129204361732267)) (lf 12175328513094859710474) (lf 53332689936415)) (node (node (lf 99516071190661) (lf 1157564759124410592) (lf 99516071190661) (lf 99516071190661)) (lf 450613) (lf 131405532717255) (lf 15369543845))) (node (node (node (lf 10000375941) (lf 69826572574799) (lf 10000375941) (lf 10000375941)) (node (lf 10537312397) (lf 3506473) (lf 10537312397) (lf 10537312397)) (lf 16845889723) (lf 14564384919)) (node (node (lf 13624500363) (lf 2023543) (lf 13624500363) (lf 13624500363)) (node (lf 56628540153895) (lf 3457359) (lf 56628540153895) (lf 56628540153895)) (lf 43435608825863) (lf 16846151899)) (node (node (lf 96217938927759) (lf 141304224768221) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390292621) (lf 3211639) (lf 97318390292621) (lf 97318390292621)) (lf 59929625469003) (lf 140202833862863)) (node (node (lf 30238650327047) (lf 3416479) (lf 30238650327047) (lf 30238650327047)) (lf 7852171301) (lf 123709085573321) (lf 15503777959))) (node (node (node (lf 10134560903) (lf 132507192058063) (lf 10134560903) (lf 10134560903)) (node (lf 10671579287) (lf 3277107) (lf 10671579287) (lf 10671579287)) (lf 11658900732827557789724) (lf 66526963769429)) (node (node (lf 81000833945388945089052676) (lf 1117028512710705334) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1384489) (lf 3391835) (lf 1384489) (lf 1384489)) (lf 1035945575462789254) (lf 53332555702301)) (node (node (lf 149534722342924) (lf 14093884494345342271550) (lf 149534722342924) (lf 149534722342924)) (node (lf 11142328850567594852366) (lf 3309947) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 112713566560397) (lf 1585320401457348696)) (node (node (lf 48932092846101) (lf 3326223) (lf 48932092846101) (lf 48932092846101)) (lf 7986470967) (lf 8855446076609906966728) (lf 16711753897))) (node (node (node (lf 92918464454789) (lf 1974385) (lf 92918464454789) (lf 92918464454789)) (node (lf 15100780689) (lf 3350935) (lf 15100780689) (lf 15100780689)) (lf 105015911243935) (lf 136903762043033)) (node (node (lf 95118293049477) (lf 16712114393) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879653541) (lf 3490145) (lf 11879653541) (lf 11879653541)) (lf 14564270279) (lf 139103322218653)) (node (node (lf 7674638247921714299016) (lf 9445881521099734106302) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959783715618958) (lf 1425454) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 61029271330887) (lf 1925349)) (node (node (lf 17044376608779) (lf 3277079) (lf 17044376608779) (lf 17044376608779)) (lf 8120639543) (lf 6241820741) (lf 8255266859)))) (node (node (node (node (lf 9262121092) (lf 68726792429645) (lf 9262121092) (lf 9262121092)) (node (lf 15944730714125) (lf 3178789) (lf 15944730714125) (lf 15944730714125)) (lf 136901614280857) (lf 7986683991)) (node (node (lf 5033385995) (lf 13724936103172250435636) (lf 5033385995) (lf 5033385995)) (node (lf 125905424130181) (lf 3490121) (lf 125905424130181) (lf 125905424130181)) (lf 112713432342661) (lf 6376087627)) (node (node (lf 43432789794827) (lf 1144052860663316666) (lf 43432789794827) (lf 43432789794827)) (node (lf 129204361715851) (lf 3375473) (lf 129204361715851) (lf 129204361715851)) (lf 129206509478091) (lf 69825364451359)) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (lf 1499317) (lf 131405532717199) (lf 7449927719))) (node (node (node (lf 13221666949) (lf 69826438324271) (lf 13221666949) (lf 13221666949)) (node (lf 17044242358287) (lf 3260715) (lf 17044242358287) (lf 17044242358287)) (lf 1126004372998013082) (lf 16577650887)) (node (node (lf 24740152582155) (lf 66528440279127) (lf 24740152582155) (lf 24740152582155)) (node (lf 10847144912192706764806) (lf 3195219) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12027736550504854511622) (lf 16846119067)) (node (node (lf 113810124955787) (lf 140754468946140) (lf 113810124955787) (lf 113810124955787)) (node (lf 792728653582860428) (lf 3309943) (lf 792728653582860428) (lf 792728653582860428)) (lf 51132458639373) (lf 122610245034143)) (node (node (lf 10256777044239291965446) (lf 3514795) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 16443187381) (lf 123709085573265) (lf 16711999689))) (node (node (node (lf 11208351879) (lf 132507191861423) (lf 11208351879) (lf 11208351879)) (node (lf 14966579351) (lf 3178809) (lf 14966579351) (lf 14966579351)) (lf 8523341883) (lf 66526426865689)) (node (node (lf 86321394720907) (lf 1693419988264583224) (lf 86321394720907) (lf 86321394720907)) (node (lf 1333096278779019300) (lf 3244381) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 1477229061188665412) (lf 105181121517887267174711324)) (node (node (lf 18253750284) (lf 141304358985951) (lf 18253750284) (lf 18253750284)) (node (lf 97318524510351) (lf 3473789) (lf 97318524510351) (lf 97318524510351)) (lf 121509793800333) (lf 15101321437)) (node (node (lf 10330573028832560988180) (lf 3457297) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 93696104730989123407757334) (lf 712789) (lf 1117019166727536808))) (node (node (node (lf 110512261111941) (lf 202317723713644) (lf 110512261111941) (lf 110512261111941)) (node (lf 123155906789528) (lf 3473729) (lf 123155906789528) (lf 123155906789528)) (lf 140200551833775) (lf 136903762026697)) (node (node (lf 6346382602072256233604) (lf 69827377979499) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416524425) (lf 3195235) (lf 12416524425) (lf 12416524425)) (lf 14564270277) (lf 139103053652125)) (node (node (lf 46731190542357) (lf 9408965512754617893054) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849709) (lf 1835104) (lf 132503030849709) (lf 132503030849709)) (lf 12322920488879339946054) (lf 7852630117)) (node (node (lf 50029859659787) (lf 3473689) (lf 50029859659787) (lf 50029859659787)) (lf 3825639465) (lf 5704818709) (lf 16040943787)))) (node (node (node (node (lf 4630618117) (lf 110016824868412175078228012) (lf 4630618117) (lf 4630618117)) (node (lf 6241361947) (lf 3162407) (lf 6241361947) (lf 6241361947)) (lf 483371) (lf 6376054807)) (node (node (lf 10403029131) (lf 139104933028053) (lf 10403029131) (lf 10403029131)) (node (lf 1026915284316102788) (lf 3293515) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 117111747289221) (lf 6107521051)) (node (node (lf 43433863667727) (lf 8389615733) (lf 43433863667727) (lf 43433863667727)) (node (lf 3020251173) (lf 3482023) (lf 3020251173) (lf 3020251173)) (lf 129206375243915) (lf 69825364353055)) (node (node (lf 954862087519248516) (lf 3252619) (lf 954862087519248516) (lf 954862087519248516)) (lf 1482805) (lf 8781587041621250719886) (lf 1958119))) (node (node (node (lf 1543626759) (lf 61029808201775) (lf 1543626759) (lf 1543626759)) (node (lf 52228882882575) (lf 3408175) (lf 52228882882575) (lf 52228882882575)) (lf 8389091373) (lf 1777753)) (node (node (lf 15944059559941) (lf 140204444672231) (lf 15944059559941) (lf 15944059559941)) (node (lf 127005338443943) (lf 3342675) (lf 127005338443943) (lf 127005338443943)) (lf 127008023060679) (lf 68725987057755)) (node (node (lf 113811198697607) (lf 69827243728959) (lf 113811198697607) (lf 113811198697607)) (node (lf 1433647) (lf 3473785) (lf 1433647) (lf 1433647)) (lf 12249052438445024641036) (lf 140202699579551)) (node (node (lf 118207768879239) (lf 3358987) (lf 118207768879239) (lf 118207768879239)) (lf 1098979476296204436) (lf 114912724066449) (lf 16175112393))) (node (node (node (lf 7305658333200028598407) (lf 140203773452495) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10671595673) (lf 3178813) (lf 10671595673) (lf 10671595673)) (lf 4228243487) (lf 66526426767385)) (node (node (lf 112710479093899) (lf 1693419988130136120) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716168335525) (lf 3244383) (lf 101716168335525) (lf 101716168335525)) (lf 180325813133382) (lf 139103053766861)) (node (node (lf 11879456911) (lf 141304358887615) (lf 11879456911) (lf 11879456911)) (node (lf 105015105904807) (lf 3506559) (lf 105015105904807) (lf 105015105904807)) (lf 990906280989769868) (lf 17248821465)) (node (node (lf 12416393367) (lf 3195157) (lf 12416393367) (lf 12416393367)) (lf 12819292311) (lf 1761493) (lf 7449976939))) (node (node (node (lf 110512261243017) (lf 16175194321) (lf 110512261243017) (lf 110512261243017)) (node (lf 29140078370853) (lf 3178821) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196298398) (lf 123709622395033)) (node (node (lf 7527046286980976582788) (lf 13946306041455445884986) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 25841543503883) (lf 3342691) (lf 25841543503883) (lf 25841543503883)) (lf 1663051) (lf 1826911)) (node (node (lf 10182836931263069331460) (lf 141304358969585) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 97318390276241) (lf 2080894) (lf 97318390276241) (lf 97318390276241)) (lf 12322920488879339913230) (lf 7852564517)) (node (node (lf 10404369013426366930954) (lf 3195163) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 66524279119913) (lf 14564368581) (lf 1126030764498567338)))) (node (node (node (node (lf 9592613182896179609605) (lf 62129856929839) (lf 9592613182896179609605) (lf 9592613182896179609605)) (node (lf 6241361933) (lf 3326247) (lf 6241361933) (lf 6241361933)) (lf 3959775259) (lf 103367511432038939215052822)) (node (node (lf 11476787339) (lf 139104664461493) (lf 11476787339) (lf 11476787339)) (node (lf 30239724216359) (lf 3539277) (lf 30239724216359) (lf 30239724216359)) (lf 1026937276964839556) (lf 14832853195)) (node (node (lf 113809185431691) (lf 8389566557) (lf 113809185431691) (lf 113809185431691)) (node (lf 7315234853) (lf 3195253) (lf 7315234853) (lf 7315234853)) (lf 1053962173398212746) (lf 123710025195679)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (lf 434213) (lf 114912858317001) (lf 16577847527))) (node (node (node (lf 4764917767) (lf 140203907735787) (lf 4764917767) (lf 4764917767)) (node (lf 10551960965571011592206) (lf 3522863) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 368669) (lf 66526426882121)) (node (node (lf 42333143965709) (lf 140204310323415) (lf 42333143965709) (lf 42333143965709)) (node (lf 127005338427527) (lf 3211609) (lf 127005338427527) (lf 127005338427527)) (lf 118211393151111) (lf 53332555767885)) (node (node (lf 7600842271574581174410) (lf 14093884496544902529118) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61027123585039) (lf 3195259) (lf 61027123585039) (lf 61027123585039)) (lf 12249124504285601103884) (lf 1843297)) (node (node (lf 963870386419851398) (lf 3244301) (lf 963870386419851398) (lf 963870386419851398)) (lf 3825655831) (lf 132506252353737) (lf 15369576617))) (node (node (node (lf 92919001325703) (lf 9372026984762366017742) (lf 92919001325703) (lf 92919001325703)) (node (lf 15100797081) (lf 3211583) (lf 15100797081) (lf 15100797081)) (lf 69823216705583) (lf 136904298930391)) (node (node (lf 112709673787525) (lf 16712130777) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416524455) (lf 3375457) (lf 12416524455) (lf 12416524455)) (lf 110514274869385) (lf 139103322218709)) (node (node (lf 14026940557) (lf 140204578824415) (lf 14026940557) (lf 14026940557)) (node (lf 7010555477762724118670) (lf 1277980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 61028197556295) (lf 876645)) (node (node (lf 12416393353) (lf 3326229) (lf 12416393353) (lf 12416393353)) (lf 9076653869361651826838) (lf 1744981) (lf 8255299691))) (node (node (node (lf 7379454317793767399556) (lf 16174948529) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528894308389) (lf 3211591) (lf 55528894308389) (lf 55528894308389)) (lf 46734412161093) (lf 9150593986187843240088)) (node (node (lf 43431850270731) (lf 140204713140443) (lf 43431850270731) (lf 43431850270731)) (node (lf 10994736881380318609451) (lf 3178861) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 58829979623499) (lf 53332690001999)) (node (node (lf 10182981059645553156100) (lf 141304224751841) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 797232803100295312) (lf 131405666967755) (lf 1876165)) (node (node (lf 120407194837147) (lf 3326235) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 14832803989) (lf 68726792478797))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99e5af826716b5337e5a98a0299bb26cc4e44cdb964e22ca65bc1f7196e1752648cb6305662d9a119c233029a27344e789ab135a27b457281d1033608c40038c910e8908ce080822f000e074464889ed166a2734571814d04661d1266cc53109b1335e2f78c8f89b2323a66ac2a1068126564ca800699a726b44e7814c977b0d1c5de834099a32d8c144833497471f045d14ccf909e220265ac00703ee32d44ca48479082211c3b54bd596e22da45b688811082211c5ea4ccd990a1d2a4ffc9a313fd332e080814c998b27e40fb4caf94ae111a61ccacf0d9d07d65958ab08347068c0e841a1841e2d7c0f2816901560684359822a8343004c042820f195e050c66281c104e608b45b78419074230e40fa838d13ea27e41f2898f132e27544ca817f000e19240d08c590e9933261838cc78f721eb43b54cc5841e2d7c5ae825716c2004c0428caf16de07940b480ab08320e8461c822b02ee0e3435989d508a6263c0bc898d13ea2b7c00381f7136604040d386fd140609120bcc1790e061d22543caa116a62a1a648c68d0bd626346488994998714342ab4caf841e2d7c0b480ab03ca32bc1154c9b993605fa648c98f132e27544fc8c909983194c32a8cb399662da265fcb71197b0ffc1fd8bea992307dc1c4817e98eb0fec6484845908a31d2657c20f16be2d6c12c8b6104c62d746578b6e99772d945b18cb985160cd2646cc8d03ee32de5588cb5965627e2659c7c116e532be359820f010a004c20c83a118720e3422983e5195e32c662a847a98730e8420c8c38995f19240e3817f13aa263c4fa8a4103ee0e3437e8453195b1d24628cc5108f532ae5748a708b87170c5b44ca98f8e309a653cbc316c53296520838c99470e3461cca41148a263c4cb89d513f230e40bf4ca1875217c40bf89d5131e2904556838d03e2175264fcbb1000d282e4d78a0a90971ccc4258592979f1edc5e74c9d88a6069c12241798e9a1d242f286fd02f22f9e2ea89d5167a2ab2424c84910862f9a64dc38d1933275464bcb3d1481325642488430ed5324e03b8b6299231f0c5b14c8f8f822da2646c63d0c921752645cc4d10e53226625814c990f1d34642c14d19072b94640cb17139d312e62589ce98ff26c45394c7d85a227bc512cb17144931ee62e874c98f3263c55685d4985b21146164c7791d618843d487b512ca31d641f876a98e717c446b4c7193662d444a24c6f868e31b656f8c6b96a628d2033c067001d31a65398c678e9231964d88aea98c727e45958a4498c32b843a44c5f8e92317661b887298b72c5c58a4c5983a2311c5714c5796da212c5b8497792ee2dca62aca7118a726bc573874c98a329c4627cae915cd313658a8c4b962e29ba624ca6d188f2cd44f64c4585a2310e4d88a2898832d4c5a84c3f935a2c544394c3d962230ee5a68b4a987317440fb406980d22da261bcb15186b2c5c572496992d22dda452c8eb0bfa1df44524c338d3a17d4618c6210bb930be032800e985b20fc615c7b50ed530a64a189450f1622ca613c4d916d101c60388b62984b20244394c2391d61e5c3be876a9843037406f8b65101a2daa60fc72710ba04ac2d7859a86570cac5b241c5838a136260ec897113222542ee839510b21c8c45c846f12d9306e4968899181a300e2348c0298332e1428f80a706d1302e47f8c0a982f1b7c36985dc982b1c8c609c8b912d1303644a8c0d10b222e44b34c11887e2fdc1438a41167a283a607c96510b222544954c0d912e22542ee885918171c744b54c098e4e16bc3ad4c0790a623f44b3466b8cbe19aa602c96512da2404601c46f0729300644a893292bf258c4af836697ff05ac0b78bb297fb120c23f8bb3800e2ecc2ea4bfb8f36131a5fcc8b90c6919ae33585dc97ef10ec219838c97eb048c08e800e97e703e409582430e2e2db25f8c38d148629144c98997143228b45f88343068e0abc11b8793128d2fc618087610fce0abc4a2823706912fbe3e28b6297db1e5c2ab855b0fda1dfc3b54beb97c62d8a5f4c37d0f5a220441f8be78f721daa5f2c7bb0f5e1daa42cc85310b21daa5f1c7c316e52f8644288d697bf052c4e88827135e2c644384bdd8066003a5edcb4d15352f66095816697af16c43a2870716d92f563db876a97a722045b84bd196e221344404bcf8f561daa5e6c7070e892f2e57a876297930bd41a34bc78d922e7c5cc8aad167a2c725e2c84b11012f0e3e38b6897831b442ee4bbf846e1d2a5dec78f055d2eee083814a9773001c4cf899c976f1c243a54bb58e961d3438386c716da16945b54bb395662ec65858998975f229c5d6c96516ed2eae4218b6694032d345004ba994062d4c56f4ba7909a2dda203c40d080e0e525d2c5130aad2e8e46b8b729743197433485dc973f1ae436185d484c309845ad4b9d8d921d320b2c16516b52e6e33c81d316b92e662f48892972f0344182832e972b143c2ab4605889a1bf40f88241048600dc0d643b58c0a0ed44514b938ca2233215bcb63056e2d9a5c8c59f091e164c5c7c511001d2e3637c86ff0ba92e2e32884ce8af715642bd855a97132d8c5b2828d06692e1e2db848d0ab52e16050851e9707156c2c08558869f0ccc19a834f06252e062c9859b014214725bfc80d10e52df62cd859d0b4a14725bdc87110e61e2c3eb876296f3235c46683c11169) (q (ReplayFast.packedGroup 6 0x263c31489d50bba177c0bf4d57894213426aac3fb16c60ffc5b981c719ff09645af821b19fd354e23683949aa30e343b18a471a9f2c2c5794d4d95ca13646a5c9ad15193526106826e961320f44cd8b089763001c5d88a469a8f0d945b34d45905621c24b3c96716ed2bd64ce8adb15e9350e4ec8b2b137d35064d58a8b09b134fe3bf849a93eb27d45b54d3b84322d7a69acd1514d10cbe1978b66974f116c22b8ba69a472824553cb17154d34462f784d0972b2e543b54d0b972a2f92683c707048533d63a4874d0c161bf4677c5e51a312f8e10c82628c0b18141c647c595c61f0659a8a8a8de31f143e08b6307fa2dca2f8c3bb089a0e320bccb6f00261acc378817907fe0fec0e38b7316c632fc3a68ae315ca26ac4d68a8b139e2c540a680830be233bc5f14c138892115c22c8c1316c133ce1b5836706ca0acc181839497c72dbc65f81c70d661d3457289ad162a2b8c4d58a8b07f62d8c1ff8b7316be1bbc67a8b6a8be32dbc3788179197e071c359874d15ca26b44e7814d01062c5457189ab15162b844d38b4b15360fec5b183ff16e60f941ce801316ea33c42f88be319df02fc0b78cd98f8e32a44398b690ee234e424480071a2229da5f1c083002605fc2b28441019517c667789bc8acb17bc2f885d1101221bc4918535086a1f7c2b2838d0a1629145958a9294a32d8c1ff8be282f32dbc3788cf314a234d45b88d0716e608641f38b5d0d660e741f081a1002605a45af81770dda1bbc36d89d516d617744c780b102f226345208adf15c62b94003838d136626ac4d68a0315162c5469d8cd916d201dc33281e304ae06645b08101047933663288cd910e5341e10c8b5d0d660e741f081a100262d7c0bb86ed0dde1b6c4ea8b6b0bba263c058866704ae05e44c68b6115be001c6838d0b020226cc6914d35873a1f0c10c8d349a7b04140a64ba7974e2d9a69bc5a316d934d65b986b300262d7c0bb86ef13aa2dac4c780b1131a2bb469a8006917322e45bb4a518432294264bc705128d0cbe3d687b90ed60de4421830706c20b6c1974a4f88060e3464b8a4e94a32dbc5ba82c70d660e74009817713aa263c5208d370a4205e456f89b3140629441f38cec9a7711346964a51873a004c0bb89d9132e26fc4eb899314a22d7c5ae81a10806095c1df83bb16c208f422080fb019505e65af817916b934e626b803b029934de0098d3716e22dbc5b58b750d6620245af8b5d10e62c544d68ae502f305e46964d37873a004c0bb89d5131e26345b580b1000e2dbc57686b30f862dcc69ac7b90f5a1f143b58b690faa19443a68ae313562a2c26b84d9095612043b14cf38de22d8c10c8cf29a670534698cc830e9134962d1850f0aa933ce1fe8b7307c62d745b7839d07c206840098b5f02ee27544c7898d14820e3467986ed0dde1b6c5b585dd0162199c003825716c211340808d07029a3494697ccdf139133ce1ce83e3002633cc0bb4d2d84ae2d82378c2190de1304e5bb8737182534ae1c68d299346292a693c37700ce0bac185832e97c72f8c5b84d258482090c01b8007131a26444c7899313aa278c0be85cf0359348e501824298cb31943a64d218c4218b40f14d1f903221c268ec6b30e9930b661688809a37179431c8d1997ce05f268bcadf1a2b2d4c5504bc586f62f12689c007137a344659e898c9a1f280c4d98d0d95be1d22685c44908b6115c5bb8b671172301c4758c231252259a683c6f70e121c1c5bb8b6d117223ac494896510a2308a302c44d1a0e18142ea4d098c2e06b2683c70303520902682c899125509765ae825d16b5340e61b886e9a0321c461b874c98eb209c43846f199d6098c5b781c707fe2dcc1fd8b6316be1acc37886ef18ea2dac5b88cff8e9a33e65718ae5135626b45458b1519e933de3d888e70ed623f44954cf5995214c443948a5860e2d9a378cb6f0d66070c0e383e507fe2dcc1fd8b6316be0e740098b750de21b645b587c30f621f1c3de8b7116d21dac40487d50e9a2b8c57289ab135a2a2c58a8ca909ae21a42f784810f1a05fc3b189d5167a2bb2378cb7503422dbc3598cf716ee33d45ad839d07c2004c05585dd0de222e429088a50cc62da43a68ae313562a2c67c80cd137e265c4ec8cfd82fe17bc26c48a596ea1acc47588a5076633e45b2837706692ea611e8ba90e9933ee2ca8b6c99f31f0c5b8880b18f533de384845b0e8e2ea41204cf596be0e7400985df0dda05fc679cb7519e32754677c98f148233b621a838c84c72d6c5af826316b930be02c8c2e99d72d6c5af825916c13396090800e80cf016c0334ce38f7a1daa670cb1110e528d651a8b53161d328e32181d098571ea461549f5972a2db220ec14d045f0d1c107cc6b139106860d0820f16be02140f2801302d202ac6728b6104561b9c5ba822f083a114c21e8ca2845f06841078b5f02d202ac0f2822b002602146718ce516c21b9c5ba8ceb045e27d423d484996e222045b3884916c527d620c83a1194606745348a6d136626ac50189ed048a1a4c0fb89f5131e27540bf85e503a108be670820f010a004c080822f000e11ec4c68a6d131e26ac4ea89ed03a2179421e817e99d70f941f88435194533a659c89f195d227c24fecadb13f9339e084814c99cb0684107825b16bd16fe2df8b6899c706841078b5f04ca2d72670c1a1041e) (ReplayFast.packedGroup 6 0x2db21cec4a30aed071e27c84fd17f9070e3d687b9172905e637486d70bb905de384845b0485031e030806d001d01de5b780c7073a0684009807702ee0f940e181c702f22d8467f814d1392273c4d989ad14062b9411e874d0be217ac10d8c98877705fc0ffc99f13b905e60bb83fb16c60ffc5b981c700ee2dbc063817900260eec5b881ff043602b40b7874d15c62b944d589ad1516273c58a8cd883ff0fec5b183ff16e6071c1ce801303fe053466689cd139e26ac4d68a8b15ca1d342f5868702fe27544c78aad0baa184c26b8bc283ff0ffc5b981c7073a004c055808303fe17ac0bf89d9132e26fc56780cb0c0a2a2c4d58ae316261d2c34386cf101621ca0ffc08307fe2dcc0e383fb07ca2dac1ce801301561d3457189ab151607fc06589bd137e263c4cb898d13b2001c0bf81050bde2d2c5b641ff82d202ac5af822b048e09240ff81fd01062d8c1ce83e1002611043028b750bbe335c67c85dd16ce22f415983de96972f8c6134a59895e001c53f8b41132118165b5817f13aa263c4c68aad000e2e3401d8b6d09ae2f8c5b443bb997a05de03b8b6f018e050c0bc860516e22d2c0bb820d04e105de5b0839d0342004c0b480ab16be05dc4ea89d9131e265c4f08a4114b22b3c2f88d0b0776001404080af199e280c4d98adf161e33d42f5822b1a12111c49088729a17020c1dd4cc38b3e330a5f1c59f1a1518165b78179018e01dc5b58b4b16c20e74009860516ca2ea45f1821b190a33d25f1cb6b16c218145b28ba9073a06840098169015605dc5f189d513b20014040898f132e27845208acf0be2333c50189b315be33d42f58b5f045634241c683e707c62faa684c413086a082c34286ce999f08f412183bf1a112ea608381091a2118165b0839d0342004c05e80af02ee27544c7898d13c2290455680070202333c2f58ba90be208f41df8604999f0e742f88cf515be10c44d9838d14060efc11e436581f2042c5b3836f08e621341b283071855168e2d18cce9a232db45b385a3109e0dbc4404a4b949617544d18ab699ff0e7400980830202001c4c68999131e266c4de8a47071a10c410c80ca99f3040c00389990862266c678ca470719335e1ca8cb9913224ca654c007023226445a089c2934f12240bf89a714f12e365c6810519990eee1ce81a1002605dc5f189d51952263c1df83bb131a001c080814d1a5e08f2654c39d002602f40bb89d5131e2904616c43107192f8e00980cb1a8605da5d4cd2f02992e3e5b685a30f852d2e5ae82571a75269e4cd89da8f87156c2ab8025171d1bc60a685659a82273215ccc2d16ed01de5b780c7028605e41ce83e10342004c0b480ab0a4202fc05880c116be2d9403b86f103820ffc1f283fb038e2dcc5b187c316e215945ba8d65045609cc4d38247049207ec0ff82b906d62d9c5a58007131a263c4ea817f0bbe177445e8d48969703045b280ab006a040c007814d0516273401989ab08fa2a2c65447c792da2dda15cc3350516003c15c83df0f8e34fc46c88df117a181c2ee49a7872a07f41154077818e02fc058814302f22dbc0d0801300ee1bc40e08273017e2d7c0b480ab00260e740588b7103421bc41ff83e5038e15945ba822b16e60fec5b181fb03fe33e4600839d02d21d343a585eb0d6a05fc4ea898f131a2ab400385d5006a1824380800f0bba2ddc012889719ee181a2b2c6c50e9a2b845728cf1134e26b40bf8a9b1696273c58a856502991bc65af839d16ba05dc4ea898f131a001c696839d02ee27544c78a410be204040a689c9139e26cc4d68a0315ca090c6b0874119e901de06380bf01622dbc0d08013197a01da12ccbb1071901de5af839d16ba05dc4ea898f131a2904556800704b22d8c03b8b6904ae2d842f881010de2358467a86b51a351bc656f8ae3136626ac5018a8b048608f438186fd007e175468d8d1084b30e740bb89d5131e2ab452089e116ba2d7c1fe83e316e6095c5b08101029a27244e689b31356280c54586050bca335a101cb710de22da2063c20317c60fec5b181c703860f945ad839d16de02ac67f8b6b04b22d846ad8b6d0b4a2f645b380c716ca0ddc0b38125023e32e400740c78432115c0d0801308620e34520898f137a2754063817f01062ea25ecc37117b1359e40c882719e611cc5bb4d6591320a241db4d638b4a04a40b34d4985ba0f7a67fcb6f16b62f8c65e8b7107f62d8c1ff8b73038e070467f8b611a920e740098cf91ac31d343a585eb0d6a1c0c6afcbe702fd2ea62f58ba899ff2dbc67f8b7099cb046c6724d5d90aa2d9a64ccc9902fd356e38381c703860e740d080131ab61d2c0418aeb047e35564d88a0c9343001c4d189a084072d6c5f183fb16c6019c04081c7038605e41ce8b6f0342004c055820316d609645b08d5b1aaa2db212ccb5b04b234ea6acc4a709ad35562d285110aad080e5b7817916b62f8c65e8b7107f62d8c0338081038e070c1f281c1073a06840098d5516c2356c5b68d4916b6058c5ad8067023e01d45b48d5906ee080c5b24d5b8e0e1d2c56f89b31406090411f85f102262ec26accb5f16b6019c03a8b6902d202ac08f820316ca08ac051833090af215c5bb4203901a080c40c886f16262c544d589ad15162b943a6852f09b1264e4c98a7e84072d7c0098169015610c4115838d0406029452085990b2e))) (q (ReplayFast.packedGroup 6 0x2d6c03a8b6280db2da40368b5c83c307845ae407396d22d6c0398b5c80d301a45ad406596b601945ae406b96c601ac5ae42e585ca2d8a649cc9316d1016e5ad805b16c505860b08b5a80f30b1c0e0814300f101f616381c10286132c03e4381858e0cdc18a886707010a661638298852f0b1c18a82968f9f232426582c70f9d1f2e16388c910ce1f2a5cdcb6f17362dca2a2c54516d5151e2a38b6a8b0316045b645178a2e2daa28ec5210a3930662ae8c1916cd147e2ae851e8a2b14545b545138a262daa288cb6b0a222db22a0c54116d503d618a820d0a4203d2077c20d062a050c077413d8aba050c116813c82770cdc1168143027504fe19b822d0286157409f425584aa2d822ccc59916d9127e290849e832f08340cb41958382065224ec4cb09391a0e39f88c90382132c341466396d2198c5b9465f96de197c5b941bd837a2d82193c32716c9039e5b280e716bd03860708b5e81cb2dac5ad80e516c90dde5b28b6306ee2d6a1b5cb6716ca0dac5b140eb96ca03ac5b540dd96b603745b2436d96ca2d6c1b68b668a371574290851a82830cdc2ae822d02810dfe19b82c702860c541bf4383866e0b1c0a188670705059e0b38b5a81d32dac0748b5e8b4b2dac5ad85a516d916865b58b6f0b422db206ccb6b01b22d92069cb6b01a62d6a06fcb6b01be2d6a2dbcb6916b616dc5b545bb96d62dbc2dd8b5a8b6b2dc45b485b516d516e65b58b710b722dba2decb7116b616f45b5466b96e619ac5b745438a862daa377c6ef16bd15262a48b6a8a9f153c5b546df96de1b7c5ba46ed96ea1bb45af46e796be2dd43738b6e982f2dd460b8b6e8daf2dac36b8b748da32dac3688b6e8dd72dac3758b5e8dd32dac3748b748dbb2dac36e8b6e8a9b15345b5422984522d7a371cb6b16de1b8c5ba46f3841a148439f86f28deb1cfc48a820d0de91b6e5ba86db16bd1b665b586d916bd1b965b58b5f0dca2dba399cb770e662db2390cb6d0e422dba391cb770e462dba39bcb770e6e2d8238ecb770e3a2dba2bec57d16d91d3e3a78b6e8e771cfc116855d0e751cf639f8935045a1cf2397cb610e5e2db239acb610e6a2db239ccb6d16ee1ce45b0473196ee1cc45b0495992b22dda125c24b16c1094e1298b608e572dbc5bb872b16c117c65b785f116c11c965b0872516dd1c7e5b0871f16dd1d6e3ad8b6e972f2d9c5ad8b9716c9261648a88c9126a219c4c24987922a24d439f88c9130d1d462cb87510b39215642a885b0ed503865ad80e116c9375632a83ff0e9a374e46a896b95c6259659a8b3287b325ac1ec896499c7202c40686ef96ea1bbc5b5466d8cda19842ee46778cee2d724b6c96b12da23f445b8ce29ba323f4428896a9b9f04240a54dcd821626aa667cccf0aed0d9e1af83670fde217e3cb885e9b9722ac45484ad1a9317546a48a7e9b930cc41738332856706cc159840507bd27464438885154126be4e882d1135e289a6e3c1d319d2235a6e2c2a305422bd22cac5110b2926c64d88a3e9b531efc6d44dc388b637060848717048936fe28785949b7b12c42ca4dbb90e2052c6dccb191b6f2ba44e84db5910e22245254c99812a32625e0c6dd178136ce3cb879912dd36c63b387690f95292e525838c9b5f19543a54dad8d8a1d226d5ca35068d36a63d9876a9b4f19546664da587fa11ea6d1c3fd19fd3686698814e9a1334245b34d9f936227ca6cec1e903ce09626cdc19f1b092ace55985d484d309a45ad43ab87560a626ccc27505a5324e6498b5c9947067c651484388fa1362183c843060d365e055814e82ab05545ad4d9594e613644d88a909b2729bc4d6c9ad139e053a6c8cd6f029d318e03380d11a4e331a477c8ef11e22e52547c9af151d0d8e1c68c6303f10c1e18383629b1f16b46b44d8d88b225122afc55f09a5362e25284d69b13120429f4d8787fe33fa6c2c5d515662c2c0cd8999000d360e2bb8a8709ad36060f581e717f9342e2ba8d0b0aed156e072855a925b24b45ba4d7f94962fda6bec4a30c22135a6bdc3fb1af3322423d4d778ab62daa6bac36716cd26364c680069ae7002c006807a9aa702fc0a7446796ce119c6a944098812103c1ca4d719896051a6b7c9b113a511b62368b669adb115c4ec8ce691030de4440406f80de018c0074d6b86c62d9a6b4c3790f72211c4404d618b2a166c3f6851c9a5f195c0e98c4908f50da61b48b6693370914121819b19691ca64cd872880ff34bc121407d80fe002403e4d5b835e353e2ea89e31a932d045574af58ec62bd40034d4388b233fa69fc65709b134ee08384571a5b27640a24a1f96ee2dd447e892e933f0ecc14c499d933e13444ce8483000d268e4d18a1e9a370e340d78a431682278a688c945128e23bc4788aa1915622a45ca49b3828e27244d98aa10aee15d42528d0b89462f0a684c30306bd33fe4ec814e99f3115c1214cf5919e1e4c1584cdd9a962cda66cc575199f052466e8aa086df0dbc5b84cbd85620e34655ca191682290a64cc021001d309e02f806b001d2f0e27c84fb172b17543b18d4f15652e36395896a969720ac4364acf8dee1c5c556c96b16ed2776673845b13b32744655847a937f02ac0608335866a2d924dec79509ad118614f8461069126ae17a845f068d265e0d781d0931f305c47e88bf0ed51ca657987628c0b2bc43b145f18e52) (q (ReplayFast.packedGroup 6 0x2db2287cb6d0a1e2daa2c3c58716d916162c28b6c8b17162c5b6458d8b1a2db22c7c58f16d915fe2bf8b6c8af72db42bd8b6a896b2da425a8b6c897f12fc5b6412b96da2d9c0958b5a97f3315c5bb484f96da2dc44278b6682732db45b3813916c104a65b68b5b02522d82426cb7716ce21345b8415782ae2d6a176c2ed16c50dc65b38b6306e22d6a1bdcb6516b60dec5b8436f96ca0dbc5b3487f90fe2dc243cc87916e10dce5b38b7106e62d8a1becb7116c60df45ad437596ce2dc41ba8b5a86f32d945b8837916c51b565b786d516bd2e965d28b6a8a1b2dac2868b6c8e5b2ddc3968b6c8e372db438d8b6e8aaf155c5b545518aa22daa2a9c55316d52e1e5b48b5b170e2daa5ebcb6f16ee2d6c6048b6c976b2dcc5fc8b768cef2da433b8b6e83bb07745ae44ef89de2da2270c4e116d113ae2758b688ccb2d743328b688ccf2d743338b728cc32dbc3308b5c8cbb2dbc32e8b6897432da45d08b6e8cf32dcc5b7867916b919be5b9866f16d1139e2738b688cd32dbc3348b688ceb2da45b7867516e519fe0e0873f119219fa33ec73f0996232433e48e591ca2dca076cb5f16d603b45b240e396be2dac0718b5a82a7054c5ad432986522d9206acb6501aa2d7a068cb6501a22d6a113c22716bd036e5af80db16b505760ae8b5a819f2d7c0678b5a81af2dac06b8b5e8da72dd43698b6e89c7138c5b444ed89da2da2279c4f316d116ae5b48b5b0b562db22d3cb6f16da169c5b444e589ca2da22cfcb6b16d2167c5b6498b96e22f5c5ad45b396d62dbc2d98b688b832dbc5b485c116b516fe5b785bf16e1260e5da8b5a8b532dc45b485a916d926065b88d3716d516b65b88b6f0b5a2db22e2cb7116de17145ad45af96de2db42d78b5a8b872dc42e18b5a8b632dc45ad85b116d9097e5b08b5d04be2dba12ec25d16c1096e5b08b5f04b62dba12bcb5f16c2095c5ae47538ea62dba112c22516bd09865b7826116c1076e0ed8b5c83b307645ae415b82b62d6a0a8c15116b5088e1118b5e83bf077c5ae426596be2d741328b6e84cf099c5b7415982b22d6a0afc15f16b51d563aa8b6e82c7058c5ad495592aa2dda4a7c94f16ed25464a88b7691c7238c5b9487b90f62dc2493c92716e925364a68b7692a7254c5bb487590ea2dc24bbcb7112ee2dda4bccb7316de25e45bb497f96e62dd44bf8b6e92eb2ddc5b7897516e925f65b88b7313062dba4bdcb7116e625f45ba497196ee2dcc4b88b7492e72dc45bb897316e9230e5b88b7712f62dba43ecb7116de26045ba47598eb22dba3abc75716dd1f2643e8b70876b23241da4681919224d446143159192132c0e086808537232448a88670e7e262a106c4cb1192219c3e44143862a0a6a07bc315041a050c29080f681e30834290814301e12fd65b38bf516b50e1618a82c70286219c1c240f3841a0c54290814301e509c6106873f045a050c138427383821cfc0a1822d04e509b6106873f038208b40a1826c918b30845ad47cd8996219c16387cc898f132c26344c38996157426144c98aba1322262c55d09961312431c8c9126a231219bc33710ce15744314861866e219c49a886090b32ddc42c8b6689371484265849a9147232445145978b2e2db2605cb7516ee302c5b7436186c22d9a5f2cb7317ca2da25c0c52117022db2488c91512212e162ae8b8490cb0cdc2ae893510c92df65ad8b7d16d9244e49a891292df25bc5bb4c1596e62ddc60a8b6e841308341044207845a08341034191841a07040c8426f8e7e08340e0822d04dd30165ba8b77180a2d9a607cb7316ee2d9c6078b74980f2d9c5ba8c0716ed08ae1158b5e861b0c345b34311862a0c42184c30916c922964528b6486bb0d745b3435186a22d9a192c32516c90d361a68b6686170c2c5b2430596ca0c145b3430f861e2d9a189c337062524c64988b74925724ac5ba42df85be2d8a1acc35916cd0d6e1ad8b6686af0d5c5b342e185c22d8a16bc2d716c50b6616c8b6286970d2c5b342b596ce0ad45b142c3858e0b0a16ac2d516c50b7616e8b6286a70d4c5b342bf857e2d9a162c33705890af615e8b6685770aec5b342c1858e0cdc16048c79192231a0dfc22d037d064e0e0820d0325300e5bb8c0316cd0c0e5b3830316c924364868b76920f241c5ba446996ee11a45b34477926a08b423b435586aa2d9a128c25116c109261248b6092af255c5bb4475866e08b423a447396ee2d842398b6688db11b45b0446b96ee11ac5b0426b841a07040a1822d04d5164e2c98b6c8b37166c5b6459d8b3a2db260fcb6f16ee2d6c5b38c1f16d9126624c8b6a891b2dac2468b6897232dac5b68b9116d1125624a8b6a89b7136c5b4448b96d6122c5b44497892e2daa2a5c54b16d512462488b68891f2dac2478b688927124c5b444dd89ba2da24c4c8c910ce1cfc49a898897e72d6c5f98b6691d723ac5b941e383c62d72134cb5d04d22dba60dcb7316ee2d9c5ba8c1b16dd0d3e1a78b64865b0cb45b2433386662d92499c93316e924be4978b7486630cc45b24c0196e630045ba407b8382132c163807a8b8f1cfc2ae852110ce132c2e347d18996232443382c70fa1172e39f81430aba219c26585ca8fa70b1c46484cb10ce1f4a2e4c73f02861484265855d0b91173639f8867099614840a185cc89bf137c5b4406396d2018c5b1407596d2) (ReplayFast.packedGroup 6 0x320c0a34b7391fa331a5b8c38f07220d846b58477024d2dbe49589330d42244a5b6c44f08aa116c68d4b6b9682290c1c64b67989e1d2a5b2c5970b3218a45fd4187830e019c08e8b63998e0b845b1418790f6061c0b3843f044d061e0938bf5030e09bc0c64b63861e35aa5afc53f0a7612045e14b5d87fe36bc4b588d692db0ffc131466f92e621345f48bef0f72331c2d885c5180e23f43288473175a1c1c3a58ae715d22ce44958883076a235c49783ff0d3a01c467b873a8cc7198c33785dc8fa721141ec47d18fa61d943e8475196de1d445b6485596da21545b343d987b22dda49acce316bd19b65ae866d16dd219e5bb8b6316ea25b45b9455d96da2dd46e88b7686cf15744338b67126a0d9a42fc867126a157442f4b6196ca37245b142b396ba2d8c5b382b316c116565b5859516d92da65b88bcf16d1267e5b48da916c50b1e163899e87570b1c1d54c9596e232545b3440996ba10245b9406f96d201bc5b14d3796da36f45b4484796da211c5b84cc796e2331c5b1452196da14846b0484596ee21145b84d099b662dda233c46716c1318e6848b6496b72d6c5b18b7118c62d92693cb7116c62d946b48b6c9a4b2dc45b28b6316da363c5b7455b96d62d6c2ad8b64971b2d845b78b8d16ed22065b88b6511022d8a183cb7116ca0c1c5b340c796d2031c5ae4c2796ba309c5b14bc196d636fc5b6498f96d62f045b748c996ea2dbc4c78b768997219c46482c71b61070616384cb038235ca668ccd116c933ce5b28b6719e62d8a690cb6316e62dd46b28b6486cb2dc45bb8b7316c20d945b24cb996e632e45ba4ba996d62d945d48b7098572dc46158b72865f2dc45b1832f16c92e9e5d38b708f872db43e18b6a971f2dac5c78b7080cf2d6c0338b62985f2d6c6178b5c99ef34845ae4cc396e62ddc5ba8cf716c52f8e5b48b6d19862daa39fcb6b16d22dcc5f18b6c83872dc45b18b6d03862daa03bc73f00ed335e5b98cd716e9304e6098b7297f7132c5fd4d0596da2dc46928b6a99cb2d945b18d2716b533265b68b6116d6358c5ad45a396e22d9c5b685a316d52f665b68b6316b62f645b34cc196ca2d8c5b08d6716cd32ce5b98d0516e905e65b5817916e9329e5ad8ce516c10ae65b882b916e52f165bb8b6d16e22d6c5e28b6490972dc45bb884b16d9323e5b88c8f16e52e8e5b48ba316e131de5b88b6516ce33245b14bd196ee2f445b34c5799822dc2611cb7116e631dc5bb4bab98462dca42bc85716d9216e5b6885b16cd25866ae8b6c90a32db44288b7690a72d9c4298b7692bb2eac5b8484196da21045b8483f96ee20fc5b8490b92162dda484c90916ed240e4818b74920b24145ba495b92c22dda47ecb7511fa2dda0c6c18d16bd063e0c78b5e917f22fc5bb494b92b62dda494c95d16ed23064608b76916f2ddc45b8b72924b252c5bb41fd96be07f45b0489d913a2dd246dc8db16e5236646c8b7291bb23745b9489f913e2dd244acb73112a2dd248ac92916e9243e4928b7483ab07545ae4247848e2d821afc35f16cd22f645e8b7291772dcc45d8b76837706ec5b0489996e622645ba48a191422dd244dc89b16e508b648a8935121d082e116820a831306245ae418196ba06045af418596ba06145af418396be060c5ae418b83162d720c3c18716b906e60dc8b5c83af075c5ae41b196ba06c45b041b396ba06cc5b0440596c610145ae45918b222db22c1c58316d912de25b8b6889672da42598b6c897b12f45b648b991722dca606cb7716ea2dcc5b78c0d16cd23fe5bb88ff16e921765b68b6710ba2dda60ecb7316ee2d9c5b78c1d16e9257e5bb895f16cd258e4b18b7692032ddc4808b7488e32ddc2388b6088df2ddc2378b66881b2dcc2068b6288172d742058b62881f2dcc2078b5c88232dcc5b1841116b92fb65f68b6a91bf237c5b948e791ce2dca3ddcb730f762da2177c2ef16c51ece5b487b316c51ebe5b487af16e51efe5b487bf16c51ec65b987b116c523864708b7291d323a45b947b596e21ed45b947b796e21edc5b447a996e21ea45b947ab96e21eac5b4487790ee2dc2278c4f116d113a62748b688cf72da45b9867b16b930866598b70852b0a545b2428d96ca0a345b142e985d22d8a147c28f16c50bae1758b6285270a4c5b242db85b62d8a148c29116c90b9e1738b6285c70b8c5b144f589ea2da23decb630f7a2dca604cca716e50bc61788b6285132d8c1448b6485172d941458b62880f2dcc2038b6280e32d740388b5a8f732dc43dc8b6297d72fac5b84bef96d22fbc5b847ad96c61eb45b84be996e22ddc5ad8be916c515562aa8b6a8ab315645b541b5836a2d7225cc4b916d106de0db8b5c897712ec5b444c189822db202ecb6900ba2d6a030cb6900c22d7202fcb5d00be2d8a02ccb5d00b22d6a100c20116bd08161028b6083f72d7c0fd8b608b1316245b6411d96ce04745ad4b8396da2e0c5b5412396ce048c5ad412596da04945ad411f96da047c5ad413796da04dc5b3413196ce04c45b6411b96b6046c5b0412d96ce04b45b0413396ce04cc5b0412196b604845b0413596da04d45b0412f96c204bc5b6424d849a2d82093cb6116ce049c5ad424f849e2d82370cb6f0dc22d7a44bcb73112e2dd2338cb690ce22d72339cb730ce62d72393cb6f16ee1c9c5b644b196da12c45b445198a32)))) (q (q (ReplayFast.packedGroup 6 0xa7419d8d6a947f057412e826102be036c51f83fb1bf2195413a8781052e03945e986c712e631946feca2914e60b2c23d829d1bc137ee38284b5030d37e64bd8bd2947f0ecc0ae815f0f2e21d43c08a3f0ed537de498822b1beb1abc489489f84521d9c3b2889e9be723b44984df1991236926f7c9cf03a62c5c4f74229908e374464a40db81b621d406d887d12f608a43288bee96a3042412b4a5181d2003a114ca51019e036c43e897312f60e5c5a8822917de331c4e9814f139e273458b8b3515ca2a2c3a584d70dee1c14250850f0b25274e43e8bef12e602ac05e86ef038635dc382847d133335343a5422993021c143a58ccd15d6041407f8a7514e6274c0a780b9000e08a44cc4b5194a21eb406780db10fa25cc4bd8cd101b203ac055800f16a226046f5c14f18db1c1461ac9cf186a1d2a5a8ccc716e2116467f83e107fe017c6364a518f5a033c06d887d12e625ec1cb8deb17de331c3288b5105122dc44df845914a233fc1f08c6c9bdb10fc12b4c6d871e0a241968b7105e20bcc3fa8459058a0a7402780550b2e3774085874b18da0d026f5c87b01b537a63828d32948f361c64940db81b62faa450c44908ae1ce43e340db948e036c17080cf17de331c43b865111fa08bc49586b3110622843a68aeb15ce29d457489d3167223344538bad0d3a17743998ce70e6d379e3a68c2d9b222baa523c0db148e08ba469c89311a5291e06d875505c126b6453888311a50b865e9883f198d08be5b9892e81b70b8406d8a470b5a20e42dc85bf08b2033c1cb8cc70faa08bc4d68a43887e0992117c5ad021616e4144832d137e0bcc1178a4295e72f4c3dc8846948f033c06d82e108b22bcc6168d93148d30b605580c116ef1b8c5b1cbed17a52bce144832d11021fbc6634a4788f610fc1ff8264948716b4506c10b029526b632b89ac85c30b841448b7685c30b84663489f87221dac44f8b6e85c3036c0678397071e0e443ea88490b7e16e42d680c105c226b431b86570816097c0848a0d1902052a506ca091b86066421f818303c50b864ae87d505c226b432b8c27061e2d8c1b08477025926b6060814f139e273458b8b3514de2a2c6c584d909021d8c57982299616291c50640db819e036c5f787b9198e211c5e9898104522dc406083970ca226b45214b718512376a114c0db0f5a1ee44238bd31302331c5f78651019e0e5c22c8a51045219445a8ca43018226b2114cbd31302033c1c7828919a20cb404c87f3125624bc6eb82c5001203c41144a51872e0bac4df814f19fe273c1ff8b17184e290c185832c8db71bb436d85dc948729bc572874b0e9a1c0437d86bf0baa2ad456d8a49141b283422784550719283623d83e71859036e5f78705019e19443a58aeb14ea274c06d828919a20cb4055814b021631da06dc0cf0e0a19443a58ae715d22ce456f8b5316a22b9458b8a8d15d629d44e980db018217240a5810b1091036e1cb80cf14e6274c06d8a0d0dde24cc497888311da10c4528847b12860ffc1f388ab071a34e45218b4113c606b46e1825694a311e446b466f87fe095a06dc0bd029d033e3378b7100ea01c406780db14a22fac32b847b14da2f4c59a8cc71666235c3f58de5910624aa06dcbe908b22122067c87516e201c44bd83ff019e25cc6f0847b14da2cd459980751a5e05a432b82eb05de036c46b4b71819e19bc5f58dd717de331c51f887d12e621d43288b710d66378462a8de49bc3112422c845b024e35d25b8cdd712621fcc3f88b7108b237845758a7514e6379623d83e107fe0bc41448de3887e098a6f0cde10ca21d2a6f0c6f70e0a1c240948598947f24ac3f58bd2819f19bc1c780cf0f5a331c17082db17a621243f787eb058a013c0b3832d125e10fc11440cf85c2033a0c3c7050e1204a46ee40cf92e621f44bd829d0cde0e3c067845910ea2fbc3d68cc705b60b7c32882c500120034027805502ce061c51f8ddf887e03926eec6f70e0a166a51fc6c701ea0cb43a682f30fea2bac2cb8a75107228fc1a141878ca233ac11382630e12377a067c2b510fa25ec5f78cc705b60b7c43a86511bba25cc43e897b0cde033c5ec8cd10e0a061c1318ddf96ba036e44183b6819f033c06d800e9bbb10fc6edc8a50659376628785989b1b20e46c64dd7875e0ecc178466f8cde10fc0af8cd09ba31c1422c8dc88cdf170c2e28beb0ca216c44b6815904c633ac3838daf15d62b9c53a8ae914e62ce423d844908b62e9c22b8d7505be2354453866e9b9331443a54dbf925224b26dec7330bb936ce105872d0d5a16726aec2b705e21e5c033811d060a35aa655c973072232ac35986c701ca16f419a83311aee0ecc1498291114a127449885d9122532ae4bd83fd0ca225cc6ae80e50b7a0cd4198827505260a4418288a517ea003c3b58167006a1e2402c874d1baa2bac4568a7514520b3c1588cab17ed35764bd83fd0ca225cc3a68ae515ce2c5c5748a8d1672235c46a88ad072e13642408d5c9b6322944cf4da997a6363e3db8c949ae722945b44d698d661b1c43e89329abb11fc4498b1d167a3572578c76316022cac5784d679152251a671cae115ca2d3458b8a9b162a338a5afc53f08fe2d7a6b2c19900ae358e25084d697632ec45fb4d61897e307a6aeca4117ed338e3fd88690fc214ea5e7ca4717ed2dde63b832c96eb) (q (ReplayFast.packedGroup 6 0xba416d85d70bb21a04105824704920f7a2a5c3350f02002c0168e2f1c6e08ac497842912f60c4c3b487ce89371dfc2a5849b01ce33b601883348a971dfc6108b690fe624c430088a3093e0ecc0738334898704fc17586b3098616d45b482030fde1fd45e9855712e602ac6a144c3827e0bac359854b098621ec4bd89731aee154422c80ab0fea368c66344c3926624bc3be8e370132130a2a5c13f05d61acc3bf8a8b10f6152c49983350c0200c424e4a8b8efe092c0758099093a38dc30089308497155c19a87f5014e00c46638e371a9e24c209fc2eb0d661b143648e45027e130c125898113ea3972125c6b305d61b1472286c9027e130c23e86c10d6e042c72f876906120c2c3fa85570b6a092c1f08a8b0f9e0ffc61383351aca0a2424e800f072a17dc0da8a7295172fac1f783e3029a273459a8a8b191e18e42ea8ab515b62924676424b8d66391436282eb0d9204fc2618e5f0fea155c43d85b506121fbc3f987690216092c5f5814d139a2cd419a8a231b31092e35986510f9e374419a8d65051212741ca85d70bb2180c1ec873b049608aa5b3c6f716cd397e09f8e5d9c8e2da2261cd770ab226042da88770fea029c6158cc70ed638dc189851f0ca20ff43cc84230d4a37444b7413f8ece1edc3bf8d770ab226043b280a70626147c1c883930852176c2ec822b066a130c016819503aa0a34007825703b20b0409f80569c8f0cd47238031062612742148e5b8c0608aa72cc787093928ee58b8a3a9caf15d427b85569cab26040e14e4f8a1e1fda175c6b3065a0cc413a80291c8a0bac6a7893312f625cc1fe84591c9337fc23d4a418f020a62175c32d05120cc472286b3198e0bac1ca8e49120a24c2175cbeb17de194416d82e90f5a331c72280ab0d660bac499893112e621ec43a87f108b2392c4e780f9020e2d942cb8599037612fc340825307bd273e055814b1482273c58b8ae5176e1d2c21986f701aa04d42cc42eb9c9e220c146828901562fac5f782e905d6228c1da86510bf2052c4e78b17166e235c1ff81e31c9a06d4729c27101a9393e722810702162fac727844908b225cc39c8e518aba331a727c28d051202ac45183b50bf20ba41758d871c9b06cc0f14e49865a0a341988e450156104c724897b12e6243c22c8e4d1c9629040838cc70fee143c3638b9f9b0e095a520ce450156052c4e78b1714de2b9423d839907ce0e345208a49167a2b6c52b8ab5088e2e7c31d87010e95392e22c810b1072392a726c4591032211c0858e4b8e0a052c4e78b1716aa29bc572894708f6232c3a54e498d6624bc4828cc69c8f002c05380a30aae156411585b50f0e180c24e4e458d8a1b240764e43841608aa720c709020e333271fc6a50b2d148e29184d09c7b166c2cb86a50a3938ee6b58d7508460c4271cc3b5045538de3f9842b06251abe357820a9c6b22941984e339c62003a06ac0d501ce003a718c0d51c4938be0738cba9933011464c4e2d92ba1fcc1b04a6594ce2992715c601093938a6452876a9c4f0364712c305066135960758cba9a9f1e141634d299a9e06b25fbcc7706612dee355896e962b18d42ee4ae78612331a53ac1090ae929ce0c281e294532024437432988e60da2114c14f01eb36e443840cf82b6098412e8ca702ba0ca40678229088603d46ef49f397ee300207ac0f5001e10fc06840f58d8e0fec00680f514e6194c3a68aeb15ca29d458b8a2913e62a346b24a738d8e389c3a68aeb15ca2b9c53a8b1715d229cc58a8b3908f621cc4028b7b11aa38925fbc6a112552dee5bd83c715ee34a45fb4e278caa389644c832d1c42389c4388b1b14ea29cc23d84591c49389e4148e25914a2f92710c9711c3f24ac70ec8fd17c938162ea8287156a2b6c5094d7383a20b440cc829d00ad35960e882d1053a3592655c8190b2d08a62218228913f220c46b42b992ee0ae2114c2291bbd093e32a81d103a60b4c46a88d7079a18740b7827b178e356c37d87468453098412e822912f61954067815f02ba0ca412783fb087e1b1c196874d15d629d4539847b08b232ac6b9422982be057419480cf049e2f4c130825d07f608a432a889e84530fec61087b50ca608a2127c97317a60e4441f884d087e0344189832c819f0ca40ae8ca702b6057c70e8ae5162e2c54221843f019e0344072800f1c3e38147108253049e1ce471182b51aea164402b4e23905221c2702c00f1c0a351415a4e0590e231d440c882b1c09388668f85989c3f0e4419687f50626147415a86ab0d3e375c4984e1d84c20974705874d04c2386e3638dde9c332fe42cd4e178e72166a70ac17912590ca622183289c1b1ce42cc4e0588e635d251fc65318410ca61d9825d04c228fc1948e0507f63832709c2d31c2321c4707ca23166a2c4a706c8190f2e1e0443887cb0ed60a5c58d8b150fd6039453a8b1712561b1c5398ae512e211ec3a4870508b22152705c6550ca63022704cae51c0f2c5c58a88708653098451f815d194e09740af83291c0b10fc1444e038a1e3806260876a98cf0ffc604432987f60ca432a865318ce1e0414b4c67876609d406880e5001e1b1c5f28c671bfb25c46fdc8fd1255319e6fe8dfb18cd0ca61fd843f065137fe5368b3514460b4a632c2f71b890ca613a80e506521b1c3a68aeb15ca29d458b8a2914e62c54165847b10e2) (ReplayFast.packedGroup 6 0x164c286850f174213d43bf848b169b1dac5a685dc9d1b3a3425a84b30962263c769809b0a1a143c2a3800f174217743b580270efa181a769c98f0b323a7e2a8871b1d3d3a362cd85970e36151c74647b18f7a1ec43b54ed18c863b3e45588d49d9b2ad45598bcb0502327a765cec70b36166425a84b10a22003c4c78ec9891e35da763c7210e36263c762c5dd1d87122c6bb4ec18dea39662fa84f49987165c611c50d0a8e19c427a4bbf81b203ac0074b5d80623962338c6710cca17725a9cb530aaa155c247848d09161bd434e86a10b260144259800f0ed6027c7274b538a1a143c2c4858d167e1bd42ee8d770cca12345c8876b009a2d363cc86349683143c4cf4b3f891619c427a4b3d8aaa155c2cc848b166b1a7437a4b2b8ca631ea594c125163f12d458bc5971617143c5f24b0382ce01a402e800f0a22155426f859695fb04dc6ba80550b352bee0a78af99b6e2c644394af78a222bb2577c50f1c9e258c2cc4aed8aae16642cb86291d5d2b6e32a840110e62c6c58c8d9f1ade2b6a149c3031c4e22943b582950526003c1ca8137057635d2574c65508020b4c51389f11b6e2b6e62781d1177e053256cc7bd19852b4e32a8b5c94cf25dc6114a5d94ce297252aca6714a9271e53389c69383299c4e049df94ce277a50aca67142928ce5338a3293d7299c4f54ab595b62ad2566cadb15b12b2656d8ad2952f2b6c54b4a8395b62a0a53dcadb14f5271656d89c493d32b6c4f44ac796162c0a54acb0b15292a065858a8094232c2c5084a2f961628ba50dcb0b143518165958604936f2cac4db438d96560e324cacb2b13292b165958b2895832cac5604aaf96822aba4dacb411369001e5a08006957b2d0459f4abb96822c7a55ccb41159927de5a089f693af2d044eb4a4d967a293250bcb3d142d278659e89e0953b2ba454e4aa995d22aa2049cb1701252ac659a8ab08c3f2cd430f43cf966a0f3a021cb350085264659a89908ef72d343bd4a45969a29122f9cb4d0be526a65a689a8803f2d3400f49bb96a626ea4d2cb5313491dee57c877a956f2bf43bd4ab195f61dea3b1caf70ec52abe5778762949b2bb43b1469b95921a6a522cac70d3526ee562869a8c3f2af430f45f3957217ca4dccabb0be5175655b85d4936f2ac42ea49b5955e17521e7ca4d079d0e36522838c812726ec04949a99372024a4d2c9b70125010e4da8042803f269400f49919352007a003c991000d3afe1bc80da97e3118c5f8486792e2219a697c3ff1a5d0d960848364998725c46614ebd92e224b2750c1091d4130764b88c1c981f25c46074c239172308a6dfc971125d25564aa8dbe9b9b20e46e64c0d92e230324c5c98b0b89306e4b88c1a998320ac6604bf397e6049a5cdc637173539be2d38e6e944718945114ebb88863002450c45911413ae6221892a96e30dac5b849f3912a27ca718c36f1c6135a63668d68978b16c45e24d5d86e2357267cc10719f130461cf8c109d6f0ff446b42e192e60b825eac5a917a90ace23682b29a4316d45e94c0b92ea302a5d2c6d717490c1e1b783068ab716f42ad484986e621225f4c97317d110362068d20982b25e460a4b9786da2e5a75ac5970b321cd426341a5834a0742759c133001d294606b8a509d6302f43648e809d5f1bac36c85dc9d5b36d446b4eab891e003a754c12f001d3a9e64c85969d4b14442cb4ea3853e0b42641cc8317753a863838ccc9d3f122c2ee4e8f90963a3a74ec045027536166518d8503a13a6e17a8a489d3309dc1694e97833e1c0c1224e95974613620d4c1a904893a4e45589469d2323fc5d64a2b968228aa747c5930e5a1772550caa111a93a365d084f49d17188c2634e8983a2074c0ce819b02da05ac12c41c78a76071c29f4e8788fe13626b1cd630b2d3a162eb873a9d0722b446a4e818ca2379a4f6c9ed166a281a73fc1090e0e39ea73bc1090e0e39da4f2cb2b13c939f6328874c9907320c5db4e7b8ca2333273cc131001d39de3628e7596ea1d22739ccd51a51264e3b184ad13262bba738c2a3053e3542737cba109ce1c6c2c94e6d8d8a1d3253ccb0b14f139ae28685929cd3221c47747258e3e1c92733c0dd001d2ad655a85d49ccb1c9c2cd4e639946074c0cd8bfe9cc306740e84e5f86060cc272ec5f1026a166a6fbc53b0a7e13ec27e848109062bd26ccc77905a5350e1818d46994b013c1614c6585460b422a5c54b068d1c9639285dc974717bc00d817e949329241c64b339a622a6e060814e951b042c6664a238bb61884488cbad0f8e109c4884a0395c22b945a68b1715362a3426b84a509462d7a4e7c3e905a1263659e8ca48d032cf44c641f58baa07d4549454b86920be463244c38e36177224dc8b717590bae13d82d285d30a74164424994da091e59a8a22827f04fc17586b309861b1c24d824717de30843db8b6904061fcc185892f126221ec4b98883076a11646d28a6914da2d4c59a8a0316662e8c31b8655018e13d4124822b03ca095c163c10702ed092605580d51c9612d2123c13f09861b1c17586b3048e02ac04c8e37125e24c443d887512f625cc441865108b2392c6d18cc70fea273c07c81070b321bdc5ae8256848f0cd43c0854b048e331c14c82c707220ec44998df712e5091e3c087690fe60c24185892f126225ec4b983b50766353c11583951146))) (q (ReplayFast.packedGroup 6 0x2bac63f81c11ac92a2e6bb849716ba2a2c1954f7f804616f4341812b0e12261c7b58d2715d631fc0e04f438efe12724b6c83908c615dc2ba89450486129425384f7011e1a5c3f285550aae14247a185fb15260044302876d09391a0e34180230b7a11044b6897b1ece2d8a4b6c0f90e1219443a58aeb1aaa05dc0f2896d17ea10fc7b3822b005e35da4b6cdd1087e25b27bec6c904c53dc67b88bd28d0716f422086831ef737e47b8c7b5108d1a0e09585bd0046118c78687090d06378a5a6c03f09a91a0e32880f907fe11ec5348a7119be313c122874703321acc6bb855713ea125c24c850d0b1a16243418b4c993b098c01184630e1209140bb86c903d6079c3a386390c8a26d45598b27193e327401e8c2906820d2447682f31032393c6154f6b8b7a008c32889870e8e1acc5b14f598c8a34a27a8c3fb1b91008e01181219bbe038a011c121004616f47a8855716d23d563fa83309c8f3d840b34ced9eaa2352090c0230b7a0ae47a8855b01ca11f45b188c312e604843288ceb0d9225666a68e7c824316f415c80231ea203945b188c30ab611f409080231ea203942ad895919da3c324acc5bd17f2008c7a880e513ea331c15c855b0efe1f3c3cd879d0aae14342888b6311863d6c5be89591aea391c1984f519e9e008c2de8f5116c5266621f826682431c1c3288998804716f47b380e500463d647a68f6b19d609844b98f7102ce329c090811b091e155434f8f4b0dea1da42eb85f5099213d27b8cf671eb203947b0c5bd1ee22da27acc0231ece3d8407285bd1eb216f40118bd312e63de62218cea9eef0a2c1954f539ea60caa650cceb09ae074c0e884d90946129c0b583cd091206bc4f58a7c804716f47b38ca11e9a230c4b9802301ca0ae45f78b690f561f547b881671ec6070471a4f7587260b0a7b1c0f90e0e03943598a6914e2337c6358c4f0e8e18dc31d86550c8e098c7b18f7388ae090c12281eb03ce07a45598a2f060233541a0829f1a513dc602e806909e2003c28b85549943008c7b380e50b7a32847acc845107e1dfc3c085550656029c7a54ca180463d9c07286b30b7a0ae45e988c312e61c1c328874715d62b945718c7f1aaa367c6a589651eb2059c6508cc71edf110c19883350dd61fd45ae8554994303e41fe8be10382235446b8bf51112221c0088f6f04860914221861d079a098c65081d29edf11342298d2b14fa122426784a509462c0a7accf670b7a2f4c46182b90ca21acc01187070e8e2b946a58aeb18fe03945ad84d908fa15540e083311c4e3d4e3fa8f4a960711342298d2b166222d20e0c4571b49008e7b380e50d6616f415c8bc51606230c4b9865100463c3409580111aca115c1fe8da514da29c41238965189e2f8446a88d70e8e185444488870dfa17544da8a15164e0a1c165829f1ea5008e7b38bc5118616f45fc80e51606059c7ad8f5916b63abc36c8aed03821ccc287833516fa008c25f800e9edb04a47064f6b8b7a2fe40948b030a9238327b4c3ff04b93d9e220843f0ddd3d862de8bf902521ce45e98e0d1c32230c4b9850d0a921e6c664804b19d63d842634f659ea23d327b1cbf50246123c2aa84f50d3e13247b0c5d70de92c0e2de8bf916062da47868f5f891e34127aecf5117a53d6e0b3826f1eb330bc02c811f1eaf14445b24f5583a20b441e48f53854622d27a8c44112e53d3e21f80e29e9b2f4c41f8b689e971a7c28f4f498eb63d1e391871d0bb93d1654b8a309e87268454c85089e8327246408d1515ca15c43a584a10c6e13d279fc48b1742177479ec7230eb53cee027804d07bd3ba60228ee89e73017432984d89e6f351c0538d470fea147c35586a515593cd644b889509393cce37185a10a1a3c12798c4b11a6e188427a4f03904a207c5e54adb8caa2b6c0838f030e06369a797c901125d3cb636186b90ba93cae2cf848d0aa13ca63c082f09e4f04dc0308f258b3e12d46614f23801200340774f219c1236ba069c0df01a6003a78fc137056a35d278eca2505a53c6e47e87b09e33215c428876a9e2f2ad459788b29e2b090c12281e703d23c4e0ce82589e2316946bb8bed091e3c345814f0f86920b441238a388d63201c13d86b09e1b049408f800e9e1738243a44f098b42155c2868ec717421d6a782c66b0eb61c842ee8ae9912e24ca56dcadb08022ba43b98f051632289c43882d10fae1e3c783c83d0c0a2c1a782c9f11b6e313c0e8814d046e36ba2b2c0f91706053423e85649e07041c56d84010caa2ba46d3814d1dc21f5c64387730dfa27344128c471796074c2f58ab49e031c243a44eff8bda122276dc5a10aae14445f68ec700de3b6c7654efd8b3e2d042c94efb8b3e3bdc0bc8ef997c6177277bc6e91d853bd645c873317593bce3fe8ef1903e21ba777c14f029a02bc05c8101193d3bb638d850d19f53bae092811f0aaa3ba6012800e9dcf1a7467d4ee580d2003a771c5fb09393b860838edf90e236e66dc814c812f161c25885510056123424580970bb93a7e27a87970efe1f2a558c7210b163a7a358c86b15622c4a04bc7a1096a1dac00787eb012e1ac276ec7ed133d3b663f68be48f3f1e7c31a4ed39db23b4c76d85930962263c2ab8551012a00ac0074edb9da614342c48ba1172213d2769c051009a3b4a76cc7210b1a3b5e38d898f0bba3b5624585509da7) (q (ReplayFast.packedGroup 6 0x2edc5758d6f198e390471388a5001e0cc415a80ab060e03e40a542bb8ca22edc5758c7f08b611ec21c843107ce16f4678424f8046093c4268bd312e61104723865105762bac5728ae31ade352c4b28f4f198e159445280ab177e373c78f813715dd3d3e1fe8da509ae235421e86190f222c0a2b2ccc7065e2294601828906550aee3288e7d0e961acc72286f70e0e35dc15d877f0ed61e6c2b28e189c8f19445368a710f82313c73e86b31c8a39a22decaeb1ade3bba15dc6511cfa1d2c359870713e9093e3288107049e110409f8c86849f25cc5e98ea117f1092e28885988047092c130824f1842092c1278ceb0046049c4d585bd01be034c067846710ea35d46a38b6905760c341ca45bd849616f41278023024e391a011c02304963da422c8f4f01ca3d8423d4f4f804611641258f6908f63d3c7b04f958b2e143c5b44f6194e2313c1278f610b7a092c12e86550046093c0b38cc9194e1c1424787471e231acc6bb424f8496093c1304de18f2e1f3c3b3886489ab286c4f3424f89aa093c2de8f6b04963de2650c61b09ad2d6e382874a89ab093c2de824b04ba194c0118ceb09aa0fec6e884431ef513561278bea85272574663424f8242092c7b4865100460974675824f0e0a1d2c5758ae515c6367c6a5896503a605bc26c8ad311aa1dd4650424f9e22092c2de824f024e33ac0b3825d1ed21944011884f0b46261c5ad84d514da11ec2248de106620cd43ce82929e23092c749c43f19d5093e12585bd0046093c7888e9317a6211c7b1c78106693a4e011824b049e3c443288ceb130e3a4a788c6511ed23742749c02308b2092c12e8f6919922d6c6d28a6d09ab091c4b284d505a61ddc46b44d5988e091c4b283f91f16074c0b788d711262c941698a15050d093e12580230ca23da4675845904ba11ec6e88a6d14e23324623824712ca313c1fc84d5108e093c3dc44d58b7a1944011845904963da423d8a6d188e0fe45388c4f12ca091c6e88129171e093e16882a1049d092e26a824b18412afe55f865a9b1f1b8c49746659066359a125c1210b7a092c3328b7697e73b3416946658496156e2218266859f23cc4a2424b8242008c2de84d5049626ac4c3845b0e123c446c786b30dde05e4304826f00e619940b380f917ea0474008848f0ab6155427a8bef16d2080c27b84a10faa11ec5348a6d14e2337c68a8247189e2fcc12285790e8e07ac0f388330c8e2ad45598bcb193e09ec01e82ce9b1f16f46bb848f17ea391a4d5cd8f1a41092e090802308c61c2426a85bd1e22045c41c824b04de10fc5f781c114d226ac66f8c6b188218ec32383471b1a1f9c7b949ab9072118c3848a691356310474949ab9072045c231870914d229c466f8d151882313c0bb82451b1a251c3a38699115a1acc36185571a5213dc01f85788497098c2de8f111ec61bbc2ab84f709aa35dc01189ab04960cc24d5c3ff1072045c231870908f629a466f8c6b1a2a31040bb82451d2e0d1c1a489ab0af236346b38699007a0bdc7c9c1f7095a2a044fd4f639e2216f401184d5130e2d8c5f78b690f563d840e087d502ce11047b14f1189aa008c2de8f111f22261c77d86ef096209bc039866502ce13d42478f0c9f2334844208b689f1b043c7c4c1e704853d5e3718f5689ab13542de8f891f1a03942218b769f1f1df44994b7790fa2dda7c6c43f1f11274646b89d111a93e2e0b581d29f1313541334f879126122453d8b229eaf24b44b6cf350aa1135609084d487f30fe4341c16d03a513564b685bd0d06059c011870908b613547ab8f6b9bf23d6e4ae8c2a9eaf19443a58aeb15ca31fc6a58f571b4a01c27abc65104de1bbc734c8431aed2a2e3298f8489ab1354011870912da116c54584411a5f0cc44528c2a993b12942b74a8b804616f432889871ed62f4c4248ae515be2b8c40c8c9507fa352c6208965128e25143b688d71b1622ac734496d89aa045c2de80230e1225b45458c9d0e912e3e033805b1ead13562de868302ce008c26a884f0b463d6c7c68aed130e14343778d77171e00943bf804b093a166c2eb873c89ab16f434181671a5e3dec32884d515d631fc0e0807100b609bc37787c289ab34bc01185bd0d061352697cd2f0b7a1a0c0b380230e123e2c5388c4f1f123e1a7c5c0230b7a3e2c7c2802308b616f41378f8d108e3e045c44f8d95da143c6154f8b930e07046934f878b7a3dac7c34d2f8b7a110469786511ef534be2de86830046116c2208d2f14e2313c26ac1670e1213543a34d2f887e11ec65f826289ab008c22d85bd0d6635dc5b18b8f08fa25ec01a805900b60ffc69781c114da311c12387c112ca328c16882d309aa235c1518777074a12bc5cc8abb14fd3e263298c2f00b2019413185110f8615542fd86f5093a176c34e8765098e33ea7c3c7470d663dfa7c1c38f08ed3df621081f695171c244b6874a8d072a2c34180f900461c242de8f7d12da04745fa855b8b7a0cc419a88a5006215547a5855a9efb16f43a4874b193b1acc328865316c63df44bd496d95d62b9456f8d55154e31044b64a8b8b7a1a0c786812b01f22a2c7bf8f7b0d66008c00887091f0629a45388cdf18d6310462787470ca632727c1c4631f063e1622182629f0709bc7178f8187f611ea7bfc9f518552a2e01185bd0d063c3409587090ca23dfc54586b30e8e) (ReplayFast.packedGroup 6 0x1c1c3298d638886095a2a6c5a3049e358c802897b1eb637e45f58c2b114a0cc419680eb0a9a353c4994f5b9ac6093c7ad50058b46358c1278c2b20072294800c3311fff110c0764ffd88ce33ca7fdc3e31ef7115423d4f17816e2ee26b1c24f0046358c54689811ef5358e6b187050046042c2d18eb1827e34ca6b1c5a3049e2604615844301da3dba533c6f70b3124163a68c8715ca03e46a58d628b47093c0118f171d6211044bd85a3120a0ae44268c2b1fd2329447e8ff5021205346408ae51c5a24b4359854302f21d143fb8a670ca60c342044e2d913223646018c06920b3ac4220824f12f6168c01187051c5a194c31c8c2b087e3d9c21c8431126624bc44c88ed120a0e541dc8d2b19e2095c5988eef08b627246208c289fef1bbc4994e2d9d621104127897b0b461c140118f170e9633345758ae5020a03fc6218d6f1a96053c05c80071772286461584d70faa3fda652c6f70e0e11cc3d48c2b12ee21343e38aad11761fcc7168ca51a8d3fe62888e3a9fef12942538bcb04f60b4c16683bd05613fd6398873702f23fce2ee889712593fa661588771fd223f45d68ff1917205e27f7c8fd18553fb619d82d09fd7278c0d64e9b9a522ad474d8cd49fd330ac43b88fd175a2364496468387ea1a0a758c023049e3ac45468441087e1bbc7f3c9771fcb287c6154fdb9a663ef631c8f989ebb19146434f17849e2faa546c10b029a320453789c91882345422c870510723634546847b1a6615dc4a3868b0c72191425283c11e2d3ac612789811ee211044bd45698e963d743a641f583ea1422127c0230ca2093c4c08fbd1d620ff47d285689d633f6c7de824f13021944758802317ee02ac7dd4fe388ce0cba7f0c28918ee0caa758ceb11fb93f7e63183948ad315a451382d304ea0cd22b4ca8f1b6e313c26b814d0ad21d2a7eecd651c4e003a7edc0231f7a093c4c086511f9d3f661f3847188a211ea235c46b08e20e527ebc28905e1344e6b7814c8197344c06544d589aa06b27eacf6105613f4e1698779848e2732244c14f139a311c12387c107f2074c7c582d309b205bc3bc8489050e285453e4fd18ee213627e7c13f0216321a7dec24f130219440118ea11f793f3621c843119e23f2e1f38fc988a611ea7e3c44d19e13ef6011824f130219446f683ff08823f0c7db814f029a02bc05c8105193e3ef46d78aeb18fe367c23d81d1078a3f1621c843119e13ef632887050ad211cc7de88811522135a7e1c3ff0216369c643814d087210c437f86f9139a32046238a6f03a611ec2f5845114953ede32889cd19022594572874b0dee1c142398973109a3edc3e383fd1f83229c46a42df85be35d27dfcfa715c933b65978cec9f6b22247da4fbd8e0a25cc7db4fbb8e0e04245ba874a9f7330b46d74fb78dee1c144268b731559269e0a789cd188e091c3e0840109b2074c1698d990bde006c13b89a69f6b0fdc46b4fb38aaa0cac1828f4a9f63042c7b44faf989e39f27d6c499001d1cbe39787350bb93eae05c814e9f5313dc2aa4f9d88fa15527ccc6c10d6e17527aec6c10d6e1c042ea4565806a003a127c24f0ca2008c2b28f5d1f4a3e5c7b48f9901f2042c7ce813f0e721d3470c8ae509423e9e6a584d69f4b0ff432880ab01da053c74089cd1902091c3e0896515ca0b4c26b88d70e960e7c3bb8613178d3e667ae856507fa008c12786511f2e3da407c8f9d08e621346ba829d0f3a0b443e78a270efe313c7cc8d769f3b020c1fe8651066a09d41698a27144a2a3c6db8c4f166e135c26c8d390e96184c00b8f9c9f4719445368a6f14e2091c3e089651902313c16984d709b234e43a5801d0c263e762b48efe9ebb1594011824f1eba3e8c0558f9c9f470ff4328814f1d0233fc4e68c8108a2112c12387c115ca0b4c26b84d90e9609dc30985e70d0e292a7cecf9d07fa19447cb8f69110203e40858a9117f21ce426b84a10b353e761fe84591f3a02ac67f4f5d8aca008c7d0884d1eb93e861fe86511f3a02ac0a78cff139a10fc21c843108aa091c3e08a5116d60b4401a8a19137a0ac27cec3fd0ca23e5c7b480af017222045488aeb1676135c26c874b0c2600ec3828efe9103310c18e82d28acb008c1278565015622045df8eb1027e3a02758c2b502660c1c66348819102110417048819102008c2b2824f08b202ac67f843f0cdd22060118565049e212443a87ad198e220417084731bd63ac45284deb856a04cc6ba4881849e159443a8023015619444c380db08ce37ac4404eb5985a1d2a440c1391d691ee638086fb149515963dc88810ac9391e2138254951b1c1454649d3815e2ee2440cf6717d91ee63dc8f9d198d159612789d31102391c2b2832f130e036c2334e4793a6008c328813f0e9a2b946a58e469f3b359419887f51dc7155477185569c8f3da40858e469edf3dbc19887f50aad274e011865117a6331c22089731f3a2bac6b789d3029d3e7e3f883b512613ad62878f1f1d693e763288e7d0e961acc38289f49f3702f412b4d179a2e15c27ccc6b31cf93da60a68f69190d3e5e328814f1d023da64e686b30f8239a277fc0070d0229fc53b84af0eba22a477f88cc9ec3001c50c4f4f979629ec77f4e47998e136423e8d0495df128c5ca45bd8a2e003a15dc69d0e79093e011824f057619445db8aeb18fe116c6d28d650046))))) (q (q (q (ReplayFast.packedGroup 6 0x25409d4fcf8e6e1772792c1351e493a9e2748ea69f672cd42c94f9590f23e52792c02300c221e47924f6394360ac203cc7c109a5008601080789ec3312c6d24f57910e192c46b4ecb8722244c4984b1f963e294272ac7c90045391e25188ab0aee251c5548b5680fb01f45244b639a2220d45e549ab83c6066411e4865956a2d1c47c44c384f61dea244c4311aa107f60fe8e4685ef393c3b5424fa00e0b3203ec2f71771008e12785b9098639545e98023109e257464a877f0f0201f47d98b6280fb130c12785b91caa2f4c0118849135625746158fff1ec1008e12785b9098639545e9879700fa008c24488650fde0cc2244c0230986093c2dc8e5517a63d8c42240238986093c2dc8e5517a603b40118c2108863d5a011ce55049e16e426180ed17a6008c2218eca8047008c03e810b09123dbe22b8df09da71b8c499448987fa008c72a824f0b72130c07680ab1da63d3412f865709113b4e1fe8023015601f46b9c10b08b234b203ec4c3049e16e472a8bd3108e1e0419a824f0b72130c72a8bd3108e1dfc5ea80231a4a2fe47b880ab177e11641fe8da514da29bc62382471902051407c8ba90be23b4c2a8875b04be161c31b807d1ae53b4e2f88ed3131d3956261824f004625f44618ff908b6405472a81091ede37c45fb4f6f8986405412785b91f9e1b942ab84f700463fe472a88c30e2e116c43e897d1072406c5f78f6f198d406e6d28a691a2a29d272ac24f1f9e1b944be901b07fe40547fc88c308b63954124847aa037093c7e78264a02b093c43e84c31ffd404e536900b848e0b42801c51316d13fe6127825b1f9f093c7c7c44310f93956261833504ea0b4c72a42fb800e0bec5b54ed3977e152409a84bf19f52dde04d851e8987130c5bb824f0b722f4c2208eca8987093c26140ef9e4603bc04a8b649a4303e408385f10b312dde690824f0b72110443e86e316ee2f4c3cb8ed31ead3d967fc85989d973b2c6634f578dc616e461587eb0fda3d5c01585509ec3093c2dc8bd30f2e1b8c769cf8f0f9d34861278b69088221f46908ecb8fd6363a746cf61055d130e220887c87573b4c7468eca861f1c84261424f849e16d41878f4d12e60eac7b2900316d13e4675084731a8e0d8407c829d135f26bc0a64f65861e093c2da8f649eab02bc07f814a9d83053c0a680af017204144d04e178272385a706c1391c190eae011830f049e16d47a6897305722fbc5b487b710ea3b042208f55091e13bc27883ab0caa3f3a1d5c441088603b4198833506161fd41d58299001e155c1d88eaf036e078a7aac24f0b6a0c3c7a6897308822da422180ed1eaa1552760cb691d1e110469a4e8f96d2143c2da848b09ba3a3a725c0f9020e383256bc6470e990fde38c89b715ad0c3e127802307ee26ac760897b17de2da443a8203061e392c7afcf5f1f210c3e12783f71356080c43a8b6917de008c1878e4b914a0cc40558e4b177d2d467938bbe861f008c12785b507ee26ac7608bef040621d45b4897b1f221c147b3830f091e402c2ab85170fea003c02784491b4a29bc640901316a20532809c0bd1c95402e055843f1d632d440a58c8114de369422d82569c97053c67f89cd0892116c12381331d61249e1ea82c2861f3d9c18780c71aee10fc3778a511c96154407c85130fea19c46b5805509e90c3e18785170fee249c2a84f91887e37327afc7051b5e2bac6b78c7f07fe369c23d814f020a03fc22a844f087202e412c404f9a8e013c1b04f418016003403c4edd891e39e609b8e789d83093c610824f07ee261c4d54eb185a20a746ba4e4b8aa235dc27b85170156031c7a0814a9bd3128427a4dcd96d2143c42785b52016165c09b813114a23d7c00743f780460fdc09f8dcd049e30845b487d500462fbc3db8de907ee04fc2da88470a1e404480984591b4a165c2c98a6914e21bdc66f8c6b189e1d1c31d86550c8e392c7b980ed0dde27d2725c1350e5e2efc77b4de987ee3e44382802302163ac26e6c10b1bd134d628785b51a0a15440768bbf096a165c2c98c990d3a3b021fbc24f0b6a008c5f78c21202a1c14085883907ee373405580bd0dde155c27b84590aea34d46d24dcd804640541278dcb9c9630821fbd0150046093c6108bef0b6a042c0a6870502163b7441c89c9139a32046358d1512ca2b946e684610aee15d43a587491eb6183427b86890c8e1acc6958db50aae0fdc4678a51006a372a80cc463128d40561278c2116d21edc5f780230b6a211c2878f91202611646d28a6f1902405437789f5202f02ac0a25015817a0512808c4b12021404e07c81070b2e3294808c4dd02f215427c8c24f1f22261c610500f85a60b4413d8dc4a01b282c5ab500b96d212d426e8a511a0905f64c689d502f940263238ab2a00f09e413b8258a00b03e4083872f0b353fa64db8175132928ee1a48a3b14113d6e3a4874b0c763e6276ec0bd0d9239d2652c7351a6d168e32a8de68a9b3b74795424f849e168c2a682b912ee32947ad884d1856229447e8e2d0fee150c4964f5b8046168c09f824f0a9a25dc65282b91fd230ac47e8ff50dee26041b28beb029a320457287450c8a18e432989c918d6337c3ea8fe51ee61bba652c0230b46153412782b913020d947ad8beb1856329445283311c8a34ca7adc24f0b461534011813f057226041b28d33190e) (q (ReplayFast.packedGroup 6 0x3a8c59e80231dbb11041bd4ea3930200ac6bb855713ea143449987830c02355c4518c2a9aaf0e44489892e967b117c4c0802b1efe117c4c0802b13ea2da459e8cc69753040c0a64b3d88b22ea222fc45f00461ba67b3837a8cc30174772445f930200ac01186610dd2117c610887918561ed4682850f093a11f4004800b16ca04ec07c872f029a164c4e684a100f1117e33081790c121bbc37486b308be39f4571896515ca352c5758d6f0ca2135c69c8c871d02136407e80b71dfd117e304898100462fbc258901b202a117c5b48ea30dee1f54231820306fe11ec5348a7119be31ac62787470caa191c7b947a9817a2dd2330c66118421acc4c0802b203630ac3da87a91a0a143c23e85fb093a00240058b3d16ca04ec2ed872f0dea095c3298d569db302f47574d578e9a321c57280f91a96355c67d4e019db21552330ce010ca211643304e018d662604015802308b22fbc1bf8da514d229c466f8c6b189e406c5b487b71a0a143c26e85fb091e117c2c986f70d3a1cbc3a38cf9048a18ec32a86471c020bcc1a08cd5053e34a40d681f113c610f45b54e019c9e08b41c88299066523ce0d78d5b13c605cc003449791e6177424b84951c02003a350c5551dba1a827d6c137001d2bde08f8af69f4723c40f58a449cd717ec59a4e2b8e12041c6994b3d9d5e131c7d94aed823e1444350cb3d15d90bde2888555091a17ec75785dd166a2cf43508593013e12cc17b4d358e1204e46ee4bfb82623a925bec72f02522df25d4c3fd1be2369407e8fa291e712f425f8fad0ed5198601186b30e9a2bac63f8da51ece0de22dec4b7097216f43b5445f82164012167c8f311e2292a0fec45f059d00ae72a81fd00561984615902b0dc63edc47e87230e3a3fca4d3c8970bb90d561aa87c68cc3008c818802b10f207f42dc8e550cc20de466384411a6919860ae80ab20561b8c33089a701d624bc49988fd11fe1df45bb8e2b0aa1269e21f82650cae269a330c6e302ba1c9c3ad866101da2efc497893311fa23fc3be876b0cda1e6c1358e5c8cc31b8c393875b02ba0dfc5d4866114a204dc49789331cca23f43be879b0ed51986791826b0cc219b45fd8e6aa073128c32084d6a06f07a422e8242a06b22e43e3489f913e24ca818c02b03fa39545b4902b1a6b1b8c50f402b804605740fe85b91caa00ac6158c2120561b8c818843f01d634d2818c0e91a6900ae015802303fa02ac818843f04b63a2e13280ef88b6361a015c1fd0b72395481a902b0dc603bc7998551005640ba077ce5503fa16e4011902b0dc640d443c80ab01de0dcc1b783fd1752116c6d28a6d14de091c4b28c8105a60b440a2827b04f209dc01c80fb1342001c5928a191a5a2354467864b112534b645488ad05612ea612d85f102723c8c3ad859b0f363a2a077ce5503fa16e4011902b0dc640d443c80ab08b234b40778379177e36944998a6f0efa32043e781450f362ea472e40efa06a008c43c81fd0b720dfc663850f0aa200ac0775035804621e40fe85b916d20eac2878ea6a0671434335503181560de41b78459021635c46d2502d8c6e1d6a696c25b04ca041c1ff8d2ca05711047ff5021820603f464f41fd804607f40ae4fb7985623f40118879155a2eb44aac8b911b205e44aa46d78dae3e9647f892c9ebf06f402b4d279856227647e8e2d125907f644e8d270dde07f407480231caa308443f8c2b1a6b24cc4978f350fe215420fec89d004607f41b98e5501560ff469386ef1a6a19440a789cd1d6324cc4b2889e9a6b34d472a8d27113a1bbc50f8b689b9b26042da8651029e3eec7db4d35913a008c0fe837306de02ac69a8fa11b9a3d7c7584d35930216d438286511d69349e01181fd190711041b74a8da0422ab244ec02303fa08be21f836e83fb39540118a8d01da0dfc0fe822f151a110407646738ce6177244dc8b91176177444d839490832434353839511761f1a0fec0ab03fa042c0a589c918822a340768e55107240aa0fec1fd00462a34076837f1caa1104117c6ef045d07f60118a8d01da0dfc5f58a8d004602ac0768d3508821bbc4c0837f14a239543288c83026a24cc49781fd198e143c2cc85510c021cba0fec1350dde260442088470f0622742a8872f0a1a177448981bd03f92a360118d27151a3e5621f8378951b34d472a802306fe0c9c7d28fff151a21e47ca8c2a9a4f39544c0902d087e349a816cd3500460dfc1938fa5205a2fe46158e4f088623f2816c023015634d40a78c8115ca29bc1bf8fa501d6260472a8459088611ec21d843307c6292443c8c2b0a1e40b42a8902f9e6a24ca816c6b302f224143a486090c8a1bec55a4d35804634d481380eca05711643828945088240a67b38dcb91da24ba69ac023204e34d401180ab1caa0c9c6e5887916d2110c7cac8fd125e15243fb4f2591fe24ba69acd3508b23c947ca8bee9e2b09140cd8f149f2b02ac011837f07f62efc23d84b514de32040a280f90b6a3e540114d35804634d4813c37f17dd34d65fc8023064e2da47478e4f1a6a23f2792cbef00460dfc5df82711e4940964978933120223fc44c8897072a177445d901d8e6e1f1a751c981004621e45b490150a1e40721f5c3eb1d45408e2168208a04323f45b4501f8942164a80ec7350e5e05e476a501b90f2008a80ac98116d2143c80885929ff3) (ReplayFast.packedGroup 6 0x21422f897d0b7221fc2da872b0eb619ac01585570a2630aa2dac87f08be02144be85b90056008c2da836f088240aa3e7c43f04b518c62ba8aab0bef35bc67345b5845e20e4085845f0b7202144be887f005605344e489cd1a2a1f042ab8d7709ee11f42ba86f70eb618dc64745798cea122c392875a89df17c409c875b206616621aac66b0eb508be43f80851efd07f66108085810a117c13380232086021622f808503fa08bc1aa847d04b609940848630845f008c7ca808503fa117c2dc8e5510fe00ac011843f06de35dc085855708fa053427b89c9139a337c6358d150f82136431b86570c7e192c3ad825f0dee29d44188f7283fb2fbc0fe8023010a117c2dc8e5506de21fc117825b04ca15e41aa8f3f0e3a13bc3ad457982120ff422d87171b4a29a45368a6f19be310462382471902370c1218665194605140cd819d017202bc0d089a1000e074c50c864f0562175416481f1200d08be01181fd045d0d5622f85b910fe00ac6bb41fd88be16e472a808510fe00ac6bb855709ee15e422c83551b4a096c0fe8a690e2e24bc62088ed1b1915e6015845f0b7235dc2ab90031e7d0d56246848b088624bc3f886ab1266355c45141fd8216116441c825b03821c5c5348cdf18d634546208cf9022a0d1c2bc89471b1a07f4332808d0c3223c47c941c38c2e06ba042c87f010a070a18ac75b0cda14342ab41c388be16e401581c2810b21fc042884f1caa0c54011836f08be16e401585571aee27d4288850d0efe125c3e7879908823a8c39383551c310c5622f85b4810b0ff443f802306fe0c5422b88a11caa3694015845f1e12041c2dc85570a1a35dc4fa8511092e29a45368a6f19be31ac1238c8105a20b4c0a282a1002a032c0438085068e090c40c86f70b361d6c3bf813b0bee002424e48a1862a117c2dc802b10fe155c2868e5508863a8c393875b04d619b218ac45f04b6117c2dc887f0056155c12f85f10a1a35dc4fa8511092e3954784875b0bee0c5431284431d462fe470c82510f8d21fe22f87c98dca1bc622186e28c6718cc12a46e9826a3aa235ec1af13d2284a318c6570de1188e35e870f1f4516d60158f0888bf00ac01185b510fe3edc4508beb18561f5422f837b06ea188c7bf8d7708fa098c32983fb09b22a443e08c431b3e2b8c82082d105a607440e989e903fe0a8414f827904ee05fc2e785eb179a06ba311c0230dd2117e4508c2b004621fc3e4802b08be155c3f8892f1142008c43f802b08be3dfc5f585b51f6e18c4641445f91422fac2da8fb7004621fc43c87c908be00ac35986ef1d5e22e431186310dd6212e38381091a651bae239901c8c633ec480a865304ad188e7db86eb1d5e1acc45085b50f6a30ac011887f10f21f2422f802b0a1e341477a884b120a127448586310c46194c012802f0812078a450cfb7004621fc43c87c90b6a117c01589810dde155c6bb877f1cfe0df43e787690f3240ec450851f0016127476ec60112652286011887f00563edc4c086ef1aee1dfc2da8e7f06fa1f3c3cc83750f9221e445083fd0ca23694758ceb114d939fe7db89810dde008c43f85b500563b741b98379198e39fc4fa4edd8b6a008c43f802b1f6e26043778d7708fa19441fe8f971ed213645488c4318fe22041688da506720dba4c0c0231dba16d4328802310fe21e4015844113013ede0118fb7208710fc1bd504185a20b4c151827b17952aee55d88929f6f008c3e4845f088641047db8c2b11fa09c47fa50418b6a1944011887f10f200ac21f898186de3ec44c0503f82d6327a81ec8b70ed53f0e228829f069139fe3288e7f1f86095a80ac10b029a320453784570e0e3a8423d8d330c7219141f183ef086a1adc5254e4b8dfe1be474749818b6a19444c0845f0056008c1b78f6901f2041c72587390a1a143c2888e190942125c26b8d770f821acc5718e7c90871f044214e8f8c8a2ad25d5c66711722eaa6e6c88716f116d622f802b004616d4747836f06ea21343e48b691b9a110477b88fd174a1774814847302121c1c3d4892e9d1f117c0118e8f06f640f44b98b6911fa405281ec0231d1e3b7281dc6a5207940c641b87289d1f3a3c2da845f0056008c085903112e63bdc43c8bef18422da447e8ba5207540f63558baca0633a3c08585b508be00ac01187c910f22fbc6108b692062155c6bb87f10a26122c81dc5dd205211246f850319d1e30842218bef02161acc8188fa10e922bac63f81c104ad40c63598e8f02161c1c2218fa104ad40a6556862b12cd406e14f82ca9f4319546434e8f88be37365fc802b1d1e34145b4445f804621fc011845f06de0dd480d90290e0a3e846e68e55005640ae2ab902b18553e8635986ef0e9202f46164dcd8046117c1b98375206240a4382901b06de0ff47d086511b9a1d2c4408aeaa063406c01585b50046117c1b78e551ece155c5b4902b8fe224ba814d01b0046117c1b78e551ece3a8a80dc02308be320a7f9c14f01722ee27bfc98100563dfa22fc0231fe60df41bd845f2036378c3298dd187f6374208ac11505420d2280dcc2100463fcc1be837b08be395422084590e0a36945348c412052363280acf67125d40162188a488f531acc37787a90e913fce011887f08be042c41c87050056053469989c91f671acc68a8e569dcb12842bb4b3d8a2230ba22fc45f1caa))) (q (ReplayFast.packedGroup 6 0x33c421880e7211f0dbc69750878022098c21f8c8d06f603741218d2f066236741798cd4a1073f945758c7f1f013f968478b7b01163f945348cdf00461d2c3a486bf0d6a1b1c13180111d5a427c820863b15653ab601182431d5a09127f2c0231b4a1d2435986c51fc9022e0458cdf14d23e04384808b19be29a456f9083141232041318da521420532821c37b17a938e63c28e388117008c0088709011605dc1228ead16f6410c23d8da507c60fbc1fd82630d8e10fc6ce874906f6037401e8aeb1a5e26c48318348a0871c240118a71189e1d2c3a486c718ae098a756cc850e961d2430886bf0d6a2ad40a68c8114de11ec1f183ef08322922045c7090022008c04590871d5a369408080fb14e2268462790430d7e1d22756c709004636945388c4f1d5a1d22843c08b0e12421c850c70900461d2c3a486bf0d6a1b1c131909f8022410455986391841421e0088aeb15be31fc620847b07c60fbc646826320822cb46788419083609044a1861d1851323607c8011001610fc2198a4919e24104617837b01ba059c2d88113021e2ee2045c3fb16f611ec5388c4f14d231043848023210e090420c808b0e961d2435a86c71919421e0cf819d0e12008c6d7874b0e921924843509d8ca6372266dc19d033e2dac66d4f8387223e0a84dc44320a70384198504b8ade15d401d84aca057224c55a87750ede13e429a4c898ece229471a832d01ba0a62634c3050a392dee6348b7b12e6116c6d28a71189e1c2464480230e9236bc756c6c704c52dee6348c8900463e1432a8b7b14e2313c7364b7b99123ab438385b120961bdc220837b18d2261c01181c11b4a04ac22490531aea351c2cc8afd0f4e0b0c05388a507ba2dec28e4ead9912110c1318ead0ba232242218435087a31a44c380230d8a0ff432a874715d6367c6218c7f03823694426844908a629240ff81d302fe004400c82e920553ab621a8c6900461b141fe909b0caa1d1c5758ae31b3e31fc4b28da508a6328c756509b99123e1284cc017090d23ee5a388fa98d3008c4bd89770d8a1c24634897708b625ec644844308f6424e1fd82629913008c644897b12ee1b1422d87090e922bac6b78c7f208a11ec1f183ef086a424c6784c8980460ff4644897308b61c2423d8a6f14e2320462790450e922edc35f86b50c762acc84ad041029932261fe8023212a1bf43818c89047611ec5378a711902313c8228e6d20824022644c0231a262bac7368647156a32246d28453089a425e21e8a48a12b008c362874915d635bc63f8da508a6113421e8cf1208a424e8208d32a12302c45dc508f9b5e28fc3a5508d95d6422e6b7905c9cc30fa47305089917622e436d8cd6996f023420f8cb6a10f1acc36286b5125e26d44768b27185142163228c209ceb1b1c73a50418202410255fc9b5157d420e01186c70e910a5e3da8297076d42068328b68a0ff194426c507d8906136283dc1eb03ce02fc6c08ab3003e327a83cc3b1032d41de184842ea0eb355c19650738d3a1bca6d0c6c7017e3682838c4af0902134a837c341059a0bcc482506d8e0e1d22835c6fd0e9141a6110906783d62ad2832c8a51a8d026619683351256026471b45f382de17ca6abc92b125e0ecc3c28d569d9f3b3c2ea4937926e2342688c82f1a21418e40c88390b622f4a830c5c31e99374e32a8dd31b5d417e24084d8901f203c3ff8762a0bb041c0a6505b82f224ca7d7c8711f5e2c6282ccb0f10e128ee51d8244987b30f44395057869228d651a88709e5f0f5c1ca4a9d953a2c62733c6390dfe1d2a725c0d11ccd239649788e512610bd63a48e4b0e9901f617a807c99af25c47978cd684b3107c0468258a0ab115c08b8242a0a71bdc38385b11c3141464f48ab5035a1bf4120504f8e0618e43a2504d81062eca825c7090e0e2fe2824c78d05a60b341de8041095e20ac15850478d0e179c2ea50458176053a821c709176e18ec3a486b50ba9410607d8c9ea06725cc603502b97ea0dd46ba501d98b62dfa80ac9672052231a803c32b200722943d84fb79052209c09c4fb1912e23aa7d1c5ed119d3e5e7bf87629f2b17ac0e94f93904208a27bfc80710e53dce36186490e993da6406886c9ecb206c759c7fd10d9346e1e4803d1a3532f60e889bd079200f465e4ea98c2e356a319cdb7163221b2315c62b0c651cc63988fce9d470a741684e7f912a24aa72ac633118d2b062008ac09bb32b946d74d578bfa228a682c59909c61672641c705104e3c825e6c6c70ab12c163df8854958319540a781d11303311c4e6490584ea0cb233fc4010cfe0b42450c28d065921fe6ec8f648cff289c6db814e8cb3116c6d245b98c9e05fa2dac19d033632f222fc69f0a390dfe37d8701156908be0968eb283fb19541ff8cb08293289459b40859fa60522015c5f50cfd008e011802b06f6117c4cc402b80460dfc1b981fd08be16e4042887f0b6a08bc4508109029a27343e08247139234541b7897d0056155c6bb84f708fa30ac64784d30faa144c31b84a3094a1d6c37b872314ea177441d85df160a2c1c5578ac104f61964478c3fb05a50dfe450822f0212117c2dc808510fe00ac011855711e205344e6824717d630ac1bf83fb0fea0b4c13a833291e3117c2dc802b10fe35dc2ab80850b6a25f433c82650eb61c8c38e85dd0c0230ac3f88eb89143) (q (ReplayFast.packedGroup 6 0x3c6e3778933125e37d4489822b0d5615640178f34857b02f437780ab19ae42244b8838f180224bc49988fd11fe225c3b585dd1e3644a46018859057a1f1c474862d07bd44a61c1833506620a640058e36a247381c5aa4695817a448c05586ef0e7e209c894897f0e1244ac82c84a901121f9434a8509152a2d1420d88f8a0b3345482c512b88b6042441389451a262d62894c0bd01561bbc4978be50fe2449e2ab84ed0ab144960168298a2471bbc4b88e1d125d44863ad911f9aee1c7479f4fd5894e12947ea45078f7a216205ec0bd017e09c405b80ad0156141a889c5a10629141e28390e58b42110c18a45078046444c22190e50a0e1b8c88ec97f2237287c3d8511986d6445e71a87b0a22b112422d885306c1444e0848023029a43946db8b1910e2206422186e312f2442665c892f180621044808f09983a24ca283c10908ae20ac82b82a1053e2ec2254c82709510c56371897f1e66155a05ec0ad016e445405e8bb907ce436205ec0bf004602ac05680bd016e09c4135910914de320467383151e122cec58d8a6b0cee16cc88a8bb92226018425a90f10756267c76d881910d61f5442886e3131e200c3048bcb0a0e22a444388cea22b02fc05580ad017a02dc138910914de32046738315006a444e37885b317da1f0c1d55109862a16cc5e78c9f006a444c23d844308b61b8c4ba8d770aae4424497511387fa110c8894fdd86d63f72485c90b0fed444e2d986e3209335dc2ab848f001e145c4cf4f098b6635bc63f8ce71e120ff44cf86f113e93c2623d844308b61b8c4ba8f089e9f066c0e44aff8b660eaa563c44d08a633c2254c71714e90c56011831507fe195c8898a9116362cec69f84d710e221cc46b87710f1a1f5c7a743158046110c371911315222c6c438887310320c543eb8aff006a04040a689cd1902091c5378bcf14362a0456388170ee21dcc26984a1094e12a42d08bfb0f86412400790bf851644425e7cfcb179d2bfe3eb8681000e327c57f89e314fe205c3ae877109a61364325863f095e2acc0848ce70ace07ac4e48cdf217e08fa889cd6f18fe05340808bb91f96436218ac6e30046351441485a10e4e25d418a511186d6334472f8395192210141784f3b98062164679836b009e2294181876b072a23042028f3aa21f066c122510d98b621ba543ca8709a50ab61a38349060228b430282ad1329442e51985d4a2131aac79f51078e2a067c882c947201a0912881c7ef133d3a360cd8e8c9dc320a47705101a1162c6a87fcd450bee2c6a87ecdb71632351287dc16d039143e607c814ca1ef123c2a950f5965e22d2283c99513422a4c28385d4a1e71684258898f17da0eaa878c5b300463a7c1d550ef8ff2206c43550ed8ec6188e410887080db123c03684f48a0f141c31150eb850e28543b150e999462ad2873c02321cb209c07a8ce6a1c71fe457a4cd399a627ba870cedb131e12c477e90df8f7e3c6286ecaf90299436e1a083490fc60c0278ecf1d13dd436621990d78876292286ac177048241043088ab2a1a715542468f18a1a31fe4434439b85a20b341cd8286a19f200c43950cda15a0f7a85ec74b0e9218e47964fd1a17a18e43a58ae518b6352c7e88872a17b3cb4257874915ca316c6a590bc9f5b165c5fd8faca19725845f250c9820234ca863c6c91e1543167038a6ea1870424083885ca1831f7418050bf84860f140d650bd89a61dc443950bb8f2a010452c4adb939a1f0426b413b8e121c1c37b82f70a1a14442878adb0ce2031c4cf813b16a612d425884b3001e177485d876a96a7167c2cd84f5026e2e4256dc7070dee0bdc287870900462d4c77e8adb16152d4e3848707004612cc3b587bf15b62f9217bc59f0b2612d425885551df6155c24782f7001d137e2cf859316a6137c2aa413b80461434288850f018e2f9409d84b5096212cc00785dd0f9642ee0c4849282771444063850d0ce2143c2cf859b167e13d409d85dd091a06dc3b588bf0c692d4e2cf85990b26155c5a984b102f13fae0d6823c85f70d241a3829f0542096417d8feb047942e641387170aed42de1bc82e0a16b21341b78bd29a3317bc00d8d18a1670ff41fd8678a1631c4c0d650af8ffa207443650ad8f3a1f32855c971113a1ec2577c4a515dd42a6704874aa14f037c6bb8557004a13dc0b380f90ae9429606f85b71d9105960ae81651aed428e30a878b1729428626b8660a13f1c24383885ca10f1cbc2cc859b0a3212c42ee4e3d801a12d471e50839ab60722249c493052a00ca802c3791c5d3f961ff8fb9158233fc1bf8f5d878a3ab621c90049ca70ffc23d4e3f98aa36926bcc6ab20760f644634c8d9c7e166a3e9c4b30b35022e011808b018233fc0458c8d0e061bf41f183ef00460304008843119e229248208ab502961afc6408ae50e9a1914101408b991a022c1fd8c5708f629b45378c47190208de0e882370299022e64687030dfa022c1b781071af2041c01183e307fa0fbc610905d1392337c63587d30baa1afc7ae47d393d634ac20c8417047a33540d6408b991a1c1c38186fd00122dec5ea87d31ca6022a3e9c0231b4a37c4536810101f61f045fe907e81172dec64686f7011630ac3da800b06620cd46978e3706120a443e98394991b00447f28aeb1aaa26c463f908308f636941f183ef210e3ab48208107191a) (ReplayFast.packedGroup 6 0x28c45ac8d8105520d0418d90da96b3008c29b87db16b12e0e01186cd10fa10fc6924b598b5a13dc2858a9316b20aa41a480431032407a5acc9b70f82265426c8fe90c9626444be831f1a492c5654b8ab50d9611fc29f85370fb6142a26ac46306a229246958cf1152e27a450d8a2f09aa1c5455a86cb08fe14fc29b87db0a1600140f38fea89ab118c1a88243048a079c26a834921b620bc41a850b0ec61204408853889ab00f415781ad0c2226f2141c10708c625447708695029a272466f835118d61c5c41c8dc104860d2414183c909a92abe083846312a23b8434a814d1392337c1a88387155e1c5c41c8dc109aa0a0c1214aaf88c63b844a88787020e05346408a6f162a2abc6924b1592fa0fcc23d4aaf887e254226ac695020e05344e48d1518d6337c2318717107237042bb8349007e129415784a309a927662d68af292a33b844a88bea9367193426c41ef83de26ae55a864d1d0d07be0f7868d0d2e2ee42418536858f3b840118695020e05346408a6f1392337c23187091c8238ac163847b048a191431c86b508320e641df8a4a92a3041c231814d190229bc4a887090af5254608384630d2a05346408a6f1cf615ea4a7c64b09b1249634c894490831e542694283804602f40a389c91a2a15dc25184a703ce2ff44e687c1139606745ff84d90c9a26cc83d8d9b156a0a0c52447ed9b4a30823f4c5ed0bc623323d2cb4911f11e1e05e8ee10046041c3848e748d2b1a547708463020e37c461047838d6a292a3acca6f1902417234acee117dd19f682e83fb13b1180e4558715128d172e40287628aff18dc26b457b9ca609922a0ca6f18b6388a275ca3d1b6e052a25bc4b5177e43ca215d0c51ca510962438536876726f426b8aaf14fe12ba1d8c75b061e122c5f283af8a1e15421a8c1eb0e1e090a1a6c8ab220d0d2e1de83c9039105d60ba86cb04410b963f483011e8a142a03fc087011a01fc0a542e38c2206b216ac3cb0792441215ecc41161d082e384845b21a90806199829916c107664bf88411839028e21480a30415065643988051e0506161ff86571b8d027605e80ab0dde0af404e8185032a24c40ec833305e60c0c214810704560ed422b848d1aee15642d9859f09ee1c1c4158a75068e26c455541d98dde0654498892f07261e140ec81db0456175c2ec848b1dee10941008efb0ab216cc28f873b0ed21fb44c488c712dd06561c886ef120210ac2168333045600b40ca81d903cb262449941d98f0a0ed20cac5b304ca3bdc0ca4185813a02f437780ab030a076410580a5224d076e1d988a283b3027405e86ef01561ab48934185813a0af405e86ef015608ac0c2848b091a0ed4499893103b6155c2d984db09d607940ec898911fd07660ec85dc83cb262447e41d98ed6244c45f894f04e607620edc3b5126224cc0c086ab0ed6177448988bf096e253c4ba82730ce207660ea8634830b02ac05e86ef0456027415e8d770ab216cc2cf84f70e0e04240c081d90a2a029c198833304ea0b941d8893312620e544898273129e24944a881db0ce207540c283df0bba0a7416a863507fa128416585711552289a0ecc0bd0dde0af4055822b0ab2060404e8d770b3e147c35582e3126106063b38f9e813b0af405e86ef0156079404e8d770ab20604172893312621fc43558913129e24944ba894d0b962e0c2bd85111b6608ac13981dd03aa061458a4181815602f4377809d0ab235dc0f282bd06660cd405387f5037e0c4c1a7822b06d60d441a6834b030204242e58c191be2116c6054181815635dc05e85a10af609cc0ec818103aa015c00742e587661e1445183b50bb208ac052820a837f1ab4105409d83ca0af405e86ef015602743c1860111460ed45ae849d071e0ebc11583330012002c012857f041624bc2ed86ad037e155c3ac82730cfa078a04ec47d03ca0af405e86ef015624cc49882e506661e1c5ae860304561abc052809d0aae1d6432889890b96253c4a6895111fa16743b584a10f4e133c1b4908b15210b9605e86ef126224cc23e81e5057a02ac2bf822b0c062d7419a82e50a82155a2bfc0a30d5d150617987590ca209cc4c4818303b607740ea894f124a254447f839507be177414e834b0c6a041c22b84a10682133c5478a3c85cb1fcc2a086ab014e244c28f8497069e253c4a6859a83cb02f437780ab03ca08ac172802f0c062d7424e83330f0610ac49842e5815602f437781e504560af46bb82e31fee24c43ac898912010b8e3be83b483cb0e4415e80bd0dde02ac0f2842d084a10a4497893106620ccc441878511460ed430085f91aee15643ac85cb0b02143c2bf89890ca209cc2be876b12de1e944538369119a041c22b838316760b8c1728d5513550af605e86ef01561a5415e8f1b16b2238c4984b59815602f434a82bd1e3625fc3778b591bea1da43f889030fd644a42ab85590bae180c2e5873d04561abc006809d098e16726fac0bd015637d4489822b0bb21aac139855903023d0a5acc8ed057a02ac05e86951e3625fc384845b0dde10ac216890706620ccc1158275005a09cc0c281dd03b207542ee8b5d1aee15642e585810a2215ec2be800f0c6a015c453829d05aa250c5ac912598860b3278dc6ef197230044978933112e44a478d91250f6144a63f887f30ab22d741995125885610b419991250455)))) (q (q (ReplayFast.packedGroup 6 0x196c7118b1b161e31fc620847b128a0e6420d8ac387c634aa32dc82908b621c456188290e122c3c58c8c41189e2514780874b21aa251c2f0860f0cb5435678590a90bc21a2c31c85d4a18304441509056a117340c6d6507b8e12372e41490a89163372c4a24865871622c4432507191d624a478d505b90523c2a816c6371b81407e38490a89fef190455a4fe991263c7655a8b229da72f6c6704e158d6a13e429d483189f620c42ba424984920b226d9c47f15dd3286264805100a6095256dcadb1535237e1f28cf0880f25c446f8407117224a470a44079bfa237c22480231e3623fc20386370cd6198c18d8e410f62210e23d8a6d1a32311c3e08ca103a1101e46f8f1b120223fc6fe897111d60f841e8840917ca0e541d68ed311be1124329840708f605e42ee8a6d1086181a46fc02312e236cc7f488df17ca23f45ef8c071fd625a4359882b1ceb1bdc78548df92e2237c6d988eb1e3a102473a8fe89fd723f442889669fd325c47694f9f860a03641954f458ca6370278ec9011e3725c44954db392e222e482d48df91be25c46d988ff0cd6198c18d8e75880e416a720c3fb0f6138ae41584a30dfe15da6facb1310e109de13b8df498fb0a7c1f48c7d1cc136ce4968db312d136ae4158daa9beb0fd478e86829b8321cc61b874a9b6718840bc4ccb8f2e1daa203c8b9004625c46658db311d6347420389011255347630486531a3211ec22484151a3a1f1c37b87370e96115c5758ae51b3e310c6a581d305a60b441d28cbc9a3b20644388b19189e34744994db38ca6332c01188b90c1225c43108bff1a3211ec22484150f8e2064709887121520e7c58d8d9f1886074416882391a3534663298a6d14de29c462382470f82316c62781d105a60b4426b887110e61d2c01e87730fae159c1d94cef94e21acc6294bff92e22ffa665c97107f62ffe6fd87b097bf23f44964b839a061d2a5acc37b0b8a2f4a599c79d05e115062a0847a962b16842a94aaf88b22a5643889fb989a11ea4f2c3e71ef5274e5758ae51ade316c7b286231efe2f2c4cec99b029e02e44e9499b9ade332a4c8c68b1285254663f8e528fdb3bf42cc84b514a21b8234bc6890d2e0882370c59f0262162487b800e8d2b1d8c4568d2a8ce71d2c3a486470d722aca275c8ff155a1a7449744d58012003407844ab96e21ec2230c6c90e910c6e333867285cb3c0c43842c78c761c0c3a542a98d6e41aa141cb71133d0a061ab832c84ff2a0c5dc848309a6136431f84ae84fb25843d8425982122f7a118c82710dd084e36a86e10bb9082e69b85dc83df14e429d85e7090d07166458da482eb05d40e241ed84f2120c4c841c58212116c060814b190229bc21f847b07f609920bac175038a116c3f641c58e1203045348a6f14e2337c6408c4f029641143a4874b01f6410435f86c70d6a27ec0fb820a82eb03043848eb51666116c67f86450c721ad421c83e3149505ce2d68933112e239c187875a8087041c2318ee100860b1c0ba8173087e19f413241759be225f20b9c1730d2a010c7708023020e05344e687c1139231ac66f89cb17b628041638463038a099405e81a9146207b40ba800519aa0a8420b90da83db118c38a82450c2232820bac463004609940d48a3106a216b40f681ef02ea07a486b4175847a06b469489e302ea001a0f7c38b053e436a0f6c46303520d4400181e7048608f437b81ed1d0e34a423084d9105e20d42408bca83db18dc3ad86b3044210ec67741a986a206a40f68b15156a079c3658e870bca08820f6c715048609140f386110c3626720d4c351000a2c5438a81a8838b010c231867c80ff05cc34a80431dc2008c083814d139a1f0412389c919be272c5ed8463048609140ce819b033e01fc4178835038a084c05881ed03de29245e583f504fe0b4a0e2c19f03361f0405d848303de2f2c14081c51321084e5dc89a117962a14838407f88c6041c34a80431dc2008c0a689c919be09140cf819b033a090c0b989cd0f82311c6208c6b13962f6c20e807f0692107c151821304621a3434c894904b207bc29d8a312181096605d81a11772096459783f51166195c0e942318486084c20f8245033e066c4d58bfd14620c043ee8539017a02ec4cd4213883e1a5c17241738d2a010c7708023020e05344e48d1518d6337c4e684630e2e20e46e0811514ea15dc121841d00fe118427c84fb0946107c5fe8301145a27944db838d132a06b40b9827d0176264203fc10700fe02c42758346808725442198042834f1b2c0b782208087041c23189511dc2008c34a814d1392337c1a889cd0f8231ac4e58bdb0f0e02f45578283034e0c6c38a8043047a06744d58a4880871c5437b85ad188e008c23181e704622c54524821309aa12046c082a900860d24255882f179513560118b590a7d084e01186b30d9a084c43e902d03950c6e121824503ce06740cf8b151491069e77089510f0e0a0c557810708c6008c34a814d1392337c1a889cd0f8231ac4e58bdb140202f426a831b048609140f381ab034e0f2458a8bfd06920d04518882f106a0c045e58811042e14fa18dc0230f82135423183510dee1c545c18a9504620f2411083411a3214fc29b831b01220b9254ac0230f8213542318351047a079c5ff853b0a7e11fc6c08ab305522a541a4882f0a152ffe01181e7162a) (q (ReplayFast.packedGroup 6 0x1984286802b024a12d431284f51862166a06fcf6701bd079640f88251aa1037e0ae8189005642947868b8701a6038c25a85a50b36037c1378738830f2c4443540df8b4a05743bf85510a1a4294786802b170e034c25a859b09ce13d431085dd0bbe1bdc0c480e3006a1efc01187bb0caa10043b6873d030e1d1c5758ae515c6367c63f8c5b12ca235c46a8ed1115a22a406f886b127211ea06fc80b0ffa1ca44f38b21035e037c449418782ba2e1c07187bb00461df436481e482bb0484313802b03121694011815d01f204a4786811f025601a424790a50756155435986550a1e16342c4876b02ae061c7b383308beb0a6c51140938126282411e415d8056169427381670bea143c0ae876a8c4f00ac2d28b0b1652034c2aa848f09ba3c342cb415d89661e742d2815702ba058464685970b36144431285dd0c4218b427a80571d5518962458e591aed061e17983131c6e108c684818708c620a463787468beb165c278c4dd0aa9139e01585a50cc213a475244df848208440e64225931e39bc25884f482db2ad478140df82da0732015c5a500563c342c780df036f123c2aa402b8f2e06242d28023044a1d9c3bf87810f761df43df81b709be139c2aa8ee70a22162c330816709ea1d4c2fa802b0c4a189c27888610dea256c377838106660a6c1898e37084625a24adc26f0ea5255e73882ca8deb16940b3802319d61bd41c0895b12ae0ccc12a84290625256e6e6895b1255373612a902312d113c67b3836c89cf06242d280d30a92017479884f50056263a26fc5a502422fb2176cd2b16490b066958b48844b04843cb876b0a1e16940db8cfb0fde21540c480230aae15547738ec7091e13c424581670bba1cbc3168225001e015c16e82c1071e0e041004225815209bc11241b78b4a13a425a84dd09ce034c36c418985da06240908be28313048433885a500e6137c24585dd096212342478dcd0046059c0c490d5001e06dc02b82dd0702215485350d58b4a0bb4288855689bf0bb403985a509ea12d40698d7685db01cc2d284df0ce20bb4069854f076b12d427a42ed89be19c46e680730b4a0bb41da855509ea143c28884b5096212cc00785dd0ed617fc3c08032876b122c2a285dd0962165a176cdcd0b4a01cc0b3818904c609a412e84df0ce2008c36c848d0916082c42a8f190bba1bd4316838105aa2624176899f03c61fac1da892a8db315542c384f48417122c2a2820a89bf37342d2850d0da21b6434e86a30b3233ec25a80d30aaa123c246800f10aa137c0544dcd8b4a3c3406f848f1b9a01b487986709b9b3c3424780df0b4a16242aa4aed97961ca455a8b2d1b9906261b6837700e603942d2826904c6062488384b521aa003c2888aed0aaa155c2c8848b0dea137c35180a8a20f1694039826904ba008c8538ee70ce213d474f848d05aa3c62773c50d1dce2f8a853cb3f0b36165c64686710bba18b40118b0b0a22003c25a805709ea1e7424687ca89bf1554246802309be33ec78c87ef0f4221820c4c48f214e07740c4806d09621774879c50d0aa9429e24784930aaa143428786710ed61e6c0364f83a1e611ea70dc82b1de92cf637b87071e322eb252ac971125623ac529c9010811196e42c896688071c1c78542d584c6050e32d870908b6050c40487fb100a1b1c7158f01195a20845758adf0e521d8c6aa8c7f18822d145298ac3073210cc20183c1077e250c12081eb11f1050e16a87db0256196c2d28143118a2f944b091391652034a462c70908b623147858f01103620845758ae5188631fc6a58ac3150a1d8c3b987711fa20b3402084d2918b169409586b3087e0db40728557167a059a0a1c5a5025610441b8807117b2231406980e5056a1ec43de82f112c2050c7c18d748fb7196c384845b104e386c85382631c561b1c2db91270fb62aac68a8aa718fe2b7c5aa847b217a325c1cc83c114aa100a70dc65b1c36038c40680e09c37209c70d8e2a8fb7209c38486c30d7244cc2ba87db03ce441c0bb5133904e1c2422d810f0fb615bc2518ab510e22c6c5878c7f188211ec64b83c121b11f6e3ed8509152626dc31c90a8a14f209c16a8709224e0dc4038816704c62fd471586c720b21acc8535127904e21c4413870908b62c6c5878b1918fe3104627847b192e2514780874b07320f8c893465b8cb6098a894c70908b6209c5c1886f16362c3c58c8c7f1882313c23d8c97128a3c041cc83c1224f183c345841b224d196e32d912922661692894c2d50cb604ac384845b226e44d48948819227644cc89c513b90e62c6c58c8c7f189e2b0c85e513997ca2c2c2cb859909620aec4fa51378cb60b540388bd9226b377c899c6c722633174780465b904e44a216ac65b04c60b5441487091c561acc3639131087e045c07290591cad44c613188290cb60b5471586c700e210fc897c37701ca059c896ccbb1e1944ae1bb81669c571c2478542d590521c2478588290e12116c36186b90d8e16dc2d2811720b215dc71584a5094e2acc50d905705aa0aba894c70908b62e0c4378b1b161e2c6463f8c41189e11ec4a389451e02183c1e0868b0d8635fa893c5e11495441e7038a08958711ec21d8433158544161e681aca1ef0a8c14f88b2a1e710d421e8ac2a1af1f545f2424987c60a7c124847aa1ab12d425880d31df5196e414870908b6) (ReplayFast.packedGroup 6 0x94786844900f6056c22d800d0fa20da405182c50b32166c3b3850d0942125c26b81650f822c4c43940a380461bdc399872d1e8a3d9c2ee80a31cb605923e8c29d00aa0b442cd8b67144d01ee0b0807b009235d22c5c58b04cd1dfe32686dd82de074a2c5c4430b151a0e40f90d08b1f143436885568b17034c0118ddf00561f448894499965a13645bc85ed15650bbe3b387690419092e0cd81d082af04a422b812a81a71694069826704963c340a881570de235dc018843f06690a3e286871b0b31092e12580d304ce1694177843f0629092e147824b0b150b1601285a5023e16642cd8e03001d0a3e06985a50496266418a424b81a6099c134802b0b4a3c34095812502a205540ab824b051e0a2c01884410dc635da147c02316660834872424b8eca12641478f2900660b141c781930dba35da08fc0250b4a047c12540d3805616942c7877f0ca6034c072837710d609bc341802b004a16940aa80670a2216642cb86f70e6612843a58eaf15ca154c6a5847d09a121ae01285a51eda3324288806681a710fc06947d98c2a2352069c0d300461dfc2d280e319d6115c3ec8873163631fc7298f6713ea1ec23ecc02b0b1e1dfc0698ceb08ae21ac3ec80e30046194c01285a502ca24d457b855713ea11f428684970b363c340ab849900621dac59983e11b2a11ea435c0230ca61bdc39687331b9217741ff8f4510161ff644b84068fb3038c01285a50fb1034e3bf858f004a1694069826f01c62f643eccaf700cd034e1b880250b4a3db439c84730a222bf403380d317b11dfe131843f00e216948974683a25a0c52312ca831795163e011802b0b4a163c038825d0e12378c072815b1052159432890a88b1f009401585a50046189434185990b36144403383150b1e2f641b8887f00aa034a2c7c58f0e123a4a341c02b0ca6008c094907b02551896015865300461bdc3128dcb0255189637b802b004a1694011858b0b1e2f641b880d3056a35d4071826f04a5163e3298dca8b1700ac01285a5171d00963cb80248acb0b5412e454b86fe2f2a1d5c37f0e950c56072912a82cb008c49a8d76808b011425786130c32251a022c04100760d22012c04519d6377c0b2802b008a09740128ceb0046206466483150703194c1fd887116362c646cf8c4f03a608743a64315887e0dda0b2c261008b01140b2802b0046206418a885d213e1a8c16a4315808a048401188190b4a0c5443089f50d6638aa18ac45702ca048401188191e3216344388b1b18fe110c23d844104c60fec18a4165824200ac01180450ca2009440c85a502ca056c85488710e122c6c78c8c7f03820c561bb8b8882cb00ac01180450ca220648548871213e2c6c22b8c7f087e394c1314045804a00ac2d28023008a156c37183ab0aae143c2c785110ed621840b3876d17b2056c1348165062a0fec32b8499070215943ec43ab9bbe099a0adc12b06da059a022c267088609a442e84570e4e0eac2d286e312ea1d6c78286371ca60ffc75840258efe1a0c2d2802500b60114312805907f6008c0258035103223bc2c58bc10ed61db43ec845708f629a45368a6f18d6311c1238c5b10d6056c01182d304ea20642a581610669152e22b82671f16152c3fe810d201d1f6640c885d08b611ec5348a6d14de3104623824718b6251c4a28e6105a221ac3c987d912b70ac44d187628b171694312858a91df169431288ef0b17162c18786dd02b6155a477c02500b200ac320864d0cae18dc34185a500b6011431283fb0096011c40c8bc114461dac3b6815b08b611ec5348a6d1882091c4a3894505a21e4c47783148d071694012805b0c4a01641fd802b0096011c37b877f0d0618dc32b81611446056c4ad4a23976a25e44c78bd692b72064011845b08f629b4537824718b60b4c4358275062a202c19a477f8c4a0982341c5a5004a012c02286f71782016c312805907f605840ad8267087e1dac3b6877f10ba1c3c38a845b08f629b4623824703a61a0c7c582d302de38123bfc33508ae09d472446f585a20b4c15183a5003243aa1c0c02310320e0442e870f08b611ec5368a6f188e259462d81d310d6202c3fe831518e62a82351c65321511896011802b1032009402c865300b600d400683fb215221c44218b1b16262c646cf87c1189e07440e98f3921421d3430d8239078a17bc3438d5a804b034c2d287c30c4a00942888c2f0d6600ac329802310323402312c0d30b4a1f243e140258c4a0094134802b0046169406985570d6620643518e7519f51a8e011881910e22c4c3e084a11f3a134a313c58d1e31009631285a501a6155c40c80250056194c01186b30b4a21c45898b190f82313c26b874309421bdc67d40258b4a00ac06985570dba034c0128f430aa918962d280d31dd5009601285548beb01140258cfa875704841d5458d912a101a2c4c871099e139e5478b18875714342ed85a50aae3abc2d285db0a1a155c1a7c44302f1082e4058d028153082c351848f091a003c3b587ef0151062662481d282bb2c7444840df9b3e2c6a015c5a50056037c1d580691e1a139a06fc15d0f7e1eec3c0877f0ece00ac0c485a50046195406f80e5170e15542c486b30a1a14440078661006617fc2ee84b109ea2df4310859b025607045388c4f0e8e1c242fa86ef03260e441a7458982ba1dfc2d285550a22))) (q (q (ReplayFast.packedGroup 6 0x3c2c40c8e1a805700ac2db882b12510f7e3b4879d0f2e0f7c77a846f0a3e20ac78586b31799198e47e88ff12022f943b585dd072a42b43cd81b9176a258c1ef43b7925623f447f890117ca0c6c4758799117222ec3e685dd072a1e040c5c18b076d146e134825d00a62dec55087070cc504a661588fd19660ae443b8023114a38b460187f70252351c050869f0a35198e134805304ba2dec550837b04c6008c363874915d62b7c6aa8c7f188207a4615866302be38d2331c5c306f6008c363874915ca352c57589b11886115c5118117195a0f8c86c906f1afa27a415081ac83d30ae422d8bd3185620643ea895d128a4154331844303d12a861bd85b11ee1288e2d887071a1e1e9622b8117048907a60f581e90f49260e3be88ea92533c44785466388b22b0a029cbeb082201c41bb89291446260c07280d101c2003c12e82690aca05440af86c715422bdc79482f105121ec4221897111fa24bc49588d9112e2cf437986631e161a7c34e8053103220ac2c94af7801e0a7402a82170f620b6c42885970fea0cb2550c44315b1260e12e8263130609a2505d05710e2313454549839252115c3d887d51812288c038837714162a2c5378c5b10e220ac0128f0d1306059a545c47b07320ef42198a4e9417159449487b108220ddc10b844312e2334447e8eb906620cd456c88d9112e0c2416d8feb1e5e198a4c1c6c714de29c462d8c4f10e221cc4c18749209e209440286450dfa2e5210bc457022e20ac3838349147a282c6279055042e1d222b2c56504d1288e1bb828b01ba0cd2494ca2301ba0a2c4944a2386ee01c420882690aca288c5fa800f01a20c145458c031a8e2164146832a951701c41bb841104d21594511800f01a20a244944a23856a3ca417889b985123cea494c377200d240e49789331206269a477c8051b11236e23f864d02de26e2462c819104e39e46b5486b85b60cb23c1c06701a23392331c07103c60bc401681968b4b21c45878c411be62512094c97b1259048609487bb024204a42d289711e32162c33188b912523ae434bc6db1259198e4b88e1d175916964b88899112a225c78c858b08d610fc84483b3175a23fc331458b9e3225c43e3855d207904a621f8128897b1bf40b64129824225c40948899112a225c78c90890f8e11ac47383b39e321f1c5d68c0511fa23fc48084750ed617741eb84bc858b25c446d8e91063504a64b881290d6624ca094c025024204a440682c5076623fc2ee890111fa162c4b887b111d6199c7208d1c8b172cac20443b392e22eb473f8f18858b25c445c85dd0db63e92094c9710dda24ca090c025101a1bdc39c87330e5a17742ef8897087e1b6c090902d12e220344758b7f16362c645ef83e11b8231fc6278be508f61d2431c8453089a10e43c1412192e2252c49640d38f763c6203dcd2b19e2175434b8501207d0096090802b0046162c06980250b4a01ec094825d0ca60fec42182c50766028c3a584a115d6385c6cf8c4303a6074416883a10c3600f45b643b387f61bdc2cd84a109ae2a446cf8c4303a6074416883a10c2e105468d42c587f6116422587390b36128443584d71522367c62181d303a20b441d081578c2e346a03dc02b0046162c069876500f60b141d981571446210c0518dc12152115c3c687f910063c1a0abc15704c50ece03d858b151600aa162c1572126034a0abc44300f7008c01580d30b161d9403d8009004a169446283b31446055c1fe82c482af01ec2d2802b004a162c004802301a61d9446283b3144601940ab88ef14e2313c3a686b31cd123be23d845711dd055e1d986f70b4a00ac012858b00f6002401180d30eca23140058a910f8231fc571847b0e9a055c35985990b3635dc4fa850d092d288e2c587030dee008c069802b004a16941fd8d1908f6055c11c859b03a212847d389ee8767169401580250b1601ec004802301a61d944628dc121521d2c3eb8aeb15ca367c6218d4b14460fec43584d903a20b443b8861b03360eca511c02b0046162c2d2802500f600240698765118a1d2c5758c7f00ca0b140e088ef84c610fc0ad42c5804600ac069858b0eca01ec0058009004a16944b884070ffa12fc13182c50bba1ccc45c8ef5180a23f44808915062610fc6bb803180620cca462c6370ca2194c4b887fd0b1a12fc16285dd0e6622e477a87c7180a23f448084750ed606e425ec4bd0c691d9622d87090eca3724328865305a91d961fe83fb05a912fe44c8406892b1ccc81a434f81be074a162c72d0bb6143447f8593175a1e8c263411f9dba35da03dc07b1e1a00942d2811f001a125416285990b361d9c28684bf092e0d3c6bb44958046162c03d802b0dee12543a584610ca2194c2b287358e661cb44d38406892b008c2c5807b01a63c3401580250b4a2bac5728c7f18b6352c43988710fae1d94286850f118a35dc23e87350bba180424a876b0f1223bc26c865304b923be39e8443080e07045848bce8e6b175c39a8733093a116c410876d15861d8a462c02b0046034c2c58ae518b621c443986f70d66110c0bc87350e66116c4148cad07f623123b2c5970aaa155c3148e6b02f1047e786802b004a16940078511023e165c31484c70eca3b8a435c65301473efc3a5407b804a169403d8af7001d01ee2d28ceb04c600ac01180d30b16194c1fd884308ae) (ReplayFast.packedGroup 6 0x5c4d0409181220c02358c6470d7e1d0a242c8f91686265430289b7111612143584a33860228cc5a44e05905642a2701c707215137fe2cf8bbf0d4137ce64c84f49bdf1fc42c94ddf85f2207c1a34dcf858e1d243a686fd2011342625884b51a11373608080fb1771372e359893518f536ce2cf8bfb018e003c09b90a6987326dc61c409f9aea027c1b045538916154a319c8270c6615926cac80d15f5362645688ce95332a642854d798e0a431a5acc8291e1621c411486fb0e022c6c58c80b71ade313c5ac4d698c8a2aca6a7c00713422ee44e187631e06208c08c44e789ce135a6a1c82b02163b7a69ac01d09b134a60568f169a231bdc6e04b639a222d8a690c14b208a408268ec7e511f131b66368a0c9a3302fc4148d0f985e21ba684cbbf1df533de77284f4874f235c46a83a7115624ec6958f2d0e853396085882b1b7533261d7899e998718ec3238ab4991313e427e8bb290272024845480b9026202c0114c7381d6353a637c6510e9a2b946a584d715c6259446a861915d6310c7408c8705a202b405b810b2175312635986c9125d30c61cf8a48985f364458d4bdf8caa1d345728c5b15d6310c2008fa110e20cf41684bcf861e216e2d3875a90af215c021885a979b2eb475e89a78e5a269a5c7cd0b167b1c4c584c70d156923ce4798b090876099a584c8f315422cf45848b8f1842115c38383f121392e3e479843b19d528fe5758d9f03a523ce21d88f316122cf433e8bea91e72cf4584838707e2096c21e88f308f62df451f8b6691e7008c5368a6f14e2311c6408c4f147e1d343a586b503a205340e98617020603f44794b878df21d225b3c10b07e205341d08dee967b2c245f58b6707de00ac5bc8b3d08f610f421d844908b2422452a8897112a21143e384eb1f9d2cf60158beb16120fbc5bc802314de32040a6814f021602fc21e8b3d16fb112422c873921122fe43e34b6787de00ac5b38b798eb200c25b3c023005619e431b8b6715d61d34363825696cf35bc0a780bf04ad2d663a6814d0c8a40845594b3d87de11ec1cf8dfe965720e464b4b2999220e524cbc5cf0c9a265a4eec3ef13b92c261b7839717d630ac520c8a51c6a0cb40148a4081ef014426440f3844205bc1d08a4a801703cc00580f68613043c18440a9815216623d4c7a90dc51fb62cf87ec83b322640ec4b038e22391a277c5a109dd160e4b89024812f160c04b4b018b3e330a370c0510dc113ae4b884ea8cfb115c33e4af78bb635e2558c36d191115e62d985789447138c80849fb92e23fd24b1c5a1156124a62d98f3e91b71b2c46d48dd8e122cf2462c109217121de22b9114902b20a4831479d8e0a34d2279c4f31d4d1e160858d208de725c471646af88824002354c45b1605172e4bf8f328acb02f46e7428f8b420a3a04ec09d004510be42e8e0c885b217470b43b78b423bb2067c0cf19d50c2e6b48022837f02940df402d805a41e20edc78503b507a621686ae82530db46158129072e3222094c02b185625745ac8c210ca6008c55088a506da07a484d905f02521f043828ae30e9507a60158c21185625745ac865300462a8445287d506da0fec84d81290e0a1d2c0518aeb15ca12946cf8d4b179618140e984d903fe2c045d188150d8e0864501402b805601641bd8c2f01a20cc41858c2a83c320644158163860a351a0b0c87310e22024415802482b320ac7034155853a019641488c480b300ac0b1805384c600ac0298159185e05542b2816100b20c142218971076e225444c88591806351a02cc44300a600ac039826904ba115c2178c2f087607842b2815502b2034402c806512e20edc44b889511323cd42a081e90dee1c1c1d98f19117222dc263859a83d31d247858ae51056316c01281e9086634aa2a0c6c71e2110be1f1829f0813404c23d41e990e221cc0cb88250b95077e15090da82b3077c015c02b04b9050e22c8cac805709a40a1842f0e0e07a4011837b0056102413181590d8e15042248ba708ae350a2a0c3e11959146e22d8cac83d3050c217802304d20dec02982b904ba1c145bd82630d8e1d245758adf1aaa31fc62081e8885f014c550825d07bf2dec4be4143828609a2184c0b309fa15d42b985370e1a36ca10bc45b040f209c54a420193f621ca0a1c02b1f0a050c06880e108120f8412e856512e22404100890112e2112422b8217060610bc354820682873e1401582630286097210bc96911ba24aa0dcc4590a81050e20483e1028625c448081b9040311ec5388c4f1cfe25c4497892b0d66237459e87488373115c1b68e5e832f1fec778403188ae11ea015c26304ba09a428d81430056110c4b8402b84c6110c015402f904621c2015c05304c60974134851b02860edc44c8895112e23644738663167a00ac01787cd0ed638b401886c71e162064415872d175900c607285b7174900be34287970f5e2eb44b3872d0892300c415821710e23c2c86090a9053e2c6c36186391aaa34a43d2402b84d2098c12e851b00a6050c1db889511b2225c44c88e70cc62cf42ee802f072a00ac3cb8bad12ce33dc211819701ba00b4199402b9132225444b87cd0ed624bc71683090de603940158031040100be029826304ba09a428d8143076e225c2ee889511b222644738663167a06e40f181970016037401783df0f9a1dac716802b0d8e)) (q (ReplayFast.packedGroup 6 0x11ea212c4250a7602ec4d040078caa194c01a800721ae17ea0aecae115d62f6c61d8d6f0a76248c82280b1087a1a040ae45fb8012195403f801b1dc60fec1298aeb0e921acc36286b51c9230045e587890c46287c3b542539dc635bc621814f208a17640588af4800f01fc3298009006a006c77183fb0c9218f43a0825314d629b45378bdb048e320421285d9029a411464f800713422acc4e187630dfa065c08c42538e821bdc03f86550ca6002401a801b07f612d4006847b089204945758253026e21cc4048601213e3c04556859d0aba17ea300c873101221c422486f7103224f42ce8e6f0b0517ee355851c884b3b8c00180b1029e273412385d9084a1fec281853a8bb30b443c78870884b1ca45268ab314ee1a3c212425380fe194c00483fb003611ec0928a9f082a1d0477186490c7a19f42288e5b032e1a3c2908a4d04a629dc00180b108491486412887084a71ca43b189e719e226840d783a1208a26040e441259dc635bc621814d029e4114041823b000e26844e1811918ca065c3b1401b80120fec03f86490c7a2c6c58c8d6f188631fc627814d029e411423d8083193e10540038ab313861ad43a486fd0232114419c8cf1073e0b22004c1210c6e1954329807f0b56006c004800d00ba12d409284f5181230843dd8be5093e0fec2eb85d90bf6180429086f704a6383c58c8c4f0e921b144994e0f90e621c44048819125a1fc42cb42538dee16ac707887310e2202440c89710b2e20a439e87f506da094c6a34e0f96362c6463f8c4f08f61d2436286c712e2038422c815a8037194c32a8c210caa194c0908c0907f6392c2d58e0f1c56056c7758ceb00362c6c63f84431da5006e439807f0caa194c0908c091c9616ac715815b0036116422483fb1c1e3b744048e248037383c00d807f0caa194c0908c091c9616ac715815b1dd633ac05980c307f611ec5368a6f048e316c0cb8ee3152a37144128763142a0e6a775c3fb00fe115c0188cad14de1bf462d8e5b1dc720144394e2b9c1e194c32a8c0907f616ac0348f0d1c563b7477184e90b353b8e32a8653181238ac77188191dcf0fec54a4ee388b2034a76ec6f7195a050c22b87389c57194c33081211c55249e6a38d6b0b361e9c4934e2b9c96142a707c6530242392c32a8c0900fe1ad47078edd0cc2142c1fd88731636310c63f8e2b1fda11ea76ece0f024201fc36286531c96195460483fb0b56056c4398b1b18fe3b4e23d80311dc6116439c4e0f80fe1ad472481210d8a194c725865518120fec2d588051c1e056c7818a9508ae116439c8edc9c1f01fc35a8e490ff620145e581210ca6392c32a8c091c1e198200dc6530242392c32a8c0900fe006c3fd880510123b4c77586611dce39245e58e0f8a160fec72d8e0f18c93b9e37b86550ca63b9a775c01b00fe20144048ed30242392c32985ab02b61bdc32a8c0907f63b8c5378c5b1cb63b9e37d86fd1c423b9644c889508d6162a771c47b1dbb112422c8e249da7194c0908e4b0caa30241fd85ab195a112476e8ed302b53b7622486610a163b4e0a184570e7238963dd858a8a170db4712401b98be194c0908e4b0caa30241fd85ab00fe192431e86f71da614fc29d84f70d1e392463c89b7143a29dc5498edd00d2198478680810b32142c40c87610ebe21bc2438b1b0002007400d8d9f18860b24715834b05613b762d5815b10e62c6c63f803108f611641fb4ec78db625c46004eb187ca3dea090cc571c1601fc40686490c7a19541fd84411b2a04847588ab506fe1ad43a4901d15c93ac64398b1b18fe11ec218843908aa2922737c55d08bd2ece22d8cea955f1a3c5d9407f8caa194c03f8aaf096a39bc755c43f14a13a462588e909cdf12c421f8e9097f700940118f191dc22152557caaf00fe0094329859f0caa30243dd8be50cfa143c21f885517f6165c09b8a51036e003a557c07f0ca6167c32a8c090f762f941fd850f155e1cbc7b38ed4955f143c0118bc10b2604e440c8aaf1e3132ae3978cfa80ff194c755848f0916123401180250b3e19546048be509ba143c03f873f0d6632ac37b8bc105ee1ba433e885480ff143c01180250b3e02ac5df80ed0452110c40c8e6f0b2e1bdc39a872f00fe04da755c023004a194c2cf86550c6e30245f283b507f6143c2aa855101562efc359822919fe12d449e8caa876b167c3dd8be51e32143c2aa8bbf09e60ed2448c3a3112131ce1988c7306593a9e3dd88589d4b2ab427590290e753a6645c89688417082c2304e919d5e1cfa6bcc8271af136560608d948d2f22e446c86969cff209c73cc7051e1539d604485089cdf167c684850f1782164c07c88191dbd32ae6998f0b01f232aa735c3db06d139a6411881d1795396e72482e490271c243628dad2192204c6998aeb15ca208440d8e5a9b73209c0848db910dd396e07d8d6f18b641148678af49cb31be435b87489caf40840a6488b8e0a36b21fac3f505a6222c1684e498c9218f455a4e4790521c244094e2d905638ac41586b50df23c2a715c3fb0c7a192455a88711636367c63f847b08a2112c52483a1073e0724164803d0062356a49acaa718b615d443784f7126a155a70bc74b17062b9449a8e169c372b9470bcaa71cad2aa65548b18979311745e443f587ea3a62706c4f90e1a15d2445c27b1ce10e76389839c8e87) (ReplayFast.packedGroup 6 0x11ec22d8e930251243e4138f6882532bac63f86550ca6001c006858108f611645728c5b18ea25ec0948e0a8d9302ec848400d801a315a066c2cf1851003600686c90c7a3e6436286530caa10d43f08441124221cc58d8c7f04a603346044891903a43423f0c3f107ca34aa3afc82b068d04961f28fc8801b003400386530caa245c48c875f16222c6461d8c4f0e921c1486b81248ebf003448c88728d232dac300ca5f08c903361fd800716362c646b78d9f1886313c69e814d029e396404180cb086a10f472480130c020d2c524407f980633ca006c0070ca6192431e8655001a200c03f8e5915f2175406686911a7a3024401875f0eba433c58d8afb029a310c0418bf2819b30241fd90cf189a094a03fc80318b9003600386490c7a01fc3fc800d019a1ca43b18ab31cb22bac6b78c7f029e094c348c3e50191094e23d84430192114c67540cd8caa18f432480070ca6208c4388f0b16361be46218c7f0baa30241fd8f8301920f0c16840c9886a10f4695400d80fe1fe4405800d04a62bac5728d6f188631fc62d8e0b000e0fec23d8443086a10f42ce89c11a560f0c30080c9019a020c0a64601802a0b222cec02f0ec5094e00386530c9218f432a8e590e9239242ea89b70e0e284c5e58a93104639d44388b1b161e35bc6218d1504a6020c064801511e23022129c0070ca615cc3ca859d0192005416682528b3b194c32a800318120fec243c2cb087a0a1a129c011029a16dc03a8ca7062903264e080c91a7a268203fc0070c92195462e8e591c922c8c61e8252801b001c32986490c7a20240068a7b156a13e472c8ae117b6287c29a90991c29003640480070c9218f432a8b2318ba39643a48ab30e0e00343b6807f12460e8c3bb8441088610d4524887307ca2c6c6218c7f08f6112422883c30596121c4458858890f0dac6f5842480ff202461e400d9012094c5a78c5b14520026411881d0e51001e03f8c57000e2024439863d0c92003455987e100fe001c362800916362c646b78c4f0e920fdc0a780bb2129003603f80070d8a315c404800d0d22317a006c07f000e315c4048c5d001a2c8c03f80070d8a315c40486550c921d243478c25162230ec50f825282432f6c090400d80fe001c3628c571012002432986490c7a29ec55a800d10de2c4458c8bdb189e1d243478691024314ec29a8a1f090d0036324863d156a1a143f0807f000e1b143008c5702422064448874905521bdc3478691121e0034239813906d6351c2ce88a518d1003603f80070d8a315c404800d19c2287e5ed8c3b0a6a1dd4491400d80fe001c62b88090012194c324863d0019243e03f800718ae202450f489190123172243c0bb090d1f8603f800718ae202432487e10fbe0dfc62e8dac8fc3202464547df9d621ebe21a9096800f19543298007181115f65b8876a884b0dac7178e3280370dac5c48854800f10940038e490012315c03f83fb0afa1fec40d886f1636006c6b78c4318fe0534758847b0072113c61882c88afb109431e8649000e2acc62b807f1122188c7718728884b001c62b86550ca601fc60487bb17ca10944488ee31cb623f453387de87af300c2c540078ca619543d786550ca60f5c70e812100fe1ad40048c57000e195432986fb0fc21d246d08d3315d6035407c8c4317ca38d42be836b0892238e1fd8cac8afb22944b08e3506d20ccc1b5829d04ea0fec16443d78caa194c2be87bb07ad22f64c68cae8afb15f462b865500fe3c6c3f0c6b50df6416a1ebc76b0afa195442a8f1b0caa194c09088a50fee001c2c0857d00fe1ad430080090c6e1bec656844908b604e449883690bf60f5c6d086da8bf70e3c1618b708b030fec60443d78bae1cbc09c84670b360da467982c3117a0f5a2bec57d0caa194c3d7457d8caa225403f86b50ed61f542c088fd121e1bec3a48aeb1ade310c0048c570ca619542be8c088b03195444a876b0faa1a1444b85dd00fe1ad40048c570ca6299c37d874915d635bc6218c0911c615f61fd87e10bf50f5e2c0857d0c6a0f5c7354a679e3225c477a4a1f98ae224443949c3829e02ec72b46018caa194c3008c08930311ec018844908b2160a47dc0a71c6d063e0c78032801b21cc5888b1b16322f6c6b78c4f029a053c07e81030176268453e85d5090e1ad40064601884a315c30080090706194c25887df80120fec62b81210caa194c03f8be5114a2244439833304ea0b4c12388710fbe29b423d489180120fec58d801b1ade310c3f0c14d00720b423efc809066609d41698a271b6e313c0a780bf0a661b6c3a48903127a25c2300c00918ae048432a865318122f941fd8425066a0cc413a88a505a6289c1238db7162629b40a68871067e11ea212c0090ca6195460483fb0f76315c003812100fe02ac06a822919fe3684221893d08921bdc2c5409b81aa026c5338da085b30c146b582d90659094e4488922800f194c32a8c210ca619540038c08801b00343a4419790aa35aa092c74112461a4420d8e4911f5003629f8535017602c45574007801200d432a865300fe192431e83fb00363b8c003800d04a62bac09287490d8a1ad44b88e4902bb188c5e541259dc621cc40489710c46152a006cee3096a00d400687d50ff6065c437813710321f8440d87df12e21b140ae87490dee167428e86850baa109454f8c7f024a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f40818d4e8a33433c2908763103e21c20c5c3fd07f60f844b8851911fe24043cc8983112a1e0445c88bb0bba062c1ca451987fa25c41f08ef5134e22dc45d8a77112a225c44c876b0bba0e543968519155a108c3fb4a7787fa3c6a42dcc1710b5269e4b88ef511d6269c5d6479991fa1dac3cc897111d6260c44b88990cc51a5e4b88ef50ccf1a5c36d8bcc8637199c18d86db0e5a23fc1628ebc94b311e422a844f05a60e7c6784a2995ca352c5758c431b3e0fec42181d305a20e8420a833b1979285e1fd884309ae2a4420a8d9f1886074c0e882d10742346a4f0ca6d14de29c43e08c5b189e135c43885670e951ffe22c8b2a8cab001c362839907ca1d345758d6f086a33c40a780bb2042321a305ccbf0c160f9c1cc86551cda2bac6b784350ef5195632882028ca7417412b460b8d8a1954575874d17d60f8c3a4844304ae182c15486528cab0e646b784350caa1dee4e18cf08e6f2ea4364814e8cab0f8c5f54653819242142ea46498516003a31ec139109e3ff2312c4810ef514164f280c8886f13e43438536875f129c269422d8c9a3e520f6c7c1048e21041664171818a07b2094c3e308f5003600386fb0e962b946a58c5b15d631fc6b785d30d0a04a40068dc1215231d440c8829045a0ebc1778171101a13642988437060a0c0c28e85050b0303e40a5812a8a0b0dac28282b519222d94007839519a2173406e450586d635d42248e52886f20a41b588191ade10dc095850190d635aa1d7c82910322bac63f899f075e203445284ff1f6e394c224836b1a8d13fe63f845b1ca510de0a780ab16c10ebe5728c5b18ea2bac6b780250b3e143c511859701f204e40a589d3013908b600686fb000e42a441488191b821d2c5728c5b18ea04a42e986851012202c0b8836b133e143c4528dff1c9e013c213822c801b04a400680070df61d2c571896515d631fc66387d5075e3ac41ff8dd517c203244548762875f0ffc00386fb0e962b946a5802302522fbc83e800d15c625945758d9f11aa235c45488ad075e074401f84d6875f008c5758d9f15c21bec00383af03e60ea40e943af95ca352c5708bdb0ba612043b784cf0a6a140427c8a588253003400386fb0e962b8c4b2840111aa04a446b42bd8faa2da440d90a883e717444498b1d149a1a044c688f50a0a07cc5224129915a22a42008aeb188635546cf85d103a6074416882d307521ddc00c82bd112604a43b18a151a5610dc14342bd807a22b42e885d3163a2c8c4f08a170d0207fc0d78d2d02fe118c0868f14825323d45728c5b15c22f6c877802309fe1ffc52281a10a75003600386fb0e962bac6218d9f1ade174c35986b50d72008c6e090a91032209c414881b104200940068171025210046d3814f03a607441698083002600dc19080ca82e3008c00390a9104e00943a58ae312ca2b946a58aeb1ade135c73d8d391a7e053c04180171dfd04a601280230b3e267c28783af13ea1fb424580ed13a61cba006c02515ca352c5758d6f029e02ac39f84d71a72136425787710c49001e003812918ae1954382882710e23c2c5878737001a08a468a81050d1605c2006ce49001905c60038c570caa209c38285810ca618f4324868908aa15bc0b884ad0f2221c415e893e82e305c45424a1f81fe15d40448dba93f7001c094810b0e6d192623d8cad14d21a2c63841718252001c39b810501fe042462b8655104e160431e89eb134206bc00981c91c0e27ba006c129000e1cdc08280ff021219543828581001a192431e85d518f226845658171029e02dc05d80130d9e1d246568aeb08aa367c841417194b627346408c4714de3ac423d89191ab6436422781c902e2111a39bc00718ae19544138edf0251195639b8655001a25c40948c57000e194c5f288fd1a86301c3798c0f08e61bdc0848d330d663af239bc655001a194c46c8e208cb722e42248c130cb5160632986550b01149e22c8c96825327ec2938129001a194c32a8c091842236439b840693f7287c2938655001a04a44b880070ca6302461083fb0e6e20ac54a844908ae27ec4b44a1f8caa003409486531c39149e32a800d0252194c70e85270caa194c0068c21025225c460487bb17ca1bcc1fd8859080e2dfc58d8c7f08f6112421f90290db624ca293c655001a04a44b886530a4e0db470587bb17ca21644b3c8fd114a32cc6018967009e0d8445b88bb0585149e32a86531842149c39b8c08938323fc6df4737800e20ac7088e2c8a4f1954329800d184204a44b880070b6e12fc20380e51c160fec293846b138205e448a87371d31270607286530b6e003432a81291c16001c61083fb0a4e03942db84bf08d62fb42c145a581ca0cce05383328a4f20ac383811708ae00c46568fb314d104a632986550252149c60484590046001c4138ee68a4f04a429380e5000e008c41386530b6e1c142d280f917ea41642ba848f1f5116961b680e50b6e059c71386608a4f001c0948023104e194c32a8e9308b63b9c6044129800e1c1409487490d8e33ac2d2800710721c1409487490ca6195408b8c210e0a44a482c85270ae9169631e8649000e1c1409487490d6a2acc72486c70d66003432986551842209c4e0836d01c22ecc67591290ff6201471a87290f121dac44a85a493832464626890e92333ac475641298ca619545758c7f0b02) (q (ReplayFast.packedGroup 6 0x102420a843b16d6297c232838116362c4c58c8c4312ca313c1d382d288130f0c1e382d1029223521c0c87310e2369449e89e518a610221a7c34f004a01640118443102e0e0413344ef88ae20ac54a43818ca21c1c2778dc0869f01641fe8023102e0e042218435087a18b44c689d504ca195c1a78ba31a7e2a446b78d9f18fe05340e882351f0125ae084881d104605346188762913722d4467481780460164221862d04b50d3e1fe8657030a24741a788728c5b1944277887318f62c4c48f89651d6d13be328891d12423adc4b58e7c86671c1441390a8819b2bc440b40ad804a10fc072892f1aee155c47e88ff16ba0ccc28f4059819a0094056802309de115c4158a9507f6378c02c44ef89de0334056862d163631fc44d898384d23e0422d88e78b1a101c25f82c4913718b458c8c4f09de033401280ad00461d9438389710b1a12fc3a58859180618dc0038ea50f33294c3cc462d89de033401280ad004621c440c882712e21ff42c68407097e0b146018ea509d6240444d85dd072a1f1c31688e9219913be06680ad004613bc0b08457163631fc7c08441005513be06680230882110c0158caf04cd0b1660188591819033606680ad004620f458d887110e620640f6814f190229bc27788291a86115c33e84070e6a11ec162818a89df008c05680cd107a2c6c43981ed029e32045378871103213bc371897f126624bc44b81d908b6209c23d85a1061e42cc3ad41d99132240460181d8907b35bc63f814f0252027421c84310cc73bbc67844ef819a02b4011887110e607b40a789c9139a320466f8c41048e29bc572812909de12fc6018aaf0cc61c1c219843b1a5642f2331c0cd097e101c2c687fd12e202b401186ef211224bc47488e704e6198a277c12908b61c245db8f0108f6001c31c864507de0d541218101189a414420d8b2f18510d5620c868d149504a6229812883db0c8c04e40cd8886008c0568381107a033437284ef088210d421e80c901da33c40f68355163635bc621814d029e23c400a904086ab008c43990cf0ff2167459985a10e4e25e42c78354907b41746db8b1901921462277c265019b008c06680ac859b37345e540cd870210d421e80cd019233c40f682cd02121c1c7ed8ea083db286c438822916362c4c6b78c4303da05321c0c45307c611ec67f8a6d14de091c6408c5b05a60b440a68873219e176400a82a501f6438a166c43d086a11040648cf114922c3450d8a1107022c6c5898d6f188605340a781ed8202410400a8017059a07b4158438190e6433c3fc8921107a1e3c3c6839b15c60aa48278e8f0e99033622d8709063a0f8c06480cd21523ef4785431d88f632b45378921187d033640d8821087a032459887631006433c6e08b0f0c72191462080cc815b008c62f831d015a00942778261000e28a45ad83811056160a277c443063902b6056831d0046110c5ac8d4318d2444c4148c12815b008c18e84430b0602b4371897f1d762ec442a84ee863b33ac18e8c5f0046096c351c3fb000e260c351833f067626ba18eccbf0b06317c12d803b80460fec0038a2910861d2c380893d142e21c41148e131636344c00a831d010600ec0654cbf98be008c12d8caf887a10d41fd800714521d34490887316362c4c6cf8c430f8231c665e82d09453001c5728a291c0d317e12e8d6318be095c12f8b598046350c634882916b2087c1144c69897e11ac5574c5f9ac6095c056825e98a733c46958a4918d22cca204c82119e234ac5408fd1166502b60118583081202b44398afb16362c6410f8c7f189e31ec3a486390c8a271637d837f0baa436422a8ac28b0725c43fe858d080e11cc3988859155a24542c14409904e1c14114821f1e1502b621d8433004627142048005015a053c11489cd048e313422a83e319fd31364108cf11436313459949c588e62aba204c9c518a611541f182a50811314e000843b086643646788d2b18d22ccc60888710452317c58c821f18a531a63b8877318be13645488d6f1886053401c82cc98bf18e43228f2d06fe42f46998aeb007244924e2c9c508aa0f8c67f847b152a02dc536881b10422ee41238bcb18af1dcc16949c5887610cc86c8cf1138a2ee450d8119016e053411489cd10422ccc1238c4d85621dcc166439b848e1f041cd82cd003a134a59ccb3b167208dc6278dae987b17b47c34c1d894a1ca2351c6a310e23b7c1148b131632040c07e87c1189e136426b874d002e184c4d09046981b302c6068901183902e605c8dcc986336dc58c90ce846f35bc6cf8236939f0a7c4e74bb1904e08a44388b1b1ade31fc0a68d3d0212020c12f825b1d6202dc5d84c13815608a25f9cb1b10e52fb62658b8497cf19842478bf502cd2f3642e8afe87d30fa415282d08db3167c2aa85111032008c4388b19189e1d3431b8007018e1b625d9c59f0aad2d962cf802518122f942878555091e13746d985971dc21ba25a7cf650c463e5a599c81b10421ca258bc59f162d0b6642e836b16660b646134b3390ba0dac208807f05121ec457a8b330bf60bc2595c0d506692bd615a90031ad52b2e4028c7a955f1cd42c6858a953f2014406828695270e9400c8d5e8bdf2e8c2f78be6950b115c6584a7785420b424fdc97511fa216c5d683d9118e19d24c1c3fb13f6210a45dc61309ad1fde781881f1b9a) (ReplayFast.packedGroup 6 0x69453789ef08f6159e0e883c50d2106966408c5b029e0c8c43940df8312095c02c8119003a06942b38777087210c42b44083880a102c1ca405980b2110c041811900461d0c00e843f0046209c06f8fdd06d60ad40998367132f112454a405981060464011805904ae1d0c0038023104e1c145ad8b83199a2bac07f81051ade367c0a781d30646004c0654059804610d421e8257000e0164011811901060eae1a7800713c211ec1e281d113de320462d814d0ada21c21a7c0071b921d2c1e28c588107046400e8083088610fc63480df1fba0e9c01a80ab069e001c0d2814f21b2273464089e9188e2b944cb83aa81bf06e40114083823200740c48c6904ae06942b38777087210c46958cf114922b540038023010600ec599874d0e96201c34386cf10e6037c116477781da0e9a2b3c1a5000e116423d8dc9196229b453786fb0e02311c64081d1045a2ea46ad43a78272006c2b341a5800e11547588cff1b9232c45368a6f0df61c046238c8103a2074c116814d006e004c82641898232008c00e8441086a10f40c48257000e0e9c0d28059819201620d2c00708a211ec6e48cb114da1adc3608c47034a0fda1d3c13910ba11cc1b58deb1aea0b6c5954189887a10d408c802304ae001c1d380c9031233c21d3c00708aa3ac467f8dc9196229b438086c1188e3e640e989df002605fa08cc023003a0f8408c865107fe0e9c19987771a86205e21f84731fba0dac02f82b51bd63ca442c47778cde04621d3c11907ce0ffc011839907c2095c21981b11a56179c106887116362c646b78c4f074e39f2106c20d0705179e328887318f62c6c10f8d90841b19443b8876f041a39f43a58f2d0c2a184c4668cdd171508363288d4c836310fc00e802302723f741b5805f03620ad479480570f3608322b4c651004634ac4c68ad514ae111c5a78b1316321f046278e7d0e961a1c36785e709b10e0e40f88250ec506262b48ae518b621c44398803166504661c181890232008c31687439a86160a316c00706650e0e0c4811908f20e64011801d04ae10cc52783b907820e0c4b887fd097e1cc42358395120224bc7f889688707209c8918c96823306246348119070517e61f28399131a139c52b8f65088d04660038023023220a4438822921522c6c5898b190e0235bc3e08c4f1752053426c874d01fa1d0c82341198046046400385f90105046600383e5086643643f0803b217a3dcc1bf408390e208a48548b1b16262c643808d6f0f82313c69c814d09b21d340419047138e04622fcc139000e008c00e88191042206c2fc88731b8231ec58d8b130df61c046b787c11a72135c26c84af0bce35222fcc02309ce10c42c7c0ed0acf0dac6688ffc89cf0f941cc87e1131a1d8c52b8807088d0e0e0c48c69004600741a7882910e22c6c58c8d6f189e0e0c3a68257074f087c0a7438380460624634801d069e20a44388b0f18822c6c63f89b108f20e643228257086610fc5058a8b149e03f41a183c11282251c3f3837f14620c021a7c13904ae10fc3de836b1fba215457a41898732008c221843504ae0f9400387e100b30164524411f8c2e072a056c7f90ad2206c681405980761d343a589211f32184c273887280772bac5728d6f1a9605340a78d3909b2020c00b8bb8803b007402c83fd004600ec01282170076008c02c83fd003a00940a485bb069e1b8c4ba8267087e02b4072811e82931944383874b1b9237048548ae308a611343eb882312ca235c1d1876f1aa100ee00e834f00b20ff4011883d163621c443987d703da053c67f89cd08a6113412382d30bb20e7c3b98d50803b008c01d802500b205246a28b1312ca1f04415834f07fa062432b8e1311ae13641cf8777003a30f219ec65110562a548548fd91cfa399c22586f9062717a45254189807609720a4c03b004a0164011825d04c20ff4328884308120ccc514841508ca1d2c73381888077008c01d8383069e01641fe8d4302921a8c19e85a10be21b8c729844908b225d42ae875b04b610fc4978933120217e40ed8c73066a0364189438184ea0caa0a4c25f007601641fe802302920cf65368a6f048e320462d82d1029a0cf44384149807601641fe80231b4a095c637821f029e08a44e6833b201500ee01180590292195c1c08567074e00ea2b3ca6d14de1f046408c5b08fb135c0a6856b10e100ee01d825a870300ec0a4805907fa17c409c847d19fe02ac1c0447d827200ec2f8814900b2195c1fe8023082a102412d843b087e33c450d838101562efc33f8229006a1e3c15843818b420d3c371802300b2163c2ab8d7713ea144423e84971a7e166c3e088191be900ee0a480590cae0ff40118a29108636bc20a840900760ccc73384650313285c52f856716d60e7c709403b829201640118a291cfa195c1fe803b070208740c4403b804601640a48a291b5e39f434383fd0cae210c2048415069e00ec2328a5f14c62ae456686cf0b9e1c620a4c14904bd0e9e1fe8433087611ec2048b6b14be119463a8b1b1ade310c169882708f608a469e814d14b200540418c9e829301641fe80230ca20e9c19989e11b4a1054204846514be2dac1cf83a305a6052475b43a780b219441fe83a714da29bc53882470f82320462782d305a2135c0a6814f0e9634d4309808321750e9e02c802304ae0e061fe86511b4a))) (q (ReplayFast.packedGroup 6 0x2e2c33186fd0fd23c72331ce7d17322e4a313c431087235bc63f8fcb0cc5180626080ad004602e402c81ed185e116c2188439169e34ac2fcc3e719fd139e6e6814a898302b401180b900b2027426084cf8cae0ffc114814f058a33fc4e68a9116761d0c62384d711aa328c3c686a8898302b405c8059013a00741b580231fba0ad402f81970212052c6db8b1910e231d4411831d10e61f5c79d876d01990c762058fd6832f0ad41b58137063a020c18188a1032d0c7609b805f056a0dac79482f105de21543b582891e3e35ac26083031e5e015a056c0230172016418c844101590c6632b83ff058a2c6c59d8873123a235a162c3ff1ade367c63f814d03a208d472940ad8172008c02c8443015a09940a4c7070ca205248548dc107ce2074411880301921d8a056c44301da0074056885d06d63f7419a8137051201fa056c4430172008c02c826508b61c24328831d215237041f388211006032405640b98046016405c82c50882115c083843f08620c640a689c9190236dc6358a6f1632377c23d887310e2209427343198046016405c8ee1058a110422b8107087e133c4158dbb004620ac02c810703da0c646d5886e899f25c425f858d0ffa1cd4313831b059f42241d942c580b202e401182cf058a027487e8bba859f016405c80231dc2007416287fd0b1a12fc4b88735155e255456c83b2858b016405c8457020e008c162814d086a32046db8a6f163211ec3f08518858b016405c8457020e00742218435087a09940a689c91902337c6358a6f15ca00c41548a4f077a0efc1a08245047a1c0c65b8645099d02e602c80b902121804167801d0bf2163420384bf058a1c1c3d490aa8bf302e4167802300b21b3c44f81ed1b7102e602c82cf07ae180436780b9163617e205ccd6f18fe05340a780b9123117e6218843f00b2116c011887310e207b441085f919fd1e866e6814c87af163425f83d68d9f180421f82650c0210c421c843f00b2116c16787090f422c6c5878b191ade31fc6208c4f1dde11ec5db8f0115a233c41e0864513221b3a3d0c601059e008c02c801d0f4236dc0a781ed10e51e867b28709086210e422d8b5714e211ec52783c1077e251c4a188730e12201c59981a5168a282457288f904821a3478046af9b9a0572300c01d059e12ac02c809d00461804084814b1b6e2c6440b87a10d5e233444f82c5080d227e084814b190229bc4e48c411a2a337c44f48cd800e3eea44fc45b0e2e209c6e188c508f625144a384a50732106c66d47a1803a008c3de87a0902f00747ee47a198ea3cea1ebc73507ad1abe00e87bc8c03007402c87bd17f63f742f3c36b0b9704dc57a42cf8882172a00bc45b10e62bec58d8b0f162635bc63f8c410f82053409287df02023734541843d002e136426986410c9a12bc16788210f2225022e5c01d06d6400c357456990b20dac6018f3b027a0c14050809f056e32443b5890b0729133e360874c893b08ec3a5447d985a2e72214c2b71ad50eae1e38cf116d61ca452f88a908c90e9e316825c86cf128c267422d966633c2106c13910ba1ce42398d751a8e0adc6488395120210a472a896e83130dac15a813305e20d9c1448466815b02b43b141858ca229b45378a7112ca316c627887110e61a0c73e874b1006246c35b86c12146233208cc87104522c4c00b8d4080b301641308059004a00740118189088610ec21f837701ca2e246688d650662329c660820d04ba001c316846b02320ffc4388b1b16262c6463f8965189e061208cc9710ffa101c398849d023224bc47d8558841b10fc1bb8d65194e03946688b891fba397c71a8ffd00b60ad41ca876b0f4206ec02b418980b233aa0c2c33d11ad04660bc89151d31037e10c814e80b3008c02c80df088610ec371822d030a097c1ff8657023208344ba8b37113d0616011822d01be110c02c86e30312097c1ff8657037225d44998883030a235c10c8d9116750626011822d01be10fc00e8fdd03120dac1d383ff0ad108b606f843f08860164371801d004625fc75d8cb9126624bc1168d43087e3f741b584671bd61fac665422d8dc6168488985cb01d625b2106cc8118b6352c23e41198cae0ffc63a882716362c4c54a8d6f1b3e1f0469e81d120722db206fc25b00b3008c08c80590ca2037c219843b045a083419983ab1a8627845b5860108f5083606f843b0866016432880230232083406f843f0232008c00e8fdd06d60e9c2b4c0ab045233fc40c84491bd508b606f80590ca2008c00e822d0666350c21f8fdd102e0dac23982b502660e2e6318082845b037c21d843300b219440118119031208361168d2b0bce083443890a916262c644b28c4f11aa39f430a8f2c845b06e47ec845114da372465889650d721b0c46a81b18c2a0fda0c4c43f003a04e47ee81b106d60ad4205808308ce318a06fc0590ca2008c08c82570e86037c19983ab1a86278423d84150d21037e011805904ae1d0c328811901be15a40c48431034a29bc4f78ae51fb2074473e8daf1a56185c3438add0e3106262b4818900b2095c3a1865102320e2c116841511791d0e1d083a3030908b623d8dc9196229b45378687188e32040e8822d17523aa21c5c651070e0e2c7ec8451069e111c5368cb114b6311c343822d15921b3a2b4c0df04ae01643288023023200743bb84390862) (q (ReplayFast.packedGroup 6 0x1b8c4bf83b0836b110405ec023034a116c02980bd02121c5c41381b50dc625fc04e814b1392094e62088b0836b008c05e8827034a007402985b320b212a427b84430dca03b42ab40bd803a014c2d98be50a1e258457f84f30f9227d2029c1b5087e06d400e80bd0b6e0694011826f00a506d60d280bd004a008c13180b915d62b9463f8c5b036a04947bf802f087210c467880091d661ca20dac0bd04c618041fd836d034a009405c8aeb18fe001c071801d0b6e3e040d5844902f21bbc4b8858d097e21642ab8ab109d62e1479b417995ca316c5758c7f004a008c44890cf04a6167205ec1a502f2001c0da80bd1f7611841eb81ab07f61802230c00708f906d60bc81a5000e3a840bc81a5036a118422083d688c3001c5db81ab087210c457583e5149235bc4ce4403800e37020dac179000e069430083fb036a06ae22d87091b9105e60d2801d02f21c1c20181ab017a15947dd8c8115ca11843a487fd0b1a12fc35c86c310b2300c55f860909d617720d5c1a502f2100c00e867b004618040d586ef12e216343cc892e8a130c643a441ab803a008c38381090356142476f41ab88a60f8c0948dc9195a29a435b86c119be2afc0d582448a13008c064896a8a0f0c642b8440380460074413912920b212a446284030d120c647dd892103d90c6630685e1157d05e618c843f02f10c6600e90cb003a0c641a7cf2714a10c6600e867b0c023a440c2c01d0b3e01b46d94179803a05e40c283d682f3110c0768179036b21740da83d682f300740bc8855091a1262105c72b12f21d6a0d2c1a5003a082c33a85b30632110c371897f0af21d6c6bb85510e3e1c945bb87f1112e3ae218cc25b04170d3c00e8ea7034a19b418c820b04ad0c661a7881900460c642c185ed0a0e43142d0434f869e142421f866319d519b600383330045198e01181a50c5a160c4058af91016001c7aa8d3d1f56268463d8f990dfe3702316c00716b62bac6b78c7f1eaa34f47f989188a1337b41a7420b834a097401188270e0a082c284458f95d62b946b78c5b1d823dfc7b2859c869f008c0d283190b06163c07c81270bda18041a7814d189616822f6c5ed04ad163e18c85830886163a300c01d181117b622185828b1f0c642c18023034a095c675858f0b77001c1fd834f0b4229b45378c471902316c0e98d3d029a053c86788910b3a004c07f89a08b430fec003847b086a10f434883c503a227bc6238c5b15c621bc490874c869f001c1a78a6f14e23204627814d0ada1d2a1a7c3fb000e11ec21a843d0d220d3c1e2856d19a6074206fc3fb000e037c0e943198632001c011833303490c6618c81a50a33095c015850980461c14413801d1e1621c485486b90d862c3c68a8c41157e183c3068c97127e15dc2b7844f1a3a03fc5a38a970fca142218cc257004635e40d2c1a50be204e400e859f06322c2c2cc4319803a432a0d2c1a50631126600e859f1c010c6600e859f161610ba0d2c023034a001c012831910e22c64627874d0d660074114840781561cfa18cc13910320c64220843f003a167c3778b1f0e7d0c6640c8139003a0c646848b168633206422181b5803a167c0768b0b0d4106960118025036a08a40d28f9b004906d60d28023003a20645b28f271d55069600e8185a19605e600e802316a22d920a4cae518b631d2056c9d3176d016608390dc80af3c7c212401d803a02b4012802300b205e44cc87070ca21d2c6e090a915d6201c63f80091f99007601180ad004a016400e837701ca015c08b8457105621c458d89b10ebe0bcc1984057815a007402b818480b73f7402d81230629015e00e80ad01ca0ddc6688e5f072a32440a480591fba2e2471a805b02461dac13781b50f36015a0a4c0ad01ca00741bb8023004a016419882f30292045c22b882b146a1d7a0a4c0ad003a0ddc0a48d650dde0394668802302f2009402c826717ea1c1c1318ad3110624cc4988989129a01fa0a4c443015a099c0118179015a00940a4805882f3007424c851912e205e4371911a82f305e40118059034a10fc056802510560c641314179803a126428c858d080e12fc4b88859180642ac0bc8915205114660568059004606940128999098318b416a4499888206920c2c0e50b760ddc0c2805b1fb9069605681a500b2115c24c8059004a045c01580e5003a0ddc01183311aca0bcc3af8a3d189e02e42dd86e312fe40bc6bb4499815a069401580ad004a008c41580590886099c18cc0071c05069605680e5003a0ddc88b4185862a32ec5fa40b98e0e001c3a540ad80b2008c05c80ad08ae061421f86270632394c0d28a6e8633008c02c8ee115222bac58d8b3b1efe3bcc4388265104a1944163874b0e521bf424c418580b202b422b8023017206141ff8319013a33fa0c2c02300b202b477080b9030a02745dd89cd1b6e1f0458c8d4510e221cc40f8825019a1dc483f86e312ea1684393875b125e23fc336418580b202b48808443004602b405c851901923f640c28264815b008c05c8059015a1304300865707fe0b145488b1b167634fc26b8f7f10e221cc46b878d0fae17b45268b1d0872224a300c4c1015a008c05c8059087e10e4218862715222bac58d8b3b1efe21c443987d703da180433181091046052c3948c810d9f33c45378fca8cc70164783878d0f16099432882c70e96) (ReplayFast.packedGroup 6 0x2f400e81b70a1a0aec1da867105ee02f4029801d036e14341da86710802009431b8299004604ec59c8da71e4237046e988d7020e1f5c3c5876f1e0d0ed60db82bb0a2214342878299076a00742cf848b091e12342ee800f0ed61ccc45f859b009a18d21dac1b70576144414c8053004602f4012801d0b3e35dc27a86b3018e168c5ef8007080210b463d8b390276027446a8be11e161fe415ec78b1e0d06de14c801d0b3e06da14cc0bd0532143428882bb00a6008c012801d057a18dc338840105ee1c2477083b485ef009400e859f00a6008c17b8d770d6630cc5ef81390b350af60298023004a0af43848ee1030a001c20083b5a03e36bc6d38dc11672374c40d882115d6040446b88ad18861dbc4ad82d0857b014c0118025003a167c17b8d7709ea1acc063800708022f7c006874d02721e74571859b057a259439789d11ded0bde00e859f0916123c39786e90b350aee288850d0a1e00742cf84b1096612d424b85dd0ed6003c6bb85ff09d2124a14cc023004a00742cf82f70aaa122c247872f1dc23eb4397801d09620aec77c40bd803a02f414c80ab177e02341d3d0df059f007425a8063004a167c0298efd0b2e1bdc39c872d0e6604dc5dd85dd1902376459f4299817a007486f80bd003a167c04681b785ee1cb439985dd0916155205ec0bd003a167c012802300a606dc5df84b5041602342cb8cfb049a30cc31082990bba1a9c4c48443125d0a6600e8ed4849b007425a80630b3e009427a899f09162584021872e841704dc0218134836f06dc04680a9803a167c0128bb30aaa122c247848d10aa010c39786e919f612cc25a80a8836f007405e8b41003a167c01282f70aaa155c245848f166a1cbc68487871f5902f600e80bd21be02f404680ed003a167c17b80fd8e5a1ccc75785530bb902f60128023017a3b8404680ed01fa00742cf85570d421bba05ec0ed003a06dc39c8b41003a167c05e41b78eee095c011805307fe06e207ec01d1609023600e8b4080a7023400e80fd0b6e014c33a897904161ff40db420b81fa156c029c053004603f4012882b0416001c701824d087e093410580070046014c07e80251056110c6808601011a12fc2c6897101ca00742db80250d6631248528557138223f414c85a50a3d093607e8cea841703f4015843f01fa098a0ebc0071d4106de3718f48834b293c1de83bf147503f601180fd1a86014a081cd45155215ca07ec053003a03f40d280fd036e040c21f808d003a19ec0eb89710ffa163425f8735059d075e0db8441020506de07e801d0b3e023433a89790e4e1d6c4c786e5161612c45da826b0b26075c4288baa8207014c07e810702061acc0db8007190d06de081808d003a19ec5f283b510a2143c245854f05ee1a746de410381fa014c00e8103034b19f46044103803a167c046867b17ca0ed4428850f09ba1cfc2c98fff0e6903f600e859f011a1ce407e86750416263c45c8b0b096218d41268ca481fb023463480fd101606940118739003a167c5f2887310a2143c58d85931b2212c476c40fd834a1acc3008053036e001c1fd874d190e32c4575810301fa0ce46b78d9f18860b240a780df002a032a0dbc08d0e7200742cf867b07ae2f941da885109ba2e420d2c08d18d206944058023080e02ac57d41a5811a31a40d284070156118407641a5803a167c23e40bda1a60bda046c08d0f9202f401281a50e2e014c011808d0d66416a0d2c0bd04c202f401280530c0209740038dd0817b014c22c8043017a069402980bd0046023435988291cf102f60298043011a00742cf80bd131e1b8c2f88b0b1a6e04d43748441177e06da05ec053008602347b3805308b202343598601017a001c1fd8cb0817b00742cf808d00460f5c5df8b650932122c24785450e5e1ba40078595096602a2046c0bd004a130438b8053022e118c0118829074e13ac3008f8114d2337c6358c4120aa1e945e4875f069240646c6808d0d32067c15190f719b62c9c4fb844503ed13ae26083a70046014c05e80250e2e045c23188290c023e045348cdf18d6310482a87a50ebe0d2480c8d8d083e02340cf90f70fce2c9c5158300874f0e9c05e826889830e9c05e8260874f008c05e8025098202f401283a70045101e00e873e876303e464340bd80a6010c22c80bd080e06963008053021635ec12f40bd8046014c0d2804310520074203810b0e0a13ac00380bd0a32163c21f8749076217845aa87ff1b1a183c3458abe89d71c140858023105231b45ad80ab1c35101e0298459034a010c00e8601080e1cfc2758eab07af00741eb4407803a0fec2038cfe89d706940298043003a11f639f8bbf07af04d403084b516162cfc65541a580a6010c00e85b30b3e06943168dec834b00742d9859f0e0a014c22c8601034a094e0038f50834b014c00e859f021616cc0218519017b014c38280231052007482c8e090aee2d6c72c8508809f2294027401f82d6007a029c0bd034a014c47341a5888206920dacd150ae1069602980bd088625e400e86750b661b940769120817b014c0d2802308b602f40128717104e06d4371897f0c02260c1298a68836b110405e801d01ca0db471a8be4817b008c0d2845b003a014c2d980bd036a042438b8827087e09941d88a6f1f0230221d8c0231902405c49a41b5803a014c33a85b3036a)))) (q (q (ReplayFast.packedGroup 6 0x22402983fd004602f431d8647068a2bac58d8b3b18ea21c40178873064a1dcc3b788cf06a629b4123829905962cb41e580411ec50d4e6d283c7082a119445a8ac514c10d16029863b016e022401180bd07fa00746b78c43068a21c458c8c4f06a604141d884ad150219cc12b43b18f2a0b421a9cedf00450d162b5814c816f014c1fe8023017a1c141a28871152a2c4c4b28415016e235446b83c703f30e8c34840b78046014c1fe8345152a21c458d841518862c4450080bd0df21bfc32387411a26175407f810513fe095c4d082d303f202dc00c8220868b014c1fe8023017a2074411834506a62bac58d8b3b0e9a21cc46b876f123603321a9c0bd0ada344a189c02300a62b945718c5b12ca0c4c4394345817a15b401188230df21bfc382805307fa191c55989b500122c9c6898b1b167621cc3b78299119e091c45a8a6d078e3692044c05307fa008c05e808910e23c2c8548b1b161e18ec3238c431a2a15dc2b78a1f020a1a242ea89a104520054169408980a60ff401180bd103a208c0448dc10e96372457189650627235c3b781f4811302f40118823103a014c1fe863b0c8e022407f810505661d241898b1b10e60c943b982570ce6327c05b8fd3029d0c9601180bd1046207473480cd1cb22ad2189c3fd18860b4c76686b904ad0ace05e80231046207402983fd15d62b945718c4318fe316c4b28da510e6315c0fac41500a6033448e843d0756233a044c0530c8e18ec05e8023104e208c40e83fd190a1d246898aab16362cec2b88689156626d40fa8009164e02240a589cd048e21cc14cc7730ede233c45a83cb0595078667881d58742074a0dbc0f700b906ce5408729095a1f74020814d041e0d1207bc0bd1a86008a02ec01d00a30dac6d88330805b02f40118053003a12840db84f7053200b42db80510e0e03dc6d78ae5154e15bc2b8882b104e03e41b681670cc2017405381e11ad611bc3d382c281ef02f4383805300460ff427780f68207115c54a40f7803a01cc2db84f7017a0db4131816701f202841da857080a300b40298023053206dc27b84a1017a0974003840100a220ac4388b1b161e2c4c58c8c7f1a2a2594627856f014b235c37f86f900ab001c6d28fd90e9a112c1d1831280a30a6402981b7005a0974200801d0b6e008c05e836d024e059c330847d014e351a016c3bd0046014c05e84a1036e13dc14c8103005a001c200833308e601440d98f9100aa029419486b30761029605e8023094213dc081847300a206cc02a832518320ca43b480f680ab11cc028805300460d4c02a87a7058613241ee83db0c521bac12a896f0536029447e851e83670c1423040518bb61a9435686ab12de1e8c650402d80a60a641fe8023036e02f400e847d005a06cc24c81d500a20284007848f1aee132c7a541d5803a0da418280c709ba07520d9c01d03660f4c6ba836100a21fd40078f4b1d9106ce029802300aa1e9c16184c9072606cc2ed862904ae2fb46a38255060a0822016c02300a602f414c83fd08fa06dc250801d0a86139426d802d09320754028832509921da43d18b8505661a943558496864b13dc25080bd00a6008c2ed862f0c5230643f8896f13120f5c49741d586d20c143fa83250a3e176c35286ad1942095425d81d517b912661a980550f4e0b0c26483930366176c314825704aa0294104402d836e150c0118053017a0a641fe847d094200b46ba836100a21fd45c285db0d4a1aac26487a30566125e4b78989125d11f6224820708e50f4e053812d1ad500b600e84e109ca01543d382c309920f4c72685d70bb6095c0168f9f065611863fa851e853306dc05e801d053216dc03a8377062a0144050800f0516111600e8f5321490ace27b805300460a6c1eb82b2853306dc27b84a1017a008c0818298880f36c41b042998532101c003836b017a008c00e899f06662294239836105b60caa203c1b709ee128405e801d0276042468b80b8853306dc27b84a1017a007464982990b6e0ddc18a825d01f20144050870704c615c40a083b597ce150468a8d0c856711cc81d8c1885330ef425081b709ee0ed41b5801d192602f48888e5f19a20a3414583951ffa16f4159805105310f5e01180530e0a209c2b78aab1a2a31fc56f85051eb50ef60db84f7094202f400e813b021215c46898aaa876b008c05e81039056042c08142f7994622d214cc7a3099106de00e84f1003a138a05ec02300a60074012859f017a06dc05580ed177e036425a83b500c20ef414c88191d3e21c431b8b1b215235bc37b814b01f233ea14cc01d096a0a6417b43bd803a167c61143b5836e02ac0298023017a009420082290cfe168c0a78afb0fae1e3c72289cd019a091c62b42f7804a00742cf80530b26165c37b872d0e6603e464c85dd1b4e2cfa14cc01d096a00d40558053004a167c105859b0b2e32346ee8547053213d45808621001a100433f8ac10b461cf46e983cb0c3a1b0c6ad429980a600747dc80c6836f02f400e859f036e086c78c848d1e221b6210dc02300a6009440c88711632313c58d8c431b3e00742cf80a90a1a14442c382991d3e18dc33890a90e9a100411486fb0e02074c169821b0bd62a4a14cc02300a621c458c8c4f1626259458d8c431b3e00740638229000e1004790874d03a60b4c46b8ed10df617a410d8a92836f) (q (ReplayFast.packedGroup 6 0x2b4383882b036e10fc0dd82c70e961d243238c390d1a1a2482a80fd9a4615d206fcf2b1e3102b6019804d002610fc046801d008606dc05680ab074e2942056c6ef012d0136019804d015a1c1c06640ad804600cc009804d000e02b4136808d10ba00740b480fd01560b3c528404d802610fc0198133036e063c084870700a606ec163874b0e9218dc3238c390d0a1a240ee81db009a04ec40c8630809b1bbc00e8c930066014c0508b85027a07d447e804d01be175c3b389310302228c20581e281bf1da439d85dd01be29cc20288c68277076c019801d133e1bbc28b87f503ea04ec16e8d4683eb300c23481831c8504ee09d8c1883bb04243838023002600740558a51029600d44e48db71a2a2c6453a85711efe2074411899283b71bbc2ac8557003a13b20ddc033021232120dbc4410025063e08487070046004c02980ad2252116c41389d302f218ec323880b1e0230e4346868b02ee40344a24133806609c40994179887e004a099c08d003a04cc42e8169069e03f20b4c7ed1dfa12c475740fd803a167c07e4133811a00742cf80330026008c05689d30c6e3c04359809714a23c9c25a8137049a33ea019c0331d26004a036c01d0b3e16640368cfa8067004c21f8032825b176c104862a823700742cf80a90b3103de00e859f0a1e25842cc4033804600cc0558a5101ee339400e8085000e008c2cf84b5026a023467d85970dee206485440f7803a00cc528808500a6008c15a813301ee033464186f708e6046c09681bb133e11cc3b48853118e0ca43f9896e825b088c12a411b80c612e408d40f7826600742cf84b5011a2c142cb40cd8046004c00380531b5e2bac5728d6f18b63eac7aa8d3d1efe2ee473490a8806700cc01180cd1a8603da08ec03f132503de00e806f03f6021400980cd01ee001c029811d07fe04b40e98169045504b64f78c810646053a08ec01d00de04b40118013010a18b423981fb000e3444011800700a609540cc83ff03a227bc6238c8118b62b8c0a6886f0ada36ba019c023019a350c0428023019a00744cf87d5023a1bdc00383330f7e03dc2398859006613b48248557056a04cc09dc7f506d104760118013000e014c6d78dc121522bac40388231ade2f2c7d58f551a7a2ee2019c01d133e15643fa87f10a26145c6bb84e30f7e216423987b300a6008c4b78aad023a175c08d800f0536060449881db006504762ee88c719220d841b482e70266063c007411b856a04cc7af40f78046004c0038dca81bf214c3f8896e819b023400e859f010a001c00980231b96155a05ec6e9091e3322052c6f91569025e00e8bb2810b37b4009406d8b22025a02dc44f1a55010600e854d10a9004e02980bd002602ac07280ed0082016c38381091f761594642863b0c8e32043a48a6f0d7204a46bf405b804602f400980ab01ca3394011801301ca02ac114805300820ff4011801301ca02ac05e881d1046209c02d86ff0ada052c4e68c811b6e25945378b191b4a0d4c43981f50ede233a02dc0bd0046209c40c8053002601041fe847d177e04cc02d876d00da0c9c19482bf0f9501b66ba8d47057e38a202dc023017a208c40e805300820ff402d863b0e960c4c6e4405b804602f40048041002603b402982b30ce5010600980e501da02ac05e805300821c1c7dd85650c76191c6408a6f15ca3f2c3a486b91afd010600980e501ee2efc00e82b502660a0c1b58ffd08ce440c1af40138026206405e802300a6010402d83fd10e22c6c5898b1918fe2594627806d0382097400380a51e4101b6009801d008216dc1b6850b066219841ae816680b7010400980bd00a6016c036870708ae021400383ff1b9102160208263017a01b438380230026010402d801d0b6e01d418a80f9103204ec854406d8082046a02dc01d0b6e01d418a837706ba3ddc5fa40418026206405e802300a606dc1fe8871152a2c6c06f8d43082a008c0298013103221c45898965017a01040038333081207e446b40558f7e2162016ce6105ed004e05e80550e0e004c0118053005a001c05c83ff1b922b94571845718b6259402d8f2102f200bc75b8dc1103a1dbc066405b803a16dc02d402d80aa02f40118053010a0ff42778013003a01cc2db802d06da059c08e8bf517ce01b485285550d3e19c2042c013003a01cc02a80bd0e0e16dc0168023062a03e41318085105604ec702415982b22b9209dc4570046014c31d8871152a3c2c58d83e707e63cb46aa90371a55021600e85b700e60ddc18a811d17ea2f9c036828b03ba00ca02ac085000e004c05e802300a6046c09d882b1e4221c437f86f916362c4c58c8c7f12ca313c02a8eb68277014c0118013010a0ffc00e85b7017a0db4093847d02ce351c1828660823700742db80bd00ea0ddc18a811b194e123c14584450aa9021612e8013817a008c029801d002604ec08481b707fa0d1431d864701be2bac58d887110e60c943b990cf013a02121a2c74b01be2baa14cc56900fd037e2fb80bc816f3f2c0644013817a008c6a1801281130e8c45e4013804606dc02980bd0082001c200801315d62c6c59d8daf0e9a21c4017887311ae1bfc37c881d0bd21dbc5ca401380a6100400380bd1ade367c69e814d029e074c07f801301be032a020c02300a602f41fe80b7008242a43a58dc9103a208c1894041816e) (ReplayFast.packedGroup 6 0x5400e85b300a6008c0ab8bbf01d6036464c804b0bea011c72e8bc1076e151c3cb876b10c21df403786070bba18d4431839308da04b2037cecb03210176024801d002616cc046805d131e153c2588df3194901b600985f1003a16cc056405d803a004c2d985f1011a012405e806c8093004c00a86f1002617c400a801d0b661d6c024804d888625d2024c013003a16cc2f8875b004600540298985087e05a402480130be200742d9815703023bec4fa87c31cba1dac0de879e8093004c2f8801d21c2023400985f1003a16cc08d80a9025e1ba4037848f044a2c5200ac01304b6014c0268023002a038c02480ed015604246dd814b103a208c6408db714de2c647e58da51efe113421c8d508093007400a8a51096a03a407180ab009a004c029804917420edc07c86e9026e051462581c08093008c026801501da038c1c28053003a294425a80d700261b948788c99009201742f881650996258c71d405d8026007400a8a51096a014c02690f119320edc02380e30dca16cc0118bc10b361d6c2fa825b044e151c42b876b0efa181c2ee863512a6261443189310726244a00ac0cd00ba014c02683fd0046085c00a80130dca00742d987230e3a3b1202ec01500261b9400e85b31d860c3a00ac015002601740668267003a004c043867700461b9408481db088207b486e40878046004c372801d0b661d6c133810908823b7c413897480bb014c02683fd00460054009801d04ce0334084805d0c6e19dc5d082c50d0a3b7c0a690dd167620744118827139a3adc62388830ede328c3ab8aed0dad0176084802300a6004c372801d0b661d6c132809d12ea3b7c0a6896b190229bc05b4015809a009400986e5003a16cc042825b0eb6008c02983fd00ba3b840e0810712ea29b453782471902316c16981450d06005404380af201d021e00986e5003a16cc042802500ba096c083804d04ca014c0e08a6f190205141fe8a6d048e0b4c00a8a7714d231ac22b815701963d0404383471032060474e859a8303007400985b3096a1f0a042c01d0026021202ec0130dca00742d9805d03ba21740c08ba10eb611044ba41dd80460134012805d070a033402983fd00261b9400e85b308b6025c6d2850f0a1a29b45d0824702d20b4442a876b053a21fc25981370f862d4a0c0c01d002616cc286828f0dc2164a0abc01300a6007425b90f080bb013400986e5003a16cc02980970a1a144415d8ba121e205a46bb88551dd2166a026c0cd009a014c00e802302ae017405580e301da294403181790212052c6408db714de2c647e58e531efe113421c8cf1001236ea0bcc01d002616cc38d830f096a2e8424584f480bb0134066805302f201720b2c013004a010c393405d82ae033400986e5003a16cc133813502120174220816512ea447a0abc0cd009a004c372801d02ae02ac07180ed14a2076c25a81811dfa010c86f41db80a6007400985b3021211040a58c8114de394c22d81bb92ea06de3ad818f9e4a2e820c0c01d002616cc25a8137011a33ea0abc04d019a014c0ab817988ae394c5378c810026099c82e80cc82af033400986e5003a16cc133805d02ae04240b2844112ea1d6c5d08ba5133d05a600e80130b6612346bb4165809a03340298023003a004c2d9871708b6209c49a8a6f1ca5055e04680130dca025a09dcc0310b21f1c5568909121a1dac460839480ab015403f409d8046014c22d89851ca602746b841358026007476d41338b6635da066c01304b502b625a813519f502165f18ba0809b004c132403384be004e01180130066014c02680850e0e02b400380b91e423704575881d1046201c63f872902523f12056c0131bc6013404287070046004c029801d021202b45558aeb16360b1c3a587491efe21c4857802f0c8e00243b18ab31d821a3434489c90ae2337c4c9803f047d02160268023002600cc0298025010a001c2008b3911ae04cc5758b1b019a0b1c3a68f7f04ee2f1a099c0071ade310c11b814f05a60c846e040cd80a6008c0198085000e10040268013004a2ce446b8aeb163636bc163874d10e61bf42f4880b187102160128023002602b458d887110e62064099843f0026202c00e859f006603340428db28267014c019804d01ef1d640e040cd803a123c0748164815b00cc0268013088220f2042c01d096212d45288efa809b004c21f8ceb009a021406686f90dfe00cc0298401000e004c07b844115d62cec3a68eb70bd230e2026c085004a0134029802300662f7c2008007002602b434380f716362cec7bf8ef310e23adc46a85e9214503de6b78881029d02b601980530802001c0118f211b4e0cfc6e4404d8066021401280230026014c1c2804d01563ee4560867f087210c40ab404d827200742cf80850066004c02684730e7210bc216885d1aea351c07b8afd0a2212cc7ba8310809b00cc00e859f0046004c02980071b96100410d80970a1e144471d829d0fa20b440078247091e2c4c0b28872806700cc02680ad002610fc01280231056045c0098707003a16dc02980e3126a385c5378a0915ca18ec3238fcb20aa1d2421c8354815b00cc026801d00ea0dc405681790046014c01280b915ca316c5758c7f0e0e00742db801301c6059c7e580f91efe10e42188cf1001224d2056c04d1bc6004a026c0330026008c029804d020e))) (q (ReplayFast.packedGroup 6 0x112c08ac8bd0742095c07dc00703a503b60098025003a02340718ae50d8a03a2075c0130ca239f43a586b50d7e19bc46b88d503720e8c19e81b08113028446b844b011103a63a680e5800e095a071c0131902316c61f8737100a0b92046c013003a02343638beb1cfa2bac6b78d52811b02345f540df802610c421c8a9b131a2dac4e689d513c6311c3e080d9800e074c0e880d917462d340d740d983a607445d1861b09a10236009801d004a194406c845908a2112c23c808d08722a6c52489cd190225945728e7d0e961ad435f87d9156902360098379019639f45758d6f0e6e292421e8973011901f6009843108722a6c5b58cf100fa272450c902118d62ef206ccb9f0026007401280c1019639f45758c7f08f6182c00980c106f20cc45c4801d004a032c73e8ae51a962bac6b78651029a03e408588470f5a331c26b80230fea128443d859681af22ec55a40cb86f204fa00ec013004a007412d80bf01ae1144225843b19e234ac06580a681af004c12d80bf003a009421d8433019a097a05ed0d91a5602f2066c01319fe1f8405480cb900a031e1c18228817b004c436838311de120435d86cb1fee1362057c013139234544e58bdb0ec613ec41885390a7615cc3099046815b0e0c70340a991be029e0098af913850286009847b152a29bc6408c5b0e6e065204ec013017e339200ecbeb0f9e007443e809786f202363d6802280bb27343e0903880472e2419883350ed61fcc6ab401d97d6110400e825e8043004c240847f172900760098025003a02c405d80bf0042112422c88c3198e20fc5c687f316c1008600983ff0042195c7298a6914da29bc6208c470f8232040e881d30e6e2ea40a68c9f0216279c4ed8d251d0e230c0bf8b63070e070a00ec0130cae0ffc012814f19fe10f421a89cd08b211443e088c31a5634940858d8b0046203c00e4025802601746ca8024810f35bc025406388e61cac42c886680bb004c01280c106e62fac3d68cc70faa257402e806301b6119c6f5806f01f2097c09c86510b9213140a582e10f3a30d2042c8fd171901be6a38d75061a2ca2031c01317d6009406080630d8a3a02031cbeb004a331c3ea825f00bb004c02583ff0cae273456d8c470f8225940e884d9007e186c240847f088201743c888d480bb2f2c52689e9163a06bc1c383cd11a5014e5bf801280972a6c009403386d60a24145803308ce08bc7ef40339922119c1b5828d051608bc7fe835f10b22154452885e804b0dac012879700662294023cb890ed500ce1b58330804b0dac19a8289051608bc7fe402380261b3412d401d803a051a010c0130cae12045f08cdd1a7d007600989cb139a2f6c6238b5f034637da00acfe306d63f82009c05d002a004c012897500660394042806e802b012c0118053004220ac00a8459003a00940238717022e07045348cdf18d631041a88f8d206e04543af86031b1a359c3f3848500c328cc47c401d802a10fc00e4047802600cc130401d802600943718061003a00cc03a804b08b2008c010882b002a16cc0728315008e155c07c82690e2e028423d814114d200d466f8c6b18821e9481b8f8d033a10ec5f840618066004c02983ff04d100ce012801300660184395801d0b66018a042c8ff0026363a025c015004a10fc025406f802625d4371801d0109012e025801312ea1b8c037801d0b6603941b68d770aae2f9c28a892880df012c030806e810b24a40994061802a10fc0098021002a159401289750dc6272468a8109003a16cc13586770eb61bdc38e89291aee15445df84f700c237a42b8406f8026012c395801d0b660094031c6e30375017621f80148097005421f803300260094371801d0b6603941b685571aee2f9c053833080670084873801304c2008c0108827045200cc02983ff004600540108827152a3b7c22a81051a524362023c01304c101064548694804b110c00a4021804a00540208063008e3c8c02e80210026012c02e801d061e122c390898f0b66031c288855080bb004c02580530082011c220801d0e362e8487885851445011e0318015004a011c02580130082007438d8ba104d60172036c43308762daa031c01d0026012c187848b0e42263c099404b802a004c00e804b17421b44042843f0a1a004c3688025003a16cc5df84b5076e164c10580de8097005400986f10096005400e80130b6601343ad405d803a055c06c80c68097004c3e48047004a010c0208015003a004c2d9826b00ba018c2888547018e012c27a4063803a018c795885480c7007400985b30b32326457f405d803a025c0b4850f10aa1dac25981848083009400a801d0026010433b826b008d010600e80130b66023402087211dad012607d8f8880830124046801d002616cc020898f0a9e12c46f98d3680830124012801500ba3c8c0468047003a004c2d9826b19260104031899f10a23fe42cc4063803a324c0098bcc8083011c0128013003a010c0208afe80bb0234012801d002616cc5df8063096a2bfc0bc8cfb133e082c428404980261f2409a4047802a0074009804717421b44042850d00da10fc5df4047803a004c2d9805300920174023898f0a9212c46528c9921e1011e00985f1002a00742d9875b009a0174009801d0b6617c43ad80530046012400a8985087e011a025c58715fd011e009825f0be2) (q (ReplayFast.packedGroup 6 0x2fba063cb8911420c14078409f88ba105c05340338066027605f809d032a027c22885f8813f02fc219843b1a56031a04ec0bf15f500ce05f809f013a10fc019409d887e2c141b5809f0272027420380f51ffa324c236409f813a06c404f87071a62159204fc09d087e0dac04f885d01ea324c203846d180503d61b581b1017e001c0fe874d08922bac6b784690b0235d204fc709085d027605f809f0506027422f881904be0ffc07a90c508fb3f6421d847b089633c207ac0f507b9117e2d385f108fa25d41ad825f0892394c5378c81029603e43c2845f0b3511fe57b8ba088fb11646c98e5304bd0d6e4ba84368507027c05f828308fe00ce23e8407040a00cc1b58ddb133d08161b58c91056a0adc1ad82d70ed60cb43f585fb05160e54007820520ed11f61b5844908ce291c1448281063a0ffc23e440786d611a4203447f817e060423f80bf013e0a0c240847312ea0b7c5c64481985e0ec2141c09f087e2c1414142d786d60b5a141c13905063ff223fc8191a1d027e05f809f177632046db843b086629bc58c8fcb088b34ac08ec87110e606541c1409f817e027c2b28c811b6e29bc58c8053023a25d42378d1f088911be1b584491806291c729846d85120a0418e444586d6101c64882b7202a0b7e47e899e823b15946db8b191392310468a8cdf08b618cc4138dc3118a188c0ca81850c06047204fc43f160a027a16bc35b1141027e04f8975086e0a0c601428186d60a0204fc0bf08b6291c22d809f06d602fc16b844506d60bc4145899f114a38d46b5809501e10b5e22d836b07c20f4423d847714de0c0c64085811ad60b5c196409f86d602fc78f82df08d2027c32482f088d30adc23487bf0af911a6648836b072a118472f42df86d60f8423d8a6f1902160416f446186d60e546798303012a0cb414580f088bf12c42598af71742216a21bc7270b4e15746058436888b0d5c4354437974204b4258885a80272b2c009442f9b42004a20ec6550025102e3058012880b3b8c00943dd9386004a1edce4700250f5e54f801287a71b2400943cb8ef6004a04dc09b002505c60b88012877b189400941218242004a1dbc6b100250ed644580128763243c00943a7886e004a1c9ce0d00250e1683e801286d33654009435f9026004a1a7d05f00250d164778012867f3484009433d91b6004a199cc8900250cc65c7801280f701ec009432989aa004a193d0730025002e0058012864b309400943098612004a0d3c1a700250c8e4d58012864320c400941a98352004a0f7c1ef002509fe13f801282eb05d400943159c7a004a189d02b00250c468228012861f39b4009430d9b5a004a185cd5300250bde22f801285cf280c00941c7838e004a16ece7700250b3e28e801281e303c400942bf99c6004a15dc5cd00250ace2e3801285371724009428f9b02004a13bcbc3002509b6685801284ab26fc009424d8a62004a05fc0bf002503060608012846f14b400942278a66004a112c5290025088e297801284371b2c009420f88fe004a105c6bf00250826292801283f714ac00941f989f2004a0fac6bb002507b635a8012816b02d400940b38166004a0f1c4fd002502c6058801283bb120400941db8a06004a0e1c4fb0025031606280128187030c00940bb8176004a0dec483002506ee362801283631b1c00941a39022004a0cac805002506464008012830b1fec0094181901a004a0bcc53d002505a629a801282cb14dc00941578a72004a0a0c53f002504fe3668012825b2e04009408d8a76004a042cbfd0025020624f801280bb2024009402980260074055825b00160de4096887d01b63494014846b010228344e589cd19022f6c623896514de3f6412f865707fe2d9c3bf81d30866436410e8d2b164a017481588d6810321f44268085198d00a6009801d04b6002c1bc812d01b6020422c80288103004c00e825b001604b443e8d2506f202ac09f810b141a35cc41c89cb13920f9c1f98b0308662f6c6358c4119e20d1c51782f3065a0a2c6ab80f111da02044a08301115202343ee8b5e827f004c00e825b00160de4096813581b600a6009800b06f204cc7fe822f198e00a46ed41338026002c1bc8c9518ee2282046c0130616220c36586bb028e27244e68d150f8225940468ab521b20f9c6c4412f8e162492046c0130c7e128c388808c825b110c12d411f9196250a054c01309f21c2c66c408d8a4615c2012c4a30e22333a00ec013004a007404680e316aa29bc57280a9017e1b1c73e874d0e92001c32286f7088610ec21980e908f62a2c52783c101d603b408dcee517fd03b6415810b141a083c1a440eb802620a41bf89410df62d1c68c87fb11f103a600984430d8e39f4224845908a2436417a87bd0b1502a60098025011a03a44068439086203ac054825681d702340748025003a038c537847b08a2037c12b40e9804a007404680e315ca03a4009811b08f20e640768025003a02340718a6f15ca2cdc07589ef0d6a1afc12b800707ca1d2c45e8417023225c408f89c9139a31ac3e080a711760fda053c10b0ebd01de00980e313de1ad435f8ae5000e1d2c08f89cd0f8214cc2978077014e13440e5861b1565047e00980071386053c5598077023d04660718ae50e9620a4380841d15660464810411b81da009400e808d01c629bc4f7847b08a2) (ReplayFast.packedGroup 6 0x78208fc03305be015c24c811f0916095c846848f858e0af43238ab503da41aa15ec74b0e9a1bf415e41e5830210c47bf81e489170ffc0038e5303fa372453681ed0416311c55a861703a1047e245805705be00cc22b8257000e0ffc225845108ae126424788bd07420e8c5b3811e893321cc0ca82e4823f001c5668a3f000e36bc3a681ed0e32185c30a811e891f112c22881811efe10e40f2c1e510dd11b6236874a891700cc02b804305be116412b80a58916394a02bc03300ae029412b44858906330c232448383da2e1a232c74b0e9a1be437f82bd84162ad2052c485014a015c16f8033057a2c6c5898b1918fe25946278464857b1214241805705be0c44202887310e205340a781850162089c6a78dd51a7a0af2242c033014a015c16f825707fe122c4f28e53089e1212245ca6f14e2316c627846f0615121600388bd07420e8c242830b16262c644b28c4f11a224ec6d74485800e28fc23744838066029402b82df139a32044b28a6f15ca120c12b846587fe001c7298daf0e9a07b410584650fb21752232c41514ba2994223838708c9120e6db8b1919022b94019805705be0c2c12b846f800e36bc236c74d04160dfa052c0a5082729bc62d8052814b015c01980a51ca6095a052c0570066095c060805705be0ffc21c8431014a053a08fc8d119d20732052c007030227346408db7188e2b9458c8daf10de24f42b3405785be047c05d846f2082015c5388c4f058e029202bc46f021203e42368033023e030405584831b4a1214649801b0826015a237c14d08da047c06080ab190229bc6d2805088db1134229845b0892047c06080bb006611b40848101208237342478ac7143a0ff423783a3073e122a236c03305be047c060846d0299122e58d8b131886259467a82ca88db1134229845b089227346408db712ca2b9458c848b0e0e1d241eac22710e5047e08f814e80af015c23642d786d6215416b8f2880af0dac02b847707aa36c46b540a59b9e07b4052446d86d6123c236807e892f29c462782c714de316c3848f0106160edc0f68ab4890b3f2c23d83f3117911be1cf83fd091621cc4388b3b01ea310c3c782ca823f0b7c01989c9190236dc66f8c4114de2b9458c8fcb090a11ec6d283f300a622f420d8419023e11bc24781091a0d123e42e8056823f1c2408f8bb6890b0b7c6408ae5058e29bc7e58db7163227344b280330892116c226848509163eec38386470e9207b455a8405091b39a4438448b90ba015c1fe840510e221cc45e83a3030a0af446744859b6e2c64029448384e60b7a02bc36b00ad11fe00383ff139a32046238a6f15ca394c0928daf058e1d3422686fd0472082c55a81cd0742292219fc4570eb2394a16fc0330dce0b7c19f897504b611f413283fd029a43744e68c811b6e06540c2824714de2c642ec88f11b4a0494394839f1f8d11f607c810921861c9c2d38e650b321d6c259847e85bf0cfc4ba80330dce0b7c497433f80660cfc12d8033017609941cbc45b1ca629bc6408c5b0f420c2e311830a867f00cc19f825a86a7188c07a886e867f00cc745430b90e603d60ca8185179502be54982d2814b082c5594033806602bc0d88397067e2bac3a687490c76191c1858fd901ea029486c40f581ea0d4c05781b100660e5c19f8aeb0e921bdc4b98da5089211ae2ae8b68872f00cc07a80af07fa0d4c1cb440786de42021cbc84d12e602fc2178cff0dee1124546435380660d4c19f8b1b080a21c42908396867f0ff405f8d6f18fe0cfc23e439787fa02fc40f8729029e312c23e4353806602bc07a80bf072e0fac1a9882304510fae0ca8afa86a7101c1fe81b1017e053c21782291396273464086ff0ac21be40048bdb12ca29bc1a981651f462aca1cbc03307fa03d41cb43d9830a02321cbc0bf050730bc202887310e20614783814f0ef217620d9cb69114a23f483a40af81ea00cc05f828307fa120c242848b021628344e489cd18d6091c6328397103221147e1876d017e28344e48d15021610ec2198cf11a561ca405781c3064215cc30981b2872f02fc01980f512ea0a0c2418485091628344e5825f07fa27341238c4709022f6c500872b16d21eac33f8a7707d61f5447e8b8d175a0f6423588c7072e24bc30484331ce21acc03d8d9902c9122e2df872b12ea2fe421b82511c322da43d584b113f512161fe825f0cfe08a419d8cfe890700cc14180bf08ae3d845dd448182de193c0e9428381ea25d414185bf08bf10fc85a435b838607ba141c03306b6101c12f83fd017e19fc1148cff15f61e3c40e843b08660f0c14144078aca32046db8a6f1632369421d8fcb080a21c4226800919e10d6e01983fd01ea02fc0a1844919fd050e42e835a81eb00cc05f840701ea06c41fe84590286369471f86fb0e0229bc3238ab319020cfa07ac033080e010c05f83fd1ae611646d28a6f18b6388c640814501f221f42f885a717aa2da443c8d05210e175c07a44078066101c0d8845f07fa11a42408705085d120609c843f06de2da43d583071c6a290419485fa88d31c2428d445f836202fc0a78c811b6e29bc5728b191b4a1d2449e8870880f101c2df887d087e0dbc6d4430b94de3204185445d86de2f52203c033017e10ec21983fd045233fc57d882110361154141c1951aa103d660b885b125e1aac5d040338066))))) (q (q (q (ReplayFast.packedGroup 6 0x614437418d801a0ba4384845b016e0cfc0c689c9190236dc66f8c4114de2b9458c847b02523c045db840507de082c0f68abf0c22183c1208947083208b20c6c1cf03190cfe00383fb03550ba622d80b705d209941fd8cfe85d302dc006845b17ca1f5457d8195031a073c6408db714de2c6456190ec839f0c44273418d95f63e4c07a4163837601748984145800e379a08ac00d0242308205bc00d1811019600782b500c9013e0988162801b0ba405b804f001a03bc05d8396801b051405f800d016e0ba40a28407067e073c06080ab022a06cc87c818c87230dac1ac832a831b1c9c2d3836b10ba16642cd807f096212d41c88289042606fc195822b060a063400741b3817602c41ff89cd1902311c5378fcb1ca6113421e81b2880f001c14882c515d50f7662d8498878f01740dd83c685d3003422182e8878f001c63d42e9816e0034027805d10e62c64627829104b5045605b804f001a0ba408a43b781ca1f7a174c3ff00ba21cc58d8b131ade31fc4b280e51ca610d421e891f14920f1c4674115816e0ffc027800d00ba21cc5888b1b162635bc63f89651a7a03947298435087a29241e388d5119e193c3218917029e02c405d89a106660452072cd3d01c90a46003830e81cb0f4c0a740b7801a039400682eb016e013c006805d18f502de00680b701cb06ec09f8264816f0a44072804f001a017417485d1110e178c4398b1116362f6c61d8c7f028205a449180b701621f9454c42e985d20bae221826485d3017431d887316362c6463f8c4f016e0aa42ea429181ca013c00682038212080c0a6422f903a070c2b9420380ba2be20f0c1bb20d9039607280bf04ad039612f804f001a01740dd864701ca21cc5888b1b16322f6c63f8c4f03c20232072c00d0376013c02e887316222c6c58c8bdb1ade313c04680e50295073e006804f00ba21cc58d8b131b3e310c4b2822f08020b4c16882031f6a2f8446b888715f602c405d80c1017e0a1c5078a130d0207fc01e817f039d080e027800d00ba21cc58d8d6f05220c441014291845e001c027800d00ba2bec05f825a84a306ec63d422f828a02fc006804f0176095c101c05d10e62c6c6b781c5087a425456341e18e9218ec34785d50a0a0fda0a2c04f001a048602e8afa823f0f4c21a843d0786292208aca7d024104160dd8de6809f04145f7804f028a116c006843d086a04541fe8da514da29bc6238c810622099467f814d016241040d989db033a047a0d9ccf1131a327c4ea819b023d051608a825a823f07242dc81d0822b0034220804f001a261c08a845d17de0ed45758c7f1ade369418889e5089e10f41018cf0822b013c00681bb0816116423d8cad14de29c437d87011902313c07383111cae2aca027c04f020b110c006404f801a013c12d8265088216fc46190b511860ffc006810708ae35b47298d2514da29bc623824712ca32045b48ca318ca29dc4e7814505a21f5405880bb07a6371459788851135013e0278441001903962b18748809f013c072845d020a2dec5f7410588e607ba072c00d0376212c5f7804f08e60dbc426800d04ae0ff40dd80070b461d3464380bb15d62b8c07c8105188625946ba83d317c20a74509848680af0a1c164404f801a102c5bc8bef001a102c0dd804f001a015c6408a25029a0ce4168408785220cd202bcae501ca0c3a027c1fd04ad00ce32e8f3c801b013c019800d02163dbc0434033801a0454027803304b6015c228844b04ae001c5b388bc80af013c006810b1be2021a006c03300ae00344b9804f0b522fe45b487b711fa24bc49586ed0db6228c258873320520e441c78e1908ea094208ac04f0066030408f8457022a2834640843114de3f640f0857a822b013c02b800d0229047e060800d009e015c019825b022a28346408a6f15ca3f642428eac822b25cc8138bd4801b00cc027804304b6116404383fd1b4a29b45388c47048e259462780e704ae003476880fb152623c2073c20b15ad013e02b80e706de013c4b981b2809f039c02b804f023e021c1fe8da514da29bc53882471902313c18881150e0a120c6e483b70c762acc101c14d01fe041464f411586de11745b48b7b114a04e4196830704ea0ba2073c0570182013c6d18bee810f015c5f7404f80ae00cc224804f010e0dbc08a884d080e08bc5b480e71c690456019811f0892013c043805703de113c22a820315d6367c23c811484071c146d7825683df0dbc42781392101021e025811f03de021c21c804f00ae105434883c3139a091c10182d117dd0b7e00381d0810f10e42278455149212140438aea83df013c224805703de25cc39c846a83df013c08f805700662fbc12b80c1000e3f941058de6809f112408f80570066116c5d3897303de0dbc718845d080e04f40278b6883df113422981e1818210e45248c2d091d050e224845b0285047e02b8bef006621f4132825b07fa047c7298cff14de03046408ce708b9047e02b8bef006616fc373887d04ca096c1fe844908b62e9c229844d0286302c23e90b519ce2e8406089cb139227343ad843917b6345462382470dee3d1c6788a4919460bac2ef8a7915022ad41c981f90ae21e342568729000206440f740578066015c08f8b1b1ade31fc0f08e530ca5078616f8057023e2c6c63f8d9f1ade00cc22b825708963f641ff800707ba) (q (ReplayFast.packedGroup 6 0x36dc58c8afb030a06541148201047e00340a78c8114de10ec7e589cd12ca1f044e58a0115f608a40fd878d0f16134c26b87e9037a08dc31f843321b205f48344201801a053c6db8b19139a1f0412c82010616188c000800304fd09460cb8424847f0eec783420195f606140ca862306161ca46e6814b190210ec21986ce83f7133c00641b5836a048405f825b00ba21cc58d8c7f1f96048405d823521b905fe0068657188e1f044b281d3070a3d5c0bf41b580ba00343288250822b116c10040e58dce24ba069c1d91265025614a88588033025409e400d801a006461040b786ca25ec003814d190e32043598a6f07f630044228980803302dc00c80bf01a6003408a80e504ca38743dd81b5044a095c415845703f508964b88a671e32199a0dac00d01a6045400c80bf01ca099405b80c1017602c423c847d02121c1c11f8ea1036a0f8c1f782e315562bac2418749044a141a0dac47b195a29a411281ed063206d20fdc0b11d421c1c05f80c101760b341f183ef05c62aac58d81fb14e90b3623d835b195908fe4b88e1d0f76196c24340e5822a02dc00c80d3001a039411f83cb059a0ed40858739088d0ed61fd800701763e041da8a6f0fee316c202444788923892166c14d059a32042248a6f1f010f2e003905d190236dc5728b19080a0b9211fc0e5022a034c00c80bf001a04b487f825a81cb034c006811512e202dc00c80bf018202ec058823f000e058c23982cd01ca2bac1e5874d0e961acc37b856d06a730042c540e587f635bc6cf8c7f06a6039407d8f8114b60e8420a8446859b0fec0038971029a333464389cd190236dc37b86b3188e091c5378b19180203ec16f8f81080a17642c583a1078a10540e74163800e02ec05883fb02c6082c0f68d9b05be27bc6238c8114da2b8c0a6849d1f0108fe373846c822b006405f823f04ae045405b80d3003202fc06080bb01621c2422d82cd07c60fbc24f83d585c62bac58d83d51e010b8e6aa899b193e22f44f3841905c6090224fc0bb01620402166c45b022a1c2400c80bb001a06ac234847b0416089c0f68a6914de2afc66f8c5b0c22188c202886f048a206c166423f816e034c00c80bf018208fc214c00707f610a46cf8c7f01f63ac47c083a1089e22f2214caeb16360f2c3a6874b0c46101440d820b0a950d4e1fd8d6f1b3e053401bc2df006e32a2080c709176e333457281011b9a316c4d08623080a0d4c40d8762847f006405f80d3001a25fc33a86e715d22f3c11f825a87972bac58d874d044e21ba1dac47b19620d6e5378227221908fe41385f715562c6c25481fb83f621ba101c3050851034e069800d1841034e00c80bf01a6080c0a4823f04ad05260dd800718aa0522101c0b701a6006405f825b0cfa09920a4c4350376001c20e874d08f62bac228843d1ade0f2a069c0d3003202fc05b814904060d6c2dd825686b7042464281e08407052400c80bf0406096a0a4c0b701a6006405f80bb0162003442e8149037608fc12b83fb000e1d341ad8c86847f006405b805d0176084e10990dd025208d66e687ae84270174645416387f6001c6588c870e9a08d411f41498cea25e439385a70eb6084c36a84b111723bd46f7891081a70034610805d01a620a422c886f163635bc63f80b708f610d41cc83e30795034e069816302920ed20b1c0d3016e058c00c80bf017602c412b848b83760fec0038c87061e0d6e6548037047f2bac6cf82de81a7034c08ac01901ff02fc13240d3803202fc12d808f80ba2fcc05d8d6f18fe1e843ef4019801a30840698ce50032023c12b801901a60d6c00681090e0e3eec0a589c9190236dc66f8d1515ca2c642418749080a00bc1058319157e08bc07f8611179608fc4fe841903ed023e0068115011e034c05b846b08fb11cc70e89711d4e2ab43988897125500660698019016d034e05b835b011e045400682390cf611f423c80d31a76095a069c0d3031511e642e8479090f1b6c236447d801a023c1ad80b70472045423e84850e723b9433d87bb0f323c6a242cbbb190236dc21d843314de2c64094844488fb2f943798dfc88f319ec4b88ef50f761e62236c971113a2f9211cc00707f605140a78cff041607b44e68c81188e2b940e8874b0c2e08e41fb42e58e961c0c15e82e486b7003408a808f06b6099405b812d04be11ae2b28c811b6e29bc58c83d78252101401783bb887610cc0e7435b816e003408a808f025a00661fd814f19fe272c4e68db717b6311c1238b1908d610141fd85d9082a073c1e283c303a2072416485e500320d6c1eb828710de10fc1dd8e6886b7283c5098a4d14f606141ad446b873e23c20e7cd2b19e21d8c00481ce872f22e4607412d8cea25c439385a70eb6216c36984b10f763c6453388fd0259023e006808f184103fe07f81e30ae10d8e7fd8eac831b001c2368918811f02dc1cb818d001a053c22e82571b6e2c64311840519022b9453789cb17b628040d887490e9a2be438086fb030a2afc3b185e50bc62b0c1108165086610ec22a808f06c511766408ae514de273462383fb000e3ac40a28cff03a61d2c105844f07421ee21bfc37f01e90816233836b1ffa08146314397831a096c05b818d072e097a203c47b08aa43621cbc3fb029e33fc219843b139a36dc22a8cf1048e2c642ec82e9880a1ca4116cb33039f) (ReplayFast.packedGroup 6 0x304011800d003200740058105029e32045378ae5031a095a09ec46700de331a082c05906e6041406d802300320034170829b0419041600a80c102090056011800d0ca2006402c836f027a02ac00a83fd04aa09d41698a27151e313c26c82231cf900ee1fe800d004619440dd830f1c7e00ec20487ae827b008c0068651027a0ff40a78e8119fe27340dd81b1082a10240a3c247117a0e7c169413d80b20dbc011800d0ca2006408280db0c7a0a6c17088490e0a1d2c5758d6f028e03e443a8ffc820b008c082800c80933f5426b40298df607ca011c023087e006412d402380320124011825f0052096a07bc0bf19fd012600c804904b5025e1b78088809301641b7802307fa006405f814f139a311c12387c105a60b447c7808904be003400c865707f207441c28d5920720d3c14383c90d7900a6200800d0cae006405f814f0cfe273414f82a1188e091c3e083f903a23e2c169834f09ae0a1c30d86bc8047006402c80290019006600c80f70032041c02c800d0046030402486510196321a03ec973012d012601180c1017602c40558019008601644618d25012e10d421e8ce71ada27244e683e719be31ac3e080c919e228bc09e8c9e804700640838059001a008c328814b190229bc5728fd9091e1d3475680ca8047008c5218019020e008c0a589cd0f8227246358cdf008601644618d2504ca016400c8457020e010c0068443087610cc75f8049072a0ee486c806d19e234ac4f48a19145e04f403e8003037a436c42082ae827b006422b8107001a129c01e87a50e1a1c4c2ea820f0c96134203ec457020e367467c90b1047901261bc89011aae2b9c196403d800a00f486d40238032041c0068657028e273462387c100460ffc22b81d1033a066c1c2807c804700640218059118634941ff8d6c8033012401183fd001a016400c80c106de02fc132865104aa09d41698a27048e36dc6278a6d029a1d2c11d8da4826702fc0608255084a0a344dc40a18162003404284d88047016400c80c1015603ba00cc00d00320ff40a789cd1902091c3e0896514de2b9416886590142194424782c711aa26f47e590f48033006402c800d06e604cc06d813d12e60b8460180230ca20a6c6c88aeb0e961bdc728413d8032016400680a10ca22edc575813d01f20424427862706e6109415a8c771ad504f600680a10ca22dd45db4133801a0284082c6510209028600c80238092099200cc271087e016400c814f190229bc32c884d07fa008c4e6824705a20b4c3e089c919be028207fc453158e367464f81e31349028602c836f053a09d40068335065a0ca418280f1027a00446ba8449014201b46088a190eba07741d782b08143042400683c9054a08f412281eb03ce1c4c4d085d5010a253a011cf8f0b5a117a00cc0590886028443e843f00b20dcc06d80ff19221eb46638023060e0ca400c40ff80b20dcc1ca83031cbe0cb40998d57084e1182050c87d06e62762024c27300b20124060836f017e02ac050887d0dce38c4499892f04aa07a471c40a180920164060836f017e02840d988c319ce0222077c36f17ed0286050845b14da394a050c3ff017e02ec058800d0cae311c3e081d303a2066c64f89db09b210f45d140498092100400686570142053c33f89cd188e091c3e08e6103a6074416984d9137a066c1d282b11746275c50c40a1809210040068657029e273462382470f8239847c582d3013b0d3c6084089909e16b45e9404980b200341b98049013a022406d80a1109a0b84601829b1e3e109423f804a814301241ff800d0cae06aa044c09d07fe0a445718435011102761ff800d0cae06c473e8aeb1ade367c0a382df1f1637340ce90d8809301641b9800d0cae027443e80490dce0ffc06d80ef05c2300c2d68109028e27344b28cc711fa40cc4d6892c8093016404e887d06e6003432b83ff01b6012442682e1180616b408481471392273466f8c470f820fe43bf8f8b194607446c5819d03360ccc6ce80a1089a3c545b98ace814334541c68a491d122c1c55a89a507261f8c41d404987fe003432b805908b610fc69281090e2e051c4e489cd19be311c6e183510092398a04ec43500b2110c1ff80ef1186027408481470112273204ec05908823492044c00d0cae311c4b281d111ae0674444898d13aa05fa02cc089017e016412d8089001a1944050887318f62c4c1118d4080b3022404e80ff001a016432880a1038a437411d8dc0814300343288089044e09344ac4059811202ac006801d013a02840718ae501fe19443a6822700b1028604480ab001a007404e80ff0ca23a8400680890156007404e80bf0182094204ec089001a195c1628a91163634fc1268872811302241fe8afb029e33fc0ca8185139a36dc20a82471632176416882d30ec60f0c1cf8d2a811307ec04e80a106d2095c00680e314de3f6459b809d036a195c1ff8088814307ec5dd810708ae038c4e48db7014228246358b1907ce0fcc438811d104a268c6958419082e08f41a0803d055d07ee100800d03f600740a7822906d236dc40c836b01aa2c646f5844908e6361c63a8196840307ec006814f15f627340ca818512ca10ec100825f046f06c47404201801a195c1ff8d8711aa10cc1d541fb801a07ec11b86511f76080457d818104a108de0fd82650403053c6408a6f1f96))) (q (ReplayFast.packedGroup 6 0x164084809701a60baa084c1011855034e33e801480b30054006845b00b2042467387171392320466f8a6f15ca090c0698ea11a66399c4ee81290c8a0d52069c0150022010c00583df01a60bac1b78c2b12ba37e452087551971034e02c801519ce2734123801100860dbc005808f87f601de61582d3114a241202cc01100860dbc0058059015634ba02cc00b002200541ef8043012e1c241b7814f19022b9418687490d6630ac65c8a40802b004400a403b894a336a008c03b011e04246738db7163200443838873044e34ca008c059011e339c6db8b19139a091c01d80bf017601dc008800b12e21b9c600826507f6034c6328a7716960f4c07a40d3801625c4069408f807602fc05d80590022023c0b181211032430c76f412180ee002c18d908914aa22543cc8224811f00ec05f80bb00b201dc008800b12e202ac39386e70202300478c876b0b1622dc5d6890111fe19ac0478475071e0f447d883b2811f25c439386e7116e2eb447f866b1202300c0ec88eb075a1e6c11581bf03d204c43a8407780ba084a02cc03b017e004402c80770e0e075c047812108ae20ac07182cd14121e9467c8399077e04ce20c88bc82430dac099408f80b201dc02e8c5d03c101de02c803b017e02c40558011001601dc047817f001a038c537803115ca282422b8107001606ec21a843d0e9a0aa48278a4f0c8a0efc4db8cc50479023e208836b05b204dc098800f184e0a2c1c882f080ef003402c803b0022002c003812112e2023c08380e3190e29bc03b8030811f02fc005885d011d04861e3805881cf067474640598016004401d80bf00b2099401d80bb064a2c6c6b78c7f029a049411a403b801a053c6408ae502420fac114803b1f76120c73380091ad100ee01d82291032053c6db8b19064a039c008800b02ba34ec242831b031505760068afb030a08a440c83eb029e36dc58c8325139a1f0478382830f1a15fc0c541218076053c6db8b19064a039c4e6824700220484438882b00160404393867912f2206440f818b05a20b4c1cf815d0eda300473884330dcd057633c89790f32126c3b541218016039c008803b029e36dc58c8325024211ac132414b91d6252c78d412192f221740a58495182e04820a5c67912f2300c207889920e10486393897906a5039e01d801101ce0416466823881cf00ec33e8011001604844b8803b01ce11ac3738c0101a7306c42c80d281cf0044005812112e2217413586e72211027e2da8a4d0392283c0b5828680770044005803b01ce04140a58d3b020e2eec22b8399139231ac0ae817f0e0e20ac04f81a482ff1ec4428808e82bb00345dd89c918d6272c5ed80e315ca29bc22b8107001606c4545874d0e92413c1a283490c8a12f20a5c011001604144b881478f621bcc6fd411586d6002c20882d9026e04c4613800f0f620a2c452886b05e10416073803b0022017416e810515f22eea082c00b05b22be42c040e7807600440058007119a04840a7897119022b943a686b303623004053cf19011f1ec447e86968077004400580e700b2004401d80e7011e2eec6db8b1900161ec40808b4b032a272468a882b08ae31ac05388fd0faa27343e089cb17b625e422b810706920034219892f0d660c241568301037a28b44208604820323f44bc88511dea305c481408f801625e404787b10f7a23f44298cb30531039e01d82ea81af18143948a2d19e20c040ce81e70479023e04784ab1805023e393885d10cd00ee0088121001600ec02cc6e7223900ee1f58121029e36dc58c8c8114de2bec11481850076115c1c1847b08661f8201dc8190016004401d88230e4e219c2248c0308f62dc4720403b824a08fa008c45b00221c2401d80b1017602fc02c833f06be040404783e307de0f52047c115044e11a202cc03b0156010c005911880770044006814f07d632046db8ae516323c045db820b03da18e455a8ab3045a0572008c011002e02ec05f826508b63e041fd8a6f022a320462d8195030a1abc0a6401788b633fc1f5822907320f8c1fd8b3319e210cc13240118086002c1b580110156445a008c01704ca005c021836b08b6002c006814f19fe0fac4e589c9139a36dc1cc843314022f6c66f87c11632293c1df8dc315f606140ae81a901f2373400880c710aa179c0078305003f0dac28040178016005c4bf804306d6116c006889f029e33fc4e589c9139a0e641f28cdf0f820fac00f86e7180221542e58424803f2f6c500800d08b610cc86c8cf1035228446e68285037a007a00bc04306d6002c02e80170156023c08a887307322c6c6aa8435149e0efc6e190dd01f21ec44528961066a0b6c6b540178886099402e800b001a227c00b402397961d8c55a8d2b0c82398200cc185032a273c6328a770dea03d40e981c913d219040d7401597d6002e011800d002a03040058e8103da053c6408ae501ce19443a58a6f1fb227343e080d71d5900560058023001a00641fe80150076088c83f8a911ade310c63f814d05a20ce46d2403b80320ff4006800b004619443a68c871c7e2bac19c8c44802b006401d83fd002a002c0a78cff139a112c22881468033002c011801900b2003400e80cb01563a0200ac023001a02fc11b400b801a008c3288019002a0304005814f07fa3ad42188439139a33fc4b2840911aa24ec348400b802a) (q (ReplayFast.packedGroup 6 0x30046df885911fa023a01bc019004a0fec00b8007001a004400581bb190e1d340a2803915d602c405d836f0572367c14d8036804b00640088473002e001c006800b003a0dac055814f19022b943a680590d6606ec06a89711bd6300442c4019802e001c012801908b2022c1fd80771f0237245368a6f0df61c043e08c8117520282045c08b002e009400c805908b2001c0068011003a02ac0a78cff19020f941f88ae5117a1d3420b820b03da0464065408b804a006422c8017000e1074628830e804b005c0258c8114de2b940c640198016006403b80ab211e009400c8077002e01642144077802e11740a74019802e0164003800d0022007400c80d5139a320401a8c470f8229bc5728eb10e9a1d2c10581ed0e02356c16f81cb09b20fc42f74059802e001c05f81b11bcd009600b8007002206ec1878aeb1ade31fc00c8145076e0c44058848a803300440068d970039005e03b843f0022097c008825b0032110c00b83fb001a02fc0a789cd188e1dfc3e08247139234544e58bdb1402022c0058011087610cc012810906ca016486c80f714ee0b4481c807b0676346c55a857319b2074426683a680b302fc00b814f139a091c4e7808a804b10cc21d801707f6003405f814f139a311c3bf89c918d6022c02c810b10723f0c05480251495016602c843308760064221801707f6003405f814f139a311c3bf824713962f6c500808b001625f400885f10b5a1d6c3598c170c1230ac53b89cf05a21f5403d8e7103ba059202cc08b08b210cc21d8019088602fc00b800d029e27343e08c47139231044e58a0107f6002c4be86370cd62e6c02c834f03a21a143698211043a1e244728cb911da241c1ca83b919e203cc39486170c3a20bc4a4408b8022097c008808b04b5023e81e87c6811700641b7800b002e02fc0a789cd048e023a02cc66b0cbe1b4c4f989030ed50066008825f00b2005c008825b07f6003400880bf029e10ec21989cb139a36dc5ed8c47048e1f0458c8019139e02f202cc01100b2096a03bc01104b500e61fd805d064a437457d8b1b188631fc1688f810072047a02cc017001a02fc0a789cd048e23c41fd82d10f82311c4e58bdb002210ec2198cbd0c82346c0e4816b043a0d141438c11141e28541f482a70d021d8c0ed83d8802f004412f801104b6002c5f5843308760034008801d0156016400b406382021ec202cc14f1b6e2c64066804388a2111200bc01104b60dac0068011003a110c21d8433026a0034008801d0156053c6db8b19190229bc02183eb002d010e00580110f7a018a00bceb119e22ccc4384015a1123fbc5d64011802210e421f8059012e01dc00a800d0182022c5dd8c8115ca29bc4e48c6b19be115c0838043002e002c018812907c203243838fbb0906399c3d286451d3503268448bf906363fbc4d340978116004403b800d01822eec4e687c1188e005c00383fb0872398407d8ead087e07fc74a408b80ee032400a809700b2005c5bd8011001610fc84480e50892300c045840f1132060c14b40e5980e30aa064c097002e00440608104812f0044060800d029e32045728a6f002e1c245db81290e9210c421c86390c8a07b45254017802e025c1324017802e004406480c11776273412389c918d6115c0838043002a002c1fd843f08621b9c7f38ddf07e90326005809717d6099400880c1002e115c21c84310199025e21f8010802f01dc0058015002210fc21886e7002e025c0ba8fef1835025e00b8015002210fc373800b12fe05ca00bc015002210fc3738077001625fc060801701ca240447f8f0880ef002c5f5805986d2004201ec20f13650056220801180160034008801507be016403b80c901a6041c22b803d20ba02fc4e489cd1902422466f8c6b0f822b94090813107c60fbc04b8c2b0f6a20fc47e88dd125e1a5c3d28cf90d6635f420f81f10e8a33547ac4131802a002c00883df00b20324069905d139a091c4e48c6b19be00f405f908908ae041c03b8c2b0f6a0b4416988fd053e0e7c46e8097083233e2090c015001600441ef80590192034c82e89cd0f82311c4e48cdf007a02fc05d80b108ae041c03b83fb000e03ec16f8e970466066c67c86fd014100f60058011002a0f7c02c80c901a6115c0838077001a053c4e489cd1902337c63587c115ca048461588fd02620f8c1f781330e0e1e9467c8d7d125e1acc3a28645007a107c0f88e72807b2dac1c689e3145a00f40d6413381920164008800b185623f43da822501920164008800b185623f43da8077002a0f7c75c842f11b22372098c0c900b200440058c2b11fa20fc3da8015029e273412389c919be0f7c069807705a20b4c14f839f125e24ac2fe88d9175a2374193813319f1048600a814f19022b944e687c1188e272466f89cb1402002c00883df00b203240698457020e01dc1fd800701f63a5c73083a1024222f420c8cf90dfa17bc6474121800e06c410884330e8a1bf407940d386de21344b38c2a819301dc00880c90156034c2058b7881a7002c84740c9802a01dc0dd800d029e36446408aeb14de1d34154904f0252191406485d4812f02c41c68a49145a077c1e9407780b2002c008801507be01dc615883f11fa3c6c46c88971e8e2eb203bc2eb002a19f400a83fb012e339c4e682470022002c1b78076812f002c008801507be) (ReplayFast.packedGroup 6 0x3e00d800f012d02a658d8b1918fe313c0c6404b9a563b3a007c1450e12006c00781810096100c090404b88b6125c72980c6803710fc007c0d1001e05740a281b11cfe003c0259118801f003c04b800f018e003c22d8145004e006c382882701722b7c6208945192e019620d88ad117a0e8c569401b81a2038471a8b890ed60adc4c480a1003635ac1818097018e1c24569888316dd003e0a281b11cfe003c0a281b100ca053c054415b83fa00da0a7c9391baa00da032c00f028a0194054c0a5006d019600781450362115486c8faf028a00dc0328c3708dd003e21d8433028a06c4013870908b63c045708ae515be2f6c5538c41001e209c02e8c970cca180c4a288ad21b234ac5418b49010615bc82584a7177206f40618164810707e468e400f95be31045728d4b18b6116c0a2870901a202840328651029e206440d8153032e04dc5c48e350ed60adc6b583050606003c041828b0151054e3288ae51a9605246ea414f928e21a40c2814880cb03ac032405d83c601720a2c145029b10fc00c4145804e05140a6408b894619040cf861e80cb01d4093808b00d601920a4c34f0081051607d814502b6053c0a480d102a60576070911682a700ac38b8827004e10cc21d820707ca1f8486c8b49166221c458d8b0f1626355462087c1128e251481c815311661d8447c415b829e052463a8b1b18fe394c0834145829e209c0a481451529054e0fc81eb0e2e03f41a882410226336c5dc84a5037a2a1c2b740fd83c63e3408780fc82a33a244f78d4b1ab20e145dc414f8292006407884330876041c0a7808b00d6012c1ff8e5314da29bc4b28c5b00ca195c438887311aa206c0ca804080cb03444cf8871114a01920a7c0a101a2006c0938b891c6a019c101876a829b03a443e88488293116c07d405b88aa016a0a2cc67020d0176087857480af0cfc06340278882009a01cca1100ad009e0138443012d009e013802b004a0cfc0138beb004a0174013802b000e0c3c5728c5b0462110c04b8025004e00ac19f802507b6028407b8443004e00e421241398212017a005c00b0a1504de0058e4a826b002c550402b801600aa099c00b02c104c600587828257002c3b241278016056a091c00b0fb5048600582d4823f002c330411b80163e1208cc00b2085045600588148217002c830410980163c32083c00b04d10416005815081f7002c13040e18016038207bc00b06ed03ce005836c80e7002c0394075801601d2078c00b0b5d03b600585c081d7002c2d540e980161712072c00b0b85038e00585b081bf002c0af40dd8016307a06ac00b17b101c6005807080cf002c03340d180160dc2067c00b06f903360058bf48197002c06740c980162f5a063c00b04c503060058374817f002c4c540bd80162f1205dc00b06f502de0058be88163002c6b040a980163572050c00b0255026e0058126812f002c675408f8016054a045c00b01a101a6005806880d7002c06e405f8016059a02cc00b172d012e0058e4b02460db401cc27d15e9009e00580271ef100de005825c804f0094221800b04c606ec22d81fc804b002c2ad401d8016414a00cc00b04cd005e0cf81cc80230fb4741400d81662ee2005c00b003200446f6400b803a0064008800b004a095c00b800d021605346408a6f004e2b940d882f521b1009e1f18470804b007400580250096003400c8017002202fc0d8842f029e272c6408a0117b62b943a686390c8a0fdc349868f0442059421d8433037a05f41f18038804b007400c8011004e095a005c04b002e0034012829b003a002c05f8027006e0dbc15c40258032004401282568097004400c8256804b00740058025004e25dc22180d2804f005c00681b1017e053c6408ae50e9a191431c8a6f138a10ba012c017001a06c405f814f19022b943a686451b6e2c64217815d10e6188c1bf401d8022006412b8017004a0034008801d0156009c5068c8115ca29bc14d8019001606c43a484430dee1c1407490b7151603b2013c0190022095c0058beb002e06c4012800d0022002c00c80e316aa29bc572874d0e92110c21d84330c8a1bdc074847b149e0f04075811a804b00640088257004a0dac0058017001a009c14d82b9002200740558037802e06c4006814f07d632046db8ae516320bd4246402780320452012c00b17d6005c00682bb004a002c00c8411001a004400e802701aa017c0c44027802e06c473f40258032004412b801102720dac006801d0032005c2218329004a309c035809b018e2152012c01102720dac00580190822003400e82d71ffa1034144831d004e0a0402780f08033003400b801900962734623803707f603ec01280590f82091c4e48c6b000e004421c80df08a20a7c1648279062e0d0481089db19f901de1dc8cd68073114467f40198032002c01c8971006e0fec0128017000e004400680590d4602dc5be87391dca11ec6778932807300940a48016806f009400c8017000e0034008800b003a02ac0a78c8115ca00dc4b88beb00b21d343598c011a8600640058017000e0034008801d0156053c6408ae5014e00de1878016804b005c012804b139a311c01b83fb05be32045728a6f0182006400382391f0211947ae4037804a002c1b48bea804b00640088473002e001c005800d004a00dc4b880d314521d343a586b30dee)))) (q (q (ReplayFast.packedGroup 6 0x18e432281ed156626dc63c89b500421ca45a18b1d164e068c13d84c30492223c04cc163185101a60208045106a20bc0008709001e0044014802b007e009c1b18129087210c4678898d0e522c740d1827b00b618e43228ab5111e07b41de8c6080b71d2c3e2834e808b0004384804108b2003c0088029005600fc0138439086201145348a7118d631046278947128a2edc3a486390c8a07b455a8149165e0be487b8342808b0044014802b086210e402d80010e12010422c800f007e0d8c09481ff150634ac59880450c72191455a817b03da1d245758adf15c6355462189b1188205c44a382fb21ee0434088824e808b010422c8001007e1d2c0518aeb15be26c462080450f22251a02dc0110052015e21f802a8083003c0088029007e0004013804b025600da014c001001e0fec003802908b211ec6e48a6d14e21c0437d8c47048e313c0e9874d041606c405740298022009c01480410097038c060884f1bf100a6000800f007e0044013804b025600a2025c97b026900fe01f80010022308402081211bd901060008181015221ca01fc0010022003c0158c2107f60584014c0970002003c00383fb03621d346588ae5086610ec22a8c5b19e2188c1744001829a009c00880fb08b625fc007813500560fec7c08a95037229b4537881910362084050801901e6311c1238c5b05a60b44202829d0ec635d46b58a15084611dc1dc895b0002066c87d82868023015c04b8011036200a422c805702b500a602b8037008200a402b809680530044007865107fa009c0d88e7d1baa2b845758ae515c622b445488ab1b3e352c4b28f8b03a212041fc834f09ae235c7f4803f0051010602b803700ae025c21f8011000e010402b809703621d34571896515d631fc6cf8ae117b62b7c00783fd004e07f4203843b1d621124227805b03de2c94382806903a605bc108804b062607e449b89ba80d3003c1fe85cf0ba6012a020c057012e015c01b80110362001c0528dd518f610ec2278195030a010202bc00f0022015c00881b10022003c1fe846880c3039408c4011803203ec21f800f00220184013806910fa03a405d8bd31bc2211c044c7810efa0262008c0690182116c0078061004e21f407483fd020e2f4c044865710321c5c00880fd027b10cc0a890d880c303ec03480e9004e21f4007845b0cb229a466f8c6b188210fc0304119818236a2030c027017604646d488390e2e045c7c68945068e0d4481b87e700c101a607d8069020e195c0a7406981da03ec007865914de316c63a843f001e1964536824707fa04f440c882901e6054c08f806905a20c140aa4163871223e20a9c0a1024e04dc2658314829f003c1fe865914da259409e8eb714de316c6238027080a2ccc590814589020fe4449413d801e116c041c3fd15290046007801119d23982007c145001e2faa01dc083193a22ca007c03b012e00ec007803680cb06f40b2400f827a001c0a283ff0362003c37d8bef1cfa2bac57184330876367c4b28dd5115a1b74025400f828a04f400381b1001e1d1c219843b00ca20bc0a98bee80cb04f4003814503621d1c571896515be31045728d4b15d6367c0078459087610cc1ff8945128e22b469581d302de3b3c47a806517dd052647c88650581051601d80370076025c01d80fb001e116400381b10e9a32c42198ae50fc2316c08e413d81f600ee0a2803b17d504560678114807704f401d843f018d04f6007803b08c6394c5388c4f029e195c21f8bb7003104560718af2807700ec063803b020e1c240a7802b0ca21d2c571896515ca352c0078115105e01941f983e7106a20bc2198cf1069e1ca2032c06511a9045600781450076041c384814f005619443a58adf18822b946a59019198e1f54032c4330876052201dc14f004e0514067800f027a1c24003874b15d62b9456f8d55154e3104032897b026a23cc08a811720aa1e942938d8d0aee108401d4065827a1c24003874b15d635546cf8145019e003c23183ff003e038471780651072038c084805f0262331a032c4630e12001c3a58aeb1b3e35541ff801f15be3104013901900ca251200fc01f1f16058c26f843308763c4a09ec14f004e0514067800f01d221f45e98d25022a2fac66387ef003a118c38b83ff022e0d3409e414f97de05160a280c7028a003c4148019000e407a0a2c145029e1c24083414f828a003c414810703623c2a0a2c43f029e003c41481450e2a1c3c60481b907ca21c458990d90f820c8a0a2c00f029e051460483e507e220a4231887116362c3c589843321b235544d88c410f8233c400f8163193e2fc41c282410c9a19048334163821a3e220b0c0070355057e02f815d896a04da0a7c3ff028b06e4007413d822e195c6c184a701fa04f45048a07154e352c6238393070a12046c2413d848640dc1478e8909b203be6a589ee803f0444887401b800a3a22007c01b012e009c068800f01b6006c21f809b05263ff200dc01f018e003c5f5801b028a02e427f8aea803f10fc007801f01c203ba00fc00f028a2fac22d813d00e2331c4ae88a5003e041485f80cc827b06c40fe401b801e034401380a1109e006c06d813c8037051401380d1001e213c5f7801b01c637e4384814f018e001c1ff8daf15ca352c21c8431198e374c3ea8148829f003c21f801b909e028466388a5003d) (q (ReplayFast.packedGroup 6 0x310c3e082d305a20a7403f8c65139e29dc0368a7f095e134c0de81dd182101fe00080f3014221746b58599060a0bda032c019087e00941fd89970002110c00d8979010e23a40328723182e24ca032c00100360094221808711c201e44bc807f12d21f1c47688fd1c3a1dac19b876d0f0203cc04186b3182e182419a832d015604dc179803501120614219843b00ca00f4042845310e243645888ab501171c340f581f91489019621d843307f62a245488a0117b6367c621877f05a60b4404f82a7182201ec03240858c1202240c2803d011602342698209037a0a3c0428c9f17721c346788a1301ea1a6c153839a8117182425084a515de18d413b870d03d606645228a05048102264368a9d038d020e000801b12f2110c03f80790105021e000801b00f225e40438f47112e052a043c001003601e4043897900fe020a043c00112f2305c45c8c15122a23aa041c001004a006c4bc875b18021f34076407f800222dc3cb87c680f3000433586d31381009601280fa80c7000407b847301361ec401fc00110a64192012c01b17d6006421f801b1812006c0128443007e01560008062807f10cc03f8185032a045c0158457087601545558aa5154e35544d883470692035c155879319e22634695803f145e2c74180888d01fa0cf438685d480ab06140ca81170056021c02a84a50ae6082404180791471020e1a38083069101563948054810f045c5028a37068e0d2404180d680ff10cc08b802b08ae061c5ed8b4b16362c3c6aa89b11a2a0d1c1a48393073a10ec03f80830042021c0a081570436442c0484087818602cc10a80e70479020e15584a519e215cc517809080ff070c11782fd094e021403f405580aa2c84446407f82d2087c0ab405597960e4c1ce83310042193410d85f2804b006c012804d800225e40008146807f1c4c045403b80020a2c1468289019a216403f401b81f6006c00c803b087e02ea01dc03b003600fc21f80f28077006c21f80f680370064000804d003603ea019c3fd0cae074200dc025003603a40198019087e00045e98089108900ce000803b0037006c1fe8103006500fe22b808280670064083801b07fa10fc01986571c2621c454a8b1b1626114c6cf87c11f160272019c01b07fa00cc54a403995ee0b3a019c01b07fa21c458d8c430066047c169827500b100ce000801b004a050c4388b1b161e3454621844907fa00e407c8105019a00fc04a835d181600cc3a7808700a900ce0008ba101da00cc2ee875b09221bdc67b409580020d8404a832a807f0a741ac8381059500e6076805f026e00e46ba803f0ea6305c25c8e9e807f0004497895f007d00e66218ea280370004012801b01d202da00dc019007221c45898965163631fc6cf8b111402009421d8fcb020e0ffc32b8e531f16235c46a844d21b2006c6958d9d17722c9405981a711261d740ee86a90c321622046c1e7021e078c4d48aa30ae502060b5819d039101a64a88b1a807300e422b842b020d0176035813700ea03b402e875b0dbe305c25c87bf010213d202ec0010ea6063a01cc019087e009408383ff152a00044cf87b311fa214c452803880ab000460180ed00aa1d6c36f81930926216460288c91559015600086691742064c249813a808b000402a403f800203b40db403b81d22f4201cc001089221dc6489014804f0e4c6da401180023d32007c00100ea03b406e815d01a900060088001007e1c140078253004d00460088027807600da008c011004e1154000803f0e0a00ec00783fb000e1d2c21f8aeb15ca367c63f8d4b03a624641d089e903fe0362008c027000200fc01d801118420ec40548036804f113c22a8459000200fc3828011001e009c01583fb000e1d2c5758ae51b3e310c6a58045145225ec02d88f3117a33c465e8f8b0071011601f80110056000438280070e962b9462d84550076308431184050776025a01fc0fb00770004008800f004e116c38b803f008a00ac091803b105a20cc610805d00d229ac5348a711882313c2418bb70042191455a8b4716462cbc5e581a30986223c1c3809880d3003c000845b0e2e00fc0088045005600ec41688330246009c610805d06c604a421c84311a562c943b181a304f6077402d8645156a223c2418c4f156d0176733863915ca37246a583ef07c60d3c244403b80d200fc000871708b60234052803b14d229c468a8c41189e01744a28483176e19142ea89ff1efa0234000803f007629c46278483014a2edc32285d513d6116c5348c41192e337c022871702ee0904089910480770294046800f00220114015803f00020d8c01d8adf09063a3c5db403b801e0044022802b007e04a422d8431087234ac5988b49014a02340008717004e34546208c9700762512052c045007e0004008812318410236022803f00020044007802b02461c5c22d80270b9e174c6108e67094618e45728adf1b922a9c62083ef0ade325c4a2843103860522034c01100ae011601f833f001d00fe08380270022000438b845b001e00fc0748041022e3e045348cdf18d6310482a88390f4a0d1c1a48947128a04bc210819f0fce43dc47c8abd164d01060608f6a807f003c1fd8217000100a60fa81f90119000601480370082116400880290056000401f800f004e1c24022882f106a01a45358a6914e231046278bb70e92) (ReplayFast.packedGroup 6 0x2bac57282e71b3e310c6a580b5018a398402482d0801b2fac005c003000a060400380531b822c6c58c870318fe313c15e81251d5900160008003000e0034007801f080200145bd80bb017a042c38380b915a6374c0518aeb15ca016c2528d9f1a9600740e9803d164e0ea455d40058006003400f8401000e006c0708005004e002c0018457150a07146e48a95041607b40ca870302d9002e07581270016047a002c0030036007c0068401001e001c421844d08a6001200fc0030002003c006800712e2009405d82b9026a308406983fb0e0e045c00f80e1066a3f9c13a86b3017e2bac5728d9f1aaa310c5538d4b03a641541648321069e0e8420c8e70803f000c22b80070362007c3a24025800200341fd801b01c2009401380eb00522bac63f847b00621124079885d024e013c08f40298002000c012802701d6003c00d80e1001a25c4003874d0e961acc37b8c011e32162c2248f8114de316c20282e501e638d405087d30ed5009e001801b001a0fec00780070e0e02e41298aeb089a114c6cf81d5117900960018001001e006c00683fb12e2001c4218a290892115c05c874b10ba125437b8ec70b15007600180010802001c01640198006001c125400f800600341fd800f017600645bd843508860074008c0e500210076001829115c625945728d4b15d6367c0038e6103a63d5c1c28fb5193500660008003001e02ec00683fb0376001c1ef82b901ca23cc05f8aeb15ca367c6a58e6103a610d452481ff08863a52009c8af1126174400188d511ae1e447f4820f171500360018019000e003422b801d07fe004c070802303fa394c6e4820b03da29bc3818ab507b9008e000807c8027000400680190046004c4b981148047000c00e83ff001a115c00387070172007e5758d9f1aaa007a00ec001001a006407b8971003a045400980e11712029a009c003000e06c43a68a8508662b9400987e10159007607b800d00462fac001811708ae02e457589b1003a0bcc3af4023801a2fac0018707000e06c40ac87448043000407b884d01b6331c601806f011e0cba00cc00f17de003400780190042038c006800f0032008422180f701c2331c09890050271008600183ff000e06ec73e8ae312ca2f845728aa715d6355422b843d086a045c38383211d2e1e940ce8d2b0ec6235c41b8026801b003400dc26f000500665f5800f878e000a006c0e1007603dc19a4003803210fc001400981822f4a001c001000603a4461801b103202ec5e94003820e03ec0018018800b22f41d083a31b8d000e00080210006100400d80050e4e002400781c114da2594011824714ee311c5358bdb1402209440c84330876110c4ba8437004a29245b58d2b001a2c9c1c181950052174c2e888b500f6233c3ba81788053100424090e8804b000422b83b9033a0a7c23a83cf12022eba011c0010e4e006c40c86b3027e25d406486371742235447f8bae8013000400d8021000600140788727103203740048449087e005e050859901e6013c57e803f1aea04dc16787a7024e176c263811e8013006c0108003000a03c420088191f0229b46238247082610cc21d82d305a209d43c780590b6a00cc08f8152800b1004415881d104610ec0028453158e43640048195080a2c4458d8bdb1b3e310c00680290046086c10e8ab50c86005a011cd990281003610c8f4f001900160e28f81032a03d45358a6914da280466f8c47048e1004002800d00462ee40f38f8d034e2cf2011c16b05a20d2c4ad400d81860032002c4010226066c2408ca316120912001c43f00060014007807501ee008c084828b020a0cd2011c00101e2006c40c815f1cc9003e01084571ca629bc62d8a6d12ca311c00d881f104a0ffc32b813310e6235c0ca8a4d163a0512002c021000610fc000872701e2006c40c80a10b32037401d800f088601644ba82ef0f3600e2001c43f003620ac2218003000225d403a80d100a204dc02e8105056a1d3c022895f1bae24b2001c02107fe006c40e882b0cae10cc21d8023032a00942298ac7027a21cc5178003000a02cc0878b0f05fe03fa012c06910e5008e411881d105639a4004860502a233c45638a2d0166079c08781e3033a0bfc04940218032110c010802300f200044bc801b1032032460b88b9092a3bd4480891508ea0f44475402388860084026843f00020284078872712f2006c40c810100f203cc0648c1700fe12540588357124d0086000801b1056110c0108be508da23f43a78397182d0086000804d0886006c4158979103200843599108804300041fd805510462074219843b004206540048b45158e23dc7c08a6b14da311c04580228043000421d843307f620746708bdb00421c340f581f9148a05a447b81dd00122d12010c0551046207441580211522367c621802305a20d142da8024804340e4010855f02d101563bf80ef0079013622180550886006c415804c8037006c07d40258432072200dc01b004a03a40a68065800202ec15c4025820e006421f800100ca03c4393802507f6006c4bc8443025a040403c80c9182e18240368195030a020c22b8433087639c41688f0f1442289c086811118d627c41a18301145a0e3404089948107000400d897900f2032460b88b9020203c4393802501ba217460280b100fe1e6c1c782c280db0fec4368b1b1626))) (q (q (ReplayFast.packedGroup 5 0x3b94007874d1452387a007c0e300c9002e21f8001000606c4003800f0e9a2b8c4b28ae51a962bac6cf800b00120fec05d8443086610ec4b9810b0066375446b834f079a0bb40a2400f8006002c0d8800907f60014003874d15d62b946cf8c4318fe2a9c6a5800f08f610fc219843b08a230846788f8b14220d3c3bf81d1050e0b2419d82a31a360ce437f826c801f000400589770012110c21f80d28017000c0d8800907f6001c3a68cb115d62b94219843b1b3e316c0178405039e0f1416f40098006001400380090016003c04b8003000206c421f8443086610ec3a68aeb15ca31fc62d801301c642da009cfd90889003e0028097000600040058009000e06c421f84430e9a2b9462d8d45216e037c011400d8aee0c8460e400b800a002c21f80968017000c00080d1000a026c239803f0016003400782b310ba37ac6ba8137056e011a007c003000200ec02c80670012002c002800d01a2026c23983ff000e025c02f81b1088610cc21d80ab026e01ac065874d1baa0afc6f5820515ca2b8c42c83951a9625943b683b911ae33c44c68729163a004a006c00101a211cc04d803f198d002e00080d1000a11cc04d803f133d0026001800917d600340d884330876000c003874d15ca316c005804319610036002809680171f8408e4009800a025c21f8062800b000c00080090e0600340078005038229c46278a6d12ca091c62383ff000e123c67640098006003c002845704a500160018001001600145fc80e3001e2dec00440058006002c0078b7b000a00341ff80070e0e02e46e48aeb15ca113422b84391b3e310c6a58c7100c1003e00080050016003c0718441016d003e001800d07fe02e45758ae318fe259400d80310006000400580cf001a0ffc00380db1806331c7e09032801b000400686f7001600645fc8977000a006c21f8014801b009c001819f004a07b40d8800d07f600140078457003e0b7c00e810d022227bc5128439086207dc65a89f904f2406c1c640278006000401281bb03da082c3598005156a01dc756402580060034007845711c500660058c210006003c08b800d000a001c00c820b03da007c55a8c7d1d59007e001800d07f6003c22b8007033e3a5c4f681d08033000c006800f022e1c1c1fd800508ae001c3a28ae115d62b945ed8d9f1aaa310c5538d4b0032074c1218e9708720c841a781a1038e10c418f8956801f002c006801b1842012c020800f0d6600044bb8d26803b000c00381d113da0902007c00300160fec0028007017e2bac5728d9f1886352c00c8e61069e003c0c882d109ae1e544ad401b88820012007c00307f6001400387070e8a) (ReplayFast.packedGroup 4 0x2c6c63f8fd921b2004a008c0bb17de008c008400d887e004a004c00d0011009600681528007123c001400180020034783402396f6000a010ce7d0005007e000800d10b900160028072803b0034075401b801a038a00cc001016d003e0d88002801b0014063843f0006006c0028037000a031c0028003000200ac0078ae312ca2b946a58aa715d631fc6aa8707003202ec00e811720aa1e940e0903708863afc4b9810b0ca200340118137006a007c1dc83cd072a23444808de4803f000c002843b0ca243646ce89e9037a0d9c0d6400d800619441f983e719e20d3c1909031001900760028001000600ac0078ae312ca2bac63f8019109a110c4b990b500c2008432883fd1b4a235446b8449114e220c49987c70d3a3a14193401b8362004a00cc005000600640d880c68033001401b8019030231740074019800a031c003800f15d62b9463f8c5b07ae351400a4017800a046a00ac001000a03cc038803b2222041409b82b5063a0bc4601838a80270014063400fa0da000a005c005018e001402b4007806e001600280970016110c21f8007001300044b980bc800f000c00081b1001e001c3a68ae518b62bac63f843b086610fc002800b0e720024514801301d611cc42e80170859003e0018001000a002c39c81b10012001c221843f12e2)) (q (ReplayFast.packedGroup 2 0x10fc012801480032b9462d805315ca316c5758015080a21cc438818500021e3c1fe8c448013004c21f80088007002c22b800315d62b9463f8c5b001a3f6423d83f3088a10cc009400d8016000c5758c7f15ca316c0068009802e0022006c1c108723f6422081e500360062001c00b0042003400880030932) (ReplayFast.packedGroup 0 0x4c00780070016000c00f80090002008400e80050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700175 : (runProg 6 (evenMask 217) (s700175,get4 s700175 0) p700175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  intro h4 h16 h24 h30 h32 h40 h64 h80 h116 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2744,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z652,Z3452,Z652,Z652⟩,Z1414,(R u105 Z2151 105)⟩,⟨⟨Z194,(R Z2890 u118 118),Z194,Z194⟩,⟨Z899,Z3647,Z899,Z899⟩,Z1724,Z2273⟩,⟨⟨Z305,Z3135,Z305,Z305⟩,⟨(R Z1067 u17 17),Z3813,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1880,Z2388⟩,⟨⟨Z496,Z3304,Z496,Z496⟩,(R Z1249 u96 96),Z2007,(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2792,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z693 u16 16),Z3508,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u25 Z1466 25),(R u105 Z2197 105)⟩,⟨⟨(R u65 Z233 65),Z2991,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z942,Z3680,Z942,Z942⟩,Z1765,(R u105 Z2308 105)⟩,⟨⟨Z331,(R u30 Z3178 30),Z331,Z331⟩,⟨Z1114,Z3847,Z1114,Z1114⟩,Z1924,Z2413⟩,⟨⟨Z520,Z3327,Z520,Z520⟩,(R u30 (R u25 Z1294 25) 30),Z2058,(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2816,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z747 u16 16),Z3553,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u32 (R u30 Z1515 30) 32),Z2232⟩,⟨⟨Z263,Z3043,Z263,Z263⟩,⟨(R Z984 u81 81),Z3727,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1810,Z2341⟩,⟨⟨Z352,(R Z3233 u64 64),Z352,Z352⟩,⟨(R Z1169 u24 24),Z3868,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1951,Z2436⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,(R u25 Z1345 25),Z2074,(R u116 Z2671 116)⟩⟩,⟨⟨⟨Z176,Z2835,Z176,Z176⟩,⟨(R u80 Z812 80),Z3609,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1571,Z2256⟩,⟨⟨Z287,(R u116 Z3087 116),Z287,Z287⟩,⟨(R u116 Z1025 116),Z3759,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1849,Z2368⟩,⟨⟨(R u80 Z396 80),Z3252,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1196,Z3898,Z1196,Z1196⟩,Z1991,(R u49 Z2495 49)⟩,⟨⟨(R u80 Z609 80),Z3422,(R u80 Z609 80),(R u80 Z609 80)⟩,Z1394,(R u41 Z2118 41),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2748,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z669 u73 73),Z3464,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1430,Z2170⟩,⟨⟨(R u1 Z201 1),Z2959,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z920,Z3653,Z920,Z920⟩,(R Z1737 u33 33),(R u41 Z2281 41)⟩,⟨⟨Z309,Z3145,Z309,Z309⟩,⟨Z1077,Z3822,Z1077,Z1077⟩,(R Z1896 u33 33),Z2392⟩,⟨⟨Z500,(R Z3315 u96 96),Z500,Z500⟩,(R u25 Z1257 25),Z2016,Z2575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2796,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u80 Z712 80),Z3515,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u89 Z1490 89),(R u105 Z2207 105)⟩,⟨⟨Z244,Z3004,Z244,Z244⟩,⟨Z953,Z3686,Z953,Z953⟩,Z1774,(R u105 Z2315 105)⟩,⟨⟨Z335,Z3190,Z335,Z335⟩,⟨Z1127,Z3853,Z1127,Z1127⟩,Z1933,Z2417⟩,⟨⟨Z530,Z3332,Z530,Z530⟩,(R u25 Z1298 25),Z2062,(R u116 Z2659 116)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u80 Z753 80),Z3560,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1553,Z2236⟩,⟨⟨Z270,Z3052,Z270,Z270⟩,⟨(R (R Z1010 u4 4) u24 24),Z3737,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,(R Z1817 u97 97),Z2345⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z3237,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R Z1173 u24 24),Z3872,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1959,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z3392,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,(R u25 Z1355 25),Z2078,(R u116 Z2675 116)⟩⟩,⟨⟨⟨Z180,(R (R (R Z2861 u40 40) u52 52) u64 64),Z180,Z180⟩,⟨(R u80 Z821 80),Z3614,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1594,Z2260⟩,⟨⟨Z291,(R u116 Z3093 116),Z291,Z291⟩,⟨(R u116 Z1030 116),Z3763,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u116 Z1854 116),Z2372⟩,⟨⟨Z459,Z3260,Z459,Z459⟩,⟨Z1200,Z3907,Z1200,Z1200⟩,Z1995,(R u113 Z2511 113)⟩,⟨⟨Z621,Z3428,Z621,Z621⟩,Z1402,(R u41 Z2123 41),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2753,Z35,Z35⟩,⟨(R u30 Z677 30),Z3493,(R u30 Z677 30),(R u30 Z677 30)⟩,Z1440,(R u41 Z2174 41)⟩,⟨⟨(R u1 Z213 1),(R Z2970 u57 57),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z926,Z3660,Z926,Z926⟩,Z1753,(R u41 Z2288 41)⟩,⟨⟨Z317,(R Z3156 u121 121),Z317,Z317⟩,⟨(R Z1093 u81 81),Z3827,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1901,Z2399⟩,⟨⟨(R Z506 u73 73),Z3319,(R Z506 u73 73),(R Z506 u73 73)⟩,(R u89 Z1273 89),Z2020,(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2803,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z737,Z3524,Z737,Z737⟩,(R u32 (R u30 Z1502 30) 32),(R u105 Z2211 105)⟩,⟨⟨Z251,Z3018,Z251,Z251⟩,⟨(R Z962 u17 17),Z3701,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1796,Z2326⟩,⟨⟨Z342,(R (R Z3209 u94 94) u118 118),Z342,Z342⟩,⟨(R (R Z1145 u94 94) u118 118),Z3857,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1943,Z2424⟩,⟨⟨Z543,Z3339,Z543,Z543⟩,(R u89 Z1322 89),Z2066,(R u116 Z2663 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u80 Z758 80),Z3582,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u32 Z1558 32),Z2240⟩,⟨⟨Z276,(R Z3075 u64 64),Z276,Z276⟩,⟨(R (R (R Z1014 u4 4) u24 24) u52 52),Z3746,(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,(R (R Z1840 u4 4) u40 40),Z2357⟩,⟨⟨(R u80 Z381 80),Z3241,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1178,Z3880,Z1178,Z1178⟩,(R Z1971 u118 118),(R u80 Z2470 80)⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z3397,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,(R u89 Z1368 89),(R u41 Z2086 41),(R u116 Z2679 116)⟩⟩,⟨⟨⟨Z184,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z184,Z184⟩,⟨(R (R u80 Z827 80) u96 96),Z3618,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,Z1598,Z2264⟩,⟨⟨Z295,Z3108,Z295,Z295⟩,⟨Z1036,Z3769,Z1036,Z1036⟩,(R u116 Z1860 116),Z2376⟩,⟨⟨Z473,Z3291,Z473,Z473⟩,⟨Z1233,Z3911,Z1233,Z1233⟩,(R Z1999 u40 40),(R u49 Z2528 49)⟩,⟨⟨Z634,Z3437,Z634,Z634⟩,(R u32 Z1406 32),(R u41 Z2127 41),(R u113 Z2724 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z688 30),Z3500,(R u30 Z688 30),(R u30 Z688 30)⟩,(R u30 (R u25 Z1453 25) 30),(R u41 Z2184 41)⟩,⟨⟨(R u65 Z226 65),Z2985,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z933 u81 81),Z3670,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1757,(R u41 Z2295 41)⟩,⟨⟨Z326,(R u30 Z3167 30),Z326,Z326⟩,⟨(R u30 Z1103 30),Z3831,(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z1911,Z2408⟩,⟨⟨Z512,Z3323,Z512,Z512⟩,(R u30 (R u25 Z1289 25) 30),Z2027,(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2807,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z743,Z3539,Z743,Z743⟩,(R u32 (R u30 Z1511 30) 32),Z2228⟩,⟨⟨Z259,Z3031,Z259,Z259⟩,⟨Z970,Z3708,Z970,Z970⟩,Z1800,Z2333⟩,⟨⟨Z346,Z3229,Z346,Z346⟩,⟨Z1165,Z3863,Z1165,Z1165⟩,(R Z1947 u40 40),Z2428⟩,⟨⟨Z548,Z3363,Z548,Z548⟩,Z1341,Z2070,(R u116 Z2667 116)⟩⟩,⟨⟨⟨Z172,Z2831,Z172,Z172⟩,⟨(R u80 Z805 80),Z3601,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u32 Z1562 32),Z2246⟩,⟨⟨Z283,(R u116 Z3080 116),Z283,Z283⟩,⟨Z1018,Z3755,Z1018,Z1018⟩,(R (R (R Z1844 u4 4) u40 40) u52 52),Z2364⟩,⟨⟨(R u80 Z388 80),Z3247,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1186,Z3886,Z1186,Z1186⟩,(R Z1975 u118 118),(R u80 Z2481 80)⟩,⟨⟨(R u80 Z602 80),Z3415,(R u80 Z602 80),(R u80 Z602 80)⟩,(R u89 Z1380 89),(R u105 Z2102 105),(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z188,(R u116 Z2873 116),Z188,Z188⟩,⟨Z895,Z3637,Z895,Z895⟩,(R u32 (R u30 Z1607 30) 32),Z2268⟩,⟨⟨Z300,(R Z3130 u57 57),Z300,Z300⟩,⟨Z1046,Z3776,Z1046,Z1046⟩,Z1873,Z2384⟩,⟨⟨(R Z481 u9 9),Z3296,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1240,Z2003,(R u49 Z2532 49)⟩,⟨⟨(R Z644 u9 9),Z3445,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1410,(R u105 Z2146 105),Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z653,Z3460,Z653,Z653⟩,Z1418,(R u105 Z2152 105)⟩,⟨⟨(R u1 Z195 1),Z2946,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z903,Z3649,Z903,Z903⟩,Z1725,Z2275⟩,⟨⟨Z306,Z3139,Z306,Z306⟩,⟨Z1070,Z3814,Z1070,Z1070⟩,Z1881,Z2389⟩,⟨⟨Z497,Z3307,Z497,Z497⟩,(R Z1252 u96 96),Z2009,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u80 Z699 80),Z3510,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u89 Z1484 89),(R u105 Z2198 105)⟩,⟨⟨(R u65 Z237 65),(R Z2996 u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z943,Z3682,Z943,Z943⟩,Z1770,(R u105 Z2309 105)⟩,⟨⟨Z332,(R Z3179 u64 64),Z332,Z332⟩,⟨(R u30 Z1115 30),Z3848,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z1929,Z2414⟩,⟨⟨Z521,Z3328,Z521,Z521⟩,(R u30 (R u25 Z1295 25) 30),Z2059,(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R Z113 u4 4),Z2817,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R Z748 u16 16),Z3555,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u32 (R u30 Z1516 30) 32),Z2233⟩,⟨⟨Z265,(R Z3046 u121 121),Z265,Z265⟩,⟨(R Z986 u81 81),Z3732,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1812 u97 97),Z2342⟩,⟨⟨Z353,(R Z3234 u64 64),Z353,Z353⟩,⟨(R Z1170 u24 24),Z3869,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1952,(R (R Z2456 u40 40) u64 64)⟩,⟨⟨Z568,Z3384,Z568,Z568⟩,(R u25 Z1352 25),Z2075,(R u116 Z2672 116)⟩⟩,⟨⟨⟨Z177,Z2836,Z177,Z177⟩,⟨(R u80 Z814 80),Z3611,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1573,Z2257⟩,⟨⟨Z288,(R u116 Z3089 116),Z288,Z288⟩,⟨Z1026,Z3760,Z1026,Z1026⟩,(R u116 Z1850 116),Z2369⟩,⟨⟨(R u80 Z397 80),Z3253,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1197,Z3901,Z1197,Z1197⟩,Z1992,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z615,Z3424,Z615,Z615⟩,(R u32 Z1399 32),(R u41 Z2119 41),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2749,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z670 u73 73),Z3465,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1434,(R u41 Z2171 41)⟩,⟨⟨(R u1 Z205 1),Z2960,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z921,Z3654,Z921,Z921⟩,Z1749,(R u41 Z2282 41)⟩,⟨⟨Z310,Z3146,Z310,Z310⟩,⟨Z1078,Z3823,Z1078,Z1078⟩,(R Z1897 u33 33),Z2396⟩,⟨⟨Z501,(R Z3316 u96 96),Z501,Z501⟩,(R u25 Z1261 25),Z2017,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2797,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z722 u94 94),Z3519,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u89 Z1491 89),(R u105 Z2208 105)⟩,⟨⟨Z247,Z3005,Z247,Z247⟩,⟨Z954,Z3688,Z954,Z954⟩,Z1775,(R u105 Z2319 105)⟩,⟨⟨Z336,(R (R Z3206 u94 94) u118 118),Z336,Z336⟩,⟨(R Z1142 u94 94),Z3854,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1934,Z2418⟩,⟨⟨Z531,Z3333,Z531,Z531⟩,(R u89 Z1316 89),Z2063,(R u116 Z2660 116)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2821,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u80 Z754 80),Z3561,(R u80 Z754 80),(R u80 Z754 80)⟩,(R u32 Z1555 32),Z2237⟩,⟨⟨Z272,Z3062,Z272,Z272⟩,⟨(R (R Z1011 u24 24) u52 52),Z3742,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1818,Z2347⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3238,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1175,Z3874,Z1175,Z1175⟩,Z1963,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨(R (R Z587 u4 4) u16 16),Z3393,(R (R Z587 u4 4) u16 16),(R (R Z587 u4 4) u16 16)⟩,(R u25 Z1356 25),Z2081,(R u116 Z2676 116)⟩⟩,⟨⟨⟨Z181,(R (R (R Z2862 u24 24) u52 52) u64 64),Z181,Z181⟩,⟨(R (R u80 Z824 80) u96 96),Z3615,(R (R u80 Z824 80) u96 96),(R (R u80 Z824 80) u96 96)⟩,Z1595,Z2261⟩,⟨⟨Z292,Z3101,Z292,Z292⟩,⟨(R u116 Z1031 116),Z3764,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1855,Z2373⟩,⟨⟨Z470,Z3261,Z470,Z470⟩,⟨Z1228,Z3908,Z1228,Z1228⟩,Z1996,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z622,Z3430,Z622,Z622⟩,Z1403,(R u41 Z2124 41),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z678,Z3495,Z678,Z678⟩,Z1447,(R u41 Z2181 41)⟩,⟨⟨Z218,(R Z2971 u57 57),Z218,Z218⟩,⟨Z927,Z3665,Z927,Z927⟩,Z1754,(R u41 Z2289 41)⟩,⟨⟨Z318,(R Z3157 u121 121),Z318,Z318⟩,⟨(R Z1094 u81 81),Z3828,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1905,Z2400⟩,⟨⟨(R Z508 u73 73),Z3320,(R Z508 u73 73),(R Z508 u73 73)⟩,(R u89 Z1277 89),Z2024,(R u49 Z2590 49)⟩⟩,⟨⟨⟨Z87,Z2804,Z87,Z87⟩,⟨Z739,Z3525,Z739,Z739⟩,(R u32 (R u30 Z1503 30) 32),(R u105 Z2212 105)⟩,⟨⟨Z256,(R Z3023 u57 57),Z256,Z256⟩,⟨Z967,Z3703,Z967,Z967⟩,Z1797,Z2329⟩,⟨⟨Z343,(R (R Z3210 u94 94) u118 118),Z343,Z343⟩,⟨(R (R Z1146 u94 94) u118 118),Z3860,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1944,Z2425⟩,⟨⟨Z544,Z3341,Z544,Z544⟩,(R u89 Z1323 89),Z2067,(R u116 Z2664 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2828,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u80 Z760 80),Z3585,(R u80 Z760 80),(R u80 Z760 80)⟩,(R u32 Z1559 32),Z2241⟩,⟨⟨Z277,(R Z3076 u52 52),Z277,Z277⟩,⟨(R (R (R Z1015 u4 4) u24 24) u52 52),Z3747,(R (R (R Z1015 u4 4) u24 24) u52 52),(R (R (R Z1015 u4 4) u24 24) u52 52)⟩,(R (R (R Z1841 u4 4) u40 40) u52 52),Z2358⟩,⟨⟨Z383,Z3242,Z383,Z383⟩,⟨Z1180,Z3881,Z1180,Z1180⟩,Z1972,(R u80 Z2474 80)⟩,⟨⟨(R (R Z591 u4 4) u16 16),Z3399,(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,(R u89 Z1369 89),(R u41 Z2090 41),(R u116 Z2680 116)⟩⟩,⟨⟨⟨Z185,(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),Z185,Z185⟩,⟨(R (R u80 Z828 80) u96 96),Z3619,(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,Z1599,Z2265⟩,⟨⟨Z297,Z3109,Z297,Z297⟩,⟨Z1042,Z3771,Z1042,Z1042⟩,(R u116 Z1863 116),Z2377⟩,⟨⟨Z474,Z3292,Z474,Z474⟩,⟨Z1234,Z3914,Z1234,Z1234⟩,(R Z2000 u40 40),(R u49 Z2529 49)⟩,⟨⟨Z638,Z3439,Z638,Z638⟩,(R u32 Z1407 32),Z2143,(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z689,Z3503,Z689,Z689⟩,(R u30 (R u25 Z1454 25) 30),(R u41 Z2185 41)⟩,⟨⟨(R u65 Z227 65),Z2988,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z934 u81 81),Z3672,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1761 u97 97),Z2300⟩,⟨⟨Z328,Z3175,Z328,Z328⟩,⟨(R u30 Z1104 30),Z3832,(R u30 Z1104 30),(R u30 Z1104 30)⟩,(R Z1919 u97 97),Z2410⟩,⟨⟨Z517,Z3324,Z517,Z517⟩,(R u25 Z1290 25),Z2028,(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2809,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z744,Z3540,Z744,Z744⟩,(R u32 (R u30 Z1512 30) 32),Z2229⟩,⟨⟨Z260,Z3032,Z260,Z260⟩,⟨Z979,Z3712,Z979,Z979⟩,Z1801,Z2338⟩,⟨⟨Z347,Z3230,Z347,Z347⟩,⟨Z1166,Z3864,Z1166,Z1166⟩,(R Z1948 u40 40),Z2430⟩,⟨⟨Z555,Z3366,Z555,Z555⟩,(R u25 Z1342 25),Z2071,(R u116 Z2668 116)⟩⟩,⟨⟨⟨Z173,Z2832,Z173,Z173⟩,⟨(R u80 Z807 80),Z3603,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u32 Z1563 32),Z2247⟩,⟨⟨Z284,Z3081,Z284,Z284⟩,⟨(R u116 Z1019 116),Z3756,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1845,Z2365⟩,⟨⟨(R u80 Z390 80),Z3249,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1187,Z3893,Z1187,Z1187⟩,(R Z1976 u118 118),Z2482⟩,⟨⟨(R u80 Z603 80),Z3417,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u89 Z1381 89),(R u105 Z2106 105),(R u49 Z2687 49)⟩⟩,⟨⟨⟨Z191,(R u116 Z2883 116),Z191,Z191⟩,⟨Z896,Z3639,Z896,Z896⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),Z2269⟩,⟨⟨Z302,(R Z3131 u57 57),Z302,Z302⟩,⟨Z1056,Z3778,Z1056,Z1056⟩,Z1874,Z2385⟩,⟨⟨(R Z482 u9 9),Z3298,(R Z482 u9 9),(R Z482 u9 9)⟩,Z1243,Z2004,(R Z2548 u52 52)⟩,⟨⟨Z646,Z3446,Z646,Z646⟩,(R u32 Z1411 32),(R u105 Z2148 105),Z2737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2746,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z658,Z3462,Z658,Z658⟩,Z1428,(R u105 Z2153 105)⟩,⟨⟨(R u1 Z199 1),Z2957,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z905 u17 17),Z3651,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1732,Z2276⟩,⟨⟨Z307,Z3140,Z307,Z307⟩,⟨Z1071,Z3820,Z1071,Z1071⟩,Z1891,Z2390⟩,⟨⟨Z498,(R Z3312 u96 96),Z498,Z498⟩,(R Z1253 u96 96),Z2014,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u80 Z701 80),Z3512,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u89 Z1485 89),(R u105 Z2199 105)⟩,⟨⟨(R u65 Z238 65),(R Z2997 u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z944,Z3683,Z944,Z944⟩,Z1771,(R u105 Z2313 105)⟩,⟨⟨Z333,Z3185,Z333,Z333⟩,⟨Z1122,Z3849,Z1122,Z1122⟩,Z1930,Z2415⟩,⟨⟨Z522,Z3330,Z522,Z522⟩,(R u25 Z1296 25),Z2060,(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z749 u16 16),Z3557,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u30 Z1517 30),Z2234⟩,⟨⟨Z266,(R Z3047 u121 121),Z266,Z266⟩,⟨(R Z988 u81 81),Z3733,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1814 u97 97),Z2343⟩,⟨⟨(R (R (R Z374 u4 4) u16 16) u24 24),(R Z3235 u64 64),(R (R (R Z374 u4 4) u16 16) u24 24),(R (R (R Z374 u4 4) u16 16) u24 24)⟩,⟨(R Z1171 u24 24),Z3870,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1955,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z569,Z3388,Z569,Z569⟩,(R u25 Z1353 25),Z2076,(R u116 Z2673 116)⟩⟩,⟨⟨⟨Z178,Z2839,Z178,Z178⟩,⟨(R u80 Z816 80),Z3612,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1579,Z2258⟩,⟨⟨Z289,Z3090,Z289,Z289⟩,⟨Z1027,Z3761,Z1027,Z1027⟩,Z1851,Z2370⟩,⟨⟨(R u80 Z399 80),Z3258,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1198,Z3902,Z1198,Z1198⟩,Z1993,(R u113 Z2506 113)⟩,⟨⟨Z618,Z3425,Z618,Z618⟩,(R u32 Z1400 32),(R u41 Z2121 41),(R u49 Z2698 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2750,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z671,Z3467,Z671,Z671⟩,Z1435,(R u41 Z2172 41)⟩,⟨⟨(R u1 Z211 1),(R Z2968 u57 57),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z922,Z3656,Z922,Z922⟩,Z1750,(R u41 Z2283 41)⟩,⟨⟨Z314,Z3147,Z314,Z314⟩,⟨Z1083,Z3825,Z1083,Z1083⟩,Z1899,Z2397⟩,⟨⟨Z502,Z3317,Z502,Z502⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2018,(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2801,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z724,Z3521,Z724,Z724⟩,(R u89 Z1492 89),(R u105 Z2209 105)⟩,⟨⟨Z249,Z3006,Z249,Z249⟩,⟨Z955,Z3697,Z955,Z955⟩,(R Z1789 u33 33),(R u105 Z2320 105)⟩,⟨⟨Z340,(R Z3207 u94 94),Z340,Z340⟩,⟨(R (R Z1143 u94 94) u118 118),Z3855,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1941,Z2422⟩,⟨⟨(R Z536 u9 9),Z3335,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u89 Z1317 89),Z2064,(R u116 Z2661 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2822,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u80 Z755 80),Z3575,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u32 Z1556 32),Z2238⟩,⟨⟨Z273,(R (R Z3073 u52 52) u64 64),Z273,Z273⟩,⟨(R (R (R Z1012 u4 4) u24 24) u52 52),Z3743,(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R (R Z1012 u4 4) u24 24) u52 52)⟩,Z1820,Z2349⟩,⟨⟨(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40),Z3239,(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40),(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40)⟩,⟨Z1176,Z3875,Z1176,Z1176⟩,Z1965,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z588 u16 16),Z3394,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u25 Z1357 25),Z2082,(R u116 Z2677 116)⟩⟩,⟨⟨⟨Z182,(R (R (R Z2863 u24 24) u40 40) u52 52),Z182,Z182⟩,⟨(R u80 Z825 80),Z3616,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1596,Z2262⟩,⟨⟨Z293,Z3105,Z293,Z293⟩,⟨(R u116 Z1033 116),Z3765,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u116 Z1856 116),Z2374⟩,⟨⟨Z471,Z3262,Z471,Z471⟩,⟨Z1230,Z3909,Z1230,Z1230⟩,Z1997,Z2522⟩,⟨⟨Z632,Z3434,Z632,Z632⟩,Z1404,(R u41 Z2125 41),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z679 30),Z3496,(R u30 Z679 30),(R u30 Z679 30)⟩,(R u30 (R u25 Z1448 25) 30),(R u41 Z2182 41)⟩,⟨⟨(R u65 Z221 65),Z2983,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z928,Z3666,Z928,Z928⟩,Z1755,(R u41 Z2293 41)⟩,⟨⟨Z319,Z3158,Z319,Z319⟩,⟨Z1095,Z3829,Z1095,Z1095⟩,Z1906,Z2401⟩,⟨⟨(R Z509 u73 73),Z3321,(R Z509 u73 73),(R Z509 u73 73)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2025,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z88,Z2805,Z88,Z88⟩,⟨Z741,Z3536,Z741,Z741⟩,(R u32 (R u30 Z1504 30) 32),Z2221⟩,⟨⟨Z257,(R Z3025 u57 57),Z257,Z257⟩,⟨Z968,Z3704,Z968,Z968⟩,Z1798,Z2331⟩,⟨⟨Z344,Z3211,Z344,Z344⟩,⟨(R (R Z1147 u94 94) u118 118),Z3861,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,(R Z1945 u40 40),Z2426⟩,⟨⟨Z546,Z3343,Z546,Z546⟩,(R u89 Z1324 89),Z2068,(R u116 Z2665 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z776,Z3587,Z776,Z776⟩,(R u32 Z1560 32),Z2242⟩,⟨⟨Z281,(R (R Z3077 u52 52) u64 64),Z281,Z281⟩,⟨Z1016,Z3749,Z1016,Z1016⟩,(R (R Z1842 u4 4) u52 52),Z2359⟩,⟨⟨(R u80 Z384 80),Z3244,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1182,Z3884,Z1182,Z1182⟩,(R Z1973 u118 118),(R u80 Z2476 80)⟩,⟨⟨(R u80 Z592 80),Z3412,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u89 Z1378 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2681⟩⟩,⟨⟨⟨Z186,(R u116 Z2871 116),Z186,Z186⟩,⟨Z883,Z3620,Z883,Z883⟩,(R Z1600 u96 96),Z2266⟩,⟨⟨Z298,Z3119,Z298,Z298⟩,⟨Z1044,Z3773,Z1044,Z1044⟩,Z1866,Z2378⟩,⟨⟨Z477,Z3293,Z477,Z477⟩,⟨Z1237,Z3915,Z1237,Z1237⟩,(R Z2001 u40 40),(R u49 Z2530 49)⟩,⟨⟨(R Z639 u9 9),Z3441,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1408,(R u105 Z2144 105),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2790,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z690 30),Z3505,(R u30 Z690 30),(R u30 Z690 30)⟩,(R u25 Z1459 25),(R u41 Z2186 41)⟩,⟨⟨(R u65 Z231 65),Z2989,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z936,Z3677,Z936,Z936⟩,(R Z1762 u97 97),(R u105 Z2303 105)⟩,⟨⟨Z329,(R u30 Z3176 30),Z329,Z329⟩,⟨(R u30 Z1112 30),Z3842,(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R Z1922 u97 97),Z2411⟩,⟨⟨Z518,Z3325,Z518,Z518⟩,(R u25 Z1291 25),Z2029,(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2813,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z745 u16 16),Z3542,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u32 (R u30 Z1513 30) 32),Z2230⟩,⟨⟨Z261,Z3035,Z261,Z261⟩,⟨Z980,Z3719,Z980,Z980⟩,Z1808,Z2339⟩,⟨⟨Z348,Z3231,Z348,Z348⟩,⟨Z1167,Z3866,Z1167,Z1167⟩,Z1949,Z2431⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,(R u25 Z1343 25),Z2072,(R u116 Z2669 116)⟩⟩,⟨⟨⟨Z174,Z2833,Z174,Z174⟩,⟨(R u80 Z808 80),Z3604,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1567,Z2254⟩,⟨⟨Z285,Z3082,Z285,Z285⟩,⟨(R u116 Z1022 116),Z3757,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u116 Z1847 116),Z2366⟩,⟨⟨(R u80 Z393 80),Z3250,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1190,Z3896,Z1190,Z1190⟩,Z1977,(R u49 Z2490 49)⟩,⟨⟨(R u80 Z604 80),Z3418,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u89 Z1382 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R u49 Z2688 49)⟩⟩,⟨⟨⟨Z192,(R u116 Z2884 116),Z192,Z192⟩,⟨Z897,Z3641,Z897,Z897⟩,Z1712,Z2270⟩,⟨⟨Z303,Z3133,Z303,Z303⟩,⟨Z1058,Z3782,Z1058,Z1058⟩,Z1875,Z2386⟩,⟨⟨(R Z483 u9 9),Z3301,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1246,Z2005,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z647,Z3447,Z647,Z647⟩,(R u32 Z1412 32),(R u105 Z2149 105),Z2738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2747,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z666 u73 73),Z3463,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1429,Z2169⟩,⟨⟨(R u1 Z200 1),Z2958,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z908 u17 17),Z3652,(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1736 u33 33),(R u41 Z2277 41)⟩,⟨⟨Z308,Z3141,Z308,Z308⟩,⟨Z1072,Z3821,Z1072,Z1072⟩,(R Z1894 u33 33),Z2391⟩,⟨⟨Z499,(R Z3313 u96 96),Z499,Z499⟩,(R u25 Z1256 25),Z2015,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u80 Z708 80),Z3514,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u89 Z1486 89),(R u105 Z2200 105)⟩,⟨⟨(R u65 Z239 65),Z2999,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z945,Z3684,Z945,Z945⟩,Z1772,(R u105 Z2314 105)⟩,⟨⟨Z334,Z3187,Z334,Z334⟩,⟨Z1124,Z3852,Z1124,Z1124⟩,Z1932,Z2416⟩,⟨⟨Z529,Z3331,Z529,Z529⟩,(R u25 Z1297 25),Z2061,(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2819,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u80 Z751 80),Z3559,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u30 Z1525 30),Z2235⟩,⟨⟨Z269,(R Z3049 u121 121),Z269,Z269⟩,⟨Z989,Z3735,Z989,Z989⟩,(R Z1815 u97 97),Z2344⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u40 40),(R Z3236 u64 64),(R (R (R Z375 u4 4) u16 16) u40 40),(R (R (R Z375 u4 4) u16 16) u40 40)⟩,⟨(R Z1172 u24 24),Z3871,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1957,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z581,Z3390,Z581,Z581⟩,(R u25 Z1354 25),Z2077,(R u116 Z2674 116)⟩⟩,⟨⟨⟨Z179,Z2840,Z179,Z179⟩,⟨(R u80 Z818 80),Z3613,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1593,Z2259⟩,⟨⟨Z290,(R u116 Z3092 116),Z290,Z290⟩,⟨(R u116 Z1028 116),Z3762,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u116 Z1852 116),Z2371⟩,⟨⟨Z402,Z3259,Z402,Z402⟩,⟨Z1199,Z3903,Z1199,Z1199⟩,Z1994,(R u113 Z2507 113)⟩,⟨⟨Z620,Z3427,Z620,Z620⟩,(R u32 Z1401 32),(R u41 Z2122 41),(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2751,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z676,Z3488,Z676,Z676⟩,Z1436,(R u41 Z2173 41)⟩,⟨⟨(R u1 Z212 1),(R Z2969 u57 57),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z925,Z3658,Z925,Z925⟩,Z1751,(R u41 Z2287 41)⟩,⟨⟨Z315,(R Z3154 u121 121),Z315,Z315⟩,⟨Z1084,Z3826,Z1084,Z1084⟩,Z1900,Z2398⟩,⟨⟨Z503,Z3318,Z503,Z503⟩,(R u89 Z1272 89),Z2019,(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2802,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z735,Z3522,Z735,Z735⟩,(R Z1497 u94 94),(R u105 Z2210 105)⟩,⟨⟨Z250,Z3007,Z250,Z250⟩,⟨(R Z960 u17 17),Z3699,(R Z960 u17 17),(R Z960 u17 17)⟩,(R Z1791 u33 33),(R u105 Z2321 105)⟩,⟨⟨Z341,(R (R Z3208 u94 94) u118 118),Z341,Z341⟩,⟨(R Z1144 u118 118),Z3856,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1942,Z2423⟩,⟨⟨(R Z538 u9 9),Z3337,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1318 89),Z2065,(R u116 Z2662 116)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u80 Z757 80),Z3581,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u32 Z1557 32),Z2239⟩,⟨⟨Z275,(R (R Z3074 u52 52) u64 64),Z275,Z275⟩,⟨(R (R Z1013 u4 4) u52 52),Z3745,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,(R (R Z1839 u40 40) u52 52),Z2354⟩,⟨⟨(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40),Z3240,(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40),(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40)⟩,⟨Z1177,Z3877,Z1177,Z1177⟩,Z1968,(R u80 Z2465 80)⟩,⟨⟨(R Z589 u4 4),Z3395,(R Z589 u4 4),(R Z589 u4 4)⟩,Z1366,(R u41 Z2085 41),(R u116 Z2678 116)⟩⟩,⟨⟨⟨Z183,(R (R (R Z2864 u24 24) u40 40) u64 64),Z183,Z183⟩,⟨(R (R u80 Z826 80) u96 96),Z3617,(R (R u80 Z826 80) u96 96),(R (R u80 Z826 80) u96 96)⟩,Z1597,Z2263⟩,⟨⟨Z294,Z3107,Z294,Z294⟩,⟨(R u116 Z1035 116),Z3767,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u116 Z1858 116),Z2375⟩,⟨⟨Z472,Z3263,Z472,Z472⟩,⟨Z1231,Z3910,Z1231,Z1231⟩,(R Z1998 u40 40),(R u49 Z2527 49)⟩,⟨⟨Z633,Z3436,Z633,Z633⟩,(R u32 Z1405 32),(R u41 Z2126 41),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z681 30),Z3498,(R u30 Z681 30),(R u30 Z681 30)⟩,(R u30 (R u25 Z1452 25) 30),(R u41 Z2183 41)⟩,⟨⟨(R u65 Z225 65),Z2984,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z932 u81 81),Z3668,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1756,(R u41 Z2294 41)⟩,⟨⟨Z320,(R u30 Z3165 30),Z320,Z320⟩,⟨(R u30 Z1100 30),Z3830,(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z1907,Z2402⟩,⟨⟨(R Z510 u73 73),Z3322,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1288,Z2026,(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2806,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z742,Z3538,Z742,Z742⟩,(R u30 Z1509 30),Z2223⟩,⟨⟨Z258,Z3030,Z258,Z258⟩,⟨Z969,Z3706,Z969,Z969⟩,Z1799,Z2332⟩,⟨⟨Z345,Z3224,Z345,Z345⟩,⟨Z1148,Z3862,Z1148,Z1148⟩,(R Z1946 u40 40),Z2427⟩,⟨⟨Z547,Z3361,Z547,Z547⟩,(R Z1340 u94 94),Z2069,(R u116 Z2666 116)⟩⟩,⟨⟨⟨Z139,Z2830,Z139,Z139⟩,⟨(R u80 Z804 80),Z3598,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u32 Z1561 32),Z2243⟩,⟨⟨Z282,(R (R Z3078 u52 52) u64 64),Z282,Z282⟩,⟨Z1017,Z3753,Z1017,Z1017⟩,(R (R (R Z1843 u4 4) u40 40) u52 52),Z2363⟩,⟨⟨(R u80 Z387 80),Z3246,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1185,Z3885,Z1185,Z1185⟩,(R Z1974 u118 118),(R u80 Z2480 80)⟩,⟨⟨(R u80 Z597 80),Z3413,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u89 Z1379 89),(R u105 Z2101 105),(R u49 Z2682 49)⟩⟩,⟨⟨⟨Z187,(R u116 Z2872 116),Z187,Z187⟩,⟨Z894,Z3632,Z894,Z894⟩,(R Z1602 u96 96),Z2267⟩,⟨⟨Z299,(R Z3127 u57 57),Z299,Z299⟩,⟨Z1045,Z3774,Z1045,Z1045⟩,Z1871,Z2382⟩,⟨⟨(R Z480 u9 9),Z3295,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1239,Z3916,Z1239,Z1239⟩,(R Z2002 u40 40),(R u49 Z2531 49)⟩,⟨⟨(R Z643 u9 9),Z3443,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1409,(R u105 Z2145 105),(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),Z2791,(R Z61 u4 4),(R Z61 u4 4)⟩,⟨(R u30 Z691 30),Z3506,(R u30 Z691 30),(R u30 Z691 30)⟩,(R u25 Z1464 25),Z2195⟩,⟨⟨(R u65 Z232 65),Z2990,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z941,Z3679,Z941,Z941⟩,(R Z1763 u97 97),(R u105 Z2307 105)⟩,⟨⟨Z330,(R u30 Z3177 30),Z330,Z330⟩,⟨(R u30 Z1113 30),Z3843,(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R Z1923 u97 97),Z2412⟩,⟨⟨Z519,Z3326,Z519,Z519⟩,(R u30 (R u25 Z1293 25) 30),Z2057,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2815,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z746 u16 16),Z3543,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u32 (R u30 Z1514 30) 32),Z2231⟩,⟨⟨Z262,Z3042,Z262,Z262⟩,⟨Z981,Z3726,Z981,Z981⟩,Z1809,Z2340⟩,⟨⟨Z350,(R Z3232 u64 64),Z350,Z350⟩,⟨Z1168,Z3867,Z1168,Z1168⟩,(R Z1950 u40 40),Z2435⟩,⟨⟨(R Z564 u73 73),Z3375,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1344 25),Z2073,(R u116 Z2670 116)⟩⟩,⟨⟨⟨Z175,Z2834,Z175,Z175⟩,⟨(R u80 Z810 80),Z3608,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1568,Z2255⟩,⟨⟨Z286,(R u116 Z3086 116),Z286,Z286⟩,⟨(R u116 Z1024 116),Z3758,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1848,Z2367⟩,⟨⟨(R u80 Z394 80),Z3251,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1195,Z3897,Z1195,Z1195⟩,Z1989,(R u49 Z2491 49)⟩,⟨⟨(R u80 Z608 80),Z3420,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1392,Z2117,(R u49 Z2692 49)⟩⟩,⟨⟨⟨Z193,(R u116 Z2885 116),Z193,Z193⟩,⟨Z898,Z3644,Z898,Z898⟩,Z1723,Z2272⟩,⟨⟨Z304,Z3134,Z304,Z304⟩,⟨(R Z1064 u17 17),Z3810,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1879,Z2387⟩,⟨⟨(R Z484 u9 9),Z3302,(R Z484 u9 9),(R Z484 u9 9)⟩,(R Z1248 u96 96),Z2006,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z648,Z3449,Z648,Z648⟩,(R u32 Z1413 32),(R u105 Z2150 105),Z2742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
