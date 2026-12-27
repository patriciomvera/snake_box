import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s697827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523735143) (lf 57349) (lf 57349)) (node (lf 972878684850667668) (lf 3408169) (lf 972878684850667668) (lf 972878684850667668)) (lf 136902151184537) (lf 16577716439)) (node (node (lf 40133852274697) (lf 140204444672183) (lf 40133852274697) (lf 40133852274697)) (node (lf 855771350710796430) (lf 3359055) (lf 855771350710796430) (lf 855771350710796430)) (lf 140200551866543) (lf 9224371956933029609626)) (node (node (lf 86321394720907) (lf 140754468946164) (lf 86321394720907) (lf 86321394720907)) (node (lf 129204361715851) (lf 3309941) (lf 129204361715851) (lf 129204361715851)) (lf 1477229061188648968) (lf 1144037465621479638)) (node (node (lf 936845489248239752) (lf 3227907) (lf 936845489248239752) (lf 936845489248239752)) (lf 7852171285) (lf 1504262754990112782) (lf 16175128745))) (node (node (node (lf 4630683653) (lf 1144045712696983726) (lf 4630683653) (lf 4630683653)) (node (lf 102814874558603) (lf 3195187) (lf 102814874558603) (lf 102814874558603)) (lf 16845856923) (lf 66526426865737)) (node (node (lf 110511187370117) (lf 1693419988264353848) (lf 110511187370117) (lf 110511187370117)) (node (lf 125355601207428) (lf 3277145) (lf 125355601207428) (lf 125355601207428)) (lf 106115624272048) (lf 105181121517887267174711324)) (node (node (lf 17043571204103) (lf 14093884496544365527102) (lf 17043571204103) (lf 17043571204103)) (node (lf 34637770743823) (lf 3195259) (lf 34637770743823) (lf 34637770743823)) (lf 7181279307) (lf 141302345490649)) (node (node (lf 99516339626117) (lf 3383707) (lf 99516339626117) (lf 99516339626117)) (lf 7986405415) (lf 1080987069898653840) (lf 1080990369708572840))) (node (node (node (lf 2617319431) (lf 141303419117745) (lf 2617319431) (lf 2617319431)) (node (lf 86322065875085) (lf 3375425) (lf 86322065875085) (lf 86322065875085)) (lf 1024029) (lf 136904298930389)) (node (node (lf 2885804043) (lf 2056315) (lf 2885804043) (lf 2885804043)) (node (lf 1035927981128999046) (lf 3473761) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 11953940565911115702276) (lf 139103053652125)) (node (node (lf 87420906365063) (lf 9445881521099197104318) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781442908838841073806) (lf 1245208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 51132458688581) (lf 1925349)) (node (node (lf 118208171548823) (lf 3293461) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558553) (lf 6241820693) (lf 16846250187))) (node (node (node (lf 13356032135) (lf 139104664330421) (lf 13356032135) (lf 13356032135)) (node (lf 52231030431759) (lf 3375433) (lf 52231030431759) (lf 52231030431759)) (lf 69823216672815) (lf 6376087627)) (node (node (lf 7453250302387237781643) (lf 140204578791643) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879653541) (lf 3359083) (lf 11879653541) (lf 11879653541)) (lf 6912925767) (lf 69825498701855)) (node (node (lf 149534722342920) (lf 141304224686305) (lf 149534722342920) (lf 149534722342920)) (lf 1080961229026295952) (lf 936861435992506508) (lf 1892455)) (node (node (lf 10330428896601853558792) (lf 3375389) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 94300641436780481776877592) (lf 1761367) (lf 8389501029)))) (node (node (node (node (lf 1106053) (lf 110621361578709332567834670) (lf 1106053) (lf 1106053)) (node (lf 1269787) (lf 3522857) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 16577650839)) (node (node (lf 79791760533807327459983364) (lf 1144050661371723958) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 999903581552427150) (lf 3490127) (lf 999903581552427150) (lf 999903581552427150)) (lf 140200551833759) (lf 53332555816989)) (node (node (lf 112709673787525) (lf 140754468896988) (lf 112709673787525) (lf 112709673787525)) (node (lf 128655344099466) (lf 3252619) (lf 128655344099466) (lf 128655344099466)) (lf 13490512009) (lf 1144036915530088606)) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (lf 16443154597) (lf 132505178579145) (lf 16712081637))) (node (node (node (lf 10000343173) (lf 202317723713644) (lf 10000343173) (lf 10000343173)) (node (lf 120407194820747) (lf 3326259) (lf 120407194820747) (lf 120407194820747)) (lf 8389140539) (lf 53332287234073)) (node (node (lf 110512261177481) (lf 136905775554745) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841275035655) (lf 3391835) (lf 25841275035655) (lf 25841275035655)) (lf 140750441873584) (lf 139103053766861)) (node (node (lf 2080514063) (lf 141304358953151) (lf 2080514063) (lf 2080514063)) (node (lf 11142112669538808283150) (lf 3309947) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 7181393995) (lf 141302345474257)) (node (node (lf 954862087519248516) (lf 3391755) (lf 954862087519248516) (lf 954862087519248516)) (lf 12416639143) (lf 185823505596500) (lf 7315742795))) (node (node (node (lf 2617434119) (lf 68727597867093) (lf 2617434119) (lf 2617434119)) (node (lf 86321998758028) (lf 3506497) (lf 86321998758028) (lf 86321998758028)) (lf 35738356244511) (lf 136903762026649)) (node (node (lf 5033517067) (lf 68727732002907) (lf 5033517067) (lf 5033517067)) (node (lf 31338833158153) (lf 3162467) (lf 31338833158153) (lf 31338833158153)) (lf 117111478853765) (lf 9298167940976811278492)) (node (node (lf 96217938911367) (lf 141304359002353) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783081) (lf 1425454) (lf 106114751783081) (lf 106114751783081)) (lf 59929625468997) (lf 7852630117)) (node (node (lf 100615985488007) (lf 3277079) (lf 100615985488007) (lf 100615985488007)) (lf 66524279136281) (lf 102762974726248130400518164) (lf 68727060930667))) (node (node (node (lf 22541129293831) (lf 2023543) (lf 22541129293831) (lf 22541129293831)) (node (lf 10551960982613777399822) (lf 3490121) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 96114251527134608856891422) (lf 8255135771)) (node (node (lf 42332338626571) (lf 1144052860663316666) (lf 42332338626571) (lf 42332338626571)) (node (lf 6789194545579406164104) (lf 3244399) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 126458200129735) (lf 8523604055)) (node (node (lf 97316511015049) (lf 141303956250817) (lf 97316511015049) (lf 97316511015049)) (lf 168229171806260) (lf 6375956551) (lf 7986798663)) (node (node (lf 10330573028832560988168) (lf 3408159) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 136902151184567) (lf 6376054855) (lf 69826572574827)))) (node (node (node (node (lf 1089541) (lf 132507192058031) (lf 1089541) (lf 1089541)) (node (lf 50029859659787) (lf 3522861) (lf 50029859659787) (lf 50029859659787)) (lf 3959775259) (lf 66526963769431)) (node (node (lf 110510650499207) (lf 66528440393817) (lf 110510650499207) (lf 110510650499207)) (node (lf 6778331173) (lf 3227987) (lf 6778331173) (lf 6778331173)) (lf 9371806279240076607646) (lf 68725987057749)) (node (node (lf 918813498284261508) (lf 69827243663423) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 303117) (lf 3375481) (lf 303117) (lf 303117)) (lf 119310502109321) (lf 1585320401457348696)) (node (node (lf 10182981059645284720644) (lf 3391749) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 4228325431) (lf 132505178579089) (lf 16711983273))) (node (node (node (lf 11074117765) (lf 17248952559) (lf 11074117765) (lf 11074117765)) (node (lf 981886983952621706) (lf 3178809) (lf 981886983952621706) (lf 981886983952621706)) (lf 532533) (lf 103972048106303450790821912)) (node (node (lf 7379454317793767399558) (lf 141303956283609) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 56627600613383) (lf 3244381) (lf 56627600613383) (lf 56627600613383)) (lf 42336097181701) (lf 139103322218709)) (node (node (lf 3154239499) (lf 140204578824415) (lf 3154239499) (lf 3154239499)) (node (lf 11142328850567594819598) (lf 3359103) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 12175328519691929477130) (lf 1153045214564942040)) (node (node (lf 47830836387863) (lf 3408145) (lf 47830836387863) (lf 47830836387863)) (lf 12819292311) (lf 14631485652) (lf 7449960491))) (node (node (node (lf 9597689991) (lf 13724936103172250435636) (lf 9597689991) (lf 9597689991)) (node (lf 120956816359564) (lf 3195205) (lf 120956816359564) (lf 120956816359564)) (lf 69823350956087) (lf 136903761928345)) (node (node (lf 11476770955) (lf 13946297033705294348346) (lf 11476770955) (lf 11476770955)) (node (lf 1333096278779019272) (lf 3309923) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 1026937276696404100) (lf 6510338139)) (node (node (lf 783713206245908614) (lf 141304358969569) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132504104607919) (lf 1835104) (lf 132504104607919) (lf 132504104607919)) (lf 12249124504285601153036) (lf 7852564517)) (node (node (lf 963870386419851398) (lf 3473689) (lf 963870386419851398) (lf 963870386419851398)) (lf 31339638497305) (lf 14564368533) (lf 7315742797))) (node (node (node (lf 40134925950983) (lf 66528440279127) (lf 40134925950983) (lf 40134925950983)) (node (lf 105014032031895) (lf 3260747) (lf 105014032031895) (lf 105014032031895)) (lf 140200686117051) (lf 16846135515)) (node (node (lf 15944059559941) (lf 8389615733) (lf 15944059559941) (lf 15944059559941)) (node (lf 7181033515) (lf 3441009) (lf 7181033515) (lf 7181033515)) (lf 40136939708425) (lf 105785658228184424664186910)) (node (node (lf 114908697043081) (lf 9482770506747171700928) (lf 114908697043081) (lf 114908697043081)) (lf 12483739828) (lf 7449698319) (lf 2023655)) (node (node (lf 119307280507029) (lf 3522847) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703145) (lf 5839052823) (lf 7584211047)))) (node (node (node (node (lf 4630585349) (lf 1144046262788374758) (lf 4630585349) (lf 4630585349)) (node (lf 10404369013426366930954) (lf 3457327) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 12819325083) (lf 66526426882073)) (node (node (lf 84122371432581) (lf 1693419988264583256) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528894275589) (lf 3391829) (lf 55528894275589) (lf 55528894275589)) (lf 106115691389105) (lf 68725987057693)) (node (node (lf 1171471) (lf 69826438225983) (lf 1171471) (lf 1171471)) (node (lf 1351139264657915916) (lf 3506553) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 14564270217) (lf 193520556802136)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (lf 4228309031) (lf 132506252353681) (lf 16174882985))) (node (node (node (lf 7231862348606289805445) (lf 132507191877809) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6241361947) (lf 3244349) (lf 6241361947) (lf 6241361947)) (lf 1024065) (lf 136903762043081)) (node (node (lf 1812045835) (lf 17249018073) (lf 1812045835) (lf 1812045835)) (node (lf 100617059377319) (lf 3318163) (lf 100617059377319) (lf 100617059377319)) (lf 46734412128261) (lf 139103322218653)) (node (node (lf 3154370575) (lf 140203773386943) (lf 3154370575) (lf 3154370575)) (node (lf 131403519221903) (lf 3473791) (lf 131403519221903) (lf 131403519221903)) (lf 119860459298954) (lf 843877)) (node (node (lf 10256777044238889312262) (lf 3522833) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 16577388695) (lf 7852466261) (lf 109412288176133265261412394))) (node (node (node (lf 11208351879) (lf 139104933028021) (lf 11208351879) (lf 11208351879)) (node (lf 34636696870927) (lf 3211591) (lf 34636696870927) (lf 34636696870927)) (lf 34638576082975) (lf 6376104027)) (node (node (lf 13624270987) (lf 140204713140411) (lf 13624270987) (lf 13624270987)) (node (lf 11879653543) (lf 3424613) (lf 11879653543) (lf 11879653543)) (lf 6912811079) (lf 69825498701911)) (node (node (lf 1224988445433233416) (lf 141304358772929) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 132503030800529) (lf 2080894) (lf 132503030800529) (lf 132503030800529)) (lf 121509793849485) (lf 1876165)) (node (node (lf 31337759301641) (lf 3244315) (lf 31337759301641) (lf 31337759301641)) (lf 66524816023593) (lf 16443416773) (lf 68727060930637))) (node (node (node (lf 22541666164741) (lf 13798732086666477748310) (lf 22541666164741) (lf 22541666164741)) (node (lf 105014031999119) (lf 3391821) (lf 105014031999119) (lf 105014031999119)) (lf 106115691307167) (lf 14967070875)) (node (node (lf 42333143965709) (lf 8389566557) (lf 42333143965709) (lf 42333143965709)) (node (lf 58827026554891) (lf 3539313) (lf 58827026554891) (lf 58827026554891)) (lf 12101460469257547055112) (lf 123710025162911)) (node (node (lf 936828446616682632) (lf 3162371) (lf 936828446616682632) (lf 936828446616682632)) (lf 434197) (lf 7449862159) (lf 16040911015)) (node (node (lf 119307280490633) (lf 3260711) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280873) (lf 14564384967) (lf 7584210991))))) (node (node (node (node (node (lf 90117) (lf 69826438291503) (lf 90117) (lf 90117)) (node (lf 7969822186296669536392) (lf 3424553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 14967038103)) (node (node (lf 40134926016521) (lf 140204310323415) (lf 40134926016521) (lf 40134926016521)) (node (lf 999886538786652302) (lf 3408207) (lf 999886538786652302) (lf 999886538786652302)) (lf 140200551866527) (lf 1810525)) (node (node (lf 112709673787531) (lf 1153060609606975708) (lf 112709673787531) (lf 112709673787531)) (node (lf 102266259726474) (lf 3342709) (lf 102266259726474) (lf 102266259726474)) (lf 13490512069) (lf 1008928926708973726)) (node (node (lf 1220629) (lf 3260675) (lf 1220629) (lf 1220629)) (lf 12416622741) (lf 1504262754990080014) (lf 16711999689))) (node (node (node (lf 4630814725) (lf 1974385) (lf 4630814725) (lf 4630814725)) (node (lf 120407060603019) (lf 3227955) (lf 120407060603019) (lf 120407060603019)) (lf 1126004372998013082) (lf 48933972287513)) (node (node (lf 110512261111941) (lf 1693419988130136120) (lf 110512261111941) (lf 110512261111941)) (node (lf 125356406513796) (lf 3293529) (lf 125356406513796) (lf 125356406513796)) (lf 1153027620231119024) (lf 123709890977997)) (node (node (lf 25839664226311) (lf 14093884494345342271550) (lf 25839664226311) (lf 25839664226311)) (node (lf 61027123585067) (lf 3219847) (lf 61027123585067) (lf 61027123585067)) (lf 5167996939) (lf 141302345490641)) (node (node (lf 117108525670533) (lf 3178761) (lf 117108525670533) (lf 117108525670533)) (lf 7986405399) (lf 712789) (lf 1117019166727536808))) (node (node (node (lf 4764803079) (lf 1153054011731607728) (lf 4764803079) (lf 4764803079)) (node (lf 121506572230805) (lf 3408193) (lf 121506572230805) (lf 121506572230805)) (lf 11658900736126495391772) (lf 123709622493337)) (node (node (lf 5033287691) (lf 69827377979499) (lf 5033287691) (lf 5033287691)) (node (lf 1035927981531652230) (lf 3490145) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 117111747322053) (lf 9298167940976811344076)) (node (node (lf 96216999387271) (lf 9445881518900173848766) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651726) (lf 1277980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 59928551710789) (lf 1925351)) (node (node (lf 100615582834823) (lf 3326229) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023607) (lf 7852433477) (lf 16846250155))) (node (node (node (lf 7305658333200028598407) (lf 1135043461982748884) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10551816850382935736334) (lf 3408201) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 69823216672799) (lf 6376087579)) (node (node (lf 1155085) (lf 140204578791611) (lf 1155085) (lf 1155085)) (node (lf 12416589993) (lf 3391851) (lf 12416589993) (lf 12416589993)) (lf 6912794631) (lf 8523604059)) (node (node (lf 149534722326536) (lf 141304224686273) (lf 149534722326536) (lf 149534722326536)) (lf 450613) (lf 990906280989769868) (lf 7986864231)) (node (node (lf 10330573011789929414664) (lf 3391773) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 94300641405253634983526424) (lf 5973401671) (lf 7315693645)))) (node (node (node (node (lf 1138821) (lf 140203907735787) (lf 1138821) (lf 1138821)) (node (lf 17044376608779) (lf 3244331) (lf 17044376608779) (lf 17044376608779)) (lf 516155) (lf 9076798002144061472918)) (node (node (lf 79791760605869319544422404) (lf 1117028512710705334) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351717) (lf 3539279) (lf 1351717) (lf 1351717)) (lf 140200551768223) (lf 68725718605901)) (node (node (lf 112710479126669) (lf 2089087) (lf 112710479126669) (lf 112710479126669)) (node (lf 352293) (lf 3277175) (lf 352293) (lf 352293)) (lf 14027399365) (lf 1843297)) (node (node (lf 46730922074117) (lf 3326211) (lf 46730922074117) (lf 46730922074117)) (lf 16443154581) (lf 114912724066449) (lf 16175112393))) (node (node (node (lf 11074084997) (lf 202317723713644) (lf 11074084997) (lf 11074084997)) (node (lf 120409073901723) (lf 3424567) (lf 120409073901723) (lf 120409073901723)) (lf 483357) (lf 66526963769369)) (node (node (lf 110512261243017) (lf 141303956299993) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003282983) (lf 3490139) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 121510733389981)) (node (node (lf 3154255887) (lf 141304358887647) (lf 3154255887) (lf 3154255887)) (node (lf 11142328850567594852390) (lf 3342715) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 6107521035) (lf 141302345441489)) (node (node (lf 1237015) (lf 3522827) (lf 1237015) (lf 1237015)) (lf 12416639127) (lf 1761493) (lf 7315742763))) (node (node (node (lf 4764917767) (lf 68727597867061) (lf 4764917767) (lf 4764917767)) (node (lf 990878240020267148) (lf 3522881) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823350956091) (lf 136904298930377)) (node (node (lf 80396297311661228071944203) (lf 69827243630683) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10920724715757726105608) (lf 3195235) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 117111747289221) (lf 9298154428528259072156)) (node (node (lf 711647915559436422) (lf 141304359002337) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318524493969) (lf 1572928) (lf 97318524493969) (lf 97318524493969)) (lf 12249124504285601153092) (lf 7315693637)) (node (node (lf 118208171532423) (lf 3293463) (lf 118208171532423) (lf 118208171532423)) (lf 35737953542185) (lf 14832836821) (lf 62129722712141))) (node (node (node (lf 40133315338247) (lf 69827109511271) (lf 40133315338247) (lf 40133315338247)) (node (lf 10551960982613777367054) (lf 3539273) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 96114251522628260181950494) (lf 104576584825608357357895706)) (node (node (lf 1946263563) (lf 1135045110511911098) (lf 1946263563) (lf 1946263563)) (node (lf 1400875) (lf 3285391) (lf 1400875) (lf 1400875)) (lf 126458200121478) (lf 6376054815)) (node (node (lf 114908697059465) (lf 141303956119745) (lf 114908697059465) (lf 114908697059465)) (lf 1499317) (lf 5033746447) (lf 7986798631)) (node (node (lf 10330573028832560971784) (lf 3440927) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 101717107875993) (lf 7986733143) (lf 7584211051)))) (node (node (node (node (lf 872488965) (lf 140203907735727) (lf 872488965) (lf 872488965)) (node (lf 50031738740763) (lf 3359023) (lf 50031738740763) (lf 50031738740763)) (lf 8254873643) (lf 53332287348761)) (node (node (lf 92919001325703) (lf 66528440393785) (lf 92919001325703) (lf 92919001325703)) (node (lf 55528894308389) (lf 3277139) (lf 55528894308389) (lf 55528894308389)) (lf 1581121) (lf 53332555767837)) (node (node (lf 918820095555379338) (lf 69826975227999) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 892965) (lf 3424633) (lf 892965) (lf 892965)) (lf 13490495625) (lf 1585320401457348696)) (node (node (lf 10182981059645553156100) (lf 3424517) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 3825655847) (lf 132506252353737) (lf 15369576617))) (node (node (node (lf 13221601413) (lf 16175194321) (lf 13221601413) (lf 13221601413)) (node (lf 1286173) (lf 3211577) (lf 1286173) (lf 1286173)) (lf 4362510365) (lf 123709622509769)) (node (node (lf 7379454317793767399556) (lf 16712114393) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 56628003266567) (lf 3277149) (lf 56628003266567) (lf 56628003266567)) (lf 46734143692805) (lf 123709890928797)) (node (node (lf 25840603750407) (lf 140204578824383) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524510351) (lf 3383707) (lf 97318524510351) (lf 97318524510351)) (lf 129207314784459) (lf 1153045214564942032)) (node (node (lf 30238650327047) (lf 3440913) (lf 30238650327047) (lf 30238650327047)) (lf 16577454263) (lf 1744981) (lf 8255266891))) (node (node (node (lf 10134560903) (lf 13724936101521842143284) (lf 10134560903) (lf 10134560903)) (node (lf 1302559) (lf 3260741) (lf 1302559) (lf 1302559)) (lf 35738356146207) (lf 9150593986187843240136)) (node (node (lf 13624254603) (lf 13946306040904549089338) (lf 13624254603) (lf 13624254603)) (node (lf 1333096278779002888) (lf 3342691) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 1026937276964839556) (lf 69825498701915)) (node (node (lf 783713206178758790) (lf 141304358969537) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132503030849681) (lf 1966192) (lf 132503030849681) (lf 132503030849681)) (lf 100344827939107644646129676) (lf 6778560549)) (node (node (lf 1253401) (lf 3490073) (lf 1253401) (lf 1253401)) (lf 66524279119913) (lf 14832804037) (lf 68727060930661))) (node (node (node (lf 13745036271621) (lf 66528440148023) (lf 13745036271621) (lf 13745036271621)) (node (lf 122606218076311) (lf 3293515) (lf 122606218076311) (lf 122606218076311)) (lf 106115691372719) (lf 14832853147)) (node (node (lf 1140957189) (lf 8389615725) (lf 1140957189) (lf 1140957189)) (node (lf 7181000715) (lf 3457393) (lf 7181000715) (lf 7181000715)) (lf 48933166964745) (lf 140202833862875)) (node (node (lf 114910844559501) (lf 9482770506747171569856) (lf 114910844559501) (lf 114910844559501)) (lf 1482805) (lf 7449862215) (lf 1892551)) (node (node (lf 101715094462601) (lf 3162407) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703129) (lf 7986667543) (lf 62129856897071)))) (node (node (node (node (lf 1409392645) (lf 1080995317913796782) (lf 1409392645) (lf 1409392645)) (node (lf 87421711769739) (lf 3506479) (lf 87421711769739) (lf 87421711769739)) (lf 16845889723) (lf 53332287332425)) (node (node (lf 92918464454789) (lf 1693419988264583224) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517145063557) (lf 3473749) (lf 99517145063557) (lf 99517145063557)) (lf 141300197744825) (lf 68725718556749)) (node (node (lf 17043571204107) (lf 14093884496544902529118) (lf 17043571204107) (lf 17043571204107)) (node (lf 1433647) (lf 3539321) (lf 1433647) (lf 1433647)) (lf 7969930299079227113608) (lf 123710025212113)) (node (node (lf 99516071190661) (lf 3522821) (lf 99516071190661) (lf 99516071190661)) (lf 4228309015) (lf 1080987069898653896) (lf 16711753897))) (node (node (node (lf 1105927) (lf 17248952529) (lf 1105927) (lf 1105927)) (node (lf 6241361941) (lf 3211583) (lf 6241361941) (lf 6241361941)) (lf 8389140509) (lf 119311441666201)) (node (node (lf 2885787659) (lf 17249018041) (lf 2885787659) (lf 2885787659)) (node (lf 96218610196615) (lf 3375457) (lf 96218610196615) (lf 96218610196615)) (lf 55530505150469) (lf 139103053717709)) (node (node (lf 81604190059559036492267526) (lf 9445881521099734106334) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 3506559) (lf 131404458745999) (lf 131404458745999)) (lf 128656552321162) (lf 876645)) (node (node (lf 10256777044239291965446) (lf 3178773) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 9076653869361651826838) (lf 5973385237) (lf 16846282987))) (node (node (node (lf 13355835527) (lf 136905641074869) (lf 13355835527) (lf 13355835527)) (node (lf 52231030431771) (lf 3260743) (lf 52231030431771) (lf 52231030431771)) (lf 69823216705583) (lf 6241869899)) (node (node (lf 11476885643) (lf 139105067163867) (lf 11476885643) (lf 11476885643)) (node (lf 12416524455) (lf 3457381) (lf 12416524455) (lf 12416524455)) (lf 4899528711) (lf 53332690001951)) (node (node (lf 1224988445433233416) (lf 141304224751857) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 132504104607889) (lf 121510062301325) (lf 1876133)) (node (node (lf 48932092846103) (lf 3277083) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023577) (lf 14295802005) (lf 8389533805))) (node (node (node (lf 40133852209157) (lf 13798705064517816729654) (lf 40133852209157) (lf 40133852209157)) (node (lf 122606218043535) (lf 3440973) (lf 122606218043535) (lf 122606218043535)) (lf 140200686117039) (lf 16846119115)) (node (node (lf 5167521805) (lf 14020088513050675347548) (lf 5167521805) (lf 5167521805)) (node (lf 10994736881380318601226) (lf 3178869) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1477220814650114056) (lf 140202833862815)) (node (node (lf 7674638247921714299016) (lf 3187075) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 958517) (lf 1504262754990112838) (lf 16577781927)) (node (node (lf 119309428007061) (lf 3309863) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 16577667287) (lf 8523735147))))) (node (node (node (node (node (lf 90119) (lf 7449927727) (lf 90119) (lf 90119)) (node (lf 972878684850667656) (lf 3457321) (lf 972878684850667656) (lf 972878684850667656)) (lf 9150449853405433594024) (lf 16577650887)) (node (node (lf 40134926082057) (lf 140204310192311) (lf 40134926082057) (lf 40134926082057)) (node (lf 999903581552459926) (lf 3440975) (lf 999903581552459926) (lf 999903581552459926)) (lf 105015642808479) (lf 53332555817037)) (node (node (lf 112710479093899) (lf 140754468946140) (lf 112710479093899) (lf 112710479093899)) (node (lf 128655344124075) (lf 3211639) (lf 128655344124075) (lf 128655344124075)) (lf 14027399367) (lf 1144037465621479582)) (node (node (lf 15944596496389) (lf 3285391) (lf 15944596496389) (lf 15944596496389)) (lf 16443187381) (lf 12322920488879004368910) (lf 16711999657))) (node (node (node (lf 78582687194285503361908741) (lf 202317723713644) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 120409073885339) (lf 3277107) (lf 120409073885339) (lf 120409073885339)) (lf 532539) (lf 66526426865689)) (node (node (lf 92919001391241) (lf 16712130805) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368103) (lf 3342681) (lf 1368103) (lf 1368103)) (lf 140750441922744) (lf 139103322218715)) (node (node (lf 1140973575) (lf 115457101795695841518534718) (lf 1140973575) (lf 1140973575)) (node (lf 61027123585063) (lf 3244411) (lf 61027123585063) (lf 61027123585063)) (lf 50032947060747) (lf 123709890961617)) (node (node (lf 117110136283269) (lf 3260681) (lf 117110136283269) (lf 117110136283269)) (lf 93696104730989123407757334) (lf 745557) (lf 1925227))) (node (node (node (lf 2617368583) (lf 2007157) (lf 2617368583) (lf 2617368583)) (node (lf 121506572230797) (lf 3440961) (lf 121506572230797) (lf 121506572230797)) (lf 1564735) (lf 136903762026697)) (node (node (lf 2885902347) (lf 69827377979483) (lf 2885902347) (lf 2885902347)) (node (lf 1384489) (lf 3514795) (lf 1384489) (lf 1384489)) (lf 125907840344261) (lf 8265136760400524181660)) (node (node (lf 96217938927759) (lf 9408965512754617893054) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 1294366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 42336231399437) (lf 15705358564)) (node (node (lf 118207768879239) (lf 3211543) (lf 118207768879239) (lf 118207768879239)) (lf 31339772715033) (lf 5704818709) (lf 15772246187))) (node (node (node (lf 1122313) (lf 1117027413064843444) (lf 1122313) (lf 1122313)) (node (lf 10551960965571011592206) (lf 3424585) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 69823216607263) (lf 8255135819)) (node (node (lf 15944059559947) (lf 140204578660539) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879653513) (lf 3457387) (lf 11879653513) (lf 11879653513)) (lf 12027736550504451858438) (lf 6376087583)) (node (node (lf 97316511015053) (lf 141304224555201) (lf 97316511015053) (lf 97316511015053)) (lf 483381) (lf 990904631520952460) (lf 7449927751)) (node (node (lf 10330573028832560988180) (lf 3473693) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 106115288719529) (lf 7986683991) (lf 8389501005)))) (node (node (node (node (lf 1138823) (lf 132507192090799) (lf 1138823) (lf 1138823)) (node (lf 32437673631771) (lf 3260715) (lf 32437673631771) (lf 32437673631771)) (lf 483355) (lf 1777753)) (node (node (lf 84122371432583) (lf 1144050110474928310) (lf 84122371432583) (lf 84122371432583)) (node (lf 3557105701) (lf 3162451) (lf 3557105701) (lf 3557105701)) (lf 9371810785588751548590) (lf 51133398229021)) (node (node (lf 112710479093893) (lf 69827243729007) (lf 112710479093893) (lf 112710479093893)) (node (lf 352269) (lf 3309943) (lf 352269) (lf 352269)) (lf 114912455598217) (lf 53332690051161)) (node (node (lf 46732801122309) (lf 3350935) (lf 46732801122309) (lf 46732801122309)) (lf 1098979476296204436) (lf 132506252353741) (lf 16175112361))) (node (node (node (lf 13221568645) (lf 24696987758) (lf 13221568645) (lf 13221568645)) (node (lf 981871590655615114) (lf 3473719) (lf 981871590655615114) (lf 981871590655615114)) (lf 1024059) (lf 66526426767385)) (node (node (lf 7379454313395251101828) (lf 16712130777) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239321546759) (lf 3539291) (lf 30239321546759) (lf 30239321546759)) (lf 46734412161093) (lf 139103053766813)) (node (node (lf 25840603750411) (lf 140204578889951) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328842320922066958) (lf 3391869) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 7181262859) (lf 9445746397716005191888)) (node (node (lf 17044108140551) (lf 3244303) (lf 17044108140551) (lf 17044108140551)) (lf 16577405111) (lf 1794261) (lf 8255299691))) (node (node (node (lf 4765048839) (lf 66528306045013) (lf 4765048839) (lf 4765048839)) (node (lf 120956816408724) (lf 3547567) (lf 120956816408724) (lf 120956816408724)) (lf 35738356211759) (lf 123709622395033)) (node (node (lf 9597722763) (lf 67627146502203) (lf 9597722763) (lf 9597722763)) (node (lf 1333096278779019300) (lf 3228003) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 1026937276964864197) (lf 9298167940976408625308)) (node (node (lf 783705509597364358) (lf 141304359002305) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030849705) (lf 1638472) (lf 132503030849705) (lf 132503030849705)) (lf 12249052438445024641036) (lf 7315693605)) (node (node (lf 118209782210711) (lf 3326231) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542169) (lf 14564368581) (lf 7584194667))) (node (node (node (lf 22541666164743) (lf 69827109511255) (lf 22541666164743) (lf 22541666164743)) (node (lf 86441664369572064459407374) (lf 3195211) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115691405487) (lf 14967087323)) (node (node (lf 42333143932939) (lf 1144052309766652090) (lf 42333143932939) (lf 42333143932939)) (node (lf 3959808043) (lf 3375473) (lf 3959808043) (lf 3959808043)) (lf 1646665) (lf 69825364418591)) (node (node (lf 114910844559503) (lf 141303419248833) (lf 114910844559503) (lf 114910844559503)) (lf 1532085) (lf 7449862219) (lf 6912794663)) (node (node (lf 84122774184073) (lf 3473695) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297257) (lf 6376054807) (lf 62129856929839)))) (node (node (node (node (lf 1409359877) (lf 140203773485231) (lf 1409359877) (lf 1409359877)) (node (lf 50031738707979) (lf 3408175) (lf 50031738707979) (lf 50031738707979)) (lf 8254873627) (lf 66526426882121)) (node (node (lf 110511187370119) (lf 66528440164409) (lf 110511187370119) (lf 110511187370119)) (node (lf 55528088969221) (lf 3293523) (lf 55528088969221) (lf 55528088969221)) (lf 4362592313) (lf 68725987057741)) (node (node (lf 918820095354028164) (lf 69826975227967) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7315169293) (lf 3449251) (lf 7315169293) (lf 7315169293)) (lf 14564335817) (lf 193520556818524)) (node (node (lf 86321931657349) (lf 3449251) (lf 86321931657349) (lf 86321931657349)) (lf 3825655831) (lf 123709085524113) (lf 16712081609))) (node (node (node (lf 11074183301) (lf 16175194289) (lf 11074183301) (lf 11074183301)) (node (lf 15944730714125) (lf 3326265) (lf 15944730714125) (lf 15944730714125)) (lf 8389140533) (lf 136904298930391)) (node (node (lf 1138699) (lf 16712114361) (lf 1138699) (lf 1138699)) (node (lf 10847144912192706764806) (lf 3342685) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 55530236715013) (lf 139103322218701)) (node (node (lf 2080497671) (lf 140204578693311) (lf 2080497671) (lf 2080497671)) (node (lf 97318524477583) (lf 3408255) (lf 97318524477583) (lf 97318524477583)) (lf 120410282221707) (lf 1153045214564909264)) (node (node (lf 47830836371463) (lf 3457297) (lf 47830836371463) (lf 47830836371463)) (lf 12282290327) (lf 6241853525) (lf 8255266859))) (node (node (node (lf 11208302727) (lf 139104933028069) (lf 11208302727) (lf 11208302727)) (node (lf 34636696870935) (lf 3293509) (lf 34636696870935) (lf 34636696870935)) (lf 69823350956079) (lf 9150562459341049888920)) (node (node (lf 10403045515) (lf 140204713140459) (lf 10403045515) (lf 10403045515)) (node (lf 11342766245) (lf 3375461) (lf 11342766245) (lf 11342766245)) (lf 1630279) (lf 53332690034719)) (node (node (lf 1187857) (lf 141304358904033) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 2031736) (lf 106114751733905) (lf 106114751733905)) (lf 12249124504285601103884) (lf 13134604257418382180388)) (node (node (lf 31337759301653) (lf 3522841) (lf 31337759301653) (lf 31337759301653)) (lf 66524279119897) (lf 16443482325) (lf 62129722662989))) (node (node (node (lf 22541129293829) (lf 69826975162455) (lf 22541129293829) (lf 22541129293829)) (node (lf 105014032031887) (lf 3342667) (lf 105014032031887) (lf 105014032031887)) (lf 106115691372703) (lf 14967070923)) (node (node (lf 42332338626565) (lf 8389615709) (lf 42332338626565) (lf 42332338626565)) (node (lf 32438747488267) (lf 3482023) (lf 32438747488267) (lf 32438747488267)) (lf 48933166948361) (lf 123710025195679)) (node (node (lf 114910844559497) (lf 9482770506746634698944) (lf 114910844559497) (lf 114910844559497)) (lf 466997) (lf 6375923727) (lf 1892519)) (node (node (lf 119309428007063) (lf 3211559) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184565) (lf 103367511432038939215052822) (lf 8523751535)))) (node (node (node (node (lf 2483134469) (lf 1144046262788374702) (lf 2483134469) (lf 2483134469)) (node (lf 102815008792731) (lf 3522863) (lf 102815008792731) (lf 102815008792731)) (lf 12550758555) (lf 66526963769429)) (node (node (lf 110510650499205) (lf 13872496543863466033208) (lf 110510650499205) (lf 110510650499205)) (node (lf 98967322140804) (lf 3359063) (lf 98967322140804) (lf 98967322140804)) (lf 141300197744817) (lf 51132995575837)) (node (node (lf 25839664226315) (lf 14093884496544902529086) (lf 25839664226315) (lf 25839664226315)) (node (lf 34637770743847) (lf 3162491) (lf 34637770743847) (lf 34637770743847)) (lf 1663051) (lf 141302345490653)) (node (node (lf 117108257235077) (lf 3547567) (lf 117108257235077) (lf 117108257235077)) (lf 7986470967) (lf 1008921229187940496) (lf 1117024664420122824))) (node (node (node (lf 1006706695) (lf 17248952497) (lf 1006706695) (lf 1006706695)) (node (lf 6241361933) (lf 3244351) (lf 6241361933) (lf 6241361933)) (lf 434205) (lf 136903762043033)) (node (node (lf 5033271307) (lf 16711884985) (lf 5033271307) (lf 5033271307)) (node (lf 100616656707719) (lf 3408225) (lf 100616656707719) (lf 100616656707719)) (lf 55531042021381) (lf 121510330736797)) (node (node (lf 87420906365067) (lf 9445881521099734106302) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 3539327) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 128657491845258) (lf 876647)) (node (node (lf 87421443301511) (lf 3195157) (lf 87421443301511) (lf 87421443301511)) (lf 1515577) (lf 6241820741) (lf 16040943819))) (node (node (node (lf 11208417415) (lf 139104664461525) (lf 11208417415) (lf 11208417415)) (node (lf 34636696838159) (lf 3293511) (lf 34636696838159) (lf 34636696838159)) (lf 69823216705567) (lf 8255152219)) (node (node (lf 13624369291) (lf 139105067163835) (lf 13624369291) (lf 13624369291)) (node (lf 11342766217) (lf 3506533) (lf 11342766217) (lf 11342766217)) (lf 47833655336967) (lf 8523620447)) (node (node (lf 1224988445433233416) (lf 141304224751841) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 864788446912512144) (lf 990906280989769924) (lf 16443547845)) (node (node (lf 31337759285257) (lf 3293467) (lf 31337759285257) (lf 31337759285257)) (lf 66524279021593) (lf 16443416725) (lf 7584194637))) (node (node (node (lf 40134925950981) (lf 13798732086115580952630) (lf 40134925950981) (lf 40134925950981)) (node (lf 122608365592727) (lf 3490125) (lf 122608365592727) (lf 122608365592727)) (lf 140200686117023) (lf 14698504347)) (node (node (lf 5167489029) (lf 141304224768221) (lf 5167489029) (lf 5167489029)) (node (lf 102816082649227) (lf 3228021) (lf 102816082649227) (lf 102816082649227)) (lf 12101460469257547055112) (lf 140202699612319)) (node (node (lf 936845489248256140) (lf 3195139) (lf 936845489248256140) (lf 936845489248256140)) (lf 3557072917) (lf 1504253957554880526) (lf 16712081639)) (node (node (lf 828746454143238280) (lf 3326247) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288604825) (lf 14564384919) (lf 69826438324271))))) (node (node (node (node (node (lf 141837671120900) (lf 8523735087) (lf 141837671120900) (lf 141837671120900)) (node (lf 972878684850651272) (lf 3506473) (lf 972878684850651272) (lf 972878684850651272)) (lf 9150418326558640242840) (lf 14430036119)) (node (node (lf 79790579942186610048679940) (lf 1144050661371723990) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 999903581552459918) (lf 3457359) (lf 999903581552459918) (lf 999903581552459918)) (lf 140200551833775) (lf 68725987057755)) (node (node (lf 86321394720901) (lf 139105000128732) (lf 86321394720901) (lf 86321394720901)) (node (lf 128654538793098) (lf 3228023) (lf 128654538793098) (lf 128654538793098)) (lf 14564270279) (lf 1144037465621446814)) (node (node (lf 29139004497941) (lf 3293443) (lf 29139004497941) (lf 29139004497941)) (lf 12148056213) (lf 123709085556937) (lf 15503794345))) (node (node (node (lf 9463472261) (lf 202317723713644) (lf 9463472261) (lf 9463472261)) (node (lf 102815008776331) (lf 3309875) (lf 102815008776331) (lf 102815008776331)) (lf 4362559517) (lf 66526963769417)) (node (node (lf 110511187435657) (lf 136905775554777) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239724216359) (lf 3359067) (lf 30239724216359) (lf 30239724216359)) (lf 140750441922736) (lf 123709890977949)) (node (node (lf 25840603766799) (lf 141304358985951) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 3277179) (lf 61026049777679) (lf 61026049777679)) (lf 58829040082955) (lf 141302345474265)) (node (node (lf 954862087250813060) (lf 3358987) (lf 954862087250813060) (lf 954862087250813060)) (lf 12819308727) (lf 745559) (lf 7449976939))) (node (node (node (lf 4764852231) (lf 68727597867109) (lf 4764852231) (lf 4764852231)) (node (lf 121506572181645) (lf 3473729) (lf 121506572181645) (lf 121506572181645)) (lf 35738356244527) (lf 119311307448473)) (node (node (lf 5033385995) (lf 69827377979451) (lf 5033385995) (lf 5033385995)) (node (lf 31338833174537) (lf 3539297) (lf 31338833174537) (lf 31338833174537)) (lf 112713432342661) (lf 9298167940976811344028)) (node (node (lf 96217938911371) (lf 141304359002361) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 1376296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 59929625469003) (lf 1876069)) (node (node (lf 118209782161559) (lf 3227927) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 7852433429) (lf 1126030764498567338))) (node (node (node (lf 13745036271623) (lf 1135041811574325428) (lf 13745036271623) (lf 13745036271623)) (node (lf 10551960982613777399830) (lf 3457353) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 96111964126363120197550110) (lf 6107521051)) (node (node (lf 1140957195) (lf 1144052860663447770) (lf 1140957195) (lf 1140957195)) (node (lf 12416524425) (lf 3506539) (lf 12416524425) (lf 12416524425)) (lf 118210990497927) (lf 69825364451359)) (node (node (lf 114908697059469) (lf 141303956250849) (lf 114908697059469) (lf 114908697059469)) (lf 483383) (lf 990906280989720716) (lf 7449927719)) (node (node (lf 84628054252196339615170568) (lf 3359007) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719513) (lf 5973401623) (lf 1957999)))) (node (node (node (node (lf 9262121092) (lf 140203907735783) (lf 9262121092) (lf 9262121092)) (node (lf 50029859676187) (lf 3391789) (lf 50029859676187) (lf 50029859676187)) (lf 1007675) (lf 53332287348809)) (node (node (lf 92918464454791) (lf 2039929) (lf 92918464454791) (lf 92918464454791)) (node (lf 2751766533) (lf 3195219) (lf 2751766533) (lf 2751766533)) (lf 9371810785588751548574) (lf 53332555767885)) (node (node (lf 702640716170477700) (lf 69827243728959) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 892971) (lf 3342711) (lf 892971) (lf 892971)) (lf 14564270277) (lf 1585320401457348696)) (node (node (lf 10182981059645553180693) (lf 3375365) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 1499191) (lf 123709085556881) (lf 16711983305))) (node (node (node (lf 10000375941) (lf 24696987756) (lf 10000375941) (lf 10000375941)) (node (lf 981886983818403978) (lf 3522871) (lf 981886983818403978) (lf 981886983818403978)) (lf 8389091357) (lf 103972048137830297584173080)) (node (node (lf 7379454317793297612932) (lf 16712130745) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 56628540153895) (lf 3178845) (lf 56628540153895) (lf 56628540153895)) (lf 55530505183301) (lf 123709890928845)) (node (node (lf 2080497675) (lf 140204578889919) (lf 2080497675) (lf 2080497675)) (node (lf 11142328850567594852366) (lf 3416479) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 58829979607051) (lf 1013431976714764496)) (node (node (lf 30238650343447) (lf 3375377) (lf 30238650343447) (lf 30238650343447)) (lf 12819292327) (lf 1794263) (lf 7449960523))) (node (node (node (lf 79187223900077411688054791) (lf 13724936103172250566708) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 120956816408716) (lf 3178821) (lf 120956816408716) (lf 120956816408716)) (lf 35738356211743) (lf 136904298930329)) (node (node (lf 10403029131) (lf 13946306041455445884986) (lf 10403029131) (lf 10403029131)) (node (lf 1333088032240467976) (lf 3260771) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1026932878649892996) (lf 1826911)) (node (node (lf 783713206245908618) (lf 141304358969585) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 106114751783057) (lf 1671244) (lf 106114751783057) (lf 106114751783057)) (lf 12249124496039062568972) (lf 7852564549)) (node (node (lf 963870386017198214) (lf 3424537) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524816023605) (lf 16443449557) (lf 68726792478797))) (node (node (node (lf 40133852209159) (lf 69827109511223) (lf 40133852209159) (lf 40133852209159)) (node (lf 87421577519247) (lf 3244363) (lf 87421577519247) (lf 87421577519247)) (lf 106115691405471) (lf 14832853195)) (node (node (lf 5167489035) (lf 2072701) (lf 5167489035) (lf 5167489035)) (node (lf 3154468875) (lf 3408241) (lf 3154468875) (lf 3154468875)) (lf 48933166964805) (lf 8523603999)) (node (node (lf 97316510998665) (lf 9482770506747171700960) (lf 97316510998665) (lf 97316510998665)) (lf 1532087) (lf 6375956495) (lf 1958119)) (node (node (lf 101715094462613) (lf 3490079) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297241) (lf 7986667591) (lf 69826572574823)))) (node (node (node (node (lf 2483101701) (lf 140203773452463) (lf 2483101701) (lf 2483101701)) (node (lf 10404369013426501156891) (lf 3440943) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819325099) (lf 48934106505241)) (node (node (lf 110512261111943) (lf 66528305946681) (lf 110512261111943) (lf 110512261111943)) (node (lf 6778298373) (lf 3342675) (lf 6778298373) (lf 6778298373)) (lf 175926223028280) (lf 53332555702301)) (node (node (lf 918820095555379332) (lf 69826975096895) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 892941) (lf 3473785) (lf 892941) (lf 892941)) (lf 14027399305) (lf 193520556818520)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 7986421815) (lf 132505178546321) (lf 16712081577))) (node (node (node (lf 13221666949) (lf 141303419363537) (lf 13221666949) (lf 13221666949)) (node (lf 1946378261) (lf 3178813) (lf 1946378261) (lf 1946378261)) (lf 532509) (lf 123709622509721)) (node (node (lf 1006739467) (lf 136905641107641) (lf 1006739467) (lf 1006739467)) (node (lf 10847144912193109417990) (lf 3211615) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 55531042086981) (lf 123709890863261)) (node (node (lf 3154239495) (lf 140204310257855) (lf 3154239495) (lf 3154239495)) (node (lf 105015240155279) (lf 3441023) (lf 105015240155279) (lf 105015240155279)) (lf 129206375243915) (lf 1153045214430691536)) (node (node (lf 47832447049751) (lf 3490065) (lf 47832447049751) (lf 47832447049751)) (lf 16577388711) (lf 5973385285) (lf 7181262891))) (node (node (node (lf 10134610055) (lf 139104933028053) (lf 10134610055) (lf 10134610055)) (node (lf 52228882915351) (lf 3342661) (lf 52228882915351) (lf 52228882915351)) (lf 69823350956063) (lf 1794139)) (node (node (lf 11476787339) (lf 140204713140443) (lf 11476787339) (lf 11476787339)) (node (lf 97318121824393) (lf 3391845) (lf 97318121824393) (lf 97318121824393)) (lf 5839069255) (lf 6510338135)) (node (node (lf 9346855575561) (lf 141304358904001) (lf 9346855575561) (lf 9346855575561)) (node (lf 132504104607913) (lf 2064508) (lf 132504104607913) (lf 132504104607913)) (lf 121510062301387) (lf 2007269)) (node (node (lf 48929945346069) (lf 3195163) (lf 48929945346069) (lf 48929945346069)) (lf 35737953443865) (lf 14832803989) (lf 7584194661))) (node (node (node (lf 40133315338245) (lf 69826975031351) (lf 40133315338245) (lf 40133315338245)) (node (lf 122606218076303) (lf 3375437) (lf 122606218076303) (lf 122606218076303)) (lf 140200686117047) (lf 16846151899)) (node (node (lf 1946296333) (lf 8389566573) (lf 1946296333) (lf 1946296333)) (node (lf 58827831894059) (lf 3506545) (lf 58827831894059) (lf 58827831894059)) (lf 1477229061188665412) (lf 140202833862871)) (node (node (lf 792713258540826760) (lf 9482761497348356702400) (lf 792713258540826760) (lf 792713258540826760)) (lf 434213) (lf 7449665551) (lf 16577847527)) (node (node (lf 101715094446217) (lf 3227943) (lf 101715094446217) (lf 101715094446217)) (lf 101716973658265) (lf 14967054551) (lf 69826572574767)))) (node (node (node (node (lf 2483200005) (lf 1144046262788341934) (lf 2483200005) (lf 2483200005)) (node (lf 120407194837147) (lf 3162419) (lf 120407194837147) (lf 120407194837147)) (lf 16845856939) (lf 53332287332377)) (node (node (lf 92919001325701) (lf 13872496543863466033208) (lf 92919001325701) (lf 92919001325701)) (node (lf 125356406538405) (lf 3211609) (lf 125356406538405) (lf 125356406538405)) (lf 141300197695665) (lf 68725718491165)) (node (node (lf 1140973579) (lf 14093884496544902398014) (lf 1140973579) (lf 1140973579)) (node (lf 25841409253391) (lf 3187075) (lf 25841409253391) (lf 25841409253391)) (lf 6107537483) (lf 123710025179345)) (node (node (lf 117110136316053) (lf 3358983) (lf 117110136316053) (lf 117110136316053)) (lf 3691307031) (lf 1080978823225868432) (lf 1117024664420122792))) (node (node (node (lf 1543577607) (lf 16174948529) (lf 1543577607) (lf 1543577607)) (node (lf 10478164980977407000588) (lf 3350935) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1024053) (lf 123709622493385)) (node (node (lf 1812062219) (lf 9445854497302812229816) (lf 1812062219) (lf 1812062219)) (node (lf 100617059360903) (lf 3440993) (lf 100617059360903) (lf 100617059360903)) (lf 11953940565910847266820) (lf 139103053717661)) (node (node (lf 96216999387275) (lf 9445881521099733975230) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 1179664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 194620672491620)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558569) (lf 7852499029) (lf 16040943787))) (node (node (node (lf 13355901063) (lf 139104664461493) (lf 13355901063) (lf 13355901063)) (node (lf 52231030431767) (lf 3342663) (lf 52231030431767) (lf 52231030431767)) (lf 34638307647519) (lf 6241869851)) (node (node (lf 13624500363) (lf 139105067032763) (lf 13624500363) (lf 13624500363)) (node (lf 97318121808009) (lf 3539301) (lf 97318121808009) (lf 97318121808009)) (lf 56629748359175) (lf 6510338079)) (node (node (lf 149534722342924) (lf 141304224751809) (lf 149534722342924) (lf 149534722342924)) (lf 1080969475564880040) (lf 8117504253868195217548) (lf 16443547813)) (node (node (lf 48929945329673) (lf 3326235) (lf 48929945329673) (lf 48929945329673)) (lf 94298575369917379513745432) (lf 9003002018649834291348) (lf 68726792429645))) (node (node (node (lf 22541666230281) (lf 140204444672215) (lf 22541666230281) (lf 22541666230281)) (node (lf 122608365592719) (lf 3539277) (lf 122608365592719) (lf 122608365592719)) (lf 105015911243935) (lf 16846119067)) (node (node (lf 5167620109) (lf 139105067245789) (lf 5167620109) (lf 5167620109)) (node (lf 129205167055019) (lf 3277173) (lf 129205167055019) (lf 129205167055019)) (lf 1477229061188665352) (lf 140202699579551)) (node (node (lf 936845489248256136) (lf 3219847) (lf 936845489248256136) (lf 936845489248256136)) (lf 7852171301) (lf 1504262753647902734) (lf 16175128777)) (node (node (lf 972861642219094152) (lf 3375401) (lf 972861642219094152) (lf 972861642219094152)) (lf 136902151184553) (lf 14967038151) (lf 7449960495))))))
set_option maxRecDepth 524288 in
private def p697827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee40e74cd78436092a66ac82d11321d8c5ad40a5814a334e1a58cca927b24f45ac4ad183061e624c3c98715722b424cac99514ca1402668c64910ae177a667ccab14810fe622b845307f133364f68a8795ea2a1a665c14502ed332655f8cc7962a2992662c0e30f3309445a147958f321e545a383d916a92f56222845308aa2f545a24cc38fce20aa654c0071952293a3cbcb4707b61e5a660c06b197f04940b043f987f22d2243fc87f16b1313e36e892294630f8c1b48c4f146132f603584ff008e058265dc161197330f438a4c5398a6064265bc9e7135d2f565ac86ff17a932d61b4898d145132ce3fc882c8f2f1e5c5a94cb18bee180c1014bef8d061c62366c6df0e291b2636685ad0d91210e5f78842995f20440c84cad957632ae5998a8099532c7c4bc4ca795761c525bbc6e108ae2ddc38a4ca58ff2328e38c8ca197f620aa64fc82d17f61c6264ec7f51059322e645808d0301326e39f89bb163e2b225bbcb7704cd2fc60468bf096cb2d9460b4c9199222d0264cc2a50661325e38c8ac1132e2bcc5ae4c958282003a04dc08f0135324e1de83db07b22d045a381fd014a07041038b658b9616c249fc93f12821ddc5b24c918c7a07041004c8f866232364158a1394262ccc5764c8b82fa060409e8bf099130d3c1ad8b4916a61fdc4134bed8efa2fb2643c161065e30944d7480d96a6210c5a4880d168d321603f82d299072c644e9cac513a5277655c89dc976f2edc5a945938b262d32640c60d0c5a1cd42ca8b4c93cf2ccc4f34c7f934226ba63ecb0510f5318e10c8c630b5131ee5a382b9169131e63888abb157e26844ca89e7139e31ba63bc7e70b0131d61548328930326040034c7388e211dc1b84b8d865e2e341944b738f2a2dca630c007043231844c04c3f987e1c5a638c21913bf26344ef4c6f835e09ac1c881e898db2ac43504c6b96122a42634c39b03d1319e3c687810e8929865408b3314c131965e288130689317e314862b1853317c5a6480f901e30a2625cc4b0432318e5488c619612276262fc79516a92c7658f8b1c98bb305424b4c5b8e2a304e609849698b32b1452445978b2e2d323cdc79b168d287e50f836898af265c4da8c5582520582629c9bf186b2e0400349ef933227ba5d6cc3516852e5e3c58b96951b113c0d9826a902316a44dd8b1f15192036408880d175931460ff83ab040d313e58f8a1e989b20444068744815702ac5a34ab796462ada625c6130c3e16a2624cc0f105d311e0d581e8988b242c3804c0d981a0582621c6090c020a12620c719187f058461ecac118772bd44da4c0d981a26d261cc6cf0e2930de4ce8a4a846b08d45a1818301c630d61048248986701b415481e918630b444e88a0595ea28125facbf516a930be610871892f725ec54685a8985b1f74615c82b17f61c525f7c80f17dd24ee45f85f70efa1e2449d8c2990161d12613c9a116622482612cb331425026e04d800e8d8716ac2d786c298471c54610cbfb105d307e57a8af2983b07a460dcc09157d306614282870282073a60bc201040e014c0e8494f929e2d5260aca4913322b0c38c4c13949230465628ac2981f2bcc606caf5148d302e5228c09962a273a603c6f7127e250c3dd88ea941326745044c0596662cc2601c637040130064cb8af3105d2cb65978b2c813b02745a64bff905e2ff63878bfb95e62fe657a8ac097ef24fc5ac4bf5917e17543ab886697e719b42e585f70b612fc604c800e83fb0ef41ec8be903f92fbe4058bed8f121d125f5c91f12421d8c43d4be9814a2d1a5f3c7d9105d2f962228457168a05141444be3917e1dbc3ab874497c3129c254846f08ea0fd41b84bdf97be1cd439986a50c812f7e37a86f90c822f6439b4bdd90ae216442a85b106e2205c37b887f090e250a5edc90310b22f345e2c4811789037e5af853d01be0d1a5e5c8d717952f6635886a50b612f5e37b8bd590fe24fa5e6c855179a205c43f893c97a7165435c8b6697a324ec40b885512012f3e24088d9127d2f3642b88550b62205c5e5c6f312812f260fe8b40978f205446a893c8c8318d43204bc5890e0dc25e1c18503122e0a5e0c22304952efe25884ad1707001c5c185a8977b21fc3054bbb8e661cdc2fb86f30c8319042d84bb9828604fc00742f585ea04b41974bb780fe02045db4b9d8f1a1e2c5ce4bb7969a2ed63cc8b4697671dbc2b185670f7a1d643a24bb18f2e2d1a5d7c3590f02210c4058bad8f1a1d125d5c78f0f061d1240bc815102e1d123cbc79716a92ea65aa87950f2e2e725d3c84711452e960af8ba3936e1fd44cc8af7105911ee23d8b4897432af45cfcb2f14f12e765a3808516992e6e4218b5297332d4c4098842972f1dfc3a24b958dbe1c425c9cad10e7d2e46176832e8f371e6c5a64b8f8d4616c25c6c76705692e2e093815e9713001c4c48986970f1b8438b4b858dbe1c5a5b7cb6f000e2e0e5498b8195d6260a5bfc93b16b12df61f283f106e12dee4068b4893c72cbc4f14b798e2e2dde4f38b3315750fe64098b5887db0fe41f6837096eb14cc2b14b7391462d525b8c6330c7e16c25b7c6890d2616a25b6c6990e312dae325864f169a2d0404281ea96d316fc4294b678c96257439b4b65877207044454b638bba0e2c4324b618c4e22625afc0d90a792d763ee882e96b7228c44c839710f9) (q (ReplayFast.packedGroup 6 0x2d3c0868b4282072d3c0818b3e82132d3c0848b3e8b172d3459f858b169d163e5a78b510b1e2cfa2c4cb53169a16245a7458d969e2d4c2c68b508b232d4c59f8591169d19065aa864116a1155e2ab8b4e8d831b045a145598ab22d3a358cb510d622d5a35fcb570d7e2d0a35ccb4316ae1ae45a84bd996ae2f645a847258e4a2d42354cb4f0d522d5a351cb4f0d462d4235ecb4f0d7a2d0a35dcb4f0d762d5a357cb4f0d5e2d4238ec71d16a11ca63948b508ab7156c5a746b5969e2d4435a8b568d8b08cc29f870b0d891b1e38588ef04661b1a356cb570d5a2d0a355cb4f0d562d0a35bcb4f16861adc5a846c991de08cc385853f0d911bde5ac86f716a11bfe5ac86ff16891bce5ac86f316a11c6e38d8b508e3f1c7c5a847038e16094c38147058e16242c129870492eb1c2c62246fd96b21bf45a2427b84f62d1237dcb5116b21bec5a246f9968a1be45a846f5968a1bd45a847378e6e2d42397c72f16a11cb63968b508e6b1cd45a846cb91de08cc29f86ca92e723bc38584931046242c4ba497191de223c249890b104625c24b5c8ef1216124c385888f12e5254e5a28b5516ae2f7c5a8435196922d2c1a88b5286930d245a5434f96962cfc1a78b488e032d545ac895316950d6e5a58b5512d62d421abcb4b16a60d5c5a3428196a62cfc1ad8b4a84a30a2414086790e0107fe0cb836d0b5a1afc430824d04a2177c06784c91a02003c11881bd03fd377e31583db0e3237764508ddb957e376658a8b129baf1f6c3ee86c196ae1b045a74dd58cee173c2d84dd382c6057c03f812706910a161428205051203546804dd182c6057c03f812b06932d1c1a48b489b9f190c31b85b09b9b020c03f8b4d0c9b19345a04dcb91b2343c2524dc98102058a6e3c12902bd370e0958d1898ff31fc2c14345867a0d143df8dc29b8b0fd41f483709b871dbc40c4d4990da21ac27285a91a92296215cc1bf05720fac1dd4dc187ee065c1034dbf9092211c5404dbd92c22f6439940e5823603926ddc1eb1906228a072c0e50416056406589af1666269a50ec2ab0552261a4cec99d143936563c98d949b73115c6dbc1290dde09aa6dac1ff168136ce4168db182be36be57b89b7958a26da6d6cdab113622641ea8625145136ae424884b145134b60668d2c971f1abc5c74da98ede1dc44a24da78e821d0c3cf4da58b0e1ccc39a86a316e1368e6ce805d050136860c08109192a05fa514ca2906d1367e31587169b3b0a041438603039d366e0938465190d366634a87149b2f284c1974d958f0e1d126c9c07f0e0f18ac61f47058e0a16bc3834d9181ae0c226c7c3d9092d363665c81629a1f0f9c6874d8b85022d126c4c147044e11fc1434c65969231945ac4d8783d636164ce89d49b0708341058b809b0306c46b24d7f952616a2141c283168935f60d58d7b850a2d126bcc96d0e6902ae0558b409aef04f40be4d75836218640f44d7389561402645cc8b1689265e4cb89b502c535c6689816294d3230c4628cde933326645344d6f912e140255bc45512411bc62d486f1156e2a3a6b6c4d909fd35ae3ef8d69895e15526b3c3db1a7535962d48a9315d606b44c1800694c3160c53084fe9ac7136426b8d3d1a4e2a0c5cf85509ac3083c1058bbe9abf12bc6a285551abb2e7c5314d3d8b0234f42c14d5b84f609f41a24d598a46147c26b8b829207240c5ab4d5789ae179c27f4d55981a125a2b3c567169d354e1a28b4892f325e400340af801600340574d51801600340564ce3969211fc67144a7894e2d2a6a7c3ef07f60dc2689c99d137112162428b488147028c04b800e86830d045a44c0b8c5a07ac6058496868f0d1c5a44c6184d609a40d68c60930b261468940b3996e09a2058c0b3001202c26a6c1bb1a9716a44e28d4996462a3a4c3c73f130e001a6a3c6cf0e5d3516316850093fb2d645ab88d5120926364c689fc9a870da40dd8d4194422c8c4e24d3f9242248c46188c5150321b44358cde9343056c4d789a11502160c2c084d91a7b135c6934d3b98b2058a69cc45304d134de28f8bbe9a6b135c30a88a309fe34ce66d8b169a63160463fc15d18fe2a02697c2b706d227d45918a208403080410380531a5b009c0074d2b8126027c0074d2984022d02693c51f0a42337e2d4873f19be2a4a692c06b00ee001a4a0c6fb1281348e3fc88289a431b3c37788af92822d62444c8af075a1dc44444d1f98aa115c62cc9b718b2125a68ec76d09fd346e153846106613466176845b065d345e177832e9a2b12a4253846f16f9344e567873e959b2b3439f4d1189ae160a687c3f306e13436237821d0509342e28f8523177d342623784a49a0f05f40c0813d0135341635d86a90b61340e370845704d1340604a80a1001d27060c989899312270267fc7db105d33f60038a59164625f267dc4d709fd33e60418160945328a42d4898d152d33de512836899eb0dc442c890899e313040c98cf114a533ce212836899e326144df4cef82c226564ca89b299db049426d816109f2331c4d9484390862d624a1c94316b12e065c083688f2b2d4c3ca8b4c99d720440c94c95827a3252674c26519cf26744f8498b800e26344c54ce589b613fa4bfc97f14b1338e242837099c30da439f8a2519bf2bac5674cdd8982140266dc99714cd2e060038b8114490d0e1a18b4899b3) (ReplayFast.packedGroup 6 0xd2c59f483f907e2d4a41ac83516a50d365a48b53069a2d1a1accb53168e0d6459f435396922d4c1a98b3e86ab2d2c59f8355168d127e24f8b4a8d4f2d443538b4296eb2dd45a7422384462d0a5dccbc11685158e2b18b4e8abb15745a7455f8abe2d3a5b3cb5116aa2d345b38b5696e32d645aa8bbb16a12d8e5aa8bbd16b11cc63988b508e671ccc5a841fb83f62d020fcc1f9168119365a6864d16a107c60f88b408a1f143c5a645158a2a2d3231dcb410c762d3231ecb410c7a2d5231bcb510c6e2d02319cb510c662d324bbcb4d16e22d42288c5111699146628c8b4c8c9f2d545a8864f168119165aa86451699141e2838b4c8c7f2d4431f8b4c8c972d345a8864b16a9194e38584ed111e194a458c8b116a922ae4558b5482172d0c5a7810b167d059e0b38b3e848f091c5a14245848a2d0a0b9c173167d09061208b42820f2d0c0838b3e82cb059459f41019686040459f4105969e04145a146a596ae1a945a845058a0a2d3241cc83916a5142e2858b4c8a2f145c5a64587969e2d442c38b4c8b2b2d445a68595167d164e5a8859316a516665a98b510b322cfa2cbcb530b2e2cfa420c84116a5168638581550a7e208c2d0492992522d62493c92716b11c863908b50917322e45aa47238e462d42395c72b16a120ee41d8b52906f20dc5a948fd91fa2d5a393c72716a122ee45d8b54925724ac5ac483190622d4a4a7cb53129e2d624a8cb5516a225445ac495d96aa2d5c4ae8b5092972d645a8894b16ad25a65aa8b5312d22d2a4b3cb5316aa259c5a8495b96a62d544ad8b56928f2d645aa894716ad257e5aa8b5712be2d2a4a6cb4b16b225345ab494996a62d644a48b5692c72d4c5ab89631695255e5a98b5912ae2d2a4aacb5316b225545a8496196a62d444b08b5692cb2d2c5ab896516a125b65a58b5112da2d4a4accb4b16a225645ac483d907a2d4a443c88f16c5218e447890b110d1e76477888f10c5195644784ed03a61952249c88f11de208c249870b12ed0a76276888f10461e72119c2c50539045e11981550a7e045a446cb4917722cfa089c2330a7e055408948199046242c40c481b921622323d0c4ed10460b143d044e989da13a218dc31b1046206a40fc31b1216208c40f481796b2205c5a4486791de219a14fc2c5053d133e29f84ed099d2196447886497972d5c5ac8bcb16a10cfe19f8b4897572d545d58b4c91d723bc47548e791de242c47348218636242c410481d8636242c411881c91db242c4764945928a2d625ebcb5516b22f5c5a8422f846608ba116c253046608b25e8cb5516b22d245e88b56978f2d245ab8bc716b109361268b42849309245a1424b84962d0a127c24f16850bfe17f8b48860b0c6c182433386662d2217ec2fd16910c061808b4886070c6c181430786360c1a483c90716ad24064808b5685b70b6c5a342dd85ba2d1a15dcb4905762d1a160c2c505810b6616c8b46866b0cd45a442c386360b0a15ec2bd168d0afe15f8b4885af0b5c5a344918636094c48584909117223c44541d184a607420e7c1d3039d2f165ac8bc51691101e44782c503a6101a202c88f058a124c2024bcf96b22d5c5e78b4891cb23945ac48df91be2d5a112c225168508ae1158b4488ef2d2c23b8b58893312645a5448196b212045a4448f8926242c129848e88e32d2c2388b5886770cec5a44337866e2d22236cb4908da2d2a239cb4b08e62d2213ec27d168909e613c8b4484eb09d45a2427f84fe2d1224ec49d1695126e24d8b4a891b0c6c249890b0919122e5ac8b4509162d22242c4851689120e5ac8483168911fe5a2847f169111f65a58b4508fa2d6223dcb4b08f62d6223ccb4b168a11e45a44475969611d45a2446f969611bc5a244c5969e13145a644c3969e130c5a644cb89962d3a266c4ed0a7e1332264c4c91699131e5a784c71699140e2818b4c8a1b14345a6496f91de223c385890b104625ba45fc8bf16a9081e1038b408407080c5a04205840a2d02250c4a116952f6e5aa8b5916922d5c5ed8b50921324245ab4905920a2d5a254c4a9169512962528b4a8947128c5a5459f904613b429f81550b3d166e385853f104613b42cd459d8e16055429f84ed0b39025e5a68097168d02a65a68b3f01522d1a0b8c171167d05ae0b58b3e81432d340508b4083ef07dc5a040a7969a2cfc0538b40813b027459f4099967e02645a0409f968e027c5a0416f82de2cfa16fc2df168d02ae0558b4c811f2cfc0478b4682eb05d459f40b1858a074c0aa84ed01610d8618d882302aa0b141b0435f858a124c18d882306bd0a8616282a08f47223c27682c50f451e7e162888f10461e7a5b5cb5116d62d5229bc537169d14ee29f853a81bf037c5a445358a6a2d3a299c533169d02b60aa84ed058a02b208ac2330a7e0452087c23302aa043a088c53f02aa04420a5c15504a6052a0a6c31b02aa05320a7c31b04a605540a7417782ee2cfa143c28716890a261448b4482f305e459f417f82fe2cfa269c53f09a506a611981a8834f074c0d344d189da134231ccb4d0c722d5231acb510c6a2d520e5c1cb168907360e68b4483832d140e08b408a7314fc29c47099216094c38441538636094c0a941518636094c0aa815086bb0c6c24982c502aa0d720bec17d167d05ee0bd8b3e8303060459f4bdf96aa2d145f08b4a821b))) (q (ReplayFast.packedGroup 6 0x1c640c18da98d061e624eac3db13aa29345638d9f0d9e1b7c10d828693ab292c4ea849703d6060c12480db04360fe422983429b4f24bc4814da59736368e3c58c4c9b4321ac49147af957a2b045978af514f22bcc3d74b458aaa12b45a24d9d89aa018a3d7c7cb104a1ebc2a84d9596262c5459b4d89987a056a6bcc8d518cd35de1b5836d067e0d0424781449ab721ac48d4d5181c605da6a7c901121219c44764d478896114422b8d429a832c8c510836896af06e46a08368969b319c16e830106812d162aa8551095e349a5a1c3db1b3e376c451464583fa17f469546398c7219142d84b41871617740d3490b81c603ec07b86c1049d1c2e25384a908da2df2128c90b0e1609445a241ff969a2d0c5a081ff16ad2d666eb8b429697374c5a54285969a2d041428b4496ab37445a54b519682373c5a84b499b9a2d42411cb4b16b22d5c6e58b40868b208c5a4890b06892d1e5aa8dc516950ae65a08b4716920ae45a24d2b96862d046e08b4696a72d4c5a88dbd16ad2e5e5a98b97169934565a68d95168d22264858888989b2d4c6268b489a1f2d046a78b549a1b2d4c5a58d7916a1028e5a680a3168d34266a38b509a0f2d0c5a58d0d1689319e5a98c67168d203e5ac880f16a508061008b409a0b36a45ac41d383a636745a24d0183a6368c5a24ce399c62d124a0cb4516a225045ac4cf5968a356c5a44cd9969236245a24b3f968a35dc59f4cd796962d1468a8b4699a72d346808b4099a32d2c6848b44969f2d145a78da1167d2e3e5a08d0f1695223e5a08d2b168d13b65a78b8f16a10b16411888f058a369a057c2c509da074c0574155858a13b40aa8d5096cb2d3c5a88da51699094e5a0825316c9332e5aa8b4119a22d5a5f6cb5317da2d521fcc3f916a5026e59f809b168d2fc659f8bf1168132c66588b40992b2d1466b8b4299272cfc5a38d07168932465aa8cf516ad2f565ea8b54927f2d644478b41127e2d12645cb4119162cfa644c1d319b102965a08b49168e2cfc0528b4499032d1c5a48b3f19a62d12639cb3f1692332c5a24c6596aa32445a24c5f9696322459f4c51967e324c5a24c45969e34145ab4c43967e32545a2484396a6210c5aa4c179682094c60b4b73969a2dcc5a94c07969631cc5ac48ef96b223bc6038b509853310c5a24c19967e32045a84b9996b22e645a44c0398a22d025facc5f16a524ee5a98b5512762d625f4c8ef17e92f965a08c0316a12f8e59f81d318322d125f0cbe316a91b0e5a48be5167d14fe385853f11de1b0a5eecc6516a507f65a081fd167d20565a4881516b12dee5bd8b5290172d644058b5291c7238c5ac48e191c22d6246dc8db16ad237646e8b56926324c45ac493392662d6246acb5711aa2d62121c243168506860d08b428347068c5a1488391062d62496c92d16b124be4978b58843b2d0c10e8b44843f2d0c10f8b4490bb21745ab48a7914e2d52452c8a516a922a64548b5490bf217c5ab485596aa21545ab48ff91fe2d5a137c26f168909ce1398b4484e309c45a2433d867a2d22442c88516b122065aa888116b107260e48b4490b32d5442c8b5690c321845ab485b90b62d52474c8ef121623a2118c253046106760ce8b40832b2d040ca8b4283332d040cc8b42832f2d0c0cb8b40833f067c5a0419b83362d020e3c1c7168106f65a081bd168907b60f68b40837f2d040df8b4487d72d1c1f58b4090ff21fc5aa4bcd96b22d5c5aa8b51179a2d2246bcb5911ae2d5a5e9cb5516b22d245a88bdd16ad24e649c8b58926b24d45ac4937926e2d6246ccb5911b22d5a244cb5909122d12243cb59090e2d2245bc8b716a90f9e5a583e716810ff65a08b4b07fa2d1a1f7cb5507de2d021f9cb4107e62d2a1fbcb4107ee2d1a1fdcb5507f62d02201cb55168e100c5a041f383e62d021facb5507ea2d2a1f4cb5507d22d2a0f7c1ef168107d60fa8b4088032d545a0840116952ece5d98b4e915b22b45aa48b391662d523c7cb550f1e2d32173c2e7168d1e1e5a68787168d1e0e5a6878316a91e4e5a68793168d1e165aa8785168d22f645e8b54916b22d45aa478996a61e245aa478b96a61e2c5a64b9d973a2d4a5d4cba916a51df65a9877d16a91dfe5a9877f169920ce4198b5297832d545a68b5716862cfc5e98b508a27144c5a645098a122d32328cb4d16aa19445a04bbd98522d4a16ac2d5168d0b861708b468a37146c5a64791968e1e445aa479b8f362d52174c2e9168d0a6e14d8b4687e32d1c1f88b4a87cb2d2c1f28b4696fb2d1c5be8b4a87db2d541f68b4697772d045f48b3e87ff2d545a383ff16951e365a9878d168d2ec65d88b52976b2d345da8b528f032d1c3c08b52975f2d4c5ac8b3f175e2d1a2b0c561169d15962b28b4e8387070c5a044e789ce2d320e2c1c5168102465a68091167d02565a680951681024e5a08093168d02365a0808d167d08861108b42844f089c5a2422984522d1210dcb4304362d1219cc339169109de13b8b44827f2d2409f8b3e82872d240a18b3e827b2cfc09e8b44828f2d240a38b4482932d240a48b4482832cfc0a08b44828b2d145a48145167d1ace5a886b31685215e5aa885716ad191e5a68647168119265aa86491681190e5a0864316a1204e5ac8b4910262d4a0b6c16d167d0b961728b4682d305a459f42e385c62d1a1a5cb49168e) (q (ReplayFast.packedGroup 6 0x38ce236847306e138c623d8d529c5f0d046a98417061138b65a089089c5719fc11845399c4614e2714c86d145134b60288d2c9c4f2dec3e1833e9c4b2df423984a29c4716b44324d4b9a9606e2710c2ff067d387e02983ba9c3b04a42c04e1b810601fc70cc6510409385e0cc82029c2b1f644154e1389160d1a629c0150b76314a708c7790581383e03f8e0d82c6382e6d7882c9c1319c44804e079202381646a8baa9c0706ac15280629c0321144514843929e210a6ffc6d30e252b0e5628ac30e2537f63fb882c992f1a5c64b4dfb988a240a6fcc629177937de04282d31beb20b45018b1515e137ce3158df18c521e6a6f7cac115e72bd4579882c941f2cbc5074ded8eb60a826f5c2ef143934964ad8b9a8c0f181c2754c0d8dea2d425fcc60317b12a4e3068736949707046bd4a21843609224c1c8c1120d0b766068d8e82d70b7441882dd12c2256c0b5862717690a6e104826882d7260c032829b05ba25244b0816b176a020451080e301ee1b04512c1970f3128861fb86dd0e2e2b1c52689b902be10dc09486c1032e29945e48799037a27c6086800e932f12ac2ae498382d60b744b0894912b60dcc36e8717187e2b1c092811f149a292c4dc816301e6001c4f88982899b058c247c6dd05ab26d45fc8716853705ac16e89611292256c1b98bb50f1a319c31389970c4e0dcc1b5836d00ca02041fb80fb14422a4c57a89b502be0464266829b05aa0d046a98301091e003c21b8797837a3712266c3731526019404083f705d20aec07d862714422bd44da815f02321b74094811f0e2e13346928ac70602260c526834315d6292c2228a250f2d359e0328d67015537a640389209bcf267459e4997944203ec4cb42dd85ba2ec26f0c6270c5602aa658c799019e0932532c21b049907fe32381fe85bb299416e8acf02d62ed463388330c4e235432289010d0621141c2838b10c21c645638ac3149a2b144dc8b19114622641ed886916fe19b42d88cb10dfe019462a4a6585ba29943224dd390a6227a532c2dd159e16342c9816b0d72299438d80f907b618b46e489b515ea2c5c4198c6711aa2dfc4808cf390d23146422889e959f2e6c4058c6694cb2f6441986f707ee319c46a8b7f120218241c58be48c8b35e448242dd85ba19146e988070b1a164c22a816b06e6319c3d280fb19e635dc6288acf136a019457a8d3b14ca2ce421b88950d72248c36787309ba705ac32282dd08aa379c6e98de09bcf038c07d8de58d6a378e5d98b9a9bc3125c21b83db0d72065c12687330e6e19e45a84dd3948e373e57a89b51aef04ac0af4cf3810218b453242dd85ba319a5a1c85f1a9d0b76322816b06e60dac1b687a5101a164c2c680fb05ba2d0c567808114c92b3e1fb8acf18a32d4439288db12092d0e306862d07ee2b3e5a18129159e2d3661d815e9687081410381c107162cc65ec8908959f27b46dc81ab086e065c10142dd96f61e9403282dd14ca18b44478301169a0cfc247814694cb03ec0b189b513662bd458a8a4714ca35b428084af0e7e2b3c4f8caeb144a27c2266c3f7001e066c1c68861099a00e408981a11a5607043294a9388aa189c51080fb15ea26d40af8163023a34944c18aeb144a2a4c3cb8a49158a2b0c38b87190db21b4c34785a896271afc35685b09443291c56087170e321b64369868f0b522a5455c8a2713e31e5c225845106d11e5e24b83c319e519165da816b0dba189c38b8ac3158a2c6455d8b3316622b0457a8a67158e29344dc864501f616740af812b101919161b9816b149626e421b89f10d8224244828845070a0e2c43088c1084a191424b891f07b60f0c4368369197a28846338b2311b627142d881b91b7207043cc8bc9020a223a322c495114505ae0b5864501522eec5a18c510f2e2ec43168497148a2e6c58a8c671626228c3dd8845120131465d7845510192d0e41886451776256c1ed89611b9e25246e0849714922b1456180a90c5a372a322cdcf02d62ec45a18bb518ce374c4b089491062189c6bb86831b8230541b58497077a0f6c1748387086e1ab4322825318a13706222845508ae05146a94d779686241c3e18d7708aa375c5638a4d1496125c1ed84371b8206840bf80571b99375e36e86270e2d374e48087bb1735373e16e816b06d6373c3c082c300b205fa6e8c6830e25373e15d843702d606046e6c101020e003a6e5c6dd0e2d2ade4038ab696870e141c482e882d710dc0b544e98dba11546de41a187ee37120b5c1a10202041c00781670b2e16640b58bb10c4e1e04633883b1066373427483f7032e081c6e282e90bfa0e2432986bf121113a60808107001e0dac31384e916861b3c36e86df11aa072c4458b7e96870f6c38b8b43158e21145268901149623543e1849708aa35da274c3db0c4e018c6e584e90bfe1c5c5a18ac7108a293448489011496091446a849708ae0a0a6e6c2d500ba0b6c6e28dcb1686211448482470719372e36786dd0dbe0a0c46a8245120937160cb8bc88343165c0b5859106d605dc6e28383070e0684174888d0f0201641614dc582ee0db412487990ce6035435f823118860a6c01c878d099937061de83db032e081c3cc85cb0c8a194a6decc130e2d27564ce833082d71664032809b177605c40b58bf5086e2ec41ed89d5088a125c5228a49162a2b144e78ac303d6) (ReplayFast.packedGroup 6 0x2b145444aa995ea2aa254ccaf515312a4658a8a9093372c544cd4151962a05423dccb2f0f711d565978754945b2cbc51645c9965e17224c9cb2f1325263e597898e954f2ccc5534a239666288a2facb330be926465998990809f2ccc02747b995c61ee2555cae70f712aa657287b8954f2b843dc475595ae1d5254ecadd0ea92a6e56a875495332b6c3aa4a9795be1d52548cad90ea91cfe569873e951f2b2c39f4a2f95921cfa335caab0cd528b6554866a94572ab43354a23954e19aa2faca9d0be9172654c85c893572a6c2e445a9952e16a24d4ca910b51269e54785a8874b28bc1d2499f945a0e924cdca2b07490da65118368819726ac06549939352032a4c8c9a70195013e4cf804e804b266c012498f932200924bec98f004905464c98024800f25f4003414f82a200340a74cdd900a3372793cf2708f93d9e4a5882298170f6c6054f65928e240a676c06b19d939c62d78e709e6304a47984bd3928e2f4a5e8c94717a124ee43f893a9ec7251c48248ef8b5e23ba494c9291b4d370e4038dc2979b251c5e64f61972a16625edc94717b52dae3068b6a9ce717ec7394f5f92be12a26a8c0fb1aa12a4e3138a929c4b0dbc71246c388aa1b0a69cc1271a71342636e8d08983318ac60c41fd87b607f217ac45905e93d761ec88a29eb7253478f4f59929a3c52385c3490e153a8e1a78ea29d230d6c7514c538e023a420efc1df18a5254e4a48ace890b25744a942b9890a0ae27abc58917352dc64a88b709797252c5e54b758d522dd2406c34d10192ebe4a48bae9eab040464a4bd792a22f5a644c60919113d4e23c83429ea3322c0818bf09e8b0f9c23a8f449e9f0874525c6ff14953d3625384a908de2e3a732c6cf0dba39927a5c149001d27c608289f09e9306640ca84d09e8f06642d84f45837e0eea7a1c0f70d323bc27a0c6bd0d5616c279fc1950495280e3cc824f032a086c00749b587ba18ac0b189b513662bd458a89d115822c5c50181e90e32367c45082d10d221a1c36c886f0092353279ecad103d53cee1538d4c9e73212c44e4f378cda16c2793c445180e09a40cb8f269e6b0a9c1684e718dee220c7384edb9db62e2a799c2a706513cc636f8c3e9e5f23644814d659aea35940f44f2d85da289a6c8cd911aa53cae14682d29e5306c436d826a9e4f08241264f258c562e1a791c5e10b613c861fe84a89e3f12a425383f3180d181e28d86071b693c7628d8db50332134a785cf0b04993c6e39b87331e331bcc4bb4f178c1a18ac39b4f158952129c1f88c069abb15546ae85009e271b7c6cf4f118e6a1acc35386f70b613c3e0f481eb035e06b40c381851701342e2a88d0b0aa93c3625685009e171ccc33c82309e1312a475f84a69e0f21bc4504f059e020424081888d1e072fc40bf4f01830205f409f8bf099bb1ffc39f8ac9163e293c66e4eff90d23bf626a860a9df7176c1254ef98e661cdc77bc5f70caa3bd62d687089de70f244504ef18c4e3bbe7428162939f273c58a89ea9ddb25fc25b8d489dd712a45c7846d094d3ba639987371dcf1bcc5a84ee582521b7c76c4ee382521b7c76a4ee18a6206e453789c79612271a5d6cbad04d13b7e35387329dbb189c38c4edb987a2e1a76cc627187d3b5e2d686529dab1a54769c7151da330f40af4ecf8882093a766c2f111861ff44908de7065d25fe39f84e512fe2b2a765c4e5056a297455c89fa9d930aac1538ce09d8f1a5438c4a5395d6294a762c0cf046126e652689b9171532a665484be9d8701fc0b14ec191f6224c48f4e938dea3a4a54aca950b513afe1d3840706da124275ecd7503d606b45e14ebb8aa2148c29089869d730f2475bc1af03d13ad62fb86750b613ace0cc81ef0b6219b46bd4eb1832a0922757cb5103f61a9c1264253849214fc33982529d5b15442aa85210a4612bc25889868ea71d4c1694eab88f2129a754c07f02b128465268a109d4f0b0419f4ea580b20b02751c4a71d4311b45a384a89d3f0aac1684e9d830205fc06681150012054a74dc05102a537ae6f5832e9d333a5432086a71d2f1bd43994e958e6e1cd435986a71d271be42d84e91894e3a3e60383f509513a3628f852318c53a2e2e2802103253a260638c4a9d0f199c3308264944f289c1b44e85987a1c6265cc0fb19722e2a741ccb91ced386e0328e1a9d03087c6bd4e6f8dc239ba73fcc07094939f609586dd02ba30f43874e7b8cda19e41264e79832e34a273bc0fb02c539d60958c3e9ce716bc2fb8e7196fe250c20d88ea9cdf049c61f4e6d849e093401781a69cd708941274e698bba305a6b1cd630b0529e6013811494cf2af45608b2f15ea29e453384ff09b2135c5a24e67878a0b4250fcb1f143d25e658f89789ccb11f44a14c6b8b5231ac5374d719ae22b1a6f5c33105e237aa731cd290352398610280291a51397e32787369cbb19e43204e5b88de11d41b84e59843e393a72ace550aa1395e46c893c9cab349c729c29105a535f638881e90d9e1b846be4e518dc2119409382689c9f093c126802f1681393649e8e4b90b2301a724ca451c8f2c545014e4581c638e250ccaf51431390e2c0851d0ac5390636789209c7f08741264e3d87b6020469d4e3b8c221b6438b4e3988aa04ac40386dd02be26d457a8b39148e2b044918497112a1c5a71bc231049538d61c4875f0545)))) (q (q (ReplayFast.packedGroup 6 0x2eec1ec8fcf142e290415482a713ce3014134826b156e19a46a54c0b9f6e00a44058591100e04e42328c0b030201945dd83d91f9e29045228c251c8e3fe6169828f052237aa605c80702721bbc23283db092e290452289e7184a3014604826904d60cbc68c8331156e368433481ad035e0bbc6058fed1e1e2e2404289fb0569302e1ed84971482279c13482090d6e3184125807b0306302a7fbc757121137964b08de49fdf228c6df88a09fdb061403d81ea805316447f68fef00523fd64b48fe79fce2e6a014cfed0b2200a40818f7f1fde050c78186290216202c3708d9f158e2b0455f8d8519b6376422089631736203462683dd010a1d1c0f588a30a023fac0c281891fe3214c2608a5516013fbe7f680291efe00ec08581030212202c370859108ca04e44038fef12d22e6c5d88bed0f4a1eec3de84411fe23fcc3418c450e2217845638ac1133a339c5438cdb065e09a42c082ef041e3e8c298807d14de140425989a89fe7240c7c7855c9fe3183431484011e062fc402b82049fdf201c09c84650dc2189c38b8ac715822aec6738a87180a09a42c089231242083c106820b0f6621bc2988a6f087a0da27f6cfb700513fae1ea8fe9830e07aa692cd251fcf2dec5f64fe59ae6159a7f1c4d90af500a62c8802902f93f8620a82189fbb0f5c24b40298b223f840148fc592d2378c5cd878917da31343de85610ba6134448ac0090016054a014cfe10232202c37085910c4e1c5c5638ac11576339c5438c051fc600a44b18de317362dec7e28c4c80531b8408c86270e2e2b1c6738ac1150e2aec6028fe3027e3f744468abf1bb211040c0891500522eb248ac13f023206047dd8b2f07ba1584450851d122a16027f1c80708ca160c2c0892104d2136426d851d018e199c3d985610ac614c47d185d314de0044564874709a13f86405859108723f844ad8fcb1bc53f8608c86e10c4e1c5c5638ce71a06082421b8fcb049d13f602584fc9fbf0f5c6de4fdd97e206027edc19303c93f267e488a095271bec399480b95263edc2c8880b0ac6159c0be80d9165e06027ecc4c10376273452b4fd5972e3f540c04fd798ea0ca41538d4a9fab024404e8513001e14dc2b04fd38892113c7e8ccb5161e21f27e7c4531b1d3f361ed83d917762d3a7e5c439086e1b027e4c08503d20b441cf82ab10f9202e549880b1f8f10e44a44fbb830205f409f809a90173eec2c88b9b101e202c7e2c7591f813eee5498fb7886e042a7dacb9b10162e5a5d9c28f05a52a4e2c8884312ae3ed45cd87e71026203c4058c67172e1d5c3ac8fbb17662a4c2ae810b0212040c7bf853d0b5e16b433d867512063edc5f88f031dd2015c32984a91f8736d41f981a89f6f1d1c5ce83dd0caa1cb434c8fb69f7716444ab8b9b101e1d644058fbb1f8315843378b5f02f93eee0858fbb08823d6a7dfc4ed0dee3ef631b87349f77042c4ab85911f6a2e6c4058c6710261a0c4078747172e1f9c4218b9d07ba18b47db8fb988821ad27dbc1390dbe1c4463c8ac7158228244ce8d8519b60b4c0f58501051e0a340c48deb098211645298cf69f6b255c7d9c47d094d3ec63ed882a9f5f256478a4fad8dee1bcc2d84fab92b23ba27d4c0831c193e9e2d585ad0b9a3e96384872e9ab72e247d18b93118a356a7d1c98b14ea14c27d0c7170c523baa7cfc47b102e354a7cec9af187632ac560857d0e2e13547cdc60d0a353e6677487330e6e1bdc2e686549f2f130c4bb85b10dee1cb27cac0811a893e4e39b87330cea19027c8c05900ae0eea70fc0551c3d2cbe0288b2e90330cf41a1877910313e3e42b885509a13e363f987ed17253e2e46c89049f1325347c3c47b09453e1634986890b5138a64518899079238a27c1c07f1ae23c92087c009001a043a7c0cdef1b3d3dfe0848103001d3df650282d29ef7284457c4f7991aa2b9a71ac2e91c6a24227bbca95161a21ea7bac95f094e2414254841b168d03ae18c80eb08562e027b9c26904d6082c10681af17013dc60328180942f0cc41688e47142d2bd63eb829115e93dbe6f787149edb2e244c58b93119616a27b5c6e10e293da62e184c09ce31aec56f4e6b82c6058407380f3024230d2712c1c5038616c4735837096671e641278197044308841b84b2f805a003a591c09d001d2c863148ca2963f049c58ac82d161336bc0b04b078a361dbc3ac879e95fb1f4c4238af5904e2a445784aeb86b6190439a4ae78f221e143a246198c322b9643688a0852b2a546bf8b93052a30d2571c4c70acd2b862d88adf8986159a56ec5cd0acd2b6e004805700b2068456cc2e90eb71d6c151463b8c8e18ec2d84ad78bf616c256ac4c30c8e146a569c7db01ee2b360b18acb936e2bdc4174ab98e8639c249dc94f127528fe1a48e24946b28fc51a49c3947e270a4e6ca3f13992a5655c8a9495472ae45514a73957229ca52ecab914b9295655c8a5493972ae44e54a7195d629c252dcaeb14b5269657589a4941b2bac50649f995d627e2564cb09159926a658489a886d32c241b4498196122602562cb09160d2ab65848afc93ef2c244fb4a8f96462a3a4d3cb23134d001e591800694db2c8c5904a51964629b2526cb2314a1275e59189d6937b2c8c4de4a2f963e28ba4f9cb1f13e50e9652683a4819729340654025949a0092335cac50cd529f65628a7c9513) (q (ReplayFast.packedGroup 6 0x418c6ad90671dba1a0c82e8de2a0cf00a4832cac71a2635da828c96319ad356e831802920a201dc03580811c8a014c31380e71e9a262c4ab89631ab63b7438b86910d0e1b642d44d5b9c8a014c01480811e9a258c4ab807700d6039c0ab8abd15822aec5438c0518ce1e9436e88070b06160427883170622356c4238754a0c73914014905101020ff4029906188f2128282fc9571e29414682f90510051417e72280530c4e00a423c905f158e344c0b180e701e6416a82fce45101a41766eb8956a0b72b1c5608abf1a26336c6ec8cbd0a0225e452784a1077a228c82cc74f1ed140a666d84fe9c8b3914014902920aa038c829505794a635fa82ac3d90106189c0b18ef11a7626cc61d844d088e391c6638ac105a613fc2808717051a17a42de86591451414e04190518c4e40fa814ce45005240a4826c3d90106189c82680e302c634ec4d98437086210942288e47198e27c46a082d1007627d468e82b6a09b0f640418627206641245638dcaa093282481ec31105a5391682690490052391481e504f81c6058c69d8c3b086e0ef41ed8ac113e206f4049871715b62f243678241050541264069049209b10e44a9504b857605246a9504980a640f4418802901c6189c4b5816b19c61b7438b8ac71a26057c08c8d53086e0aec4f850478db21b4c5145045871e410e10e83709ceb1b7473a504181ce2e2281fc12b1fc940f63c68c67087210dc7e585630f3240ee3e09039910e241a81bc0e7023e057a656ccad0af940d660886831db93f960b08fe5188140ce31381631de23f964d98683198e3f92818c00713e940ae5d388a3172629547b44fcd832e0dc259fc4d719bd014e3138b3f205600a476d8fcd12c6014c4064fcd80523f34816c0831dc93f360148b3f0c4e40ac63387a50c4e2e1c7e68ac119b62b1c6898cbd025205840af808107fa40b4817c445094140b604089c90c4e2e1c55f8dd9158e339c370902d010201940ab80f704d606ac1ca8205179206e40cc85e10ca540b64e488a1114621bc436884b1b7e33dc0dc821304cd3b6e3138b87157630145638ce70dc2049c73784651ca23b6c0328081010601ac03b826b041203dc07383fd1302001c0d589d9138a08145e481990ca617840dc836710de086448f88c5121540ae01489571736204c40781270dbe1e343ac808302c226bc61d8cab158231dc388851d0d06157259fc029167e189c5c38ac7186e115c24b8431084a0f0c7e68cf6967f2cfc014502990263f1c5cd50278c4e2e1280ecc1117093f365638ac11a26336c65e8e6b00ee30d47e0c11b169f039c0af4b3f8c4e10e44a9805381063cc2014c5910052014c081480b9aa60d0c5cb82bf05fe0dc2081cb4f012202747bf8c4302f9014e014859100a6040c4b3827f84fe13b431a86f90e6909fe39b87330dea1902081c05300523f344b68eab0b2200a40298b4f04fe040c04d8fcd12da202c597cb9b10431dbc3d18741104109fe0298fcd12da16440148b4f167e05f459784a704fe1ccc5cd85610f7a3f027e6c59100523f340a28fb702f9402e0dd82b71feb27e44e44fcd901611542c880291f9a3d443168053092e3edc5228dd91482309440584550b2200a47e6817d1bca324c08c8c43174e00444038dea80a71644029901d1fea3edc80550259822372a805c5910052402c80ec05300524074811c96917bd40762c880291ea218a4405901d20430f5c274501d80a62ec2605c7e7065d014e014859118162d3c80e814508f205f40818f7f00aa014c6a9833d1b162dec80fc41d061140762c880291ea22d3c4058065203a040c04d83dd1efe00ec08586290dba367c5638ac11412361466d82d305a23fb40f481eb0a02355c14882a703123f6280ecb4f1ea218a4649817d015e046459786dd100e15842b3851d0d061604656870e98173edc605501b96f6319a7a8cf51169d37fe3448dfea0331a2454a4c0b8b2200a4605900b828a05f2605c0290b22202c3138fcd09d100a60148c0b17793f5654f8630958b086443d8ac513b1302e014880b0b22302c805896d1ffa2ed47ea810b02123dfc048817f00b6015c784864d15aa3f0a80bc6b5120940564008da0a0270e7c0dc5011918e2482807c18102fa403604e888c9ffb368c7ab4c0b80521644605810b0212040c7bf809120163ff4781805b00ae2b547e1863b0882258c3548f57172e143c3de855c9f873f0c1024ffda01600a4605810b10161b84315844112c63d5c5cb87bb120a1a0c3898abf1bb224044228ffca0173edc6054ffd976a0f745b94fd58b223f527f3c21909ca296c4ed4c0b8b223f54014c5910052302c7fe89671fcd3ff66058029101616447fe896d1e0a3be4804c6b5200f110435b4ffd9f6e00a460584371ff940160979003841609a27fec5910d6e3eec782818102fa02bc59785669f8b19f41254c0b80521644605896717362fb43dd87bd1f8a042c08484411fe71ad47f94fc59ffa16446058fc502f93ff67db8ffca00310ec35a4fff837221ec4e68b0e9ffb00a46058ffd0b2210ec6f24ffd8b22259c7fdc6b71bc5302e014880b0b22302c4b68b9b0ede20843a087a31ff6042c25483fd1f723be27fdc591181600a44b68b9b0ede202c41087410f460604173c2e70951302e4058591181618b430a86211ff63edc0c04ffb900e04e4377846500ca) (ReplayFast.packedGroup 6 0x301465584550dba201c55b8e75092e32ec2c189230cba183c30d84d9072e3dda851cc6b0a61428636e8714a13f0f0c84ec44d092d120e241848906e1426e68981609feb3fd40dc5099a0620ada84bc2d31c8e26ca2bac57509fd156e0958c4080a7189c01480530ab61b7c8438f310e2e039c079806b158e30d461b909588621094849ccf7211b0f0c840c44f092d375e2248cf68ab700a402986270ab602041ed843917ba41540b1816101ce03cc0928c351bae367c5638c371b0a125c0f4839b209f10c481ec42519ed375e31386dd0aea122c827904914d613fa5eec3db02561c1c62081610862109436b86d1136630ec6048a4703d6125c2e0844d1451156e01480530ab6375c81e9081010610dc3608bdca10300a40298dd7207a41542ad862702c6058407b81190d82420438b8ac717ba0f648244bdd97ba280a840c6cf0dba093c24589491026086c10e88af0686235418450558c4e26cc61d8dd915821c5c36786dd09162524409908d12860f64822c869114140f621c80529baf00a4029855b0c4e10dc21c86c11bae020c035807702d640f40738b89086210941279045144d40f621b812b1c72057c61d8ac10e2e1b3c127821b043a41526ebc12b0c4e310461f8161087226cc72386830d9e39d4127821b043a375c82a83d9207941560b5888f06e212241f581bf05122b6c0a64dd7a0aa375c0b5888f001e0dc40ca83eb037e2f22722c207179217f40e8405380a600a472280f71f93189c84340538052391407b86271f92014c040908102c60f744d98c091c8e331c0f581e91fda0b4c1688d6d0a0213fc0c48291009a0e7c848c2b7098240a652a89fa9e8740a456040539f9211e401480531e86020c1fe883b09453d0e72290731e8600a27e4c0291c8a189c07b812b02be30ec5608b6d12c641cc07b812b02be26cc313808118762b046ec8e471812367c7788e750cb21b5c3498cd7152a0f745868fc8a0fb1284124821d171d41be425906ea0f70c34197502d944a396a722c029205a02047728e44a05b41f40148e451db640b482f4e458c4e00a4840808320f639148488d9f158e2b045048d8519b633c2848c4790dba423e4ab84a69c8b41ec23c80292102020c2ad80530c4e3d3441b89570dba1c5c61f8ac715820464092811f1412344c66d8e450686354c0b18d6d0436087418482a501e61e94167898b05221cfa83dc0292102020c313812b02c226bc4d98c3b184a30247238cc71bb22b0467884ff09ae41ea840c053210220ec38550818052014c3139081010220ec7a64dc98232056a2adcdc9086e156a827c6dd129242322adc0290c4e014c0718dc9210e156c4f8803b1bae02041ed908b1de2058c82789b31876302456081eb03d2367c2e0839b0cb21b5c6a650878dbe04a476887169baf189c0de8dd702922f7404183d902c634ec61d84451582420e14486cf0e2d2f760a481bd01260aec0d0806319c62f7414485ff04a1375e82a8e39087225243224dc981c600a46eb80812106421c22089631b9204a40ad8c3b15823c947ecc47b094d372684380291bae020407186271b920f7476189b31812391c6638fed03d607a416982d109fe14040c4804b1aae0a441cf8fd89b93420c23c802901c6375c843844112c642346cf8ac71a263722846c6cf0dba204c6bc88aea10f420c0148dd70102014c071862713e2422c843812902b630ec5608f12a117020476189b31812391c6638cf0a10f11e482588370e15420e0148dd70102038c313812b02c626bc4d98c3b13ce30246638ac121063fac84386df18de421438850878052375c04080e302c626cc604862721063fac61d8ac1198e391c84383dd09fe07ac0f482d109ae136c0c482a7210a3534844c6d10e21421e0148dd70102420c7a19050a10b13fc26b8f85085632d2841c0291bae020407181631366331c7238c090c4e4204678c3dd0a0207ac16987530b8a00841468cf0a10339d482f49b588f206f44da4dd79bae41f683e8052a0ff344c6e3507d90763baa6ebc0e30c4e00a40958dd7010605744d789b3187630946638dd9158213fc26b8f3120f704ac31390731e9a255c83cc6dd100e370c3878d1b0d0e41746d58cb520df0f4c4514dd78052038c3138dd70dbe0b545c54b6f8b060cb426b82ef16dd375e1fe80290256038c8378ed11bad416e17889849fcb211c44c4e459b1607047a0824e9ab7341c5c74b99837a003a4dac1491b160874266cb8f0941014e722907b00a6255c5cc4053899a356c0148e45010641e401486271ab63914041805320f611e47f289b501ce03cc82d8dcaa0f713346ad9053005141e64b18de30d061b0483bc0f71de13f962668d5b0052391404180530c4e3f947a6895720a611e436e811f0e2e2b1c82d8d1320eb03cc0b1503f810640fa839c9631e9913366ad80290106014c31380e302c626cc6048e47198e13fc28084cd07ba0b4c168875303d607a414780490b8a0e7c2f88fd8899b391402984cd20e3255c7a644cd9ab600a4313808301c61332837c95708fa128a836cd1320d704ac0ad5069918e230c67050678436223a82ec6910d0e16a26adce45159e014c0148d5b01c6417404083fd1bae2b1c689815f20c204ac01450638ba2194a567c957159d41766ad86270052038c0b18c3b15821c5c73a8e45101a1b744ab4d5b9c8a))) (q (q (ReplayFast.packedGroup 6 0x2cba87bc96d0b1a343439b86f909d943be30690070e661bd45a8844119e13f1e3978ffd0df2066464a8ad51b6a1dcc0de84ea992b025466989f119293d5e0298b971f8e25847ab90bf8f76405a7e3c4391f8d40c64c08a8d06d13ff6749872e9ff740c415a4fc780a61634014896d1eae3ed47fe87e70e0e2ef45da880b1113333c4444cfd8c9a1cda667c065169201fc39b86b709da1abc5b289b58c0623f62ff8fc3098e146a444c4650dde04ac0ac89af1366279c6128c051c8e36dc6e183311a360cbc49185f300920bbc86782d307a60f745ab480b80a6163401480e301ee3fea383cb650df21bd427689770e6d018615282cc80a7018402985891f6a3f1c4ab4557a0ba140c2ab4513a06e144c03480751315155e85f86d10b51144e0b1816101ce03cc092898a8a07187438c434181c6057a030c0530052333c7fe855712b6258c0308301976a01fc38340618052014c2c48ccf1ffa155c4b18bb50f2a20c43bf8b9712b61b747e580610986131c28785030a260c045ba85630b62147429b87c50bc2003c444803b088a363c5208a47149232ac61d8c110e2a1c5c30e83410c1605840af85810afa01d4073880119fa13921a0c03b01ee1a241a0815f1afe01d408f8c348603038c180800f086e182c0af8c3b148e363c2228457111205240de87c3101608141c289068c17046409481bd00c636d410282bf032e10121a0c1631a7626cc22284571c8e05243054301801a0c04066834106860ebc16040619f9623f46698567086e1b044f888e90aba046429987c50c760d04030851a91fb0c0429b87c711fa1572383c6dd1b3e2b1c6898c3707b61c1c24b8163024a047c228844b086203cc5c048898686016419f455780a62ef40298ccf1ffa00a44b586dd176a20c42ab862b1b3e01fc1ee8ac71e621c1c50484790232182e16882a51aa5155e0148053199e16247fe896b106211045da878b0efe2e5c36e855711121a0c47484c3098e143c28185130f3a0a8487a89b521de158c38285330a6e16c4305800e936b3ff401480e313e2057c4d789e7136a3e74405805700b2081419f82ff171d43d61f9819707193e76222849b04d606ac10248e98aba159c28e853701c6334c7ce815e911300a40298589199e3ff44b58b97106211042ab8bb50efe1b7438a8ac71582344c5438cbb02be019403a806901c6039c0038a5921de1c1487984c3098e143c28188890a3a14cc2c0857d0b6220042f084e49113158c7a086ab11d2182e0e282051112182a474c00f11d20c043e350f38ac21474299857d0c76135428d50ef88f243bc5c783e705fe3d4c19f81490581155e094855708f20bfc2664e27918a246a474c8e906de106c1608e26a1e30ef44504de394122b1a667c0530b1200a45da8bbd0dba04ac40390f121e6038c07b86c11bc6158c4b1851d08aa16046678d8ea1e743c4014812b0dba014c5de8b971c72258c7ab87bb120a1a0c76950f18052014c859cbbd176a162485950efa1de14cc29b863b19a6081410381c11e8d43be2b085630a1e144c7a081c1040943b61778c34a1d70aac874c2ef0659439e1de84a09537434c4d78abb02ba2a6c38750b3900e04ac36e90e502be058407380f300d2262c85990bea1cb1b7409590b1100e26bc4d98c3b184a32ac6ec8ac11b86346c2c185810e2e1c5485f85e30a3a196c30e8683196a36ac2b183d3113627c401d8d48a1c7119449150e1930a29a467b886f123d2a6e03280750c1a187428d84ab21c2211c3f08291153543866f58de71a7d434e61290d2a1bf0b4c1688291143943764f78b3aa1b726145c98d7f04222e2286cc07502b1435e4258ce08323287c4dd8190a1ab18746bf50d3980a0cbc49082eb11821f1a868cb970f4a2ef44508dbf16e5433e147828d1701433650c89eca18f187438950bf8e2a1c5c308905ca167039c61a812b158e26746e18d1b087e33da858c0f721613cee147818b1e760b2a858c6991da542963158eee9d4b0efc49dc451092d1df685887988aaf04640948f5280a7014c01490b301064294863895b1d4a210c4098bed217e1df446a90c10252058461d8ac11f42240c3418557188a1c443e3893b0c520bfc6874fa190b222945e28bc69d4b4294863805312b600a47d090b301061b7475286290c1e1e245f68c4d086e3f2c21884251212241442c88c10f8623741b8838f196a33dc8668b0f1cd6115c4d78c0517d54336671833f057e432e4f88a02a1931b044844ea5a14a014c36e80292166020c38b8c3f158e2b04092811f1412344c66d816301e6001c5c489f517da13fc3d290c48efb1b3c36f848b0efa2fb44a78813128622bc44087c31c4e3a941a150c788723e8262bcc57148d431626c84db17260a44861c2d3059e0e4c15b4fa180a642cc01490a512d2020c62986dd1f422b1c689816102523aaa860c6fd0dfe31142d88857120542fe5f68833216a23545bf90bd90fe3112796c8d517d931d66a58a951e5a31d285acbed106623545bf88a512053fa61e88fe8a14b00a4859808300a642d48528439086e1b0485dc94f217327f45f650b580a6314c014805312d242cc04190b5216f100425450b58c5239d2859c053176142c66328f40a15f0a1c6c581c112e942b60cb8248a157223c0078195040d42a626d804ea14f3d0450150a58256058461d8a47135e) (ReplayFast.packedGroup 6 0xc0e0148285221244bc18145599d5226cc6ec8bbd07ba18ac451410f850a00a41ab910901c604ac2ac808302ba26bc4f389252276043c360890511b22e3c252847d0dbe3c9a087c9250256038c041815d18762b044d789e71366043c8909137226544ee85c84010052311431e887f117e20d447f8e4ca26f1b7c6638e470c4e13fc38884d709b61a4c34491371a963cd61e38f34a26f08e4132513388fa44dc89991398802129289bc47d0dfe3114772cee5094944ce1448287127e033c33f8fff884208ba492c12b01c6020c0ae89b31bb226bc6028c2513ce201c36e8c7f1a36136426b84db22661b0448289091182211489b840110b2129472d84451b6e3ffc49251378c4e228c49083bd226b111425251338dba04ac071808302ba26bc6558c2513ce043c77091211db21004899863d038239840568204a26710046688c4511d2367642c890891d3396c1b881bf04a1156614291090ab21b0448288e911aa2e5a474c2850ab21b04884890913e2025409580e3100e1b74474814f171611944d789e7184a32ac6db83310b0606ac1528d9c91d302542c481bd11d22e5c3c58d5b2263221c6da455982560a1401483572212038c0af89af13ce309465591311dc20c0e41a8b970f162ef446a89050d7615643e380d106060db443289009dc31b7c095880708ca394470e8d1b0b0636dc197820f041617c402582f11dc144c60148285221244bc23e8835172e235445786ff188a2412897c0290256038c0af8c3b158226bc6128357100e1b746e18d1b177a1c5c38a86110c3a1a2454a9079887a289a772cf8b171d39d64bd84dd12f10a16014835722120a140418ee50c523cc404186291cea038c76189b3181211f483c908b225e1b3c870512f894a44b61de8b47225707a40d58d06a0f3038c7618c3b158218a45b64ee580520d5c14280832212038c09590791dca100422089f1007644ac36f80e302ba26bc4f38cbb0d063c9c252512b8dbe020c095815d135e30944f388071cde11947288d1b1a62183c30d8db70cce352a83cc08301c604ac0ae89af180a32ac612907908021294222847d1cb6201c36e8dc306e6346c2c189231a82136426b8c7ca0f3020c071812b02ba30ec56089b31bb2331c72389af184a189c6b684ff09ae41e423e84a5077a2e3c16882d311421024153828d1fa141e60959078a253396c25251278dfe16c2868d0d11bb61c3a6adc63b0a66356a142c2851779439637e821f1c333a0402b828691d310040de80951c310a162c4802906ae038c14281270dbe2e2c84389b1135e30ec308862b0c3a30946558ac10e2a1a0c3438d7f152a29c45cb87a511d212ac79d8b930fc3211c3f090fe9e7720141558581065a03242984d5b8a1e18ec355855c980736d460181d0850b00a41ab80e3088227c401d812b02be26cc61d8c091c8e2b04142862b00fe0f746cf871903d607a436b86d10d2241746a68f3b13860d8c0c94285805204ac071815f088227c42c48357037a0254872847d2246016c56a91250b6218ec37f8d5b0509449637e8e80a2470a246c586fd048218ec6da5121819a053288fcdd91141447604a8149037a446e88982510c76338c10f9119832e093288bc1bd09ce444a88ac7170c223e12889cdb504a244460cb8ce2a21f1854572510d90921884451423384660db44768906a217338c6c55109907a00a2883c4d710da160c4918a891675263e03b898e9fef3fdc513510590062e4a881c1ab04c5440654a8b2911a143fe148875492fb30144be50fd84a217dc14450fb80ee30d287cc42519c143be6ca891ea1c335c438b50bf909217227fbc2ef17113efe35a890885bb020c16e4fb380be36d27abc11f17013a5e10f824a9aaf01fc5da4cf18eea0b02405ce9716a1014e5078a14805333c4405802900a616345cd84391aad379645088a31226212442390e099e300a4029884388722582405cf5700a6163442189610d6a37945cd876f101633c2421c43900533d5c029858d12da00a46f28b9b19e2210c6abd0bf18cd33c635a858d17da1eec3de8ff300661572421c0530b1a2e6c3b786b510173fdc3d1402980a616344058acf00a616344058f57005225b40418fb3025205845cd89af101e32ac3ac884319e21574396851d0d9e31da678c4ed0dee1cd2421c80b00a625b42c6802910863ecc5cd880f0eb21d1c7ab8083025205844d98cc71c8e30244d78cab184a204c3f3860d1aae3eac2ae83dd19e23fb428e81e91bd6097c63b4d578c1a1adc7df83dd1fda313625384451bd5202e7ab802900a625b42c68c4d18ce1e945cd880b101a1f9c095815f135e279c6128cab19ae04ac37784650b02160c1988db704d2199c06384d909b60e7c29882b5131a29d2626cf570052014c4b6858d0106355c5cd880b0fce31340b187890eb226bc8778cab21f243da877cd5700523d5c041805312da16345cd880b0fce31340b18759135e32ac87790f98dde04a42c0851d200e1572877c9b3198e391c60490ee9aaf00a47ab808300a604ac4038161135e26cc4f38c251956391c6638dc31a3643e487b86ef08ca36dc2c0858304d2321c6ab84db0cce031c1788531219e29bc16989c706d20f440dc50f99eae00a4041812b02c226cc663805312da16343068501095643e45f6863517361ef4276855ca1f33d5c029896d0b1a)) (q (ReplayFast.packedGroup 6 0x18ac03f8c40860300a441f830086071b7438b8c3f21c22b1c092811f01e630dc61a8ea519ed00b62d884d1038200b4888430180520c0c1a986450dba0d34770808320420c0488480950ac61aec5f650218d061b0438a8d7181ee35c2180c02906060d341a98ee101061b74322835107b2413431383010e2e41245634ee18c8a02542c4802906060d448848fcb0ac62e5c35dc7c11209191601483030c8916460798b88898b08746874303a1660c0c01484c506b216441409109012a45c477086bb0c52408235dc567086e1aea8b8c029098a45be7e58280a2db04dc15483308a6b158c29a8566a2cf05a48888c42a16700a42628439050141ee14882cc9dc32ef4181c029098a0d64140910906053b660bc8567098e310a181c43908aa1b746c78a41180a0c0c55b452b9f962412262c8070dba442409590b3098a115486b890511822adc59e899d1a260cbc186815e898b00a41ab852b010604ac40386dd012a05844d78cab0b021474262883f0ac51aee4848799032a3e3a262c80702561b7401483570a56020c0b089af1956160428e8c3b158230944f384c52166025434186c1188a1aec388860d0c52100477081c11cc220fc3c484d10ac114ae2628bbc830f061c0c28cb5144e16a42958b88898b04ac36e84c50c4e459c71c907b09d23b6405e8375078601dc035916b971245a62128a26a2cf131409586dd00520d5c0418ed8a1a32e3c25244c5a16604ac36e80950b12131483d851d21ae158a262c589216604ac40386dd22120254014835721a201fc73890d70ace158c262851d0b022a2c689815f01ee28944328908a1af1a0c360871501ee3b42868c58902564342859c439005220fc014812b21660d5c04190d1900e1b7404a8161197626bc3418cab1c852dce5cb87a521a21c3c4628ac715762afc4ce8c051bb2346c48d8b73174e21ac86b516589aa160a8b1c06b024605828b0c1c117e2086c1414b2381222c8a8afcd0f1cc145760ca8c42a2b706ac6da5111832a36d27e2c6e1024e32ea7aad111215d14d629a8bf102f2310c26580371f8a16c229acf550a6a3d1a8abcc43037a0a0a83dc8070dba115471c812b0b022a2c4ce907aa023072c1444fb7918e23145144de7900e370c6f38996942f11841538a16932f116c808488985a60b4415490ce812b442404a858d11123edc8a58439132d452e8a986b5229a1cdc7cc85ad0b9e157448180d30f8214f24cbc889012a1634884899722a5401e42b89089ce7135c30b84fe99bb083422c8268932f3edc014835705020d444448835012a1634884899695733804484499781c6265c35a8ab909d9265e041812b02ba26cc6638e47229a3ba44cb85b30c5a0f7428082d30522008c66e4ab995721bdc3d187350e8239ca7dbc889012a16348848b65a2962d9437b84ec911300a47db80950b1a44244448bbd22ae401a8acc4d918fd455e21c8ff2a00f22245de80950b1a44247f9900722ad375622b8e3c911302542c6910911121ad439b87330bee24146ea8908a2af00a404a858d2212038c1ab83510106201c0958996911310e44448029012a163488480e306ae0d4404188070256401c4cb4889887200a41a8880711114556435886f056d293652684c09fe71ad47c987370e66157432080330cee3fca8a9cb7109da1bdc8a8c6350e69453e03b8b88a29b3ba439987370dee19528a5cb651e321cda8a4c6b50e661cdc4bb91478cee24124cbc15d0e661cdc4d986cf0c1a331c69885010a3a265a444c09522121634071802906ae0d444448706a28b0a341e982d2a263048c88bc11d1869025601480951f6f3edc140492997da23540148835115e2dfc43f88a5188a24a282ac6a911ae240a701c2ab1eed356e0e580628ab32fb4058c8d51f42240a04ac5591c061b0404a810d005244245de883f17da24244828f8f0f82157204ac559005202c41a8834d2212038c1ec8e030d820254041862702c626cc305c9091bb2380204ac0952212380c2ac86c113fa2e5a180c02906a20d342c480830c4e058c8439054812b156470186c1005202c41a6835113e244240719145209a2e5c3c58301012a356c305815f1876291c6c78457037a44c4484460b812a046409491170c1545162c486dd2287020c31390e09c0700a4058864588720d422acc029016210dc1a840b1a21200a40588e0306ba15648a186c10c89450e21c80b0a28319242d8485b90fe22042d8885b06e144fe472867706e222044a145598162038c095815f135e301488488070ab1380e21b80b08ab3115436e892108720c0e7e58285918224120a7c8d71209043e13581ad1ee502c688480e300520d5c142810f02563aa44d789e7184a32ac18186290162156436089f1211624144848f2d0256201c36e858309aa24940a784651b6e380c198492590b2396c49284a511ba2d1a2acc10f060618a4071802906ae04ac7548c3b158226cc6638e47181226bc6558c2500fe0a148848fe90ab2421489e847d106a2fb446a90c1115d44f603f8f30a267241448488d911ae216442b83710b622204897c6ff128542163148fe907ba140427f81eb1fda0b443a984d7031213041539085149e1c44368897a8ab304ac40386dd1b86346c2c18711196a135c7c24303850a0c0c360910912122114071810f00520d5c0958558924b3964727821d11d9) (ReplayFast.packedGroup 6 0x2e5c32280fb1bce141c04a850909362b746ed8eb30491142625084451cb6065c1248207040214240698a9a8a0f00a407d8bb5172e1a0c306863b0a0e2dcc33783bd205e2a6a7a4c80702561b742328715158e2b0455d8ce7150e30146db82691c3a160c4cb89230be2012c28f852310d63f9a6edc0cd224200240884add850e19b4857464580521a0c3158719158e2afc5048dd9176a2e5c1ee807f174e1e9432290a505a2047407a8a1c9337281458b484380ea0a3c84b815c8b1b1c3c6ed8ba68a573cd444444d1878e0a9c437899a812b0914121821d20fa2e3c1388d28805b0f5c169402989a200b401489670b1a02547c98562805300b42c6809515ba00a4295903300522b74016858d0a5602542b18567207e173639987371df21734749450f96a21cd2014c0290a1e0a04016884295bb00b42c68095221214ac56e8eb58e661cdc4bb8679049d2b76014850f21e514ae014916f0a1f00b42c68add2212143c2958f991d6914ae0148f49069a143c016858d0a56442456e80952116201c22a812b07b6020469d830d190d3d262958f490a1e00b42c6910915ba025475a84ab20a6422e81f8562a0a7020c1ec862d2276422a81fc7330e6e19d45a850339f32159a7a4c4370a55143e2878bb4975b0ad410c89dd13f5143e5d6852b005a16348848add1e92400467e90331d6a3e5c379850f0e5940ce03f812907b2115c3778d8f1482291452389e7180a30247238c3b1b7209a480a8d751d5206b40d780f301ce08d44c5800703d627d431282b70b520b2c10990cea0033a547dec7331f4f18fc7494f49a21200b42c69149087614aa75ac02d0b1a2b7404a856699df015c0074bad80520d742954add8a5600b4494d0010d6d20d60ac867b81022ed229ac6f91f790cde6bd8337050514ae016858d012a00a41ab835109a214ac7d5807f0256159c25585350c5a33ba29ac02d0b1a25b45b2452b89a200b44b6858d012a14ac2b185670e6e1ccc7d38eb48a571344016896d0b1a025487b873315ba3a4a268c02d20110c068b681b8805b025401483010a5620fc494867b17622fb43c487a5175a00b41a988350ac6159c29b84ab09a218a404283d70a0229ac6638a091b0a2afc84282d105a607a40f589cb13120aa4153828f051a064c2d185c1172a06ea268c56717e214d40bc891502a6134402b86490bb636d229ac5350c7a42c241acfcb175900b65d6867b17da2ec4014883f107a0c0404a802d0ac61f0441a890306ba3e8241ac439175900b633d8bb10a56020c5d6878917da24a4014883f106a20f418080950d061b047a086bd0d5621fc0168be91df71b7c0948cba97d3122c897402da07e45d430686290dfe00b45bf87c10ac12eb633d8789176224a4014883f106a20f42958301012a0a041a8808302562fa45d686c097d3159c25581611366331c28086291e921e625d6cf4110fe1d7436f868302c226bc61d89e715821c44306862908022fa42528197088a2eb23aec47d225d19ee4948029107e20d441e852b0602025489b86c10ac6159c3ac875d06b21e8c3a187710cf614f400580dd1df613423aec929226e414c0148835107a14ac180809520661d741a65033a0a614ac014883f012a24a489b86c10ace12ac313808307b240cc89dc501209229aa89bc43920a700a441f852b012a0d5c140905306a124a6014892921e710dc140508585a20b4c1558291172524a621b852b005220fc41e8301012a0d5c1a880f70106058c4d98c3b1812391c6638ac1088243cc31485010956159c34187110d9e421449450f3888214ac0148357010603dc0b18c3b158226cc66389af13ce0d4441f8835107a0c0404a913b0c4e1404255856721e604ac89b44b39b06289c2598a94a2f3061461a4bdd889a0a9c198475d8c4e0d748bc875d01022f728bcc6270dbe421c798871701e6039c0358ac7186a30dc84f904e910710c467b475d8d8245ec12791790436087c4fe86c10a7a15943ae8745110616c42ec90c88ebb1d74864517b8dfe1bf42d881990f3145e64a1824f04e2120c10d83f7111e37128bbca25180e3b92879c47d188a208c62050b18dfe42c48795175810604ac0b08c3b148e114c36f8f31092e32ec307861b077e0f2c2148687145145ce36b86d1216545c66878d28a2c3039c4c54d73998e35ca879d16102f142ce30d8a948d7706f46bd458990922d6a295c301012a00a42c4852b06a20d4c409883d172e10e473888d516ea16c4620848b02521b7c86b89048a570c0435d90b312922e5c46a852aa16710e435d50b18382459a33dc6750cf541364028984a043310c05381788cf719ec5bf4ee19a56120c6bd48e19316155a35dc589060202540148957050204ac35d8e71106a2e5c3c588d516ea16c4620844508fa126436f890512021a0c36080f702be26bc61d89e7158209ac38881ab177a1834443862b1a511aee5de8029050204ac1ab830112ae162404a8835172e1e2c35d90b111c2158c2b385370f8214cc26185b1188211f42388231049d310645786011279238609590b10d7a1e743418cbb0e2a0194034807f00ea2b1c5608a091a262a1c81b815f21e62e2426382a121ea301c216843f0622129451383bd0d8f0a9c16646bb8d9e1b7c23e8e65115e238c47087c10ac6158434185d3098e1b1c2d8879d054222141b890f50c8b))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc6c5423384a20d241a78d7d0b8211e411984a5171e274c7a4821d179e093477281ef066e362a5e7c21d0d7e1ab42d881c11852362c19b8bce9e9309441a4834f1afa170423c823320c21a0c7a48ee4a0c309441a4834f1afa170423c8233094a2e3c7a488d920c21b3c7b787150fe21fac5638ac11a26307c28990a5a22e1cfa830c8af127e0ce4144423384a20d3c1a48d7d129a08cc7a4cc9d0fea1b7457c8f4915ed372643783c71141244e0328204866f04645d2423384a2127c4a6834f069235f42e089d308f208cc35f86ad16b216c441781c115f2344c19b82431a522f242fb806511d33724144433783820cdc6c585f70292051c730800e846711e4489823320c209340178199032e04440a380d1050e362c30185b111d219dc2115061843a086c10f82410222009c0188bc9038206fc2d881a506e108ce4898479020a27c40868149037a0a246c58679043a09045e48201192a01542fb86530b9e41847a28371071a0a843a08232a0c3218c3bb87431eaa0d1a489c4791226093a4e9c47901c603dc07d890b0d82244e10e821f14061e645128149037a06641b882890b620afc3008f448b8301fc31583dd0b82038c07b80fb225e1b044a68799030607ac4e88c0913a6307c55f8b19105a367c48988a08b830f74315807f1d863174852901f20c226cc2f68659073e01246a68c090b8207aa897c62b01c603ec3608799030636ec893c84512113f0e1528c5d121612941d48fc2a03303dc03f8ec3187626dc5608af721ee445488b912717261dfc80c51278fde383288bc7d7105d43de349861f0e31406607b8ec318762b0403f90e10e2a184c30f9018a163393c48150af8fba20a26bed0af08f2257c89c8251069e0d2485890f7077a2d1c45a88d908421fd448580831d8626cc4db8e4715ee0b446be88290fba3efa88ac7e922131f344144d43873e01246a14d2f83d234741cf80491a5d35f67618c3b158226cc6638c09010618a46be81e90a02438432c85bd073e01242f68d4ca1ef11e4879c95f094942c623c895f120222d425250af92be11e45d584a5168e425e45a88dd1201422e4db8af7105141f6300860905112f3e5e78f9b8dfa449a7a9c855120126b64c089ac9b270f7483041a590c206941c647798dba1fd47c04251858211e475984a1094e0ef44af87791b263e6c128828903560eac7e19061171e06f420e833d1c223d4a830c07f0c56058c819c1e9181226ca7e1c0e301ee03ec10e86c106e20e0c3cc42519f36364c3bc8479094e25344af84a1077a0b04759827304a2038c07b80fb043a1b0426690330f3201fc3158ac71b0f060c6c342518cf209cc3678479203e2e3c1f3841d067a3d4c70891430012015431d8fc30b5609427cdcd930ef211e4253895f1d660b04143890b0d9e3e6c266901f80fe18ac8704f9b88f2364c1438d8b0c0612841d582c10ef2129c4a6895f1d660db420381ef0d9e32743fa897515f22bdc73d8f499a26304428991151edd364e23c84a712be1de44a682c11d6604640a481470dba32743fa800f1b262be45768af71e92344c6558c110b06135467a821d032a41f44f8824d121634b401985a10d06057438780831f3533d607b8db28ef311e4253894d12be12841608eb316fa0ff4315877902321b7438b8ac71a26057c07b821d12151de623c84a712be3acc25083fd07ca1de480f82871a021b3c67a90538fce3e0280fcb7d08f2407a3bccb7d08f2414a160c4790942129c4a682c10ef1414e80f8d8a8ef30f941fe8b7d028a11e43bc901f883a0b6c19e4779828a34041a242c188f2129c4a682c108f205141a242c1858211e4250814507521de46784f5581b6407a3bcc3a9001a017402a8d8b051205dc20e867906120dc411787c31ea90b0623c84a7129a257c25081451d660cf47a983a90ef20b04004800d00ba01546c5828902ee19e440c825121fa1eec2d58fc306e208bc7aac3851ea93f0e1b6821d080e3f0a81fc6dd1f0140ce2668ea7094e0a244b286cf1b3d31761ee807f18ba0b42817c07f214932161de8c85171d3d5612289069e971b5c3884f49905a2be468984cd00fe0582759c965094d3a9e5a3895f0945317650389b702c525ae22b8d8e812b0254014896312d60d4462e4de78cda25d262ec6270d061b743878abf1bb22b045438ac71a262af45cf87e501f615542a884af095a148428f8a8121e24184094815b1ac601ac4008eac92d70254014868312d6115476e8ac7186e344c24b909f079e2dca5abc6e1024e3944135840d16ad2b768b180f9084e2b740b14b73a2c603ec73b842515bb057c03b911719ed2a6e041850092d7258c04a862700521a0c3f280fb0dba04ac403870f157a2b1c5608b9f1a262a1c2aa815d09e2160a3bfc6d30db22a52283c5cb0ca50256341877f012a25ac28380290d0603ec36e87151d062b1c0328d1302be046409484370d5a1afc31d85b1038236d41218f54906318745c140958d0602543bfc62b0e322b1c689802901f61b267618bb4812b00a44b186c90a0e0d4407d8831176a1dfc5cb8ee308f22a6c04a8add094205245c783e705fe3a9a54dc63b0cda3a040fa84a08cdf051c7a5464582320a1a283c6830a0e115436e8715158e30dc6c78bb48a1318ac1ed8c5c8a0f00a434189630a7e1b2436e812b100e3d2441e8831176a) (q (ReplayFast.packedGroup 6 0x65c0ca919f1886362c671859b06be05fa8d0c3bd00ca021403e8071077e0f2c21b83d9231619242d88487043e020c7a0810b049d467e0df81bd2301467630786d70e2d466e3fa8f6ea32724144588906a2e71c548b98718a03b0194042807d00e2020c16383bf07b20f2c24384372039442e5e482050ba218f42d8501d877a40748c586490b62195c8c9910b08721ab2874c99d21d1442e1de821f2216087c7fb8b770d9e1c3c563899d08aa455a885c353028a31cc6e681bd1b8a442a8abc807114e0caa80ec0290d061a5c34a918b0c92256c2d8821f228e2dda7fbc21f0dfa2dde12788f39b9a041c8ab48a785da3fda33ec8551205121e24383bd00ca021403e8071077e0f2c04183d9086e462c32485b10cae464c453867d00521a3c01486df0e2e2b045438425144e2e2454a812f0a46135c2be48a7a03a2bda33ec6830c9216c48cc8b5d049e20bc8cc882d041219f42b284ab0dbe1c5c5638ac119ce336c27b8577233e09a2243c3bd00ca021403e8071077e0f641e58083086e462c32485b10cae2ddc8cd8197233a2b1c5608ce7183e20b44179199232e23cc453824f041219e433f87e70dbe1fd47a484871289467e3d3844919ee445c3f8898491e70dc411288f2a327183c8c9519da306464c38c48f3a332093a453c8690772220410284570dc23dac45588a715822aec60f8c05105e247c46088f31205466e103860d0e322b0460f882f232e1e648cccb5d0215465e7a087d90d5919260cc8649040d46564a38f8b1921464e306861b040a081c2d48197032a262c65a80b50812463e00781c306e1461e20880c517012dde014843700ca0ef45bb91870daa1b6c8c79191881a289a8c7cb89152a02e4063861b095a1c645d0854ca30f1c5455e8ac1173e2a1c014840d144e2e2405c80bf018e1534278857ca2d7115c3708715157a2b1c55d8b9f19ce30142068a27196a272c5c48b2b017202fc10880c704d615440dc85f31246247c3d388f311a12dde8c58b771b8a2f2410281990c1a16c438c8ac719ce461c681812f22d5461e673894f0dbe3d244098bc5227e22b449e4f4988a62ee609c826896ef462c0d5918716ee463c103860d0c921c642d88ac719ce2ee4722800900ba1b7c133844508a60fe47a44bb986de0ec444081c31b9a2ee4338866d17ed2ee61258bb91c5619e45fb518f83562ddc8c3918b0332065c0f891911102463c58990b8a323462c0cc85b1032e06ac5bb918706e2239421c918ca31f22fc3c48866a31b2c4c482518b8c7a08141039189838a071c8c0518796ee253a8c2c9cb152a06e436a8266a3071b6c3078710a303065c0ca917f86e2003c20480b517012ffe3418b5917fd45f632c85bd0b5145ee2c7894b16ca45d68a68b70a0231bfc808516f8dc22e1c308871522871a142d4513b92923e2a89bca65040144be36f826aa18b046c61a5061981a0a0a7ffcbcb16a13f0e4a48bc69e9322341a98d529c5b24f4620888a9afb36c44174cd988f60d242514c3f88f20d3c2514b558dba30fa233cba31d850eb67398a95055f27ec8624233974605720f9c47903e60abc119866f051108ce0f98251069e0eb407b823308f2259425283bd069235f436786fb0df23a4c3fa8c9d17b22be45768d13141230145aa8b8f0c86102419b80651b6a0eae2ee8908866f057416982d1008a047c867839910de248a157c1f304a20d3c1d680f7046611e44b284a5077a0d246be8011066e1bec74987f5193a16cc57c8aed15e2344c5048c051bb22d545c7819d0c8610246da80650142057416982d1221e011408f8291219e0abc1cc886f1eda247219bc00b03e609441a783ad01ee08cc23c8965051235ec19c833712822f2c7ff41f384a20d3c1d680f7046611e44b284a5069235f41d584670012002c0f98c85080e073c644836d0b5e08bc1438339066e2fa2642c1c103ea132e5ec873083e700241d580f7077a259437d86f91d262f640e7819d193a2e3c1f981f503e62be457884090e6e344c5048dd9190a020c2cf815d05a60b442658045023e433c2ef886f1987211444d4c858016161c26481130bbe00e442e829e88cf09441a783ad01ee08cc23c8965094a0ef41a48d7d190a1b3c37d82730fea327457c8aed1a2628246028b55171e06f4204800f05fa108c460891b124221bc2338a3b147a35044fb828d05a60b340349154990b08cc23c8965094a0eac1d68251069235f41a78c85001a051c66c8287171e036c03f81cf0bfa1cc435a87dd1cee3f0c4db834715ee330a642c3ab001e05240de81cb050e101c5ec836d070a08bc5e7c67f12050eb6119847912ca12946be825106921ae45e783ad075623b6203838512110eb611986b908f209441a4834f1afa25942528bcf075a1e640718f490436087403f83bd11da003c01d814905121bec7498c9d0b662be45788d13141237640ae8c8505a2047c146828f1c5923b611986b908f209441a4834f1afa25942528bcf075a1e640718f49043e087403f83bd0022043447686fb1d2632742d98af915e2344c5048dd902ba32141688045023e0a34716c291171227ec580915510a6226a476c7310e66167c4bb43ad9e92087c10e86b90706101c1d683ab1c5a068c74985b105120ce45f4890511da1d0444389089e931ae47278908979f11e45c789d3843a09342e0c19503de) (ReplayFast.packedGroup 6 0x81430684a9069e1294659917f06e6111457c8aed15ee26746028c11170a11f43fb832b114e46061cb8c4ea2ff301c72d91578fee43a66f78b849dbf0cc472fca13105932360418487077a224a38fc6950e1d014e0428083090e0b1c1648065077a014c5e482050c9e0f1c1e98e5f0e3e224e14084a88e3f021403280831792081472f8b5100e201f4646858f0e3e1f744178aef15f2283c4ce889321d230fc23e88a701d64492449c58f0fba224c61f88a722ae03ac2228e80991b021472f8b510c9e1744041807100fa3b7c64e8c8d15f20d3c4ce88a70fee0cb4195901d0232111460682889cbf02145a8808300e201f44b6872b0e4225944ac87db191a0d3c24e8c5f114e1fdc5778af9141e2674075832b08ca3a02646c08300e201f40328f7102fe00bc4468c43203a284c64e4053810a121c16382c9077a014c31b864f16a207c41e383d3191a25b4393872b12ca2564041807100fa1f6c72f917f069e317c45387f708ca2be44ce832aa2ff020c032817f00ae07448a6c3b10941397e04180651cbe05141a7817e9cbf01c403e88a70fee397a646c0850c8607c45a8864f0c6e020c0328c8d187e45342cc8281094609e40bf514d80fa01c44538085181a190c5a8864f010645343998edf0d4a1a9c64e87db1ef73dec075514d914e163c39287f90fba397e4148aef141e03ac10f824c991b020c042807100fa019472f8c8d1dbe163c3ee882f15f22674874d01d069e3e1a80ec8a70272405e3fc832c9dbf453435284410d4d397e2cc8281094605fc1d880571c893236042808300e201f44498c9d15de283c64684ed0e6619dc72f87db202d32363ee8c8d17b21ccc72fce7b095203ac453834e991b110473d8ede9127224c0e1c34f1dd5014e0428083090e0b24038807d00ca0ef41038053032a066c0ce81c309520d3c1408ce90b1e1fe43ee80ff10522bbc5078319087a12944538c07191a396a674c7371cbe1cd2449c7f708ca224c2c741c3810a020c2438065077a081c029802f033a066c0ca81ab058e0b24038807d12da25944ac835b078e0f4c0e1901d1b0605dc08c86ef193a33a457c41c3838206fc72d8e930b620dc41158409050e289c08c81450fea2e2464e90e915f1014e0428083090e01941de820700e201f402981c1037a310c00780b51712070c1b98197033e3a4c8bf835b078e10ac513517f8e6211045ec41c3837a003c0df81c1077a396c1b88227050e3a4c37d85dd03860d6c45f8f378ee2206a0e1c3c707a645fa029c1c306ea014a72fc6031e6d224e09c8331184a1f74576882883870214041848700ca0ef4103838f078e0d6c0e184a9094a0d3c1408c07112606a464687370e6a1a9c3018708991b1fdc2c781390fba323468d48938b5616b42eb87090e61070e0cb819f0716397c220919880a70214041848700ca0ef410382c7059201c403e81c306da0dac0cb819f0716224c2d881c50c06003c05a8b89144e014c217896480a71cd425485990b1e0d3c09c88a70ff21f74196805301d5224e0d5808300e201f403285af03a2015c44984410d49224e4f088931f4a25b41ad901d02fe05dc2c780e30dde327434f87d915de2bb45cf91a31a1540761a788a70fee11943ed91a701d53e9625484a509220d3a449c9650e6219dc48141c3810a020c2438065077a081c0d5807100fa224c0cc91890b621a9c8c781c312ca093c39b81730951278637989590e61070e042806500fa01c404182c9090e06ac44983bd040e06648c485b1231e1a9c4f08fa5038637341274fa5a3020dc4127805d00ae1024071810b144e1f645c4882f15de283c18c82eb05de0d3c236833c93c3020c2cc828112da3dc4123873691270ef410381a90b5616b42d985d713c24074449859912da1cda449c8931f49469e029832a9127163c37787090fea1a7c3ec8731105a0d6c5778aed165a30148d18fb711f6224c48d51a38c2a135c43685f4a03b256473f49e192ca1cc43848e7e890f01c403e808500ca0ef41df83d90796121c3278205040e40744f085ab0b5a06742eb819f0bba45fc21d895d117e1cc4384892d120545fe0df81bd22fd08b6007822d0379278604280650c9e081c04182051cbe27841b5838b087646628cfc1c10b614666327895d117e1dc4304881b0f4216c446b8f529cbf193c014859912ce46845fc87350cda1b2a4f0c08500ca193c103818301060814038807d2332397c21d8d830c9e27845c48427144d27860d580ed0a4604bc4f086cf0c0609942d889ed0de62a1c3fa858093c325740d587310d062f6411f860913c222fc4f388ff04c62f5422b8bd09cbf193c74981c1037e0dc42048a27171203b42918e5f099725742654e5f8d3e1f64417855114fb29f457b4bf98c9e257472f8bf90e6946662c7843b230d462e22b84550289461e4ae86b51cbd40760428083077a121c03283d90c9e08141038197032a01f403883bf0796462c32485b1231e1a9c8d0919f0592461c80e518f844608948c751878356038c0858dcd2332070c3ee8aef15f20dc45078ce708120c645138495230e2e240608262a34316644b38736a03b1a9c1274867917e1d5c433448787960f641df808300e201f40428065077a121c80e8437231619242d8821f2342468c5e481bd234b373412451a380ca021403e8071231619242d8821f0106))) (q (q (ReplayFast.packedGroup 6 0xa045dc836d07e20e142488d4f0e821d0c5bd8b9b0f46165a5dcc3710836240448285d50eae2192203c6830d2a24142548909094e106c1c283a7171e101c5be4ba9850200a44ab8bb90d061a542548ba912112ee665389570502121c62886270dbe17d40148711158e2b046738cdb1ee234dc7398501096212bc25684a708f62ee409c90db0ffe2e7269bc957050231440428f14977311145dc847a994f255c1408f1e973b2a1c66d8f0d1a7917d65ce8487050217d44358ca68beb2e7414085f5194f255c78f45f5973a1d8424382810bea183431380a70b2e05fc0c08b11194e301469b888d028600bc0198606994f00a434b8ca69623189c2cb80a70c1a00a46e6810700b6015c3c58f1c8beb121c01485f515762c4438f828112c643c425445f5973a30142fa8963038634de40190e28beb00a434a870f090e2afc6ec8c0519562004491891b08c6117446288991b5613842fa825d0b052e7624380290c562e744b189570d2a37725cec6df090e2e74014869505023bf46288edd1582336c543862b1eea1d8c3b4887109ee13fc0378d369eeb121c5ce80290d2a0a0477e8c511dba2b0466d8a87157618ac45b83bd09b23dc46b684f703b217d469b88051f0d34de2c1857b025e34da77ec0290d2a18ac6eec6e10e262aec55f8dd9180a21ac370862b1002313c48d846308ba23146d684e1203931462cb8fb4973b121c31587610dbe3144434876310d61da46ee88d50e8a2e5c5ce875709fe24246638683157e1c426eec6df120a1a0c3888ac1150e160c09c847b102624f2628c281090e1b7c3158ddd1002367c55d8abf180a3764491891b088a23042518901077a31426eecddd05023d626eec4870dbe0f7445b4ba9870a301c25348b78c5637746cf448780520a048138969177a22dc36f90170e222b045d48f71090d2ea61408969216d2b1625785008fbf1e945f647cf8fbe1f3c39f48b7850225a485b828118a625a45de8029204e22dc7518807094e111409c86df0c522ea438a8c79158e2b0455d8ce7150e30141348f290b061604627899709b2148c28f8ac4916f3a8c62988070e0a04e425386df1eea12a458983bd07fe2d1c2008085083618a44808711116e22a45638ac11b0a2a1c0f4858303563bf2813c6830d2a3dd280ec1b10be93dc666d8c8d80de3392243cbb1050225a40148b6f0dbe0a044b48bbd0d2e121c2228f710c521c4455e8ac1173e336c64644878dbe0a044b48bbd0d2e121c38890178c5242da243c28112d22ef424390b69ee7183c27f4487958e339c6c286df010a18a47f48fed03d2121c0d7842b19ed323636f828112d22ef434b84451ee218a464687109ee310042514c8d958e361434b80ff010a18a47f481e9073606c427f8d0b085613643e887e319c12dbe1de84a8947b04e46f544879ee604bc61a4469824e05821c8c53f0a0d03ae22e8a2680a701f4038848700a62dbc075802912c6255c4b48695078e189c1e986dd0e1e2af45cf82c98fca10b467b8c350a4603bc2a842c7900e265c67b8c350262148c2c040eb96de014c24382c7059201c403e80eb19662bbc57c8aed141e26746028391129a1c041e383d3114e1fe480e842d065611a41b48a3c87231fdc1c88c8d07a6229c195832d08b633dc0988c34991b1fdc1c88f71191a0cac1968375081602dc5c04f7192be1c043ed87f707220c64646c375114d03ae0758b6f00a602140418487191937fe44681432359323603283bd191a166c1a7810b02ee31cc4468143032a2f248a68e44991b32344168af7182211044af902703e5323622087f5129903ae5b78053010a020c243806501d60d3c7828f7102fe051444686df020e110434b919b129903ae5b78083090e0b1c164807100fa0194646894d0e021f6c1e383d3105e229c5778af9141e26748d380eb021605e408c9016991b2dbc0298487058e01c403e87f7105a2be4576899d180a32341c88dff12be0f4c453832b08b60da451c84429bff014c5b787f7105a2bb4602839112de0dd4243808507c228cc2168d4087230e448c04c8d80a62dbc3fb882d15ee30445768c0515f226745778a0f090e0b1c164808300e201f404280650882257c1e3862707a6229c19584451bfe1fdc4af83c707a6229c646832b01d60cb4232845b0f9a1f7408c8cb502f22cac39f8f7f11a221ac0de891b0d9e0a228d7c7d7172546b60cd8e449ef731144844c8d8fae3dec88b4b6f96de323289acaed1059429e1de84a4991b020c24383bd214e12a41a78c8d058e01948d6810b02f204643fc882d15f2267489a8330a35b020c24383bd214e12a41a78c8d010a0b1c03287dd094a11143fc8d2315f226741988119027205e472d87978f2e37328d5c37122ff106c48250a78106121c1de90a7069e12a2853cb6f077a020c243808522fe323402982c7214d46a60cb8a25040e17f4589425388fa301c0cb82531449469e4538319085a03bc5c050a78b361fe40858cb315f226742528445066204e40e081bd214d466636084a5049e28941d8841906e12dbe0418487010a45fc6468053058e01c403e8b6f038546263498d7e96df0ef465987f915f22bb44ce8cab180a2dbc252844508fa46048c44b6f8ff21b7c09c8b6f1edd46261958331114e04e41b981bf19a20dc28bfcc8d00a602140418487058e01c403e8065077a) (ReplayFast.packedGroup 6 0x1b7c0d981d505aa056a519c3c51d6d0956401802903aa2aa44ab81b3171626bc4f38c3b15821b7c12a490d9552255c01486830d2a241489d91771dca235c60381971d8a093212ac7110d061a547938ee48367200c2a981b3121a07545fa8803171630ec56089b31c8e26bc61289e704aa318c2228a3298c7255c01486df0e2a1a0c34a8ee4946709a413186d518ea352c01f9144836707544018b8b135e30944f3825508be09a413185530daa06cc1ca839f1afe0ca442190ec921b00a40ea8bf510062aa45c589b31c8e26bc4f389b1173e0954306895704b62ec434a87e5087e10b42a88bbd0106243422f82a704c60e54168490d996a35042d48a330a4a0f8444442558c1a200c12a8bf512ae2aa40ea802918a624344d88b9f04b61a543f2842d0aa2302e063866718c5096e2008edb04af129472588be84ab0954104880312ae2aa40ea80290c562e2c4d78c3b13ce30946558ac11e3e095c5c78499081232e460588d92276096c5898c411d1a31da65cc0290d2a1b3212bc957094a1114897425590062aa40ea802904ae09547698cb89dfb12940cb8c0698173d6c4ab8b8f0932236489d842316260bac6058c409db7220443f8b1323293b4e4ab80290d061a54342815f0b52366c4d789cd184a0ca41cf8049037218ac85c480383aa1b842328efd1db6057c4d889af1876283c4f38ac11ca209ac0d58f031da63c945c386110e2a183448988029da73c0c37081d508ca00a476d815f135e279c13581ab1ca226c45078efd12d2386c76986830d2a200c48289090bc2215c2d888db17d9366e062841118c5200e55481d500521a146bf85a913be200c20880c50431200e6cd87fd1006261478ec2910fc60c62781c1d51db6057c4d789e71ca20824370846518762b044d98c091dfa2aa41de8f03080201fc78e871103d61a0c0c1824c9e3b119477e81d502be26bc4f38e511e0637e42004f098d061a543428905134e23045828bea9e071b840ea802902be26bc4f3826b18762b046028aa91e4a2e1c3088b8f0e2a45bc76a84090d061a144ef8963120a08644608005123e21bc6a54edb83aa2ed476d8bb09dfb00a43478ed38dc23b4c0ea4ddd986a27246ee81b89de71a5c76940eb88c603aa776c12121893b064d38fd49c531c443088bbc9bcb00a434b87149bbb201c68d4d8d8f120a841c64cef81f21a5c6c64bb9896214024c7c20f041603e46b08d7f131e30d25d4c38703512e76655858295cb27340dc8cb5041a098a554c1d5025200a407c869702be30ec56086cc921f1b5438a490d97160d422fac23f041e2a522a9c35720bd121e0378f0e83ab07544b1848717520a0425384a912c62ee2203c7e500510f7e140860d0c56189c0538597074b06040bf8327840e0814066802f19dd075622081d484272b942d441dd921e22720eac48717521b7c1408029080e258c34a8b110e1e2aec55f8c051bb20c9c2228213124223144618fef074a101c4b18ba900520a0436f84870d2a2c443878abb180a0c9c22282131242231c554886d118a36ac4618abf1bb22b0466d8ac719ce2af45cf85f503ba2e741ea8e2906d232d44ec87cf0e7e12dc54890bf062207542a9826704d6030c10c41dd924200a42cb83751f6e0f7c2568d4503ba42fa1efc8c71f6e35042568a330a02014c1ef421395520c9c2228029090e1b7c5d4840712c61a541408b110e1e2af45968abb180a243410987e51d81084e5548ba9064e111401484870dbe17d420389630d2a0a04588870f157e376455d8aab1146211c424890d10da30143fd8d271bca36fc1098a229557212c4514aa9874a0c9c222802905021b7c2438ba9080e258c34a8b110e1e2afc6ec8abb180a17d4491891f0f5a231c7f2873f196a3ce41d28ba9080e258c36f80290502121c34a8b110e1e2aec6028327088a247c46385f512461eb455f8dd91fca1cfc1ba8cb4874b101c01482810dbe121c5d489630d2a2c443878abf1bb217d44378ef310762e72193c029090e1b7c5d4840712c61a541408b110e1e2aec6028ac719ce12841de8aab155206bc4378463074a09ac49182a502320c9c3f38d529a6f15dc27f4aa9880e258c216843f196a2aa2653c17f02fa02446e64aa9890e1b7c2fa8ba9080e258c014869505022c443878abd173e2afc6ec87e51582329c39f88c30a421fec2a8830d15512aae1408029090e1b7c2fa8ba9080e258c34a8b110e1e2af425083bd157e37645cf8c11173a165c6538b8f21e21024436886f221a228c6938a69109632d439f87cf0ff615441868aaa994f439c5d34b9d8d2a1c3c55d8c051582336c5438abd173e326c08c8ca703023c0403280a7100e2b145ce4ca782321a540718dcd0076050c3f28ead08ca201c2a88555189e160c28f852110da3bb264dc17d02023c0a588c62b1621101e14084a7088a2ea4243828109520e9c5dc8c9b06e211b4403828109520ef40148487080e2ea436f8d3707fa18ac6534d37850212a41de8029090e101c5d486df1e12329c588c627014e165c0c08b1102fd329e387858d15762afc6028dd91a7e21244514c9b890e2ea414084a917720ef42228029080e1b7c2fa837307e60fc43158713158e2b0455d8abf1b0a336c6028dd9174e326c3f38c4f124221bc8344c9b974e2e6c2cb8085221a14040f58d3f1d161fec64d4bb9874e)) (q (ReplayFast.packedGroup 6 0x29828ddc6ed036246e649190dd04d546de0338c34a36b26dc57b8cb2a36722045fb89430f762f828d8caf91a2631525b2c58716c946b654a91a7961a21f28cfc08318a946467238dd905a2455444d51818e7e45be3f7882c8143131c050851aa2d7382c62a4a999b56226a2dcc5b90b6e2a628b4cacb02c1453622284a5077a0b42897c7f9065d3df67be89d0a1e3109c2198a26a1db340c1338eed0bce35fa873c69918454316134839b04c942e63fa8028a0d31f4c417505f9e7e0eea81ec7170e2a183c7c250278d323dba80ec06902c1405e6bf8a9514a630d458684c109be1d3c5ad4fe59366331c27f4f2788fa11ec3fc86df08f6301c1b9847d088a20b479c8f6f1dbe2be43088683054e0aa46738f2715ca3e127edc45f06613f563fa86ef0b053e1e1ec83d70c9d3dd63e687eb10512a7e4d38a9f0c5d3dc637d87309e7f1dd43d040b1928e02c45734b3f89b22cfa79ccdef0e2d3c7e084858b15c5306e314808507ba07ac60d87169e130a1c144821f233d3c0e308870e9dab09c4589824c853f002c14f811300711f9634a87e50aa93b4e6a681e09d8b21b42f689229d6f0e6c74bc43122d13a161ed84969bf30d5c8284c15982a363a6d4ce8103ea12926c4ce851d85355e54a8b289a97352c39786a70b61352e359872e92b71a9c74b467d92b619f24cac6971b5102fe36f8011036602fc5638ce7186e265424b83bd077e0f2c7628de51dda40f24cac0bf158e30dc7ee81b2817f26540d98835017e362452089e7001200a438b87150d061a3c3428697032a355c0088de51a963bb43088d7e9bcb06cc01482691bf209aa6c4c0291b1e1c543418695217102fe0d980bf13ce29047ee81b3106a1b8405f89e714822aec6f289ed187600440058029032a3adc6c784971b321c546c483bf07961a0c0af8cb901c633dc12584091c56241275bc195001237346d487148f5b1eb446840bf805206cc00886e1017e340c1358df91d6e125c1de83d71d8b10dc6724eb784121b840148a4918221c5c38a86830d2e2fd4716c0091b9a3cfa714c6851afd37e66fc8ac71a2630dc65c8497077e0f2c2068cf69bf31c5c38a85e70d1e1a1454a8d7f197230ec5238497077e0f2c8c84cb982be058407480691869312e01481b30dc2363c5238a49187630440af81610e2e03a4034861d131645ba05fc6e10366004401480bf1972312c6c78121023629244c58c1122de1a3c38a4c4b82321b840d9800b001200a45f88d8f1492304438b87150c4e1a5c2cb8c4a997302fc37081b319723626370800900521c5c38a86830d1e1a1434b81951a96355e6e687989a9700447768d7f0c1e2ef265cc011158e2aec61b8c05092e0ef41df83cb197233947768b0b19ee10342078267123e17cc5f54ce5832a002c0048bf11b9a39143cc824906de19cc1184cb98022109c5138135025e2e22625cdcd02f102fe0d983d7106a125c5248c111482301437080291972099c20680bf0e2e1c543428697189532e60d881af0dc200a46cf87170e2a187c7844c7d986e125a63bc1af0362350463e4b1180e2339251fc57b0b02011c272483d90a62a543a787490a3e152a41ac83d036628fc5db894908ae363c5248c110dc220d401487150e2e1a5c5884c638862289a5dbc43903652e0603c8fda947f06cc21c895a906b06cc014883512b6253c34a84570dc21c545638d1319ce30dc33d8497077e0f2c1eb842919ee3bb46818cbb00d245aa41ac02903660f6441a894908ae1b8424b8a41148e29244f38c3b182219ec38a8b870d1e1a143088d7f0b523bb4135815f02c200fc074898a906b06cc1ec8029106a1b5436d8a3f04c2125c5238a491876304433d8ec71dda435251fc029036628fc5638ec70c3a2a542d48b81148e30ec0af816101d201a433d898a9703363c2278449155310d45134a3f805206cc6898c370cf6057c0b08d8f01d201a42278449086a2e0241ac0290d2a06cc38a8ac71a2630dc6c7844f089210d45138cf70cf63bb465d815f00d2200e0748b888cf701d407a81628367075409481b3100619ec4b18bb1147e20d423d88130f0235e4716483583660d44401867b1762258c77581d5121a20d4792467b8366200c1a8867b1c662aa41fe84a0955300a434a81d5100624345d88bb50102362476e4835958e344c41a490d81f600a233dc80307e206cc1a88aa90946255c370802903aa243434a867a955300a40ea81b31006243434a847b0dc219ee33d8cba921b06cc1a8880315522ec41f88029032e154c25086e11b3211145638ce704d209ac10481ab049a068469483910155200e0d981d5121a200c36f83511dd600a407d815b18762b044cacd9f1bf21c5a401c1d50052258c4ab86e1100524360d9835103aa00a403f8eeb12c6255c37080fb1da9200e34a8cba8367075401480fb0365095603f846883670754014880304aa06cc486861b095a26540418552932b26540ad490d805209540d9868f10060754486861f0dbe1c445638d131aae056a4dccdd919e52436014868f12ae2aa40ea8b8b136230ec5cf8ac10e321a3c30685b70c3a15543f2825a84ab200c36d8255121a460c714490d83aa26e456342558bc2255c0ea80290d061a5448689051212057c46b88d5136616c4604885710c2301c5cb80811aea0ef41ee8357094506ce0ea8255176e) (ReplayFast.packedGroup 6 0x344c291851f0a42136c26b84d9173e30946558bbf1b86346c867818d0fc62d1454b82998d06211447c8908831b37ac69e873f02a2063465a42638532098c23281270dde201c376815f135e279c61282690822031419746ed81722432208c0b300d601dc61a89db1392201c3778081017200a423281271b6e09a420882190b4e147c0dc8e1d073e2754545441186ce10440dc832f09ae477c50d42998166098c035807708ca049c07b815f135e279c6128cab0dde09a4135820b171227ec4038583066213641cf82b484c702e40598465024e2eb45ab8161135e26cc4f38c25198e47b414c820d19ba098c3768e6f084e3c864b683571e4139be01481ad1cde3f14280862d17613f162578bbf05ea1ff63fe91049e1b12bc3f1854e8533049c2328bad017202cc0b089af13ce47b461286ef100e36dc134833105320e7c059812702c226bc6558c2513ce119437788071b6e160c198804b09b20ad426b8ff49de7188c2804e6f952a39463118f0c9bd302e401480b3024e058461d8a47135e279c23281b30dc239bc7e28e51092e09ac30d860f0d0a10341ba83951451379610889908dcf098c20886e69bbb19a44904d1f8eda13ea5d6c0b9005202cc0938161135e32ac61289e708ca1bbc4038db71c3a160c1348c870662148c28f84db09b210441cf8bac931f00d41744299805203dc0ad89af1956160c26b84db04162efc4d98cc7136206bc5e185010c4626844c78d81152a0a6451340b38dde02ca625c5c30b6e2262059cc4b0166049c07b815f135e279c2328269041609ac4d98e47184a02e421e8bb5172e210c3d290df007e201c68d8d82989702e4059812701ee057c4d789e719ba119413591ed180a0dd41ca8cb5165611045cb87a511a237a25abc0f7017200a409386e11de502ce05c8465024e02cc0d986e1238646e4625815f135e30ec4f38a47158237941358497170e00041ca85e707962d5a625d1c3016602e40148465024e03d46258bbc816702e40598bb48e13377401440b3900e1bbc05c859300521194059806500fe2d245de8d1f12da1cdc39a86a70d661c2467485ff1bbb36d428d81950f16134a059c12708d2321c4d780b313ce3094655826904d645b41988e1d0b061044155851f0be23f9a68fc8070dde11940938d8f07b246e45208d1f13ce3094602806900ea09a4135832f198a03146ee51c381722ed28dcc25507ae3162809c205040e06640ca85b1038a003a79bc3fd2156081410381c51e8d331643686ed1245300e4378393114102e623281270fee02e46624b1f8fae209a0accf47180502e617687f708ca049c76f81591e6e02e48f487f708ca049c58f80411302001c4ec89c5105a2be45768d1319ce30140af80f70dce3b14809513f8332081a0accf37017247a43fb82f123ce056403f83dd143a437c3eb8e4715e2209a373c26323e609aa0acd1e705e20bb479b80b90fee119409386e700ce0124159913f13ba32cc57c8d1319ce0564131826b01ee47ca89fd1c317261f5c4138af91a26361467391fd02b11b9e8f382f105da049c23287f701723cdc8f48b8923861b9c377913e8dcf262c5c491bb1ff62e4c43791b90fae1b9c41385a915e2189488f51ff948e307c6fe51fd84c608d40f04f37824e02ec3fb8db29cbf03ec6d94cc59cbe0cba05cc0b91bfa2be4689825508d202043cd43b380fe1e6a05cc0b901ee1fdc0938db285370dac0cf8c16817302e41d986b705361fdc3ec882b15f2344c093815f01720ecc07d86b6876702e43278465024e0ecc3cc80e323f90ece23280b905363314327819708720d6c200873110ce129430083b31e6d33163598199198a0664359864f024e47f63cc824d0412033c10083bd0802125c5208a4713ce30ec1318159035601946da429b81721ae4327895d0e621b3c23281271dea47fc2d891fd0c06480c0af846901c6019410283bd092e290412789e70535480e3fb8465024e47c28ffc0b923fd480635c8904a3ff1ae4327895d228e1cc28fec401095216c4301910b23f70d841724ef58b563bd28fcc82b23ef36bc0ae51f5905629f42aa51f38dce08628f8c9af136e309457b832f061e209a8f7d057167147b610786e704d146ee43691baa3d70e4c1cf81e0a3d31fdc8f451e58be606e205cc7f7017247948f4ce0b0027049c0af801308d102e637087f708ca049c059832f143626dc4f7815f01723942059c0bb018a02cc0af51e5824e11943fb86e123ce46e48f282a9000e27144168f3915f2344c673825504d6179c0dc51e78fee11940938edea3cb1b843fb8465024e44fc8dc8ffb008201242348cb7996e09aa8dcc3a1073e46e289fc76b105a248c876cc0515d91076370845721d908c64ae913f17a5036e20e80db0461476e0d385b116a2476a8f1c4571b1e291c8f0cc1f1939477e54485829b770f6c040862d1b7547763af8886a3b7071c10243898712219281dc74120754766031800e9f1f002c06e8f8ea3af180c1dd51d595e62ce289accab22693e5e2b386f31f2d426626d84d921313e3e7c78564a3a725448a951d18e821d0c3d051c78fea471a8e7cc0f1055473646f85b0a39725e44d1808aa393159c2b184c7001e14dc68a51c78dde38728e2c4db09f5470e1e483d5144d47060d6826aa37f136c5305057983e20aa7b4c84920ae3da28dec6eb09ae)))) (q (q (ReplayFast.packedGroup 6 0x48e45fb4c798c1a1d1491a8029128e2eac3b7923b11ae19048a08085248217842fb875d1286111423d8c0706e62424864868309671b7c3fc81390e2231e45308ac71582136c6738cdb04d23374280820f0965365e3fc8d96a483251c7bd4f7d87a23df47f4523f905e48f65fd8716a4772dfc48192398bee311291bc8d908e224f2917d2350052251c91788bf168e474446c84711ea624f43b78744a46b251c43f8f7aa45f251c1ff88bf10fe2b9c622922a97df21fc0148947245e2fbc5738fcb24552fbe31480852466125c222840b17de250c36786ff0e2e114c5638ac11b0a282466d81eb05a60b441be8d2e97df1f9c4168af718222fbc4845233810a18a4918ca45148e29246638c1f182213fc41685730e2d48be4a383d715ce48b646a8900a457235448152298ff2489e6508716925b22fc4968f64a44b204c5e28bcaa447487c10f913ea3ff47fc24b513f96a244fc2d8522192ca334256ec43315b9487e0e0863704094876486824ca43720b490ccc0f092d485e3ab879c9733081c102819b173148566718289050e06fc82151af878624ea8c0d0fb01e630d287dc15f02c600f487d4a818dc202cc5638ac11a26307c88a916f222e2e4c54081211c520584222845700d2019c820c3fd1f892a065408f8381e64102714cce71a2604840b0803f04d52a067c18a8102be058c131803d023601d45c44a81816648545408abd158e2b045078d13186e307c0af908d222a046c212843119ee32d45068eed05f6005c18c87d723012a0690a84571f061b845c38f6b2372187490b8e2902be307c01e91152432125c52089e7180a46bc54a8a8112461fbc88b8b929503445488b8a80a35f445430e86e10cba197c490891f0fde21bc4179185235d48667148c1f222a115c1e18895105e20b43eb87ef1726272c54a81b90cba197c48f90dd04cd38a622b8b391c51485e22b89af18763014714ca47211a125c2128431112a38a4513521588ae1b840b18d3b135e30ec1e183cf084a30145608a27170e3dac8dc861d112a38a654a8df18cba247a508c7dd159a1f745088075105e2be457b8d131822057c5c38f6b23723bb430e8e2894231f747c186e1016637c45088af916b9284622b80b31a26284461b815f211a00f408d84250862472c67b8017141a0c6417d87b10f6a445487689209f071b840598f831b3e37c45638457186e3a126d8c1290fea36c47d842ad83660ab2907c65b0cce08fa792c91b10d621b42724df184c6483c6f887db22b23c947b58b870d22184c6bf8acb02be058c0398eec9e4b3c941a4847b242a1c04251521584c6483c789521381022b32792c263241e3c4c1ff4df1a4223c946f88b86a4230d247ac520f958e344c0af81210236098c0b1807313162b0460f882f0fb61f343eb873f069220b43f78f58a41b1f6c565520b8d261a248ef52098e7e481e4378cb4a40b235c457866d1209480e34c8714a28318f48a04e699cd216c2725c4a51c96240a8fed1f3180e216448051f38e021292861c7dd1a45098e86182630aa6430c8f4d1b51715479e281910387fa1a0c3498691129a12942228c07032e32c4126888f0412440c6e251df952a20bc3eb91c39f1a20b28dcc6110db61c5a8acc687121d1dd6174805d0eea0b0a882c1b312d9430e86181b31e4143661ad84a8a1870d241fe90c308f61282861c34907fa12841a483fd08e638cc83f87d70fb61f34775896512be1b8486190d905760ba41c382070c1a421a86cc6e1218639140cb8dc70dc230ec4db8ac115ee3dac38b882d0d121a4c30887ef19bd430e0328de121c141fe417907f15f13fd60328acc9f8b0d242504233825208ca7c3c7d9029d39be2cf883e9bd3044467f80289b47256477e8206989325647888736975b001c5c48a5917261394423886d0bc622625b7c0f521b103ae07d815d087e01d40348007171229640758cc5124621ac2724b5786920ff46958a979c661282505c51b0eb2134a156c96d055927563b6804d12fd27263fa882a921b1a9c35985b08ffb1a9c4f045438a9e15442de84be883b31246c741b58a8603ec3fe80b3083a0ab4094808302ba344c4d88a0f173e0a644d78cab121a26140da89b31c8e279c1a889c9051a33dc2318b6f05a20e7c6db49c981f604a4041815d1a2626c45cf82990e7e26344d98e472185243637787fb0a42387214cc4af05221f8c54b82990aa9150e20e86ef025203ec059880108221ff41564411810645620dac41d0dde04a407d80b300d205744d789b31956331c3fe81b51002138c2c141b5836a0ab62c98da3082106d665580050dde136c2c1857d0ff626145648a0b09f60bec25685430632349c14681b519ee0ab402747fd883a1ff20a8c28f096205423fec1290dde115c07d815f135e279c13482091b6e06ac61d8a47086e125c21c86b9077a0f5c7c387371cc20814127859302aa044220ec1b30ffa107422b890c883b1b8407d8a41148e29244f38c3b1822057c33d87150e2e046c776868f0d2e1a144ed8219083924366c78bbc8ffb020c07d81b30dc2438474184571a76186c307868508620efc514441186a22e6a16ec4b1095a37ac54a87fc816702e4014812708ca02cc13180831bd20b74377841085bb259c16e896c8ddb183427c429387a20a4c1694411900e020c07d815d1a6231fc4d889af1366) (q (ReplayFast.packedGroup 6 0x1fdc4af835b0dc2409a070c1d5050203843ed87dd03a21f342c7860083a30754140834f01c21f6c3ee81d104a610045ac810b082e12944828909049e081420d8e2b1f1e029a3e6c93703aa0a040e886e106aa0d3c07087db04a61fdc23287cd080220b47b78b7f15da1a4c34481ab195630141028923014e0e8c7014b7f8dc220b47b78af915da1a4c3448ce7180a099c4918921041a1794880493783aa0a040e89157069d105e0859198860b1fdc79c42538fee49020e8c1d5050203843ed87dd08020fb442c8e7e81c3100412980e12282074446b91fc83a303840ea82810c1a07441a786e10fee489a142c285124108e61b38877220103860ea83550502100411c8205014e2fc40b4816f1a520744129834f094a11145bf86e10fee20ac5778aed173e3014871892110d2230445f8f5323a2216442b87a11cc61d8420b836f071e0c14482868316261b041218bff0bc2038430d887b0a3a3ddc585854b119612bc4c244178fee1b84252844510562bb4602892115f226745778b9f016a2ccc7d2868316261b041218bff082e178430d80e10a3a154449b854a96ff301c12dc85916fd08e60e8825303aa0d3c14084010356096c5c28e8d047212941b688591f4a369c45f4e8d88024912712c7f71edd2fe609c826a84730dc42528471088a1b843fb882b15f22bdc6738c1104ce08e47b54b858d0649142528b85180e1fdc6508f6a970b12941b688591f4a2dfe45f892f1201096e0d581d104a607541a7828106aa100425284450762096c58986c10bc2182445f885906e2301c20486e10fee2ffc4158af915da339c655813905861604136861b1d1924de07e84af1bd604cc7b6425b8802094c25283b103aa46ac0cb8a2502de081a0e8c25303aa0d3c200864f0c0205d40b9820504b618241dc8bd903a21cc4252893709223bd41b68b7f1c49096e0ea834f04a60d541408b850c02348c5778b9f0802193c0ba8205040e163c0b988bf23a221643ab85dd0e8a1d845fc86b904b612941278905076210842484bf981fe2fe49228b7e97f317843018b450d061cc2300c64f08022fe439b87350d721ac45ec86011cc6368e42c88be970b193c20080a70b2a2fe4102425383aa0a046d1882f15ee3044129860d170939a63db82ef0a61094e0ea82811b4620bc5768c0504a60d3c200922b248616b487388bf0bba39a4694924587621292873c40121cd490e200886721cf439c3708e7ea1cf21a48738e7ea45716ac433886910fe1b84873c4650fee248a6d1c25303aa100432784411b4616ac43386090c0208140ba87349b47193c0ea8401121a1cdc0ba8173040a19244338e25077207425bfce6316fe06a400481d096ff081c6948c1702ea16ac6744253880212941b5836d03aa0d3c1408355080212446d1817502de029c5f890e70882094c59986bd0d5645041b685b123a221fc5f088eb117e2dfc1c586031a51439e200864f0e6e1cd437b866d053616c26d1c1d5069e0dac1b684910802439c32784411b45439e0ea82810802439c0cb82070c1a20bc57b8c11172a1a0c34a810b1449439e0ea8281105e2bdc60890b78dbe480a0eac40103aa12a2151c60d247d07560ea82a324561f6c151870106b61b840ea922b21ce42dc1518401032e22e410350b783aa0a8c915837306d610040328bbb014e2fc420390b706b61c04370882f15f22bb457b8a09180a304490184a102022ccc22286830e1e183c30d87f5189e24847db83a1072e0b428f0c699185d075620081d521b1101e3ed84069fcf478456042a388020a8c250479194e62c3238fc60d0e3d0a8e85b870112be0d6c8828401088a38cc1518651014e08140d583b106e210243cd87db0fee1b84161866790562fec90142c382721fdc4158af915da339c4ce8cab180a09b4198916d1faa160449180c70cce0aac2f78fe6854742dc38091051c661fdc222835b0dc2257c151882d15f22bb457b899d1956301460889231242231409c8d1b1c06186c348870e854742dc71988b908022eec102820707620b0c1748791006a0a8a161c05d0f0a0b0a920c60d0c9e48d63708f389c0704e49178e031dbd48ce28e922d82721602915c36b06da10047ad895f1f4943260cc819709063c227e8c2a705563f427dfc853152a2c027bdc31105993d2e342851f0aa137ee29087ff0b0135ce1118101049d0c8e19183210b012fbe3078f4a915b0aa419644b381023f9473b43ed928e22b41f6887f125e37ea1f6cf7b115a111425980292192235c1f686410c7245049208ae70bbf48cc24b43ed915a432446c88d71ef6251c45f83bd074e343c1f68bab06e202141c18fbf115a1114259862917de125c62285b1148a35cc2ef50c9928e24027bdc947245922b60148947246a490c4568bab11aa48ac5e38bf70d061fe43678f6e915b251c4569235117e432468784b31ef6490e4a38fbe9b23364419f51538b1e454a864c8d90966251c7e58902915b22b425989472192235c320863922823dee5f78f7aa4830f5c57344b3928e48b425952398ede0c6a917c7f909ae1b5c2c14f7d88b2289a63cc28d1ef912ce917860d246a00a44a3923918f22d1c3c8905512122eac32091410d061b0462280850bc21294222847d08f6301c1b984b2a4770a9c1e28c31146548be9178baa98f31d1463c8784a473236423890c99206) (ReplayFast.packedGroup 6 0x246a6e7c6dd0e2127966e789e4a54335ec14480d5045d4a7e1268cb11c554a762a683170a954a6e0f281eb007e06ea94cc2ed088e0cba8ccca951f7e2c34146919910f94a5e0e081bd1626373450152958fa214842a851a989b601c4027514b9a7a1bac3728a94a1af1b4438a50178bc218c279dc807189d207e63d8370822f1cc4143821f0c81044e089800b022d207640f874310390b7625782dc89df13bc80b473d8e7a3cea14cca7f05313e6686b86b496e710c45b9423190b208c22e6c5cd1f3144b68968400a20f1ba48834f8fa2962d92492c95f124932e60678f8e96872d0c1b84b6f96de32e2899c3f323513b964a68ee4812b02544b441878312061a7f9c95d1fe53d9e4a3913295b7014456d492f925e3d9a93cc00924f13e1e3af8f8682a301f40a85205928e48127b4c74f1ed145de4a69176999f161c66751498b0e4522860c94721813e667cc8b70a52720bc4b649ab8d3a26aa300c95f0c014a460948fd4853716ac14d51a38dd2468a268c46109a13fde3568ff6a2f71ad48bd42c1869e0b027d0c9471f413e261a48f889fa7115c7e94e658dbe399291bc0f71b8d454e4a89152a32f253491b43279a5a0c9a13fc58f04fd3eee2ca8cfc952725645494acf86ae2b3a383c5870e0d2ea61a58fba8207162c081475f8b5e465a01ac03517510e263af83889c571084715528f90d2313a946c1bf0436362a945c6cf0e621bbc4a84eff82721bbc7ea8eff24c94a26290854ea50f310c6c54e119c220d0a942c45518b54a0e45a8900a503115c62d527f8b1e193c45d8736a4fb115c93dc7f52435486690c882ea4f316ac0e281a91b6947fe22a91fea4ef230493ac6dd124149ce34186cc96c7114c24b49358fe220b21ddc8d511ae23645d587450b620dc479f8773038e2d8c49a83ba97f3114c5fc52718eae22fa937d1410b62067c103448d891a0a1a6f7c6dd040a18346f7870ea4db066c5e451db843e442a110c207032e463c80991db044149ae34a87d9185d0e4e24b83750726109c51850d3a1a62bb2934c7690bde337a6b4c7d51ad126ae2568623031226aa933c6e124cb1fdc8f790e2a4c72c4c4814d95895e12b46ca526191b22fda92fc683121149761aa8f58a4b701b409981ad0552013a92cc753097d45e665a8cf70b52483c2929178933f117c1e281af054e267a92bc947246e2d1c45f47db8fb607ca92ac4570dc249546de86270c52074292ac3d907ae0742929c85907d949460ca8798a49f189c31480e08bb3159c2ec89089e8718a40428f430e2d4936311818903d5492e380895f0dc21fdc3ed9226853b1d043a1829ca49306b40f4524792961ad439951e18fb647822f5c5eb1141491642b83eca487189c79c524180522d642b3522b8d6a259439951fd809a011c19851e58c520f5c042882d15f22bdc6c28c1103d608ec38c51d18802442a8d5c6270c5210040de910aa3330aac166505b86620cbc155905a931b0adc4c6873ea20318a479c50e790aa0fb24ccc82d09ee266457b4fa58e321f6c6504f5383560792746c1e91c07361457c4dfd99ce099a6d3c7ed0fe63382619c1ad18651c4e65087129b2b2a547c64b85952a2c3251ac94d121125ce65a8b2a927b0c5c11f481b9b2a248a2c4cb93130a2a5458585888f53236468743e3902e24f21dcc6df1edd07465c286e101c2115c3fa8dfd1b4e07441dc86970b16206c3d48a8b19562a1c61b8abb1672125c81e8c4f06ea0e5c51a83e283a337f46d381d101c2380c2c5881b12e6100c672888c9c071f745c24dfd970a37f43ee810a9bfb10dc070497390360d2c5dd8a1302fe166c085481b8fea25ca3d4c7f50dc21a4c3448dfd0b021ea4105881b1a0537f63fa86e108ae04bc3d4857b09ae2a544168af915da30dc6028497189e0e5c87847a98f5214c453789a90c1e3ce26d3c1d11b4e0d2c5dd81809b4f1fd40708973905a1fd4370845715f22bb457b8c37180a304424b8c4f12423dac38b8375077e25ca5c2c0e116ff1b8422b87f5244e20ac57c8aed15ee30dc6028c11092e313c4908f6b06ea0e5c4b9c5e50cba103c4b94a138696219e5dd81768c7b30847b541d181c210dc0e843b98dc23dba0e8c1d11776100c3fb86e101c2115c1dc863d040a06ac43349738b6a28a2433c7f70dc2115c5fc881b95e627b21dcc1d117761fdc37080e112e60ee43c2c60d1e710ee620186491a560814433860907721e1440d463d8c1a18f438b8b131576301449088c12325075624b8433084e075249bc3a303710f8615582a710f50b0e47a892083a31fdc37080e108ae07446fe8af915da30dc602849712420dd420781d5877e32d20e8c7f701c2115c4168aa50fee1b845768af7180a30444908f6b0e2e074449185b50bca18c20e8cf6f1e7216d432e860f0b5103860ea835505020d3c070835b12be1c0437084650fee0744161882d15f22bb457b8ce7141226746558c051822265c4918921118a134c1f087cd0b4621dc70147cda0ba16a430d870e87c328d43e6812d13160a3c03e82cf05a60a9c21f83e08f9b277c4e684651a360cbc177821923ca09b2269c13305523b7a161c1d501c210040e8828112be1f6c380835b069e0d5432880a7040a06ac16144178a361e3c26942c38fee11943708139058620ac5098d1884a732846cc41d183aa0d3c14080e10e02))) (q (q (ReplayFast.packedGroup 6 0x18445608af724161c5204ac46f0991013e07b83fd006600a43628c3b241a2b046688dcb129900ce116846f09d635ec0e086bb050e156c01983fd09420d246ed814d049e092406b8199084619c42d84033845a11bc27586bb1af60a1c2ad8033032a07bc0f8800f09421294193814706c221044ab8095049d00ce116846f09d635ec0e086bb050e156c124824d224200cc0fa85cb094216c41998671084500ce2ad822d049211bc2758287019a044401980110d7644846968d7b035604640fb8695080e03ec19383bd080216341a88cf11e9a1b742d085d302ba26c44d789b318762e7c7238ac10aaa154478187531a4e32bc15884e3009d174e36e8695080e03ec03480830ba618446578d7109aa20ec28d45d38dba1a54203870f157a2afc5cf8dd9252a3d2c7f745a18dba1a5407d85a50c3a1c3c55e8abf173e376494a8fee8b1b03ec6be44eb83ee156c116846f08121b3c71d8831239a093473d8bf30b6216cc2e989311bce376c6c581bd0b1a0ff427584008b1b1294100892720e513ae0958695080e03ec72a806500d201d404182070b420ef44ab8f4d257e135427587611ae214842918caf171218442c68b929ae315446b8857ca57f20fc28d4e5582561a5420380fb02ba26c44d98c3b173e391c560843f1e963c0c2d48cb5078e3a7c72a52a9a26233da838c3fd094212944b783569263156c116846f03ee38ec41891cd049a39ec2d885d317e61b3c6f3893102220804004802708021684678c35120e116862d08bff0c4e146c3b98606926311bc116855b06de07dc4188e3b239a09346f3800d019a0344211892712621c2c6788e12a39b06640ca85b1022219dc839c0d1084520c671d81c10bee14fc6c5824d1bb6170419341f78ab603ec116846f099246ac36788311bf241cc4b18351094a04ac9548199032a07bc0fd81f7239a093c3418b130bfe4b0461d8ac10e1e189c95f52c182ba020c95fc83f0e1120c6237822d0ab613240f98831255309241268b130382376c6c5483182561f748d586cf01f606640ca87f910562bbc57c8aed15ee2e7c6898cab182205742c185810086473412786831626155438785e1003220c28e6cddb0222362c06881c1239a108a8d5c2871af60704589824d049e06540668110a0ef0664126455b81f6156c3ee844103e63d1e5658d769c47184430e8a948f171f7434b8c228d8b35dc1fe846f1f89156e34b844108de41cc264835106ae156c4b1836d172e1e2c46e86c51c46240271dc24f049219b429f8f469ae332ac53b4caf8a3e148c5c14ad38d2a2bb457b8cab182216043878f031063147c291883093cb03e43ec8d7c8993257c89c429f9c1633e2129c1c11e824aa2128c7d904a508b61b6821d044e08ac5698caf07fa094411686990d2e4a9c014422d843a089c1158ad304a20db465783fd045a1104953422d843a03dc1b6822704562b4c6578251093e0ff431d8cd3084208241a8822d0b6207046da818313ca08fa116c63b19a60a7c1168db50bae17742208902853f00a40ce84c90f160a7a657c63b19a64ae473182050b62067411646c58052258c48289010baa1b12128c46f043a129c25083fd080203dc1048d7108823d6c4b182510fee38347b7882d00ea1b4c36c8aef15ee278c608823f0e3216ec21e8cae9ae31a6434986891eb6258c12887f71c1a20b403a8af915ee344c608815f226238ec6bf4ad3843a11bc56984a1094e0ff420080830c4e41dc6b887188ab7020c313855aa0ef1a647ad896304a21fdc07b8fa895a708741158227084211bc1b69077093e2b4c4478357069246ac07b92bf0d321a4c344894d0fee38344168f3900ee2be436c8d131afe44c40af52bf81ee4af6832871895a711bc10e842120ee020c56992bca0ef129489c83fd010641dc3418699120946ae30691ab1cc6081c007819d0b614af6014896925771a5c07d8ef095a72b4c95352b999a618ec10352b780a20532731c5ab0382398a28bc85d0fee145c5a4882d20da2be228bc9650e6a1cc45ec86b5243e167c28b46438c861ac4398485d92ca3a4c60686b10e6e21745c792a592124a9425252b583e60d8425452b3981a1be47498441121a066489b8798a563110483952af8ff247e609591f8a55b04ac3fc844508fa396c64e83731dbe2be45788d13133a37640ae832f180601dc03588a6a557487c89f92230dea4aa46bd8dc51cb54aa60de90ca84fb0ff410292ab04fa081c0de92ad088234ac91192a914054ab67498441033109f64b2873104fa1292955c3fd243e2f6464cc44112190e1e222849d1cb611e41c387f719320ba2954ce5b064e0a1a42ec96508de129c74986b10b661bec36792a310ba241446e87450ec24aa401483510b2603ec09588070106057463f8d311a26135c14c8d26a553259423784a7254f0d840f952a39d261ac44b2890887573a4c3588965254608741d5824ca5473a4c358896512124a8c952c8611cb54a8e4b28e930d621bec48485cf0e6e4a942d986cf094a129c1de8b7d171e05cc03f92a3135e26cc4db8d131956391c57b8c9d00520d442c9812b100e3a7c14c8d3ca54b0eac3cc52a3a5460d441ab812b1d514a8e74985b30df61b3c4b281f30fea04ac0ae8067010201cc38387dd1a462be4576899d1956301468c85831bf6160428f852313162cac2d488d10bde) (ReplayFast.packedGroup 6 0x14d402880ad0b2507de6948bc90aae19320fac19703ed06a607180f72159035e4b28033171e022472d8479012a0a0c06b8517033b038c07b86b91449035e32180d70b5e487c5f285350b260554117819681af2f642d8867f120902564b28f4d08f200cc5c781c104e22f64398873303e2487407b8517107d0226868803388de00cc06b8089063a259491083fd10ba32141444089863a00cc0ce8e930b66303437d808908122594910809503864a8c3588f4d0e6e0ef41fe8807108a17747dd828102ea163c07f87dd105636d45778aed15e206ac5cf91a31bb2134421e889b196a21ac2d4868d1689067606b803308de0a2414381c1045616c418e89650c85035e044803301ae08ac13b8b51033a0c847a6816d0e6906760198089064211bc06b84a507fa06a4019822b16a209dc39a8f4d0232022407b92a7033a101c2c3882f010647da0d4c0d704ee00cc1158b510e623d34137822701120db41a892b7029a36d400485d7035106767a6846f094a0ff408c8323254d035e01981f51d26303413d83c708de035c25283fd063a217206bc03303ea3a4c606827b078e1bec37a86cf011211bc4b6835b12ca1c8c38e87f506de06742ed85a1001e033406c80d70abe108c34f80f90fb2385446088e715de2bb43d28b9f165a30142a888fb1236147c6df45a18232014402d8149040a146c1fe808319662be45768d13195605742c080e301f2156e28e855e86df04646da8065193a2be4689836e878f04f46218bf1033a36d2190c44112c907d6019846f1af60c841e381f48aaf055495b43c780660c744b2436f81ee05720fac4a503ea1cc2191c9e501110c862378d7b006607045ec831d88820226019846f043a00dc68382870382243490e824f03de07c419340379d261be401b404f809e310c943828703823a4c01bc199243900ce2378033006e08740278c43250e0a1c0de92971b9a38ec129404f820e3ac201bc03700660a049584037806e110404a4037809e11bc0198409088202241aa87f9105a0c745778af915da183430e86110c4e2e7c5048cab014e0c841b783c70aae0c8c1448db50232310c01b86dd22ca146a191c409014e0f1c2ab81c1037a156c19183d3988a3dfc57143c788120db41de83d3078e398c1038205144e06f454a86570b6206742adcc43001e089c143436f864202240198355009e1fe418e86110c3a1834204836d06de0ef41e983c71cc6289c54a865712e90dbe1908033009e1fe418e8627014e02241aa882d15f228245778b9f0c2218743068af108120db42ab836f093e081c10281ab037a09ec268817901c63dfc01786970fba003c0d4843d0aaa02d42ed8a270a56146c52a80190ee612fc3a3879e8aaf0c8c2c5436f864200cc02784410ff20c7431380a701120d544168af914122bbc5cf86110c3a183420483230aae25d446f836e8aaf16ac0e088fc86df379c48243218066013c22087f9063a189c044835508de20b457c8a0915de2e7c308861d0c1a10241b7894d11b212941de83210dfe0c8c6228ee486471a5c07f87dd0aa23d2c21e85550a462a544bd852b144e293c00c82a720f612fa190c0a7127e22bc5fb82890eee05b44458605160d0c76220846f105a2bc457b8dd9182208b44a688d9094a0ef445088a310d221145fb89030d9e3742116c82d204a2bda082c86d122e0b02044c441009e11bc01984091eb612843fb83bd07fa20b457c8aed15e22bdc504899d195630146ec8c11045a022445188a1108a21bc08282d1059a005c2ab837f1dbe289c060803d171104160278f5b0fee0c7493b8f5b0dba1c3c341890681131fdc4168aed180a32ac30e862702061b7404482a9063e0c742c18581189e147c6a440898c4e20b45768cab15f2267450482d1059a005c082916d1dbe0224060855a820b0c84191858300860412116c22d065a0cac16882cd08c200f400b85570c4e0224098855b92f2268a2abc8a311420dfc4368917196a0b067c2870e845b0aa415582a7087a289c65a822d114221b47c28dce845b297430e86110c4e1dfc54a84e50206147c2bd41058c3a18443138caf0205013e0198441058100ce08280f7009e00cc014846f045a14b60f984eb82561fe46d9422d880e08b4264920d105e47842898af70c2230442ab44c98e0244e2116c6dd0fea199a082c04f006600a4116846f04a635ec6c58105060e13244b78401094207dc1b081950cdd13261298d8b005212947a68361029217044f88248860f292c37e8f4120ee16c2082c46f04a6362c08c8d7b0d9e00a420481f3254e1b0448580950ff212847ad824d049e0ef464e810513e2210c5778af915da00ec5078d13133a32ac602815d1a36160c2c08083060e108c460891b1e4a21ac52c8d41000e0a34177852d06321f5c5474307883e0c1a027c033045a11bc1fe804f04a612846bd8d8b069207dc0cc84c90d8202541278105064e17dc2d888df08460c1e183874120711326027822d07fa00cc129846f1b1607dc0cc802909420d246bd84a5099208142fb85b1224a41c445c44c98d9e1fe408c840710562bb46558583180a2be468983fd094a019444780ab02ba02d406b922f09b613640798423186a23044938b0b123624848388333873a21ea0fbc2491a5a2f22027c44101ee0ff4019802903e6334404a8d77129a013c61d89b70dba)) (q (ReplayFast.packedGroup 6 0x313c437843f061a0b1c19780450655033e220809580662e3c04a819d12c6257c4a681f30fee089c11487dd10562bdc6088323020a2f2410281a90c1a396c24e822b1b8a066c0bb8697022a033c38786cf050504160828095033a258c0f9894d0fee08a43ee882b15da30145778b9f044e257c01981bf252e0dc407f869706e610ac2a8845b164a0da44378c4e88b7137422d45178186345a26ec6d30cca248222dd27507a71ecc4684105812a06744b1895f129a07cc113822906461fdc3ee882b15ee30445788dd915de2e7c0198b8f088a116c23083d3020a06a604a819d12c6257c4a681f3044e08a419187f70fba20ac57b8c1100662e3c0d44105837e4a5c1b880ff0d2e10f45cc8555144e32d430681050e1e312c3bf41a99792081430685d1035216c42fb8289254245720d4c1a909a3065410f928687a706744a6896303e6118422d8445012a257c11382290fee1f744158af718222bbc5cf800b0dba0f4c94b84cd84364a1a1e9c0ff0d2e10f47a585550e1e32d42db83c78c2216a21b7c03309990c8e3fb87dd10562bdc6088af1198e2be44ce8a0915da01940538bf11776451479a8627016a140427f8ac5096212b4191845b144e32d45c4877f09ba450c3874323a3fa37ac453832b1a3a287426b856b1eda2a9a114c19d129a025436e896303e61fdc4af9243033a253404a82270dba258c0f987f700662e3c053858b1e72183410281c1037a3dfc1e99020844f06744b181f3129a1fdc4168227064606744b181f304522be2191c1bf00660dc40de81c1032e09bc58985b114ca280c430800f04fb00c487a4229825608a2113c19d12c607cc4a687f7064609f4113811919e908a668980f702bd089e191819d12c607cc4a687f700662e3c1418227040a019407b8e0c844f0254191819d044e396c4b181f3129a257c0198b8f06de16bc2d6867f0ce608a43298cd317920e2c483436f8c1a1fdc117863b016a20b479c8af915ee1b4c36c8d131822458c76e86931f0a35fc4c580f121f50c8e1138e5b033a11144b181f3129a1fdc4af809500662e3c0cb826f1b8a34a4032860d0c7620b457c8aed15e226746558cc709fe14048fe83230d8240b407192ac86471fdc25884ad0dba04ac6ac858085cb0a0c5f9824c83eb09d40fa4285829a4adc6e28bc9040a0dc40cc8ad71f21089e13e8289023206744a680950dba089a13ec19d12c607cc367812b044d09de69482051cc206640cb800f0b620dc483e8e1e844f06744b181f3129a1fdc04a8033171e382c0b0806503ef1e14102419d80662e3c0ce84a4833f19fc33b8d7a833b396c0ce838b1212396c0ce838b1c12067a0cece5b1e9a067c137819d012a089c35480f90d0611e423e8033171e07dc103860d257907de03281f6844f02547a6819d1cb6067c137865708f211f40198b8f044e081c0328277050a18743088d7f04fa1fdc706882d01e22be4898909a844f183404a8f4d033a396c0cf826f08f211f411382e4864341946e5431d8d2e1f7465142e580521a5c07c92bc850b02547a6819d1cb6067c137847908fa0194113827d80521a5c0fb42779b3a396a137c21f032e1ab4126419f9cb600cc5c7819f032e09dc1378d2884ef070476a426f80662e3c04a8e5b1e9a067c116819d0c1a09bc360847d00ca11e4341827704f72b1c6e7427781f641b2013c027022109be04a8033171e3d3472d819f045a01940cb819d0f322994013826f022200a2137c0e308f209dc23e422d832e371410381c104e2450431d85070499067e23c847d1e9a067404a819f0c1a450431d822d010601dc1ab80f70fee3ce441686d30db22be457b8d131822057c38c9131231108b611692bb005108b623e8479044f1fdc116419f9e9a396c0198b8f044e16c40cf8861040e0e34015826f05bd09de3fb8e0c84df11d423e82a10e822d0a113c0951e9a067423c8e5b08fa00cc5c781c11a5208141c5806512121a0c0fbc6dd025632ea0cec033171e12941aa8033171e11f472d819d033e2184952838d0b96081c04c82a10e82353a0cec033171e30fc140847d012a396c22281f70d06067458985b1188a03fc2158226845709e49368c42844f0a043ee847d187e1fdc4158aef173e155432b929505021fdc3ee882b15ee30445768c05088a1b7462789210e1e23442f285b71aad067634187f70b5e0674053882d15da2bdc6028c11044e1b74627870f10d2183431388be844f029c34188590c4e373a0fbc033171e30fc140847d0fee0254222882d15da30143fb86dd050906a634b8dce833b1a0c3fb85b1038237ba06bc82d15ee1b74561409592ca035c04a847d0111035e4b28f4c812b25940198b8f012a30fc0ce8e9301ae16643fc858f0b2a0d540b6817302ea1f74044921f1a46111472d8bd90b622bbc57c8aed15e20dcc51287310cae2e7c4ce80ff0c9e10ac8b681a90356468c2688d0b144e1a7454a41a997920a0c1c58bce833b25940198b8f033902564b28033171e0254749819d8d624a9204ac96500662e3c2528e5b033a25940198b8f094a025466b834906ae07dc0d4809512ca00cc5c78cd70e622f64172921e83ef1934055827c83531834956864e81af14d45ec8732812b25940198b8f012a02b623e84a4812b035c4b28033171e129472d8479012a09d40d4851703ee0e2c0cd8b31243e) (ReplayFast.packedGroup 6 0x422202ac105080e44948a0882f15f2344c0918aef165a01542d98691109216c447d8a4b0dfe17ec460821b05122514142833880ab44948a0863b105e2bc46ec8cc715f2344c5778a0f020a1834114850100aa07d427f4055a24a004401180f30632057417581191b160a2410d85f71256003c2d8812b1c26174402a8bc8845318ec032807700d62f244c585d11e4616a2091d1250c7602d4073811f02ba019404181a117920dc40ca85d1001e048c2d841f589de39d42f78a4f20b22d8208ac6cf247d04166068e8116a10166019810506e2094c015800b0112013c04a8b8f094212940cd896f228222ac10f86ab1e8a362c127805922420cd2082c2530056002c044809500662e3c0cb8dc5094a066c4b781151a5a1df2015c089009e00cc5c7847d1cb611e40cb8105005607d41298dc5022a223c1b08f4c83eb002c72d819702aa0254203808908fa11e43fb882b15ee304430686951b9d05565a88637043e4872015c00b012a101c044847d08f21fdc4158af7182200cc5c78e5b020a065c306821b19621a0c5f982830382373c90e400b809e022404a840700662e3c1138065001611f472d84790fee065c694825301f647e2005c033171e089c02781f5038206fc0de825303da0dc425082290056002c65885d521ea37b416f402b809e009c0078a0300560552115c21b0492033414342298b62087c73d82491e12033401341f580662e3c1138d291cc2065c1b8805102e2003c94680cd03e905c6113800d02e107d60198b8f0942065c1b881990112013c501800f048619b494685b1028e30a41b082d71e89014669482891af60c9c02882431405066e6068b510c6e3a0410f81f1243905c60288277043e362a0aac5d521e9048e4428f91202104560198b8f1a52022404a82e5043e2d444b79140820b09e40fa408980662e3c044847906a21282044c033171e022423e89570949022608a8f21012a11040148095022a0224091810503f2223c055821b07220932082c123022a0d5c0198b8f020a371472d84a0820b0d5c0448033171e06fc1b884a1045a04145da4123822a013c0148095011203ec34a8033171e089c0328de11cf9045604a804f005202240aa819b022a00cc5c781710c22187409190a083bf057c33d9130824703ec2038abd158e278c5cf8d13087e15440af81630cf6048c08e913100ca077c6bf920f044d05c604a804f005202240cd80fb085a3b1c0b88ac6844f081c1028197033b06fc1b8419b809e00a404a80fb080e0554216811512da04ac403819b0e6a164c041815d136226bc5cf8c25195610fc2aa85511ad6346c256851f1ac6289c3748a94833702540198b8f2565055608a804f005203ec04a86830d2a1a7c345869b12da3a5439885930256201c367808302ba34c463f8d130a420a6459f41158052025408a86830d2a1a7c6068b5112da087c6d491191cb504560278095011210b40aa843f0c9a00a430680fb080e2d246ae84ad09622d4432b811514d613fc83589b31c8e3cd451384d71529055601480fb085a18340aa81719a2610fc83680751d8e057c55f91311bb2372467b41558c1a09ea08acd131412057479a92a8820b16bc76b40898052013c04a80fb0112193c34a8105176102260448e5b012a04542208196822b25a40198b8f01122f7c1ab804f012a34a41038271088209241008155177902264b48088820b1834327865101063bba067c3550941013e04a844100662e3c0278e5b032e033c6e28bf102022882067c1bd04e24692027c04f00662e3c06781c1037e06f41b88dcd032e092410f821b17e249ba067c04f00662e3c0b88bc909a24742027c04f022a029c3138105019e49ac04a4115812a1104082804f012a04540198b8f094a25bc06e81c1037e06f41b88dcd032e289410382490a0e05a610f863a81bb2f248928199032a16c462186ff1e11013e06e8095022a00cc5c784412446013a06ec08d01ba07040b4816f012a11044868a0282d305a404c8c43033602520b4c11500662e3c0ba84a081bb045404a844102e1033e08a8033171e033c2c78f51033a02645f8816f02d2089c943828901ba3a4c60686af1a52176c2af4227812a1104129419d819e02540198b8f243e13b422092aa819f04540198b8f019e094c0b88bc9040a06640ca84d1188616c478490fd0dfd05c604c84cd17e1045608a819d012a05cc0ba81710882396c0198b8f032e28941168673049105c608a819d012a05cc0ba8e5b00662e3c90f8441121a289208ac09500662e3c72d8171022a05dc220879682e3067472d837308f2041423e87f7088a025403280a7177620b457c8aed15ee28246028c111e6a05c42c786dd189e24844cb886d118a32d43e64171812a06740b88e5b044e11047a687291449089e23c847d064604120cec19d1cb60dcc23c810508fa1fdc22280951f622bb457b8c0518221b746278921132e21b44378cb51f6e4174863419d812a067424e8535193206a64058736833b02540198b8f1cb604540cdc4411935045609e8bf10455041608a847d08f204140198b8f12da224a08ac033171e0a042504105812a101c0198b8f07be0a04014809506de111472d83730d2a1b74403870f157a2b1c5608abb173e26745438c05132e313c490810510da21ac43788c30aaa33dc7db84b71309041607e88070dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f40058f6b170e1a0c30680eb944a32c4100402f817a002c0d985af01d6088c059802f1c6611cc1f98197182e183416fca81170d00be0058223017a06cc0758657005e2e3c5408f6b170e46e42da862713522ac4252896f0d4203ec50842a38672057a017c00b017a088c07581b3044a00bc5408f6b0d06093c0718db081a3101c151882f0c3a2be46bf80751a2639aa017c2250cae1ab446f824f049a108c068802f02222a047b58b87237216d4138c9a918d9088e005812904462e3c4728471044a108c00580bd036603ac1fe8271049e0934071802f01a2057c4db8af71bd23b92138c6570d061d7c3558c2f105e18743088af91afe344c5b7422385be253405e800b036603ac32b8407066a088c16f894d080e002c05e81b302520b941388b568447002c05e81b30cae03ac16f894d06de098c07d86ab01e6039c0718407024e20bc57c8af719ce30448f391b91afe30d401d82712156088c127436f824e101c151882f0c3a184457c85a91a2611a40af8013067301a48b042df85be1ab40a742df880e02f400581b301d6195c16f8335854620bc30e861115f216a4689851285bf0b7c20380bd001606cc075865704c61c2c07380f3024e0b9410281ab0dbe48fc30e86111afe477c2d48c3515f2277c7148ce708b2086413242e580ca45a216fc0bd001606cc32b860d080e0a8c38586df24510a8e203882f247e30bc57c86db0d22344c2d48d7f1cd601d40348eed169e262a075c00b017a06cc07582a30e023e1c17282de86471c0435688d71c950b9605e800b04e206ca16fc701080216bc16f847709490b7e0058efd182d0a8e07585af017a002c37082a31b322b0460f8be703650a8e00580bd0dc206cc059840112be12942398e330fba065c1518c1681d710042d7800b0d5603ac4af84a5045202cc719819710b24a7c9314229a4a6301a075c401001602f40d980eb04521c0416f8c5284e31b7c1514229801602f437081b3080e0a8c20085af001608a41b58197182d08a60058401080e02f40d980eb0d5609c41278799032a463c114427181c641fa114ce1b025245a20fad1b1105503ae00586ab0802098c0718a2501d602cc1a48a9681d71aac51284010e0239fa05ec00b017a098c07b80eb016625641fe80e301f61adc5128e7e81d7002c05e826301ee038c1fe83490e1603ac3938a25152d03ae00580bd04c603dc5ab8065001602f43858965080e46c494940bd81d6110407580bd045225645b2864d00163d6c91b89b715ee09c45c7849911b20b941918bd903ea1f9c857432392b2241218ac959058a3eaa172c9590b2644ec162c73505371bdc5ec4271817a256416b800b017a03ac91b89b715ee26bc61289e7053604a4114895916ca002c2528445180e0dcc1388b970ff2348c8b683310faa1f2c15582a71d921cfc57286eb19b909c63268f5b12b212941388c0711aa0b144808593120a0e2c6748be517b10a6e05e89590452100414d8f5b0c02164c16fc36105af11ec252429b888203ae07582290c9a02f413bc7fd12b23d6c35c827681d708a405e864d1892164c005812912b22d943ec858c817b08a400580b3055a0a6c4b2835b02521fd43778c9d15f22bb46898cab180a05840af91c7252201d403480bd000e296479288c30cca03ac7d1429b801608a405982ad05360b5c3ee800b0fea422c91b42d780160a6c07b822901660ab46678232853708a414d85870d6e33f214dc00b045202cc15687f50252397a114c00b045202cc14d910504f10a7e07d8acc8537002c094829b001608a4059808319f226cc4db8e4715ee0a7c07182d70d6e289471989c9080e0c544b290a705a50b5e67c87dd15950a7e13d82288537002c11480b3010603dc22089651dd608cc1a842858fba2b3213dc7f51f5108a64ac800b045209ec35c89051dca242494f838b180d09f623d8ee484f7002c094895904f6483467c427b801604a4041802901f6058c4d889af1366344c5078b9f1c8e0a6421f8279085a09ec18582f11d920b3a13dc407085a10fc612831904f60aac15382a91d923ab486787ff0a4e23d4553427ba29a0ca213cc3511dd5094e39a87310b3e1ad2114c959045211047ad825316a209de39886f70b623b94138c00b180e126414d425392b2053a115c3611eb508a60058129010603dc0ad89b3198e26c45cf8683045218345a88d6d0d461a9458884071d5908a64ac84411eb62f6435a86f71cde1cd20fac6f712b231044978942833b04945c141238dba409a04ac20517320672044c699193d016623c8fc480ab2cfc27d404f8ff204ac14f40338bd235fa015c07700461402005c09508820224027809500662e3c203800b0c1a00ac02a805902461a540fa9141043e08a40df81f106e239ec124822b094a0444458827c84533a043fa86cf0e2507d64b784a4824700ac0cd800a80b30154015800b0112013c04a8033171e01640df81f106e21324091863b0c8e087c37e824904560444018921721e9048e0158033171e025402780890016015402c81bf099207c40aa8371037a07041c88653140629942e7827d0221016607d860d080e041489286950c7620bc5778af915ee2e7c6898c110aa21554091870f095a1b3c330822911d10156015804f001618340448095080e00cc5c78253020a01644178af71822128425280550d0e) (q (ReplayFast.packedGroup 6 0x178407f87dd08ca1fdc4138aef15f22bb45cf899d195610f409c8fd522da07bc377926483df21ac4378a2714ba2d1427241c78dc2466a06dc025001600bc06d86b9162606cc3708bff0c1a071c6e68247038a36d20e3c00b01b61ae40d9802f01c20ff45ac882f15da30146558af9133a282467380250dc22ffc30e924f0c1a2c4c2f086c1171e10241de81c7069e126423287f724ee04e419782eb08460824121915b04d9071e0bb87f502323f542c0851f0a42269c4d48a59164a23447928043009a0b4206dc00b04be4414112802f004a2e3c24f87f512ca038421083bd105a2bc46ec80db0fba241c08588450302228c927858a81b7002c12f910512ca071c112802f004a2e3c20c849f0fea0ff4070882d15da32ac20483bd03de036c08541ef805e002c3cc8177032a06640fd81ef111a16c43828efe81b7036c3fa882d15ee30445788dd915f22824370820901c6373408382410076098c446833d054a01741668db5051a0a44306863b0e1e228c887868f0d0a3efa131c82d15da301457c899d1412339c5778a0f0dc211949338cc510de098c197826d05de06ac0dc852b1b6a271431d807d000d098e09690cf059a0c7c18c425f971e08942108904844b2e3c112849b22fd0896017824f021609340fd8e2d004a002c112825f094e070c140817308ca1fdc3ee873723de49da12fcb8f083e23744608025001600bc8828965093e1f7437087f5105e2bb4602892108ca223440c4225805e2e3c127810b01c610241fe83bd004a002c0708905084644144b282eb0fba20bc5778af1141e376418c8f1d051a110c51c8aad06d221bc450889b0c3a214a0e3cb8f08120ff4012800b005e038432b88df044a093c071810b120a44144b2849b0fba1b84211882f05d62bbc5768a0f180a0c641468443147228dc1b48b1d08c621bc48f87ad124500960178f5b050200941a7894d038e2c4c12f81970486301c2528b8f11b2108c62087bf2471097e0178f5b0502002c0708355004a071c5ac882f15f22824131834f04be36d4694806517e20ef45c780b5081214aa12fc025038e2c4c4a686030c12097c4118bf684bf009401781c7162607146e68f5b0502002c12f8b59105e2bdc6088683180e44cc053924f1729071e005802f01c200940e3425f804a098c13b402584c63d6c18a80250d4a2782012c02f1eb60c54131828100160d541a7894d004a190c39a87310b6245ec2ca86830bc203fc3ee81390ff2348c5778af915da2bc45cf899d1956331c68585551ad20aa48b68b110b6e358c12f91a8862b00bc140800b01c20d541a782a3249e187430882950d2e1f7419c42958dbe04e43fc882d1ede2be45768689133a32ac4d489a70b02160c5378a5904771cf473488ad09c90096131802f1eb60a04005834f0d9e0094151924f014e1e2c2c587030b5626d2012c6cf04c600bc7ad828100160d541a783150dee04e43fc858f0b2a16c407f87dd0b6620a45778af915da2e7c65585811bf6160c28f852309ae136c26c8bbf1a1632bc14a807d04760092131c02f1eb60a04005834f0c1a098c1518ee685af4a7c48142638c1a00bc7ad828100160d3c13188d716a20a8e36f827d8ff23ce2131c02f1eb60d3c1408355129a098c13e8b510d4a241213ec00b005e038409c8f2684c700bc00580e1129a2fdc45785fb0eee222c1f384a484030bc43f6832e817b057c0b180751dd900be005802f017a48da068d1b90e2a1c6436a90d4817b002c05e81b31746002c05e8c3b15821b34068820108f61a0c772422b8242046c5c44201801600bc1008ac71a2648da100c0bd005e42dc00540d1805e110400580bd005e06cc07b80b30456098a017c00b017a06cc01780d10802450410080b318a609f4603819723f6081a13ec0d10802002c10080b323e50806068840104fa0d24250800b017a0344200827d0e161c04370826301c600bc8a08445040238ca13ec27d01c600bc0689141080202f400582a3088a11ec71986e10403065c1008d2904922b1c0d582091bf90a8e13e80d1080200bc00580bd036643cc07380f305ae16c42f082a305cb101c31e869120ba1a1c4c58d7f105e01a46d78e6a85af09f407d80e303321af43cc42a381a2132213ec0d1080209f438082d684fb002c05e81b301a2100413e8c3b136e2b0457b82011c6633fc879427d9b8e002a0e3c94d00163b944828909180e4a7c42f888682af1a1438a40d1866a02f400581b302ae071c30e861105ca20bc57c8af71a2630440688f5b06c209f2068d1590b5235fc0688eed054639aa13ec335001602f40d9815705ca20bc57b8c1124e609f21c5c869232d0b9600580bd0366101c5ac82e4838f002c05e81b302ae0cd41b781c7247e101c172cf5b1dca0d8423d41c780161b7c05e4157801602f40d98335005e098c07180e701e60b940e3860d0c760dbc1c58c2f247e20bc36a86db15f22bc46898ce7198e32f44c585a922fa14040ab910285cb002c13180e3017a06cc19a8de106de0e2c09482e48717101c8bb436f8d062d6461741c78016098c07183fd017a06cc0178b57040e3cdc10281990b62071c599868316b20ce636f87f918550cd605e800b036602cc5408b870c1a0cd46f08b56866b2a045c38f6b0b6a46e464e8af915da344c6558513238e196c2d4422382522e92100c19707e6) (ReplayFast.packedGroup 6 0x10b4469425981420094203800b005e03843fc882b15ee30445788dd9198e2bb46558139006a09dc145825908be116412f86df12b2163c13682eb0c4216a421f8cb485d736ac451906f00a632d428084ad0b51097e0058025005e038405087f90272101c4158aed19562bdc60882770516096422c845f1b562bc46ec80350b06136412f924f0e1e2d6c3488b8484bf028400581390ff20094203802f01c220ac5768cab0b0613642c0828b15ee304413b8af11bb22bbc01a89590b1e09b46fd825f1a4e18842c4428b8dd6344213bc02f00161b942c0851f0cb6163c927870e84b302840128407001600bc07087f910562be44ce8aef027200d412c924f0c4225642c78d7f04da097c82d4259801604e40508025080e00bc07087f910562be44ce832f05da0bbc76f820115ee30445788dd915da32ac577803504b225642c7826d20de097c764426d805e0d5478a42598dbe166c38785810a621a4463542258fe61db476f40a1806a098c0128407001600bc07087f902721b7c4158aef15f22bb45788b2d133a32ac6ec85830b02135428e822506aa0964306924f0c3a1844053851b0eb21e7c25587610fc2349c050810b0ac63d0435e82a10d061e7487a8c0704da09dc4258891085a0a2c1538fda85172a6465a85290e7d09de47d889b0f661994934426d8c1a0ef444b820511f6180c4608d0484b314743fc840710562bdc608870f17fe1a540858562844b002c01a82630dbe1fe409c8025080e00bc4158aed1956160428e8af718222bc4663825902161c7c1124259806a098c017818100ca09640534225805e326c005803504c61b7c3fc8139004a101c070882b15da32ac2c08af914122bbc5cf80e31b9a34b40858327085a00ec11286950a462b4c1de8555003214aa131cc491f5618dc4864259804a002c01786df249e2ffc280870f09561a542af40eb8dbe199a01ac7f500161bbc012802f01c2101c0758465027220ac9328ecd15f22bb4435886f133a32ac602832f066234642c18581124247f43328259006a10fc1234259854a0bbc012800b005e03841fe835517760ba415a8ffb051627d45288a8f1cd212ec57e40eb804a03ac22081c3805e0d3c7808c9b02863732075c02f069e009400580e104c603ac1de8b8f0812070c4b78eea83871fd4203882515e237645768c0519562bdc57786ef0b2a163c887910d04be34fc231843f196a3edc2d4868b0a3e160412c866a81d70094005802f01c20d3c0e1896f0e561ca422084a11c66065c07541c3805e070a131c70b005e2eec012800b01c225bc395844116ad097e25787e0848f1f643fb882715f22674577832f0662346c10082a91d92229c25d87e0844b00bc1fe8355074903263fa8407104e2bbc57c8aed15e232ac6028dd9133a1bbc232813922da438c4cb8cc512423b341978d1b10d6231417780350b0a35244bf8bad097a1f8201ace6914de10fc1b44025801600bc0708025044a00d4064828101b704e437787f708ca134c4168edf15f22bb4155899d1956301419782011a321604662892105de199406d41f78c3a1a3c38740db91a22c944c08ac91352213425e8af4819300d4012800b044a119406d802f01c207dc254910512ca1fdc370882d09a62be45768ce7133a32ac60290e3198a21bc23286e1124204e419785810192104c26e83d3164a2ca44e389dd0372086413641f7844a036c012800b005e07dc254910512ca1fdc370882d1e722be4306924f19ce029c09c8f9c83ef00d41128025001600bc07084a7220a25943fb86e11e721e2c927861d0c220a5201ac0db005e0d54250826304be00bc5dd8355044a036c012800b01c200d4672870503ee06845e482050c76091c24883af15b1091e3568d730832106c1278681021640ec29d41f7806a036c017800b19ca0d545dd8225004a0ec4248877506da1d6a01ac225004a002c13181b30fee097c370802f01c22eec1aa80db03ee0ec4248841b0eea00d41038e4500ae091a0fbcbbb03ed098e017835501b625942544035a3ba00d42eb890684bf002c0d98225004a1fdc4168025001600bc92786e12479091e28a817e844b002c012802f038625943709105069e036c07084a1088a38cc2398373044a029c0a98dff02ee038c3fa825f032e1f74080820725722094306865715da2bdc6028c11189e3314490870f10de1a3c12385a884bf1fd437086970e2a1ebc5608abb183e30144128c4f12421f54435886f0e7e091e2078cb4844b00bc0e189650016493c882802503df1b840e3c7f51e71036e0178b8f07fa0f9c06d809917e202340e3834f08da223417e8e110679071e01780db17e202d400580e107fa01945c78409077a00940e387f7105a2be4504852a838f00bc06d80a707fa009400580e1220a06cc1408599165d054e2c58f0481b7036c1fe8025001600bc070815303de089418a86e1038e1e2c34987f51e72493c308858b052a3c12112c3fd03de002c01780e1004a2e3c20483bd12ca3eec0e186ef0fea04e4659846515f22bb45788a09133a32ac6028dd9065e3f5449082ef118214ac48184f31c0107be012800b005e038488281b30502070c2cc8b2f1f75054e06d83f3005e002c0f7910503660a040e1859917b205fc0c0863724f203340a941ef8d062e3c20483fd004a002c01780e1038e25945ec86b50386))) (q (q (ReplayFast.packedGroup 6 0x163c00587dd04be348c0508c52875f009400580af1d3605f412c810a866b1fe4012835502ea05bc19a8a8b15f2032413182590d6e0c7c2b186ef24650326012817506aa430c35b8391074a03244b29148866b00940b7817506aa1fe40328139001628244ce8315066a2c8c05a83af052608941d8c3dd0a550a4e3ee81390ff20c5400584651a3645b41008331065e433c155873f0526348c50f88a715de28dc07e84bb08862e7c3aa88f90aa90ebe18a800b0d6e0e4468d888907ba0e961ad864b0e6d0e464ac8b64866b1fe403281390016098c12c86b70e661cdc367860d14c2136418f84650142080469187d70e7d0c7e39b91750ba21e6212cc00b0fba097c69180a10449009609c800b004a16642c785950ff209641aa80850fba348c57c8aed15e228244ce8cab198e0a2c13b82fd1ca216a217ec31505d60bf41e28cb4862b11645c842fd85a60b44148828f054e37ac22c8cb485d70f4479542778a3e1b942c0425f8fba348c5788cc715da32ac57c899d141202143fc813907ba18b48a28f351d3e2ecc56282eb0a01096601285990ff216542c7813900161f74123808504c6348c57880a1198e314c3168ac504ed091e2cc85950b1e002c7d7805b006b1bbc3fc81390c5a00d403791be8387339c134405b87fe4362012c1c3004a016c12f810b04da091c14082fc848f04e4005825912ca2564216843f08ca091a12cc7dd1a462bc46ec8aed19560f7409c82590e661cdc78b86cf12ee37ec32b86f31fde036a17ec0250386016c12f826d220a314412c87330e6e3bd44bb8679001612a473d83831cd909e61488ec884db373401d810b01c6002c1ee81390c5a0214136910505022e6c3f3876f10421e8c3a3875704f2280450a8a631506451474f8f3505a6140414782eb895a37ac8a58f7c84f304e4005808501c609b48828b9b0fce46f45cf84a7126624e44808733080e1a0c685427780160f7457c8a09133a0b4c1478c4c84db002c04281390ff21f7413191bd1a462bbc5768af1173e32ac6638d0b0a021a0c2a087330d9e160212fc0250016070c02d83dd0272060414087f904be18b404291bd04c603841368af915e228244ce8cc71bb2451479a8bb305a22c44453832f08b23f44450426d8ff2348c7d887dd16b217648bd4263801603844ac425f804a070c02d818105021fe409c800b04be25944ac840701921bbc2328c5f1d9a2be45768af124ca134c504899d195637644358d19065e160c12382ef175a01e48a2425f9d6a096648686b30d6e18cc39a85ff1415070e083891502f1016e1ad802500b60a040e1864b0e6e1cd448686b30d6e17fc20b41c3838608965b8890d0d4e1bdc57541c38016038665980a188ca02143fc813915f22bc46738a09133a331c68c8d1b22da0cc4197820105de22241e88ec9114e289c25a89dd0a02076c373405b82fe06046e6805b0076042c0718c5308ca201c1ad80250272002c86c83bd117a1cdc34186b9121a1acc20385e1082e00be0428d0b14fe28244ce8ff8804b00bc1ff835b004900be1aa81811b9a00ec0858faf08ca201c3778139005e2ed43ee882b24ca2be4576886d10d621bc4ce8cab06623b2c7ea402f86aa06046e6803b02163ebc4038139001600d4882802e806b18b423288070dde04e43ee882b24ca3b7c57c8aed15e221ac43782b5133a32ac6028dd913ea34641008581124229b45478d410a3e0f4c1ea8ba6805f002c31683550302373401d810b01c63ebc3778c670f4a00941de8b7d07e2129c20c802f0e663bd4736402f8d061ae448684070bc2342c53b8a7b195637642c0851f1fdd00961aa84a88017002c01780e1006a44140d982810b322e6c012827904c6326c05081811b9a015c02d81c310420ff456d41c399fa193435987088143029c4108bba804b11040124035804a110413b8035005e02841a78eeb12b2070c00586df044a166c12c826c844b0094005802f01c2097c20380a1105e2bdc6088af914122bbc5cf8277044a04bc09a8035069e3bac4ac86df023211ec053815302ee1a540fb80e309423c0c2d48555077a262c00c8bb284ef028401a802f069e3bac4ac8025080e002c32b86d50d0e20bc5778af7173e3044387860d249e029c0a98f4b01c605dc0a1888d02b2065429f879884bf00d4050847b208108960508035005e0d3c7758959004a101c00580e10dbe08941368695105e2bbc5768af7165a32ac6088f0303ee26a4592825f0fd614842c0426d801600d401780a1069e3bac4ac86df08f6009420380e102a6493c820882f15e22bdc6638dd918222d84451870f072e014c3488d6d09fe135c8d64225801600d401780a1069e3bac4ac86df044a0966017803501420d3c77589590016054c9278025080e20bc57b8c1111f21c3a112c00b005e03840128849108e00d4050834f1dd6256436f81c3080e1a542cd882f15de2bdc5cf8c111e0625ec1128a4f0aa2152c07e84be844b00bc01a80a1069e3bac4ac81c30b36029c01286950016038442488470dbe101c69387f1104a2be45768af7141232ac60885830e1e138c3b6860d112e32bc5ab828f059902860128407006a002c01780e101421fe409c882b15de2bb457b8b2d1956304412c858b0b2a1a5436f81f70b0616047818dfb0a3e26a4592825f108e349c112845f08b236aa12fc40711f6) (ReplayFast.packedGroup 6 0x2fd412b8df3080e20bc57b8c1115f2344c0ce862b013a1c04314861304a21c54341869520ba144c0e18ea284a3027431586df083506762208256824704ac5848cb2818f1fdc221409d813a2fd412b87f5024502765fa82571be60674063834f0dba2fd43fa82570c5218344168aed19560944085809c818f1b745fa87f504ae18a40638cb304a2024212bc6290c562eac5fa860d12be0a5412b87f509323a8c01290f3088a396c416885915da22fc602928e893318343158bf51be618a45d5829504ae1fd403f8499105a46c40f9428581f60a1224cc95f01724ad212bc95f11aa095c248c87f114a498a239c95f1c9a495a22fc7691eed108e2bd8583018614c214acbf50c56257c3148bab052a216448489010d06116c46a42959be62fd4315895f0c52187c3098423094638cc6038e5b0dba1e2c14a44239be62fd4315895f0c522eac30f86130846241446a90190dba0d3c3c582952251108e5fa86830846116e3fa84438dba3dba211c62b12be39fa20fc2651d0e082c851419d880e1fd44158af7136e187c309807f206e067220dc70101590a7e203807f053d106636f840700fe04a40b08cbb136e1a1c57b831f222e105e41580eb8fe21fac5c9401397ea101c00980250ff203aa009c01304aa30f48349159063e470a04ec58b02fa027444643338fea1b743e987c9130a29a45858d7f08022aec602891b066624820fac7f503e90676203819d1391104e3808cd8833b2be457b8d131822058c0b0840101e60672200c6d10d0e1c521fec3fd01ce03cc8988c3500ce05821fec16302be01cc89840138c3e184c57c8af71a26304400991591afd004e5c58e6b0026039c8db43f39212249448243e785d609e6169827905a10f7e61d8ac11d8d0f1608f8d0b0d162efa1d8c00b04aa0ab21d7ce95200218cc4864339824a057219ac06b229d0c8e07e80ef17110c7e30f8613152909b645a8908830b0614907426380161c042528b4707ea0874127824903a6175c00481a68177294c314861f15da32ac57c899d15de2e7c0368079195e30d409885810afe1c342728739055612fc19680bb0a990966309861f0ff20f5c12f89a71afe2a5412c8a59105a01b403c8af915da32bc61a899d186e32ac09884970afe2f7422384e5144e0aac1bb82cc84bf1fe434286d11edd09661eb86130c3e2a544168af91b0a30dc24b844d088e289c1bc837703c20b2c0248b631a99055e309861f0ff201b403c8caf0fba1604415813115ee30d460881571afd091e10e8e4f1e5d08ee3ee87f9047635fc54a8a53048e148484242478aa2152c07e92588477147c7a585810a9602dc07e81370ea632a20e6d19906c63efa048caf718222bb46028cab0016042c081858b04761a0c7a0870f0c1a18ac04e8c4302f22c8c048821b039a111423e8499093a313c1248869168222fa0e6cc4303a60734943409d8b16027426381790a3604648b2423b8b16042c5768cab047605e408c8c430b02131c2ad423b821600d20e1c0250b16042c3fc882b15ee304400592270e2a187c309823b023205e401acb230436093a012c00b027200940d986df0ff200bc7c08035021644042c580c7038605d430f822515821c543418247105608ee57c8aed133a32ac2c185810cb6269c6bf8a5914e208ea123c58b0216002c2038f1f24a639c40d38798844b2a1c60f8581105614745ac856282eb1c5c9138ac116b205d20e1c5e10c263d0438b818b958205d65438e42818f1b7c09c8465018e184c5bc8f28818f04e436f87f908ca031c19791571ede20b430f8af919ce05d413440a18f561edc415858115122bda01ac00b004a06cc36f87f91f0204e401a8465018e028419741758cbe366a050c46522ae3dbc416861f0c261a1457c8d9b038500d601281b30ff21b7c38087dd244e0ce492786830d2a00d41f49194806b12941918c070c72216445f890910fe2c4a017c355005e02a4064802503661fe400586df006a028412880e187fe3d7a064c10b0b160602063c6df1436286454489ef18222ce42c082691b96248426e84151d11028623286df027218ac6cf91bb157a2b1c5608abb19ce2a1c602826b04d2160c2c08dfb04ee248487181ad082a031c4358d4918c225fc347884d097a062c2e4403583661fe400586df18a63d646cf87d9194100be01281b30ff21b7c005862906aa06cc7c083ff249612a2012c025006a441414082e7006a16648828281004a002c0178b23013a329c28c810101aa1cdc35984a904920e0c0d3402f806a1664882828117361f9c01480250272002c0578e9b02fa038c6e6826d21b200ec1128bed077a22f445a84650f761cdc4808683121a101c2f0802e806b00940058035014205d40b780c904c6096435b80e1063d032601280a1006a091c3fc80650272002c0648af91412267417e40a1806a009400580a11646165404e8ca70202035412782490d66069c1b6836b07061284254849112b100d63fc80250272002c1aa808f1f5e026c0548dcd0dde119440e8034848f009412f80a9066a3ebc40e84650dde023c6e6809b0ff204e40058035848e05f406c83af0fba00d441590d315cd0ebe35b856284bf0cd401280a116461654653810101aa097c149c6b7049d097e19a802501422c8c05a87f900ca04e400590c315f228244ce831505260ec462940a1875e)) (q (ReplayFast.packedGroup 6 0x15ae2f484fe8abf0d6c383455b91aa1d143b88947117e49c442b88590775155e24a845108960b4c1bb8cf6864b2b0466d8ac7141236141eb85df010a07ac168837908160c94697454d87ae177c04284ff14d6102c6c28a0903d607a416883791a8500ce2038acd105e30bc91f80e715f22bc43488d13198e32f427f9181006514be22a8f3a8a3313d42aa43df81f635dc0058bf507bd12de2f484b2823b458c25b815f02c6047419a45158dde48b2283c88d142513be04981bd04090ace257875480ab00a407d81631366331c4d78cab13622e7c09589a100aa12c427782b30a3e198c2bf84db09b21cfc4c582ef13250ace6558c2500522cfc2bf8e730de2349c657845505660cc2277c12b01f6058c4d78cab13622e7c94a852105e219642bf8c8709ae1154378405589de01543e8928889df147c32c854c89db0b4439f82b7095e471225acce313a50f8e32791a082a303f40a8431f877e125a136c28117bd097e22b8e8484b306cc6fc421580f62ee2078c5a510a62bec5178979143e232c29782151459006e315862904b22fd412f86dd0fea1e6c4168f6f00fe2bb41f180f11c1a32ac092865d003503c618f80f080372fd412f87f50dba09b400986290c2612d432d84510af6006c2728769105a43b448d401b8036297a25ac49718b6290432e8c26803709641f18125023e04a45fa825f0fea09b430989cd131606ec00d81e115e62742078c25907c6049408f812904be1b741368013096a187c30985a912f6262c55784ed02c603c407a801b0d421c5462d8ac708a2361476944ed9876291c26643e397ea097c3fa8b1504b1097e27784ed0c26187c1f18d7f0c5612d44a3825917ea18a45d588d502462f1c7d08bd109160fb4367812904be1a0c7b244ef8c5618a41d9825889db18ac25a8629114a251c70343e384b212d431586570da237cc03f83e310fe16c49228cef1db50f8e12c8df300fe1b4432b862b096a0f8c2d892450d0a3a0a1f1c62b002612d44a386290f1e09641368df300fe13b40b08c3b148e125c70283e289db04a4095881717d10f8e43f844517aa0f8a136c0130c5218ac13644c988aa313a25ec45518b235da12cc4ed099212f425a86290c561e6c5de88a504b20fb2276c4ed0026132431584b5097a251c314879b177a0f5c12c87f92436111422990c117ed13b631584b5097a18a470244c98c5612d425e86291c0a004c3158629096a2ef425e89470f361e3c5d58fa107ae205c1f68b5d15f230dc24b8445086e3104589890884b31fe400986291bea09620e9c7f503a512f625e80290fea18a4009862b0992115c0e9879a8993132425e80131f9610dc0a28629097a138e2c58035821600d426844c9897a00a400986290c561324269c35f0f3513460858178899312f401487f50c52162c36e84b509921b0408585630a3a040c09c91350b01132621b8012897b1b7400984c90e2a1a1418f86290c562ef42668c0f097913360d38e968993004c314862b158e2b0461b8c1f04da125c22a918b086e12ec25ec7f5215d12ee2cb8353194d12de07a8802896b10e400944ab8782420224fc3c1213912766a08a3b08d51266172816302be01cc239c11f1711110e21484351969106649a873e85cb019c65f429f8fe21fac4c2429588522aa2136c3d70f35097e38a8cbb158e019c0398d13186a03a40af41a3834600e2128d16f172508ee16887671059074e1eb921a834f0f0449d418588aa1fdc8e7849682df295454a8185097d055e5c98a2705e20a9c19640bb8f1e205a04ec8af240a310438140138c5218ac5d5862b013a2d1c05d870111c64a0c2208012819b003409e81d281772fd400986dd0fea18ac04e8b47204e257c31490971755017e34b8c2c80270274009862b1175004e315809d07d22d1c1fa83ff077a004c72d821d00be01fc05d8683019a055c1248183034e00240e9811902c226cc61d8c09158207840d58c391a0d055e05d86830c5602741ff805f00fe0fd40098e5b168e08745fa80e302c630ec56090a1033a1c543678d07050e015c14f89f0819b02ec315809d07fe017c03f8013168e08745fa86bd0d7e175c3ec8251049102ee315809d07fe017c03f83f50026396c2538b47043a0ef45fa8e6d049a093c0c181a301c6058c4d98c0903c206ac6c580cd001e0d840a4405f8c5602741fa80131cb6129c5a3821d0c52183405d8e6d049a093c0d185db1b9a05bc0b9928700be146a05dc15717ea18ac75186290ff202741fa80131cb62d1c10e83e907fe0ef430f86130d062d644158aef15f22bb45cf8a091956070c7a08be301761b3c11d41c390fe1bfc5fb88e31755067646c8b1303861bfc5fb40bb97ea1fe4315809d07fe187c309882b04be269c6bf8a590175055e5fa862b1d4618a43fc809d07ea004c72d8b47043a0fa41ff83bd0c3e184c36e819d1cda1a0c5ac882b15de2be45768091173e28246558157047506762d585ad12ea2f8a009c62b00260094751401380261b84315809d07fe01fc0ce826d04af1a0c74186c0833b18ac04e83ff00fe2fd43098407159a039c07982e4802718ac04e83ff17ea314c0ce801308320d3a128c0e31599004e315809d00260ffa0cec62b18a602741ff8bf50c5218340ce878f102e0d8401241c3915221fc931419d968e23641fa8c0708e631044549262813b) (ReplayFast.packedGroup 6 0xabe20c925307da439c9228947047a00a43608edb120a22d445982af0775048618f808308ae1b845c38f6b092e006c307861b0796187c1348121083e46142078b0d17d5187e206865f14510c7e227831e8833187c11e42f5905e41a43e48418847b0084014823d0cc20bd4333827f00360c946e591e50ff21302333c02108761982331c1ab1d19198611e808500420f5c01482f502160284360827f00360c946e584c119661e646c38af885eb198411e808505e9198601080290142130411e83d70fea3ea41888df68ca734bc168432580362b041928af2847b008421b80a1047a194a13fc95d04fd194e94b86c102160c0e501824f011a087c10e8d0f221508f6014804f0142008411e843712ba193c35a87311d2606642e6423d814208f405086c1004200a421884250b9a06640cb8ce30606251c8738f9b102e3b6c4a1430381060c0c3fa860d105a3ea457c80e32092242c50183bd043a06f40b845cd8f3209344f8821f043a06f48a091708b8b401c749423d805208f4260c947248a439c1f6848b1f36205c45788ff1ecd08f63fa86dd1f5208f47b7441f8fde33dc4fc85d3056e1d3416743339e1248541fd864885eb048c01442558c9e075e4a88f70814310e4010402b843e4502010c00b0142075c199802b00421ad44b2858f0e6e173439985f70caa3bd47c7856680430ccc00581d707ba18b405080850dbe367c60d8ac1157e336c6ec8501114600842e2874f07023fc2015c3330016075c1ee862d010a00a420f8c3304aa48ec4d789b3184a30247238cc703d60b4c7ca802b06fa1d4c2e284c1149e29544bc8a1f1f1a0bd220fc3330016075c1ee862d010a04a40b089b31812391c6638a3303d60b4c1688f951ada2c4401587530b8a4242199c0a1005207cc3fc800b03ae0f7431680851bee32cc57c8af11412331c6ec850111461d4c011837f0583170c7f841d7814200a40eb8333083e00943099245087a45ec00581390ff2021400986df247646f453084d905823dd441487d7130a33dc31eccdd219a0c52160caf915ee28244ce8c1105fa0b02309c0290ff2257c30986b50b1e3e4c7f985628c27002c0099234883f02844af841f08fa49141f685299f3612944af8b471152498220fc00b066602844af827f03ae00a43fc86dd22010cce01481d70142257c005836106662f7a208c4d91309075e050895f03ae3a8a1d6c02903e6257c005801303de11ec87388171d4e236404e41d7814200a40f9800b010a14a407b8163135e26cc4db89e71812391c6638af70c260bac0948f75075a1fd437781d71052104463785010e96261467b820d841a117413443ada1ce205c31e41d78c4600a404280f702c626dc57b8f751366331c73981291c8e26bc65589e71362278c8e38fd5083e0eb40eb920e8c7b11ec1f6863797962f3446c8bd28c2700a405081f300160214298c0131e6114a6050802903e6257c157800a85ef1d843d042af8d8224244828e4f197238aa050c00b010a00a415780a10c5a0f7465987f915de2be45788df71412331c6ec86051d3e1404739906f1146008c7b49059205623242948a4f0f921ee417b8a1e866746d412a40a180520abc199835b0c26163c13f80250ff204e48e986ef08ca32cc76f8af915da339c4ce8cab180a47b4134832f05161454871820b014214c43c883e08c2700a402782af8016021401482af0c5a0f74309462b937e064a157c33306b63a8c157861f880e187a314c1832439187e014882f15f2344c8cf42af80160abc1ee862d00520214309c407105e2be45788a09198e37641688bb30a0213fc5d388a1221a3474260804d0742293c4f982b687a3067c5fb42af87a200a4199840706b611e40058085105e2bc4663850109fe2c4415745dd81ce047c0ae42af805220bc57c8a091a2609fc566851302c240dc07b80f314ae04645c486b7055e045c39d8e930b6613021e8c00b06660d6c0148085080e20bc57c8a0905d62bb46028d130c46185c306827f0a262b3417290370b5203dc8c086b70e621b3c37d87f5118a246c490839d081633da199c00b0052004c2ee83d105460cca1e8c029010a0f7478986df15822afc7a18c1b19b6376426b84d90a02228c010902b1ed21f243f5868716410cce00585dd0052004c04286130dbe1c5c7a18ac71582135c26c8d8519b628cc28083330e023a8a199c717157630145608c1f158e36143fa88250f921f4c19989850b8a2c2c0f5887b07a2246c4638cf68c0b0a9c733460188f20d3c25345dd8016004c04280290bba1f9c30283dd217211f430987f9069e05147188601054a30c2309c00b0c2600a2302c5dd00521814380861f0ff23a8a30fc00b0c27004c04280328c0b42e42ee4033880e00cc3438c2e8c030f7404281eb03d206ac14486cf1b3e22dc7a18ac1157e17bc1d184db19b637640dd8501174e44344e2802114991776014800b002602144168f3915f22bc457b8d85198e3764608850109fe2db438c85e90cb2180400580130d9e372c2ee460187ba41bc2c681ea8bbb11f40058085225a47ca2edcb23098e22340bd45d98b1e2ea22ebd11522de42922eac82d1c1a2be457880e71a26331c65e91808ba71fa43f78984838b071404980628b430df400f8cea8b1b3a2c2e288108b130aa403682d08b0b3fa45198cb4833f35ec0cf84212541)))) (q (q (ReplayFast.packedGroup 6 0x1adc23e89590df6175425243c180460f0423a8029001618b404080210fee20b457c8af11a26267466384ff025619dc2ee8d6d09b6057423080f3061a3fec19645d596fa11be237821d1a0e093c143805713e116f60148023078211d4005862d01020084019866b13a22b0438c87170d9e16f423e894d094a0ef48958b7c8b7b196431680810fee1b642ea882d1afe2bc42de8cc71f2911d6005862d0052020401081f30e1601641de8b7d07e20874203803325261adc57c824f049a36144f881830aea06ac0f343c18046002c040802100520ffc02c841b02560f041ad86b7094a111423a846f0cee2be46918407192119de0958d13133a0574186912e8783002c0098b54804710dc011437b8c9e1cc2011c029004602041e083db0c5a0dec09186910d32291c4e88e8503d2102c33b46999876307c66d81611a6e20b2348c62d07b6020464e87f515f22bc490d8d131b0a331c66081e91ce6351a1e0c023010200a409183c08c53087c31443c18782130621c84c08ae7087c12743c18782008c04080290fea10c421286910ae633da348c451034e34ec523831720ad0f06011802906ea0f0421c8425098233dc3fa85739c160b02011c0230d6e00a401090cb012606f40d0857319662be4689868701c635da343c24f0b9a0fac9114573837a106467185750336155e1208db4811b087c8304023886e008c3138029011a155c040837b038e15cc0919231092e102c24e437b86f20dec6dd467787361272335cc3b183e19860b18317105d155e01186270052023421c86610ff232cc90d8af1081611346ec855706f6228a330c4390d8200a40118627038e00842458431084a155c1c785cd13e2024c0de81490342410c6c545cd849e1e6410e8fcc82430fac1fb8370804710dc0468029004210e40118081024115de18b816280471b0420185cd0046065c8a081f1043e093c07189f10aea12f424191248aeb338c0a48d8a8ae702042b9801b2462125c1cd81e913a230ec60f81610af220b22b9c01b1b7a1c5c1cd8c1c811b10e4014808d07860dd421285578c4e071c65a8cf716062c3c16089b3187626dc6ec8ac115ee467476e911716d23352160ccc1206e4602046c08d010210e401481218142048c26040a18036071a046c439092a0dd40148021011a109c518838f072e02844a3924524a63e6c241837111b2241485e8bf681431fd48ea8c4e811b0dd41de86c1004617348a08197084a28c41c7837111be464a011c6c109de432a010c023004204841ec802924fa0234014802102420f6401182c1014215364a5858f0d6a45ec39b846b8b9e2422160c6270dbe1c5c6de923f1e722afc22784490f4e1fc46ec88a306f61d24670408d8046008409083d90052020c1578af9105a20bc3d3831702c634ec4d9844f0892391c169823b06ee1d34670404f914e0cb2011c029004204840468cb315e2376466387f901420f6402780850c5a37dc451850106ee1d4401182c0809f00a40278021011a11ac2c7835f1ea111ae0148021024202346598af718222bc46ec8af9186e0f6431388a306f60afe31387f924363ce484f8edd233a111c36885bf1451023602780a1004204841ec8029011a021415f862d0b1e0dfc64e87f515f22bc46fb8a09198e37641688d6d162214044518c03056e008c8149058864b1fd41ec83250896486a1bfc6fb248d0c963168085193a1fd457c8af11bee36145048cc706ee194a15fc08507b2189c192408d828a10dc7e5810b252e1e641278a030332065c10f821d011a16c490a83710bfe0afc031433783323e6a05bc4ff1146228426b837f1fa1013e014804f0052048405b862d066e020c5228a47198e30ec60f84ff19f215dc4164337804202dc090862d01060f640148e85081618dc2188cf71a82175451d87f508d50c9619285df1b3e102c31b81c7233a11ac2a68a3b0ae635041bb8df6816f028401486610d6a02dc5238c1f105a32743f3848b1ffe199a05bc0290042048405086610d6a0f642ab80b70832038c4f8842502920cdc37d894b0916190c7844337810632743fa8af915da2bc46898a09180a331c19b857502b902de04183d9084e10cc24b86371a8228ec05b846a8aaf00a401081210142198435a83d90c1a199c05bcc9d15f2344c504808305a61fd424b8e0d198233e42ab801d016e30d2333c94b1ee11986041802102420f640148627038e48c46c7840b0c6e11ac51d8d4106ee0dec169899b1eb918de1cc839d05a2266c45044198f32280c0cc8197029208f67499214838f1b740e34121824208f401480210142106422987f91966486c57c83d719ce18dc21b8fcb0dbe042c2adcf490412093a20cc0a1024208f4010841915f230dc2ad86371fba115c87383ed24a60eea31bc58f230d156e20c8af718220284090823d004200a492a86df128e439c9298717102e2f14306801b013a107e3d4855a8833028411e8029105a1f9c3fa8947248a439c1f6925307762f1404e920511b2216c2d883711286180c45a905e87772f1440b86368243020c01481230052008411e808308320abc57c882d0fce048435a895d121224143fa823190b223645e28230855f344c61b831f086210947358cf6824308f40418029004220b4417831702c626bc4d98c3b13ce30147238a4715820c7c09082af0dbe109c2198cb52079) (q (ReplayFast.packedGroup 6 0x164424c438b886e13041ea802900421b74129838b0d8210046e587150b6a108c28989b715ee445c88a8935130a432c55090172239108e2da8021154a2ad431885a70d4110065638ac11a26307c28985d6871700a43fa8407071620ac5fd840087ab00842c580a7021605140bc438b80521fd4203882b15ee30445768c0519562be468986dd1b96144c38a8a7520ba17942f1891b1186108a129c0210ca202ac20180cc844f0084081402f80421e6a011c01b044d008601480210046094c005802f071611d428a925d0ff204e4316808108d246f44d789b3136e30946048cc71bb22bdc18a8d6d1a463dd43eb873f151e2c1475c8cb510fa0f540f58381113d013e65a873f09be1db4027451588ea14541c5802f04a6002c01180b30b1e16f477b922a88eb184c01785150d6a008423a4613871600bc12980230166184a2dec253005e14544b286b50b1e1cda28ac0290716094c005802300260a8a1c5c25300420d241c585bd0042094c017800b004600a400986df0a2a0f0455f8dd90cb2414c019cf89077a00cc5be46598052008c12985f980163f9c1e0451584a600bc010834907590e2e0108253005e1454067c9650e1500ce1c588a0805f094c01180210066033c220802e819f094c010803306aa033c2dec58f17523dfc047814302fd033e129800b0b7a00a40198407004600841e08ac1183e20943fa847b0bf2094c01080ce8bf31fc43f5800b0c5a0f045608cdb191a2afc6ec8ac719ce361436f83bd16fa22dc88688a3174e1024425829f19ee0e740d7887304ce07940f4801521b516f6129802100660d5402d825300420ffc20980290046094c00583c10a632b0460f8407139100ce20382530016008c01480810066049c8b440338a6200a41298021069200cc7d7454d98f63642298c02904a6002c0408023080e07d228ac02304a6002c040853084a7094c0148021004616f42ec8439086e103c3fc8139105a2be44ce831508a644bc5768c05195610c4187854d0dde4994490851510de19947348a73144d176636f86270e2e48fc79c8ac70fae30dc14f90948b7b10dc12984390b7a251c1f686c10216008c1278cb91c5624122dec253004610e401484890d6a25742c7843702161ccc39b8e5d049d122605081d0881f042c2ec43c18dbe006c38b43bb920a235c5a842538052094c0118431084a0cdc57c9117105a20bc3d3831702521fc40af8985187633dc523908c866f10942188d13186e423467b8a271cd63f0419a42bf8456057a12ec0810c5a0f6c12e8af9163620bc47b88a284bb0f6c6898d85186e05840f4825d1d09094e014802304a6114c09387f91b6600a43fc8023024e0c5c1868d971055094e01181290872008412990e707da494c1dd86df1f3202c213fc8d71ec5094e014802304a6020413f831703e9094e01084030872008c09480290dde3e6421b82bf12ba193c1298ef50442024c44789f1049e32e448442218252081410381ab032a36e411089ed12162d3215fc425086210dc011845708721b8415f833715f22bb457b8d13186e30146088e6b092e2e1c7b58ab319ee0e5c30d8df10d410cde15f84390052008c0108337136e198219bd1150dc2109421884571676292424b8a31072e0e54491891f105e1b843eb85d30cd62c9c4f68ac111a2099c32f8f6a857f008c37084250862115c0108077057e2be45768af719ce30dc6028c11092e2e1c7b58a31072e0e54307861b123e09ac32e8eed1afd0afe014882f0052445403b80230dc210942188021062e1f5c15f89b70587057c1158250857f115c59d8a49092e28c41cb839512461fbc5c9822b196e057a13fc12902be30ec52389af180a32ac4f3827e857b006c843427f88ae1bbc3fa8db92522125c490892309b20dd42078c7684eb002c00981c6810f1b0423a40418ff233dc51389a5152a135c27f89990032021c5c480410661021e01e8019010d089e0e38028837f190439840338016004c0194051837e1224892910b228234a419b805083cf1bec86441c58102048a031d0cb0576052404981bd00c606842ba9215043e08742ff8121044e16c42e88bc8819b13bc10289f1140607047a04033810200ca04ac24f0436223c3434023804200a4011809500160d5466b80cd03e625947ac895f0ff240fa066c4410046025401083550052042c649858f019a1b04127821b043a026c5be817704ea1282066c0590ff2002c009835519ae10b4203882b15da2bc457b8c051bb230440e2896f08fa12841de8b7d07ca228c450821d11f20334387809b0da21b5c0bb8dab02320e741d08ede838b002c00983ff18a6128436e844505861c3a02cc00b08f201646408b7d07ca026c10e80cc812b008c0108029038a163c21c8431084a10dc7e5827f06fe042c1278799012a0f6c3fa8c9d1752086c0c1862d15f22bc422a809b1b0a26746ec84d1221e228408c8c4310de3b7c89780111a86229c03781e6838b10dc01480230042042c2188fcb049e086c04d8c810ff20f04313882d15f22bc457b8c371bb2304404a83db057e228a04ac10b049e086c04d821d043e1e6486585cd0332048404a8141057a16c42fc81c487830084011810b1f9610e401483c1014211d21e0d2970605008e0148023078216f40f985d581ee13aa2dec441078111d67bc8f628783008c01085bd0782) (ReplayFast.packedGroup 6 0xc54033898b1bb230441ed85a90e3216fc451403980c600a40108d150f4a068c367801b038e1e4c17e848b102e00e428591c90ac60aec0a482e18f8a0d1a0d1c029003600bc6cf923f1e722b1c3eb87f11a262e4c28a903705ca2e2201cc0211a2a15943e287c10a6614dc2b385050f26205c2458787005e00a44a288af034616ac1828609001e0b84249903b120e0e2401c42e1869212846838b7c834716c44458c7b067e0d1c17081490346003a18ac94d12090c1e014801b005e101c7d8922715f22bdc36b8d131822145481b82e511c10c1615d81491ab50bf6014801b06dd09d610f88d70d0105a640a87c11289033600d84750fb61302031c00b086e018a043c0211e3d018e01080630b163d44055810b2042131c0ca82e10071018e005808700c610dc01080ab13e206f40d0848321ca18ec6da8241060e3b82031c00b086e018c01487f904ea03343418fa50d810336010824f02d2033213ac00b0c1a3f2c066c021015617341f580cc810f00a4031808706420c5c26040878016183421b808700c508a6416911701d5083e245802113e206f40a4912280c7002c21b8fcb00c5070e2258cb48317048410e85c10495061e1398db4818f114c90d40c5888a49ec24540b18ff204ac2c14091823245a2044c3db23fd021e01080ab001600a48ff83bd019900be01780c50c6100be062808907da22d40178029016200840628087011249141f68229018e04e436f800b01221fe4009870103161a0c3548c4511fe1c4431c85e110fe027455e8ac715822f844f18ce7141226745438c1f0f4a33742c185811a461f5c0c381c305fa29d439e873e838700bc01480b1004203140438089248a0fb411480c702721fe4005806d00f225fc8758fa2830f083c743893d218a06b40c3418b804202245d580c5010e1c044fe40c78e0214a2048c0c501124914063808701620094360818a811302c404380290ff2024400580130111024601480b1018e1fe406280870e020084012847d080e20ac04886cf04ea3d04355887f0eba2fdc3dd81c311d509d604380c5018e02c4012846e84a701cc0338fa283173e6c23740c7810e031405880210052314c1b0879a810f031c04380c522a5021e05880290ff2062c00d90e9086e00a405880c7018a0084081835f0872021a0c5c4370315031e06280b10042031c12983ad08a61b7c00d83c11e6236f456381d919ce2fe2129c0c7016200a40c591b5246d062e01086510052031421c894721ce1b043cd841f1209031e21b80c7018a10e401480b1010e035e03f8122818f10e401480b102561fe467a80210ca203149298483248a3e6c87389470052021c76d841f17ed01461f78050818b02c4062818b04a6035c01280c71f71035e0c5800b018a1a0c05880290fee157c00980d684a7062c00580c50d0602c401487f70166157c0098c9e83170314494818b0dde02c401480c50d0638920c5c0c51252008412980b108aa02cc1a080c7816200a40628683018d0316010818b0b1609d41d283050dde02c409c846500521fdc200802f1fba29044f38c25180a3d245fc8315225e0cc48718ab7018a19a40d882ab07c231dc58289d7087a0862200c02104ea192c0c5858b016200a4053802f06be06040bf927f064d0c160108275031602c4014855f09a6040a13ac2750016004c36e8029060a02c21c5c02109c509d6014818b091200840c582538b1602c401480a11ea20d7c017418b816202cc12982750abe002c00d818a84a702c4059845504a60d0601780b102560d0403f83d71aa90d06010864b0716137a129c029016209d43fb802102561b740c5801b04a6100421b871505ea16d459c852f156e179432e8ec083171b7409580290fee0c846e580e30315094e058812b01660d041294275816202cc01487f70042161c36e812b04ea115421c8475086e094c2008dcb0e2a108c8f885128727006c7ef43418162115436e80290fee00841a08a8b158e2cf42c185811b961c5426e85908683267461b8393066102c61a080210162161c80483a48c6300841d6c58723a50d0601080b10b0e10e435a8b6685eb00a461d8341044902c605882f5069e0eb405882f50882184e1a780210b16329c80680c885eb0bd4058800b002644f401743b3887e10b451340b1886e0bd405880290766181e1e08ac7158230dc60f84ab0bc7445c49a8431084a0ee667b829f221226121d9c10b0042162c32880a702f2050c44684c7032a1e0c30340b1804202c417a801b07663cc213fc4570dc236f2058c2f500421b7c1dc80b101ee48dc8438c3b1582480c38a92450d061a243498ec10bc209fc2d840b185ea0ee40108651005210e436090e70162107c7b145bd905616445ce8aec877300a401087f516fe44d48e392910772196c2c88317210d16462f185b51d810bd617a85910abf00842af459185ea00842c384390909137e01085870d6e3f1a1c5c0210b0e10ec24242f587160bd41a7822685eb00a41c581f30016004c17a8b6d187a137a17ac38b0052002c00981f3080e1304380870b05ea1c5c38c86cf0d0611be38080ad08de2d1a17acac71582344c60f851305e913063fa86dd244d0e2e1c580230981163e2038acb09bf101c00d903705ca14544c584df185d1456039907489bf417436b923e88eb006c6e58ac71a2630dc81b82e5099a))) (q (q (ReplayFast.packedGroup 6 0x1fd44b2840710562be44ce86b70e5e25dc10f80a3025615cc4f880971c32126c1c3824c8147008401186b70b0e1cbc4bb821f0c66031401a847906923a041438149028e19bc4f881cf0146256c63d83e5131d031601080230b0e0ebc01a802f00520f6c06281090df63a4c4b880d901c612f40854109818a008c0108587006a1adc39780df0152042c76c40df80521fe401783db0042008c2c380df01c635dc25e89b706fe2bdc7d840df8042008c4bb821f052503160148035005e0f6c01080230b0e0ebc35b80c90df63a4c37a8971098603644f882bb02923454062855d0f7a037a06cc0210046161c73840c9805e0f6c01080230b0e1adc397860d12ee087c2b989f102920a1c141844503563a14522824d1812060c0f240398df63a4c4b88e70806b008c35b80210b0e02ac01a810b0ac6008405580350216008c2c381790192193435b872f01b219d41719012806b00a401180210b0e1adc67e802f001600d44b8864d0e5e00cc77a87f508ae1b3c09482f5148e125c1de8220806b00cc01080230c9a1adc2c3872f0dee1bcc2d8815903323ecc56a40338042008c32684de804700a4011802f006a1b7c019801b07ba0f047c08115116e07bc91f8ac7157e1f9c3fc87eb0fe221a420387d719ce282461b8dd9130a2e4c4518b0b108a00e41a7861308f6465c4a68943178e41543818d910bc20a9443e82d1073a01b403c9005171100e618f904e806700d40058fcb007200cc21b8021014e162c085817924a2223201cc0350dbe00a4011802f004204a401c8a8b158e2be48dc87170e2a445c4168f75126a187414f873f1afe144c32f865b135e15f44f3897f00960992081c0bd1afd024601084c7021a490201cc02f004600d46898c37063e363c2248431055e289c67b807500d22e2407380bc806b00a4011802f0072006c1ee803523c2071c04881f30ff23e0441686d70da22be45788af71412376460888a3114243dc54a81cd161a1ce414886c710f9024621b8035804600bc01c83dd003600a41b780350ff23e0441686d70da22be45788af71b0a26746ec8c111146228438c85bf034609c46bf89a712f60e2c8378ba7138a26ec08c8c4320b600441ce8193253500d6014803900360dbc01080910b16051401a4091807200a4011807f021207cc08184070121042608a86d10dae008c01783dd0036042421c8ac716361c647ae85bf04e1042603f8d1320923b0a081c023005e00e41ee801b005207cc23c8407105e48fc57c86cf1b0a311c14440398046002c014803906be00bc1ec802102061fe409184eb243601d403480e7089a111c021cb8918c500e60058437001600841ea84390d82010c64a8799041e1b7401c404380160f5421c8195032e066433792150d9e3e6c01cc029004600bc0108c9d0fea071c22d8af915da184430e82711a2632ac602865d0cb6144c48d857b0b02297c435812509c9008e01c80290086008c3fc8033010f002c00990e8806710dc01487f902721b7c010858b005e042c1128175148e27b456086110c3a42347a487150862187a011c03900860084054834b010e054c21b8023006604247bf888d05761e4c7cf4033804600e402186df010e0084054834b02a610dc01783c1157e37645608a870036162c0bc8119027e176c22081690a3a16043f3803282d300842c585608047008c0434153805200bc1e08ac1183e2b1c61b86df0042162c085861302f6423408c91170862109467b829f0449021e021834b0042054a021c039005200bc04381270dbe1fe408a800b087210dc02191b90e2e1c5430e82710cbe196c7a4814b999a1602043c039010e1b7c08a4087801610dc01c800b0872021c09486df005e008402191b90e2e1c54306861d04e2195c32f865b05be089c0a582d90fce205470e853d151602d46898ce702be058413280f3007e472a0a5c6c1004202ac01c802f01b22d7c0a582e111aa015c0b485ab0e82241c81d886507ee080a0b4c7430e0616c40b48e1707d6222a16cc2270072008468a86c10a6e1f1417080df05b20d0a170cbc50902065c71b40df85c2037a16fc1290dbe00a401080e313e2057c01d89af136e32ac57b8e1d0afa445c3f587f112fd089e36085650ac600842854043807204a436f800b005200845638ac11a26339c5438c1f206e057c0b0911701e6472c021803f1c52160c2be8265089203ac74380f793ba0862043c1290dbe00a401782df16fe115c3fa8a81086e184430e84071ed609c432f865d1a06437449040398072018c21b803900c60084054858b09a2310c7e5808680c70d54113403980c600e407b8305007200a417e8062860b04546bb86d70da230ec0d18ac121ed0bf617e843703e50bf62c78028807300a401c80e309d6008401c89f100c600bc01482bb029204543bc86cf0916092c14481c91a2a122c3a188151116384c3e189448497025c2738304834700a46bf91df1b5e0ff208ac029003600bc6cf8ac71582344c60f8515206e0b9488b8b8901d63ce201cc0390052019409180210146086c032806300520bf400d802f022a101c0f983db034607ac0c1824a8347274461d8576822b008405181470052018c066848b0436006c08a82868073018c01482fd003600bc0108d15038e1e940d186d70da200e43fc812b09d632cc1838b1501e6039c5788af711aa) (ReplayFast.packedGroup 6 0x344c73b41a986b61cc42b9864083470a14010409f8042025404f80fb86ae25b466b40958042024c04a80fb09d505ee040801b03d5053e0108c3b183e300408e87d5238502560108095029e1a5c0498bb11dba2b1c6898c37213e2b720a7c14f176105d600d81eb03d205c474584fd037505c60f581e91d1617c427c414f804202540498627029e1134223849508622dcc51389b3187637645608edd0e2e1a1434781698bd62a520a7c0950126053471e8431084a053c035807702a60e3c84f85cd206a29220a9c021084a10c45b98d4119ee229c4d789f5226230945c6414f8042025471e8d3b1de20ef41e186830d0a1a3c5138a030f322a5427785e120c5053607d8020822b15ac54a4109804202040958e7309b216a428f857e81b304ac06a4095886e025206ac021135e32ac4d88b9f0e7e14846fd854f0aa215fc2f4917c812b035404a843901b1035601080950126167c2ea8109088a115437d81c5022a0a246bd810501aa08740a6812102e1042621c8093012a32cc57c8c371d0a04220a4c21d0241025604a8bb0828f18d43208bd911ae2f2c33e880e824b1ae43994095886e10e44b086b9012a1bec398860d0212020401c83db1366302479e4095804210e435c80fb0126115471e809482474a842d785ad0d4a195439841158382352c0918b508217008425784ad19bd037e01b8d7a8127024c0108047013f1f7400580fb2425011e1a48bb120a20084203800b010203ec316809f0d2a3b1c6af8abd158e2b045cf8d1319b61f940ad84b101be011c27f40df804235b475d409f92da1c2a049c02101f6027c3ee8439021604541428b5d00ca02045778af901be2e7c689815f0232024c34b8519192d024e0498ce304de08b208ac0210872027c5ae8af91a2600e421b81088217008421c809f16ba10dc57c8d130072042c084409f804203ec1a68bb10f02319c3c687a516f6045421c816b19c6049409f8119013e189c2ce815f091e254a04fc34d16f6338c09f8961013e23544a0413f8686354c17f881e813f00843378147013e487c5ec886305720dc417f88dd0f8e14e4481412585b63884090412383e2256a08ac021010200e41ed862d136612cc6048cc71bb207a4280804b0be212bc256843901e61da445040f3972628bc4e58afb03760d8c1d18dd2812703cc049810d8d9e2c4c5f982570382244a049ca030b9a093c0e4809323b5042e01087dd01f62d74313843715f20dbc91f8d130d9e057c08c921506d61732084c6b9012903ce14390670665039e7fa815f2446191206fc12108fe10dc10e85c104910366010895d0b3e3a6206bcb5d0041032635c824e818b06a429a890c8163101c56580398042020473b4029804214844618aa68047008431684af174e34cc6a240218052008c01c89650041025e06b800a81232b2c91b402180424522031c437001500a621b802880731104014403590d64822019cd7519061862017c11b200500a601080230b0e00bc01480350072038c08589f1007600cc00583dd00fe0e443fa8c9d04662be45768af1075e344c5048c051bb225940ae85dd17660b4430c812b13162e244fd919122aa21242d486e31c4d00ce01c810b0042008c2c38091075e00cc031872101be0322048c02f006a00a401c810b01c604a46d9815f0fd61fc461d89b7148e2bdc8468d8f222e11242188ce080c700a401c810b01c600d401186b70042161c019872f08ce1bea01cc0230d6e00842c380630072025c30980250121025e01c802300420e4401487f5001600d403f916b0046008403186b70b0e024656f8e92807300e4017803507b200a493e806300461adc01085870dee1bcc570403980c6008c0108587005e00a401c83ae80c700a401a80230d6e00842c3806307221cbc3fa809101b2184c0948b491629018e0178029006a0f6403187f9018e024601186b70042161c397857312ed018e01a80230042018c058863f012e0244062843922f50316014802f08ae1fd48e78d8e8123008c010858701224904446851102f1025e01080230162193401a80290d6e04a45a480c5062e45a2031c0c9006500d60178029012e008c010839100c600d42c386ef0fea0364207870b025225947d88db1080e0bd40fa8aed01e6039c59c80671956262c94891c714be3c9446288c304a503660598024812f018c01a802f0052025c071810b014704a40af8c3b136e291c57b908d1d0a445c224843119ee0a7c6d9409781461b3c01a8063005e008c35b809708a63a1452089e70ab5025e051806300461adc0108587081e04a421c809712963e5a051c063006a008c35b80a301c6042c062c02f0042008c2c381290872057c61d8a471d0a115c4a5872d029e25da051c03500c600bc01480210046161c05184531d0a290452389e7184a301460f87f902720cbc1008b1f25320bbc05889770cae031421c9246818b1bbc80a826918e21cfa058c0230d6e00842c3872e8147018c01186b70042161c2078129012e10e44a5872d12ee2dd468a4097806a018c01780290042008c2c386ef08ae1fd41128a471d09018e01186b70042161c01483af018a018c1c889650fea101c4158aed1956028c36787211d26130c06c89f1012e146c08484d50161042623c8349057605241a240d98042008c2c38566814700a406280630042008c2c383af0722)) (q (ReplayFast.packedGroup 6 0x34ac6718c9d15f2344c0af8119242a1be437a81c7031644fa247cba30fea12642478a47183e148e8b781df1055123e26680968307060c7a9435d812e115c6b3835d1b8e193422b89af1876279c5238497077a08140d58db886bb115c1ed8e851a76291c0398c3b183e057c8b7822b105e077e124822d1725025e048809703be148c0d9800b00260d7403f83dd0a6611f40a68ec31b12407c6c989b30d061b3c0d58c09051207ac2478ad08a670534048809703be148c005801306ba01fc1ee902f02c60b8418289b3187630247238ac103d6367c36c85a105a5148e4b186b90b260ebc399873701663c6204bc35d012e077a28cc3051afd0d760ef8bb504b3053427541df83be09641ae84178366258c294435d8016004c03f8f3103e5096600581df00fe0f7404886b912ca14cc0f98c55136226cc4db8b9f1812391c57b8d7505a6327423d814d044e2ecc1488417105229543f387f1096e2f2c1b089770b663eb439841df819e09640a6800b019e004c84381f2812310dc07c809103be095c817800a83bf03e404881df1296148c28c84eb0b260d747da45198a46077c048853b0b2614f437d8a930a32343229ec0910a4614ec29e800a8a7f062431281ea8a7b03e40938ea91366391c03f83dd172e0b448a285891e6a0b4c42187a50522287445382db01c914ee005807f01f21fe4706453985ea08fa291c4370a45149e14f8cf68a47024407c800b0a660f7403f81f302c626cc6048e471aea0b4c29182f5064214cc00580f900fe058c4db8af7152a105e1138291082d148e07c8091001614cc03f81f302c626c44f18b9f136630244db8af707ba391c16983dd1aea089c215829103e2083c41480eb05b605bc3128f0e83bf024407c85230a4e095c817800b07b211549428d8f182a1b4c36c8a470c3a35fc61d81de8a4f148c04880f90a4e0f6425e45278a4602cc04880f9001625946bb89b715ee32742c985250d06149a29ac4d307cd149603f83dd01f235dc4d98e47135e30944d88b9f09a6370c1f34523812203e429282570a6a0f6436e87150a22316c2918ac68a6f1b8494045358122149412b80f90016004c6c445258a4a10dc299c9610a5b0ab4294c3511d55149e7de87368a4b024407c852107b232743fa8af924363834291cd130896114403a806902be10cc7ab42bf87b2115c20e8d8f1a76486c124822d148e01d43f78c3b057e2e4a290c00b00fe068a048cbb5086e024228fc9b715ee035a28ec8d51a29024607c80910a59146e39a85198d4a25da17dc7b705f502461138090804347d4010451199de00821efc3df00410c8e19180208a0b1f94010411d823a00820a8c15100410ace159802080bf017c01044ed89da00820fbc1f7004109de13b802089fb3a740104215842a00821e2c3c500410c7618e802089df2b1401044e79ad20082013c0270041077e0ef802089c74a7401044df9356008226eccaf004113568bc802089a74a54010411382260082268d1cd0041133e8d58020898f3c7401044c39e9600820c6c18d00411306786802085bb0b7401044b99bf6008225bc54300410a6614c8020896712cc01041b5836a0082258c83d004112be33d8020895b3b1c010449b9ad60082163c2c70041124e3e7802085930b24010448f9bb60082244cb73004111d6533802088df29e401044679cee0082211cd0b0041107e75d8020881f358c01044019d5a00821fecd5d00410fbe771802087db354401043d58f5e00821d6c4cf00410e962cf8020872b166c01043918b3a00821c5c53b00410e263658020870f14fc010437f968a0082088c11100410dbe6b0802086c3349c01043479a7a00821a2c9a100410d062a2802081f303e4010433f8a920082199c54100410c8634e8020862f1a6c0104307895a0082182c68f00410bfe2a3802085fb147c01042f58d1a0082171c68b00410b86342802081df03bc01040ed81da008216fc52500410b6e291802081d303a401042d9895e008215cc52700410abe290802081fb03f401040f581ea0082149c4b100410a1625c802081ff03fc01042718d2a008212bc6970041094e3f1802084931f5401042338fa20082116c7cb0041089e3ee8020844b152c01042218a9e0082107c5550041080e34f802083e3154401041e3977e00820e7c7d9004105c60108093022605c20e6c6e31bb907266028ec5234505c6010809301c610e44b086b902e21bec398860d039a376c0e483db1c7a11141448081007206ac81941c98d721bec39881c916a209bc24141cd92c20d34409848b02d6250446c88d50a9a0dc20b8c4390d72258404980e302e2115471e81c70e622d4448288db18cd05c621c896101260d340b58ce303920204049843912c20d340b58ce303920f6c31680e31c7a00e42058451086226cc5138c09198e26240f481eb02e23a2c6768d4683931ae40e3819b0e61071e35c8e93181a066401b8149226d0716010851f0dc634c20ddc02102ba26cc66389af195631fc2bf86cf0a821bb439841058dc6160206fc1051b6a090406f417b80421a2c34d88f50b52481c48e414f89ae1ba463f409f9052008425b8d948127008404a800b0102024c04f80130376053c4e88ac10e321c5c342868f132a060c0bd81e3072a17b46a6804b1fca458a0ddc0950016020404f80210016004c6fc8ec7158e) (ReplayFast.packedGroup 6 0x6001824302ae000404881cf05ca04a41a481f50fea1bbc03980671f622be45768af11a2632ac6028dd902be4a448e3827701d20abc4c58a5f175a3c9443584e1118e36b42318922869305340e78f4707de0d247d742e5800600041d8831705c602441c087f51f622bc46ec8af91a26090c0ab81cf029a0b947a3815f159a11e408f80731f8a262c1de86190b510ec60a68091048600041c087f51f622be4689800315de2e7c1d882e515e237640ab81cf1e8e2b3401081f108f201cc17e8fc5077a03547f743b1839e0abc0a681f08703000c1218157000202440e7882f15ee30440e7833912b205347a3870a8673006c25642b185fa0892141c4390015090e001800a83ff1fac157857e83cb09c46174157829a055a0c1c4dd05620d820abc00300020244081c1cf001601fc566406980d20ce206ac5b705b6262c26e8a570bca12fc423889a81232ed4001800b0122000406a896d0b2614b400080b3075e080c29240d5829a002c00982711b1102f630689770c66087c14181832439025e0558d4b0e5e070490f8db5032e090c20283a71af5015e02b8c8881230244220800081230004001800b12ae02442c983af0252154c15683b100fe0f744d98e47029a101c216843f012e1ffc1f3409787ba26cc7238e9f181235d472989af1956309413b80d502ae32d454a86251465024600582710aa6053481740158c9a3c4467e40038872000600180bd1292025c0008091029a00542298d7718761094523909f07023a1435c859319f900560a680970002000c04880151aee30ec5238ac1213e03461ae8e96817b024400180010166005404b814d1c7101d61828502802b1ae44b085932001000600a80010006025c048814d00ea02f42458795092e34ec5238a49187630440af831902322ed403f851303ca030436785b3078e36f205ec003029a00540008097176a363c5238a491876304405e80d080eb005400080970dba01d41ec8d8f1b7a316c52386110c3a0b8461d85130b5101d60018bb4807b362c0e084d0802b053408184450002000c04b809108620054205849d071e00f4233815f00ca046403a8bb50182191c0ff8199080a081a03ac14d00061b2201ec09700020054218810300061e54205849d07320e740a68091136226cc61d8e471bb22b0418c803d176a01d403488a10c22187426e8d7f0b5230d44ef811f042e264c1fcc30b059900f64d98e470f2a0b445da4019803607a200ac431029a112c2288cb5144e0d745638d1308ce057c81b803d1712005400c849506ba2afc6ec8abb180a2af45cf843104c2388c5cf826116561b7410983050b92134c271884d006a23442b8891a84c30b8417e84e28207000404b8449089e000c0a68381148e292461d8c1102be46e413081f70e2a2ed4170810287030534001809704b210c45138499158e344c05e8bb48003000c5da80910b261ae44b08cfd00fe025c800800118ae3a12000c003176a02442c986b912c233f403f809720020f64222845707f2113c2248bcb025231544bb814d136226bc4d9872d08622e7c6558c091c8e1b3c7d68cf7144e35d472985b314a6296c54a827705fa15f43b284e5130a000411984b68007000c2478af91a260e0224cd1b90932187454a82e1121d126638b87190daa09ca247ccb300050e2e223844d044e445c2188da71055022e0458716870305346bb435d8632388c15f431985c2435a15fc7170e321b4436b8273860a2a520c3c8a325360e0451340cd873a2282061ccc31211022e38c83050efd000e0018043948e005e60f80d68007089c0a68097002e3a1420e849707860f3c2128cf7134a178c57c8d1302be058c01e80030115005e0a68187012e024422280430a3e057c0b1811900ca005c06086470d7e07fc0cc8db5242a09cc12640c19f363c2200bc03d044e46bc22580cd15de283c5cf843119ee289c4d28a530006022c5c480c10186131c25b40038006005a0f2cf0903fe4852066d1af0896175c2188cb48087089c0a681870086025c04883db003610c421282bf02be1454066849d073a0e6c0f2856f0ae2489a0f2c01b07b6089c17d830501ae2bbc5788b9f1bb2088444e874f097e294c0f242fb8e322e840f841e595fe26fc00d830516d2064c44e8c8303c90afe00d8227136630ec4db8c091bb22b0457b8d9f0e32445c4158919060a12741ce839b113a07940f48853002a270458040d1a37203420c3c14d030e371a068c0d105c2146215ec1f705c22a5212cd08d1105005e00c8017044e283406b8aef141e2e7c18c82fb0441061e0218c3b158246e44db8af7210e1b7c30e871505c22a541144161829a0af2069c431114d010e12c804281573a4c01b8199030d010e04886b9012e02ac021894b01a604a40b0864d0e623eb40cc929f120905861ec807f02c245a44d98c3b136e09241168e47148e2bdc11d802d1b1e12ac4c283771bad010e055809707b2024435c82bf06ba1fd464e921b15f2112c2288d13095e1064071816302be01a408f804286bb02ac03f87f5029a383215fc3d908ae0afc6c7841d243603d45238249045a1fbc61d8b931f0608ac80e42758e6206647d640d392961ae424586fb0e6225dc2b982751796034c3de838a815702ac4a580910d721474482418b844e445c2188527105502ae0a680910d720d74247864d0156))))) (q (q (q (ReplayFast.packedGroup 6 0x2f14094815b1366376463388d51f8633cc481402f801e00c44b0834d000218b4040811d07b605ac0178813178a04a40ad89af1366279c6048cc71fd649347f68d7503d235b40d781ad09ba360c08f8449021e35e4690411f99560da45138f0f15d22a544c882770f622022017c3db000218b4040845702521bbc0ad89af1366279c6048db923da00bc75e411d8062484400080810252056c4d789e70dde083400080810252056c4d98c090c5a26bc4f386ef18de3fac6638cab1a2630ec513811b023a11146db91ed005e06b40d88a9503c635bc26f411d801e00c44b0834d00020204094815b1a2626bc4f38cab1366302408d83bd0945046e000862d025202043778c6f1fd6289c9268fed1aea3c3c54a810f04160b6c17a8277122228aa018c00f00fe10a4007803100fe0f6c00080810252056c05c89b281d7375400040b9800218b40408c091bb207a445181af1096287c4dd80b880ff441438540318406000431680810252056c4d889b3173e3024663842f09363fac6b68eb9005b33dc65a898509260abc0f8400f829a039c00783d90002020c56681631a76092411689b3136e102c7238af704760b44169873f07320ddc65a400f89d6068c075802d00fe035c000808100ca024c57c8af71a2630440af81190236189c38b87190d9e1a0c90a819707ee06841378cb1037a070400785b10062069208dc1c7242a065c0aa8d2a82071bec4a586431282250c5e5819f0c1216c2075c43701cd00b60008fc9005902ee617923f105e0c1417086db15f2028e6bf8d13017500b6051807f000203ac706802d0d72040a016c0e702c630ec523908d136e2bdc5668249005a039c00081631876291c219908d1366376466389b113c62b3470680a30eca1d8c27d84ff18960a4c19f8615084e43c40c885f481d7028c03f800101d61ae4094815f136e2bdc4168103874a1fd44a58ee881d7000403b806b0146039c07586210c2a48dc4d88c3b13c6291c219908d1b06109c87881910a722a52075c00100ee039c0818af9105a2c6c53580eb0492028c91b89b11876278c5238433211a00b4000806b00ee360c3b2876309ee312c19f823f084e0642081cd13186e057c846834881d7039c4178433084e2be46898c370176424a051c0a301cd03a64b28cd681cf046c000407f829a00040e780f5105e2be461b8d1300fe0474214909f155101fe07a8001039e20bc57c8d1302be04645668083023e03a421d807f01d61bec245921507ee039a07ac14d0002040c00540e9839e055c005882f15f230dc84681e101d203d40f2916904560a520f2d08d00020cd414a41e182ae002c0e7882f15f230dc8468d130176090a0abc14d023f040c000407f800201fc4b8811b8016031604081a28173000431680811812331c6ec81eb042a44340c9407f800202e400580eb00fe10ec1d280c480ff00040e7882f15f230dc689807f211a0dd42148cf7144e02ec07480f5066a3bb48b440bb8002057c08d90fa817302ec00080b90126038c081c1cf242502ee1ee80ba8173000412e80b90e1503ae0e780010c4e079205dc0010c5a073c4178aef15f22bc45cf8d131412331c6ec8f95221e000404084ff039e0b44026814d078a057203fc4572431015e14380571af501ce00586ad1cb22422034c64b1c0a007e7b18bd910fe2f5c2388c07168e368a000c14d000100562e28730800300045de84eb0002040c0348e05128e01cc00a848b0f1e205c62088af01d6498a00ac01f002a000409486df210e057c4d78c3b136e279c6558ac115ee0c6438a9117126a0c142c88ec103fe047c2f38b9304ca2774206821880e700040818069003e381403980bb002a251c12b807f0916055c3f38227115e1b3c6114157844e095c18e805f00421b5c368815681d7215c7cd40bb802a040c0008069128e002c00980bb210e11f4056c0ad168e23640ce83148177002c00a825703ea01ca00ac001020601a400f8015078e01cc03f84eb0175005632589470d7200543988fad0332142c66540bb8c96251c37d848b099621fc05d894280ff48dc61d89b7148e2bdc18f9117126a00b621984270771007e1e3807300fe0f5c0b18d3b136626dc6048e4715ee00b488b83d70476102c1dc839b073207a40f082cb0b76007c113882b086e2704075402d86ee00b21e3c52100e501a600080691779047e08f82db0af90bfe1fd84b51a1d088e7528e968117006c04584cc80d300041e3822300e61b743fa8069135e30ec4db846319562b0457b83191b961c54415859105fe15ea034c7f504461b7403983c7020600040b1806900fe2ca42918aed15ee32ac6028c110632372c38a83050b223b042bd85e5055e313c48d844b11a1118e61d8ac1148e26cc604807f07ae006c0d381f51a7607ac38b830508960de48234381860a16a2111c2230206000403983810fea383c4ae864b0d721cc47498e990332332c28680aa870301cc1e387f50702382c034c15f095e01a423943818a462be461b8381086b125c22890f087df174c88443c78446040c0f98001001604ac3cd807f236a05721d8c01b07ae09fa1c0c3bf21e10d2611590f0820700040818bbc85cb259c74c41038872040a121c429086a33da0fac01b1b11055e2db8ec08207040c0394091801609c40098eee80e700043cd4067839e09c4001c01b185d) (q (ReplayFast.packedGroup 6 0x49c040820f03e2134c149830705fa0b6c764802d1b0242a45198617084501260a6800100160204048800901ea25a4203814d0002002c040804900d604ac403815d029e07144d789b31a2630946638299087e10b468d8a27196a2a5406c83070c46136427c406b86a23a42024c00912d21c2c05980fa808f000404092ae805f0e9474c402d8002126c65a802d100a0422007cbb1001300bc000814d0092011c0048ef105c2058c61d8ac100ea189c38b8a47213e26cc66381151d2d002601780010c4e0124023814d02c630ec56084ad136637646638e4713622e7c004800b001e0f7474f84ef1536364c30284b30b120c1c2f88d4d01e60b84269400f805e00043138049029a058c61d8ac1095a00240078df880930004040800b00920f0c03b806b0106011c24a81528093011c0008081001600bc3138049136630ec6ec8a471582427c76e871700ea3a5c17081688093000403b80470012020c04980e3005e0204005815f2262189c244909f089a29145248dbd1bb2304476e807505c217ac6bf4047800200bc3138009008e0534024808302c60f648708425086226cc69d8dd90c6e228448b849c8093003c80d814d005e000402386270012003c1a6804902d602ac36e8717158e344c0af811919c604fc63340ab801e0d34024802f01d60002024c439008f000401786270012003c0058081029a011c76189b30966364c62e8cc70be2012468e839f2015018e84c84fe80ab1b4c078402f801200040178083029a018c05580b707b2044409186b90cce1834095906b135e26cc6558e47198e394c08d8a9b09fe0c1c02a8b510cae1bc425c8b3e80ab000401781110012048c03186b90cce183405580b701060534007906b1366331c54d83071622046c1ec8e471d3e394c6ec8c0903d201543ff80f2824710dc05b4111887202de055800f00c6255400486fb005e05340008083001611f431683dd016e044435c8125094e04ac41c815d128624244dc89b28223002c05b802f07ba00043168063001211f400789550df605340418467136631e42598c5d181207a40d585f11a86102409140b7805e0f74000862d0156018c0a68083025605744d98e47198e376421680b68157003c031895500121bec017814d0002020c409848b128604a41ec80ab1796055435c86670c1a2d442fd8039022219542598c5d136616cc3b6804d1812391c66382b703d60bac10a89f5137a064a0aac00f00c610dc094c9550171018e017814d0002020c031812907b21154095880720d6210c4d789b3184a391c7298dea8253002c01783dd00c6053400080830256201c0ae89af136630947238d1b1b860b4c1758e531d3e32d418980d8823f0a4c27d4063815600bc08f84370d7200240078961029a10c4031802716a2066c1378ce2804f009c39840ab8872047a013ce93033202ac20c8cb1004d047e004800f12da14a205bc2d3016e0b4208ec7250775046e00080830c2a33ea088c0010c5a0f640418c5d02c60e7c8194063800218b41ec808318ba058c71e89b3089630246638d2e8063069c437911f148900be004800f000205c4004800f01f50026000802f0106002423489b31c8e26bc6128127029a4514018800b08a60f6442182d11ca610946f587ff1d9100c6000802f0106002423489b31c8e45140a68f35198e30244d889e3135e049c31683dd042a16246ba81eb0a02229c1838031032616344dd897905b63792018c14d085613540728f0e805f05340048127001e00bc0d9815f1876291c560909f09323a5a017c009024e02cc00789550062002c0af89af13ce00bc21c86b9016a018c39840b5801602cc36786f71f5a34e40cc82092439018e35c8955077500c600481270166003c00080810c5a056c4d98c09198e154c1ed845303d206bc0d6821502a500be21b844106ae3d62004c14d005e002c000800901060f640b189b31876391c6638dd9148e2b04168896b0062189c24c91b91142347484691a6806300bc00580090002020c0b18c3b148e25ac007806300621ae440983d91366391c16983771ca61094094800f129200040b18c3b148e26cc6ec800b1a7642342228cb517962c0c5a887310d9e3eb42d98853068a34d444d87631fa50026018800f00020d3403180b512a60e440078949005e002c1a6816b0d7248945a887310dee3eb40cc87991962223c088800902b102d60948001016a189c7688b86816b00bc005845700c600c4007800112c21ae409486ef066e057c5358b3d135e30ec4f38a471b7209a48d7849704123a5c127824d120a272c0ca88c10222247c05a886d112a0cd427f84db0371043e278822080c700bc141403180c600be0a6802f07ba000431680810062058c62e89b31812391c6638a3303d607a41698a9b1a3a06b41be82b71d1626f44fa40b986a23f62018c02f07ba00043168081001e04a40ad89af1366344c4f38cab1812331c5198feb249a3fb46ba84ef191a35b41b08d83006210ac08f4031800218b47f680811fd604a4377811b08ba043a017c00f00020d340178031017203ae1c88952817300bc00781b307b60004316827e806300c400781b307b60ce455f8429017100c600781b307b60004316808104ae3b745638d131b0a056c00c8fed045606bc878402f801e0d34000862d010200c44b0802f019e1ae41ed816b01d6) (ReplayFast.packedGroup 6 0x3c00a800918ca2c4c3cc824d005644da017c0110002095c00f808301f2058c61d8ac10e32186c3078a470a221b4c3bf85a9086a12540ea402d84ae116a013c38f2329005600080810022007c01c89b3181203141eb801918762b04523801b1fba0afc75b4011801e002400a864f01ca004412a8051121a070403584831e9e0dc2008c0e5001e0054004802d12ce00040178083003e0534013845520d604ac40389af1366053c0e28c251956331c16e8dc317ba45b419783311a3e0bc417790cf08721ae41bd86cf1d2634c40c685b30332332c26e874700220eb2013c009005a003c0728967002a193c0138009005a003c07282e5002a193c38d890d038201ac049402d802a007c21b802c805f00245d8801f001e00540008095022600b621c8046802b003c00480e5002a254437d8e99005a02b435c90b4805b0054016800f01ca000401c89b3181202c435c80730ccd00560168015000200e461d8a47014500b60048bb101ca003c004802d12a23a641d28000802b003c0728009003e000401c802f08721ae44ae89b3181201cc00a402f81ca003c0048001005a25440178090805b00245d8801f086210940008039136e2bdc61d8a470102053401640a3803e11547ee409399c648546bd866f043a457a048c00f0012259c37d88130916024203bc31705c616a2039c00f003e0f5c00486410c6a18a45b5406b87f639e2016c02d003e069c67b85d31059003e00f8431014601cc000814d001e2e2c61d8ac1148e26bc61289e708a6049c035831f0dbe421c18c919d17f2186c63a407380122ec4007814d23d1003e00780a3012601dc039806b106a007c00484371db602cc2228bc5017e0fec42c81971b1902d63c482a081672f1c5f640a382c201aa049c001010601ac1388efa80ef0534000808302c630ec5608a4700d6007c3708b87063e1c5421284310c1e186c1708a28801f003c039c00100e6020c0d14073817201cc00480ad128e100c035801f086e089c0a68ae7017623547d0860d092222fa039c06b029a000404980770166183c30d80d700e62be417080a2816707bc035c14d001202b44ae806b171626bc4f380b30c9e039435c80b50e61039621b801e816701ac00f80e50002020c0a68b8b1366391c4d78c2508a6049c05980ad00120f5c21b84250d7242ec10083e681cb00245d8814d23d201aa06ccedb1f5a215c45f8f2f1a1d01ae07280d9001201ac32780ad12ba007c21b84250d721cc40da8fad17b6066494f40e581b2053400080830a3e058a06cc00900d602b400f8bb1086e011e004895d00021ae4023406b818a0024056895d003e10dc21286b900d606d47968bda80d702b400f84370d720314004895d029a01ac90088d911ae2f4c48440c580122ec405cc0c5000102de1838ef2815b10e400f409f8c9e25445e283fb04b5024e0008163005a30ec4db8ac115ee3dac5c3830505c2183c54a8d7f07de0942039c0011ed62af45638ac107aa2e7c6898c1f09ce0b0a023c64f008d01ae13d8000808f0e9439b402d84922b3200fc009005a257c035804708fa02b40a680010016020400f816318762b0400d82570e31011e035800b003e006c004802d12be053400080810366089c2338c3b136e2b0457b8073012620a43f3804708f62e54341831511b2235c5a38edb232a24244a1885510ae3cfc8eb85b08127027c3418092813f0024016806b1ef20c52049c00907fe01ac2098001003e002c04081b308ce26dc57b8c3b158226c45cf822700360534388820f0daa027a039c001003e002c04081b308ce26dc57b8c3b158226cc60489b1173e089c035801b005a053412b842b0e22083c8c186d5060e16a42c2809f242101ae005801f001200b40a6806b00e6024c6fc80ab0d0607d2055c95f07e6002a049c06b0016007c0a680010226095c0fa809280e701ac01680010016020411381f308ce1fdc845406b8016007c00d800101021b8416a8466803f0024016895f029a039c00f8bdf090a20e4039806b08fa1bec0a3894310fe132a039c95f0d720eac03981be80d710f40738009005a257c00f8bdf06a204ac000800b0102053440381c5029e0d5c0ae89af184a346c6e18d13053230ec65a8b030b52213c26f401f801200b4035801f0d72013e8ca847707d243ca00fc009005a039c035801f029a000400580811762058c689895f05321f7c0a68001001602040b1842b087a049c4d98e47181226bc6128c3b005a002476480ab0c0a0b3c50f828f15f6213c26f804f24b602dc86788a701c9013e3b2804e816f002c0a680010102058c4d98e470c0a26c4215843d13c626bc92d84b30c2e1352055c0010102002439f8985196a1614585899f0c2e21e200fc813003d01ae00480e7016601aa00fc95f08f62f2c320801f0462495c43f8bd9146901267bc9200805b0024024870101ea00b41ef80b8805b03d400480490e0211040058c53005a11f437d8e99107202464a1887f00ae243410f864103ad00b6004804901ea154c0358c530e020534000800b01022d2c09389b11366344c6048299085a10fc0168683062e0b8c0558b3f012220140dd40ab880e0bc43ff82af11ea1ee2048cb930e7e2a5465a8617146500b60a6804901ea154c004806b001600046298b4b136210fc203842d0e02344c14c89b3198e30244d78cab173e))) (q (q (ReplayFast.packedGroup 6 0x1fc4ae80cf086e1ae448486b901d6257442c885719c63a4c08b40298fea00a401180cf193a2bb460286ef1242230403f895d086e48020e3c1c705d101fe01180cf193a2bc46ec8cc715da30146558aef173e1fd41138029024e10dc00a81c903aa1bbc371807f07b618b4451801f1142323474b886b064610042df8a9483ab10942188023124624844378e9703aa0abc465857b152a136c1838323044107564378cb5165600d446882d90cba0ac20e1c2db03c905ee65a8a27161e01cc739887a82e7289c1b48a95164a0c1c19083d30449052e16d9005025e052a0adc0731e1e274466d8c8d042a2e220a1c81b1141037e0a28961101900be05285a88053008c09384451d66115c014845102be10dc2188e97092a01fc03b86b9139626240a28c9d15f22bb45788d85198e3764017895d0b8a045a017c62d005e0854451929b0b8e064a011c43900450356326832681270554049821b02fe0a1c0e081ed1bce2992052c451038502567398d330c3101fe09480a5029e06f40d08ce301bd01de093815b0132053c04d8143010500e64d680948053049c07581f48047008c03b81b3020200e401490228073008c03b8101007100a601186dd04e2002c009870f157e37645608cdb157a2e7c55d8029005e007c8378c8d03c101de03f8022807306cc09f844100b1008e014802300ee00e4080896d028a2cbc06a40fb801600940c080af1d3611bc08a40d5888200945ef40bb94120f9a03bc0290072008c5de8101028a11040078058804700e44b68101028a00a400584070882129c2548e91002a111423c8e3308da0ef431680850dde0e0c0118b9b0fce0cec08a80e30132053c01d80770d063c2a03bc3fd060e34fc59a8b37173e331c6b68400807300e43fa80291f622bc46638af914122bbc5cf8aed001610fc03b80851ce618140f082a9162204dc2c481db235101de01c8441004a10fc21687f500523ec45788dd915da301457c8a0915de2e7c005814703aa0f7430c80bb02f601dc2308cb48177002c01483dd0b1210fc21680bb062203f416682a7059102ee005802907ba162420381f1041e134c17e8fef07ce01e406a405982e602ec0ab8171020e020201cc0f50fea3ec45788dd9198e2bbc5cf8aed0016110421f80151d2218b4646802f003e0782014c05902a600e436e82710016004c3878ac1150e03ec0d98bb51576301455e8b9f080e10fc66b896903fa0c440148847056500a640384070dba09c43878abb157a2e7c5608a87180a10fc0fe830d0052265c55f8dd9006a246c478889883fb201c36e8271080e141424d8293060e34fc2078461026e0b1a02cc03901f606cc23c80eb02a6110466b80590132053c04d904b106e020a07dc03900ff1b74138800b002614c4387403980fe03ec03f8153001607f401c805a83fb054c0dd81f502ae110408340398c5a101c3fa882515de2bb45788b9f198e3764646802f003e00e40f0c407085a07820fac1470152020a0f2c12f0b0101fe0a9800b080e1104216843f00b6009403f87f5002a18b44128aef15da2bc45cf8cc71bb23234017801f03c30ecc65a832300ee108a00ac147002a05cc083811283ab0d6c74c400f92da0404005800f1d7e12a20e8c32303e2008428b82931711071e15d814e838b054c25041bb828e02a404040018002320202cc00100b106d600088668083000402041a5800209b20d1c0010c01067e000830283370004283419180020f8a0c6c0010975060600084fc82ff000494340dd800203720bec001252d05e60008a1282ef00040e841738002329a0b8c001164505b60008ce482d30004628416780023fda0b2c0011f75058e0008b7682c300048b3415f8002462a0aec00111e5056e0008ba882b3000475141438002050a0a0c0010281055e0008c42820f0004083415580022fc20a9c00106a9023e000808e814f000405340a9800202a20a7c0011b9905360008be2828f00042ca41458002166209fc0010b2d04f60008c92814b0004052413b8002322a095c0011b8104a60008bba8137000404d412780020d2a091c00106b1046e0008178822b00040be411380022232088c001178104360008352821300047b0410180020a0207cc001175d03d6000834e81d700040a240e7800231ca072c0010d8503160008c18817f00040fe40bb800204f205cc00102d902c60008166815b00040b940a38002059204cc00102010256000813a8127000404c4091800205da041c00102fd0206000818080e701ec0378b88808f00042ca83ae807b473c742403986ea2aaa017d1a31ce6076430c402b8c2e46f2012c0010049007e1e48f06802b00042ca900e80232bbc57c89e3173e36140f88a3309a9003e88284a68013122c059400180220054007801f001210e421b8051005e00040158199032e3e6c2418371043a133a017c011002a003c004801f086e014401c8439088a1134017802b007a3f32017c015001e002400f84370872251c687819d05fd0046017801f029a0054008843900720e3c22880010056065c1b8803d1aee12f44d78397180a14ba01ec00f043a00540158197032a00443378ce3242a043401e824e8003007c0a68015001200041de8403010634ea01cc01f0862109400880011d2e33dc1608c3b158245cc18c919d04e500be007801f0002044c01780948057) (ReplayFast.packedGroup 6 0x28242c48cc715de2e7c215843d0066021431682150a560f9c30288a7025600f2019c227004600140f987f7104e259400581470066031478b86b11d2500ce07f802900160f745788dd90c322bbc5cf822711462284099886b041e07c42e1874f06c1001611380290046259400583dd000a1ae4010862d105e182c5784021804a03d400a4005844e00a400583dd01fe0084042862d105e31e40198af902663614215853f000a0042010c0290046036c07a8147001603fc1138029004625941ee882f15de2bb45788b9f180a376430c80210c4a031478b86830fea10ac0f884d305fa3acc4d48445164a234472040218052002c1ee8227105e2bc46ec861915de10f45cf89e31146007c09987f5004104ce014800b15e2376400f83dd087a0bd4190842b019d008607f8227085600840f88a270e9e170c0b740e1860e3efc17080548143056c513405ba1de228201bc029003e320c5194029806e00a45d8404180fe3f8c43d402d828a1212014c05b005a00dc091804100b2189c36e802320a210c421280a110de21b451380bf1576301401440bf857a1c3a014c023005a00dc020812320a210c421280a1006a21b402c805b0dba00a44038455157a2b045cf8a8703a900d611982530069028601680370246008c828805b008200a4044817d00b2028431386dd100e11540a140a182520ef405f8205032a418c0ab85f7036a09040ae408f810605040a74059827e0162044c3db003613a202dc037024600b40a2813d0082053c04781410105010601b802d0046048c21b9050806f00a4011802d006e022402d80e1014204a4201817d040a194464e8af718221b74306870f060a2bb46028ab70fee13245788cc715f22674885865708aa10c421280e905e20804195813107420102074c8d1047225ca070c6dd0fee017a02dc037005a008c02d80e10252100c09b40e18046016c35c802d006e257448486b912ba215c7278e93043e06fa044c15301c100de01487f7044e20ac5778aed173e32ac602808908aa00dc36e84c910da075436e8132806f00b402d80230d7203a4094813707d604842e6821d006e057209bc17d0d72488c1028c0d02c503a6011805b0d7200a4044802d0fee089c4158aed180a32ac074814701be04cc3678d0912ee18fc10f80c91cda028c1b6836b091904ce212843108aa008c6d08ab7124621bc436812d9d2e32d452e8b2b00fe28fa074c7f7044e20ac57c845507b610942188af11bb2331c5768c05195626745778b9f0c5a0724451801f191a075474b8cb503a21b8c2df821281bf051c02c408980b600a43fb822710562bdc6088aed180a2be44ce802d0046002c0a980e90dba006c0fb870f0d060b8404484451cb6313c1b9886f10d621b454a89fb144e0bb468c832b026e0ad2044c153001612845be83f107ca087473685ab010316b44ba814c80b700a43fb802d004610dc005815319ae259400d831c807b0ae43dc402d807a2ec40168029007a1194011805b0112201c3778139220e10dc04086270e2e2af45638ac115762e7c4ce8a87180a0cbc18781d4810304a4091814512c21ae404080830e6e1ccc0a78b510cf23abc56d405b805a00a401e846500463a145248c11011218b402d8b87028a258435c8ef880b718b42328e85148a30241ed8fed08ca3a145208c05184a279c40386ef02722fe480a805b01be0cc40d78ffa81132ed401ec6ef005a00a43fb8227007a04b4044882b084a06141ba8aed180a32ac5778b9f08ca49941cb8a31198a0752096c2270fee1b840bb922724ce22540c24089844e04b401e80290fee119401186b90c9a051c088872f0d9e04e464e9265191e2bbc57c8aed10d621bc436899d195608040e18fd504ee47f44ea8d491ff60a5c42682850ea900f601487f7005a11941138133007a02240c2882b079a2be45768af10dde04e4673899d180a331c871826b25320cc463b81db03b23472099c6e10036489a01ec227005a04b401487f708ca008c01e8110825b10dc016412b845a232c0b940df825a400a043c2f506422a52016c0290046054c016808712c6051401282e7030102a609c862d14c2136c0a580a913da27ac5438cdb181209dc10a853f1ac902a61348cdd06de3c3c2808cdb13a100b6014802500521fdc01686e100bd016e09991c0800b0014243402d82a6016c014822700161fdc23280230dde04e441592650c7a323c57c8aed10d621bc673899d180a09ac8f68201124206b446882b513ee2c92014c023024e00a4016808702d6037c0758ce3025604a407380a902fa362c87e85568257008c01681270052021c0b580df19c603ac36e801b0e2e2aec60280a900ee078419e812b1aa61f9c5bd883712423d5446082871b16180c8c6412b824e021c0b581e100ee20cc09541e199c603ac63d8371043a340206fc02d01be2ec20e3c129024e071a06fc029005a02a406f8077027e04a40118127010e05ac0f083bd02da071e0cd875b038d0786313827e81bf00b45d8802907822b1c61b8023024e00b412f80868153008c0938029005a10dc043c1b320a100b60148127004600b404380eb03e601dc64e8395011602a4073817d029e06842ba824b048a446a045caf915ee30dc608808a810f089c0148b7f0fea021c01440cf996a084a016c02d005101fe17e83d28053008c06f80290046)) (q (ReplayFast.packedGroup 6 0xd405f8abd15822aec5cf8a87180a0752019c037004600cc00280290062007c044817d00b6016409f80a7010618340b082051b6a046c1c1840504820e9c6c54083800a00c422a801f0dba201c01483d9028621ac041808d019e228c21884251d2e028465a80bf109a1d3c1098abd173e0982050c431084a3a5c65a8a5d017e1cfc56082af150e28fa046c083000a00c400f85a30b4e21b42978b371bb20232041c031100e007c36e800508aa00a41ec886f0285016e002802907b247fc018c033003e00a400283d90046020c31380a1021a00c401b817d0dba012c6718373017a016c06788a110d6032455e8ac1173e336c58884251d2e00d4191837f09860c1404640cf96323044064c0bf1d2d016e00280a1021a007c01483d9010600dc313803300621b74011817d00961114671826f0bc221b458985b100b621844c140bd803e00cc050810d006200dc011817d0096111436e80290106189c00283d906ce21bc450814300b62c5c58c87fb1002336c60881f70e1e0b844688b2513522b24052c4d700ab0b6427b404b81d6362c87e80930aae039a018c0290106007c3138033000a0f64042804b00621b746cf84311d2e2b1c56089cb1312361466d81748097007c0028029010a189c1ec802304ae3b746ef8abd158e2b0455f886f10d621b46c28cdb1bb23fb40f4853f1fd613bc27f88a31f7e012c02a40a18052020c00f8627000a0f64113882f15e22bdc6ec8c111142443c4378e970dba02fa041c03301d60284086813f014a029c04140af85223efa052c01f00360014050810d0066016412b8719157e37645638c371b0a2af45cf8abb00520f640118509086a10cc0d3844b1396029458186dd015e4a6c0c48237019e12c417e81dd144502be014800507b2168c2d380ce814300cc075801f000a00a40118037014205f40538227105e2bc457b8dd9182202bc3069111222636d4102819719c6485420285ff251a0ea48ec40af803e1b740fb8029000a0f64450870f10de0b8404640a18ef2007a019c029000a007c0198fcf149230445208c05184a279c22b86e107b214dc03a83b123720b842d489cd0a5e201c5fc886f06010236014800507b210c421280ce8067007c0028457005200cc41a86e107b201943138dbc80cb04fc026401f804600dc35c80a1003e05144b081251d2a11ac749401f805200141ec91ff003e028401180370d7203ac032817d011a025c0cc81970479025e6da8a6502a902360468b5080cb00a41928004803f028401b80050052037c1af8147014200dc0028029003e19340538096803f00a4002803700461ae40508c9d15e237645768c0519562bbc5cf87f5044e051c1ec8619015e10c421280650dc634243068977003e3d74067821f0b7e170c06480e3041d019600284250862008c03240af814232745788dd915da32ac57c8d850fea03ac05740bb92ee1c8410f8286815f0014228802907b218640a380a1004600dc35c84311d2e029452e80bb0b6618fc68485a905fa02bc39c8a3e8177051c74980bd1ff902be5818029000a0f6401185a910a60bf444d886b147d028601180370d7200cc0a289610e6e1ccc2fb8ef5228e16c204ac621060e3d742df820e810f0bcc16f87b880cb4054491892110de04b2026c10d1b4900de21b8004806700148f18028801f0d9446840058052008c00583dd000a004c007810112c606cc0198417095201642538085088a396c1b98385006e013448486830dba201c3878143157a2b1c5608abf10d6282466d8dd90b12394c10a850111460c1c0788fbe809b00a4005800f020200140d9803300b20214011841700263cd44cd801e806f003c080802312c600cc25480050366129c72d8385088a00a4005801307ba178436c886d24c6230402d4033800a003c0d9800b002600a41ee802304ae00cc0428edd087a2af45638ac1157e361466d8dd91fda006429f84ff09de443c451801f1142012c6a6876900a900ce07f80050016095c00781b30046258c080801300520f7409f8b9b1b4a1b743f38d9f157a2b1c5608abf141e2e7c6c28a09133a2a1c6ec843d09a622dc2c48619003e21ac0198e53003214fc079403380ca01e404188a702320cb426389d50b05003e0058005002600a41ee8023044e20bc5778af915e228246638dd90c32228c00f88a110d6003c04284ff042a13bc17582d10a020134070400f80160014009802907ba089c4178af11bb2228430c8af718222bb46558af91412008c3fa81ef0dba07cc0fb80bf0e1e16241708d490af60abc26e8079210900160058029004625940028101001e1ae42548eb3074e23b2007c005028a0404014800b07ba008c0078033010a025401b811901d610ac1ee8085100e285c316907901fe021c4038085014202bc54a83070a020ff45358233017502be17e810481432a0c5458b9f141214d201bc115010602bc2374033828a259401986330df23432019c14517b22d4c7d38736801f00140a28101004625940148b9b0fce1dbc00787a30e8e00a400580850c5a10f401b83dd0dde10ac07f8cf70142082c09781c305b6298454580cb09b20bcc4c2400f800a00a400782ac800b008c4b2802900160f74113800503e61fdc4138af11bb200cc35c8047007b18b455c40338052002c1ee8227004600140f987f7104e2bc46ec861915f2) (ReplayFast.packedGroup 6 0xa4009801f0dba008c16d807f1712433c55b807d052625f2019c0290026007c36e802f0726008c007817d00660434025cce30095020e01c8029003e1b74038807d01061c3c30d84f509ba138a041c01f0dba008c18282e11afe08e461a813109710206504899d00d70b2c185832a80bf05f4137914100d500e60028bbd0067004c0178c9d15ee304401980392435011626b8f72807300a400983bf003e3a5c6e5919d063242ca019c02f003e1b74002802900260e4c64e8aed180a24846278cab15de2e7c011800f00be05f411380a70ca2444410281571a1e102410e84311b1611fc1af83ed098600cc65a8b2b00fe15ec0f885ef060a117a019c01f000a00a400986dd005e0e4c64e800f0046017c0be8651014e44440ab82051a1e08746c5847f15f20ef45768c05189e267450483a107f20caa017c01f0dba004c0028029088a11540af80330fce1fd45de810d1aa60a9401783d7003602141688de30e2d00ce0098033005f10dc007801302be111400f8005004605f40498d8b21fa00ba019c0330026114400f86dd001e00a41eb801b010a1c5c21b8ac71582361461b8cdb03d613341bc8035939626240ba40338026057c222801f0dba003c0028023177a327404580a70ca2017c0be8d8b005f1314102401f80260014011895d003e1b3c017808306f500be01780290026008c007800503a600b2017c01f0d9e003c009800500460394017864f0382132a017c01f0dd21b8c01480130046003c002802d0fea12140a3882d15e2331c1eb8df7010a02dc146802e803f00a40098023001e001401687f5090a051c4168af1198e2bb46028cab15f230dc5048aef173e257400f8923124221a41138fdd0c9e00cc01a8b29161a00e403f840906ce343c05540398af6136443d83bf07420b341688311021d00ce011800f000a00b43fa8029090a051c4168aed180a007c4918af1198e32ac26b85e510ea15ec588899905b60abc14982d9130d007e01480130046003c002802d0fea12140a3882d15e2331c5768cab15f230dc5048aef173e1154228844b003e00cc1118035890a051c551803500e2136c58884fb060e18ba01ac64f005a089c242814712ba0c8c211868306f63a4c2d98a95006a05f40cc80968067331c26b85830af60b6c019803900fa047a019c071008a1254168401f905a2bc46638aed19562be450483d71bee021405b82d1051e0a441468e73030633dc2c0857b13f2011426c82b6801f004c00280290046115c3778033010205dc04687fb10022ef4050801f148629045248c0518220c645c3810b0c362a545948b01161a2e4c12990ff10a20d8c007401f8052004c22b86ef00660014040808d0ff620040bb8023177a0284111831f092e10c42128053196a2c0c39f825305220b6400f861b152a214418c8c11153902868ce860f158236f466d83cb077e014c27790f8811b022401986ef0026115c04680a1017a29045248cab180a30440e1892106322e1c30d85a913be3f840468033017a2924608831901422e1c30d85a9139a004c22b8a41180a313c4f380810dde340c1338135126d02f6050808d0052004c0198223017a2aec18c90b3170d02f60148013000a00cc18f8457084a10c465a8b0f1656028404686ef004632ac6028c4f00822482050c081006600140bb8bbc811b020401980050052004c0bb86ef08ae008c2d185a7177a467426b860f15822aec6de8a87180a0f2c2bd8c4f1242109415780e8811310dc00940818066004c1d880288067004c0028023006602040c88083886e1ae2040c02900260014019864f0046257437784570fea089c64e8aef15f22bb45788b9f141232ac6028cc70386248c4908869086e04440408089011a0284041842308120d9c1918d0f161a02ae93882f710f5028632e85b5153d023626d81351fa90226009842500522c4437781c30026008c041865d03c6140403e805313022e245928e9700fe0e847bd82208107008c21180fd06462ca403f857b044a136418382d91ed902063fa86ef09ae0a2c2f288750af6266409a833306821002019c023000a1bbc0098457005200cc0a2805b02723f7452089e7184a30147a4880717f20cbc19889231242073420a81b10f6a0f844688a6d1609016e0868d248067004c01483d724f9004e00280230016257c01981a50fea016c00986dd193a0c7457b8c110e1e1a0c04190f301020fd45a385ab043a39b2041c00b00b6004c36e8023000a257c01981a5193a2bdc608870f0d062bb460287f5088a396c49088591182240a040c00b00b6004c36e8023000a257c01981a5193a2bdc608870f0d061fd418e90f307d20fd45a3821d010239b202dc023000a257c01981a5005207cc0058485044e32740a38aef15f22bc40428b9f1412331c739860505d602dc01b86b9015500de07f842b145200d617a82fd03e100ce01985f9036500ce0118005006204e42328807004a1bbc00580290c7a00cc0a580350202051407d4035805204e423288070dde0014113882d24ca323c57882a70556331c21e817a8067008c0028031100e04e401286ef005218f42328bbd028e2d9c1138bd924ca323c2f083e1054e2c1421e8d408063257c07a8ea11d65003e0078bea803f1c5c66484ee800b007c0198627000a00c422a86dd100e00a41ec814310da21bc21884251d2e)))) (q (q (ReplayFast.packedGroup 6 0x13bc32b81310de20d1a007c02b001e05140038437000a2544043400f800a00ac055864f12a200cc00786b901b21cc2056c005125902ae024800707ae00ac019822708721ae4088808510522be45768af11b0a28244ce8cab198e0bac16982d1016e39cc148828f030602ac035928b038615ec26d9099186a18ac8f540ab88a628f2050c82914fa108a048c00512a22f6443f8bd711fe22fa043cb710d6624347d69150809300140158951001e00cc024406b800a254432088d7240100f6739860d0c823234280865703c500ae0028007001e252c01e86fb0056024201ec0050142001c007894b00560514043402b800a00ac0508007001e252c21b803d00d602b4054c005129601ac35c879903323eb408e873081430014007894b01130014044829b0081026e00286fb091603ac04d8287043605c204dc005028e0ebc37d811b051202ec0a781cb1a95024e00281e7032a055a045c439129500ae002802b001e252a015c005000e003c01586fb011602460a2808d886e0492045c005001e00ac00380330d72199c306808b02ce2d42045c82d15e237641ed8ab88113051c28d804080030014075848b013600040a782bb20960cf440a8308805700140078007005605147da8087886e1ae4041d1750e6e17442e782d680d7001477486a50d623eb42874037800a395c6c8402b800e00dc1ec80c70055010600281471e3500ae01b8007001e00cc35c8015007a01043cc802b00d50106218804101063a5a035c00500d5020e4168af11bb22be45048aef173e0f64071814f008200ec580807f0742030a03fc227012a0f6416682d105220a3c4298f5d0c2a13d426e822080d702443cc81f904e901064c48227105a2bc46ec8aed19562bbc5cf80e3029e025401d818f02a22e240978040807b001c35c803c80d300140a3864d058a059202bc2db019500de002800f006e051407c4037801e001c01b805708a620b45778af915da2bc44ce8c3719563764742803302723b7c19782770516001409486b905de0a94185830d00d202443cc8915033238d47d681fb0e6101a60028227054a04a45cf8107029e00ec0f182211c6a0ef40908f2f108a228c44d82b30c421dac1b04057800a00dc007800700661ae403b803d0252012c5e2811d1a55012e03b804b022602c4928404b800a05e404c814f05760cf46a988151f160c2201ec82d15e237641ed803c808309dc1458a94806f001c01b8453000e06ec0fa921b077a0f6c06a4037802a00ce21b8006805f001437d8d7b043a23ba015c1950225009658888a1002310044388422801f10e4003c00500162564003800f006201a4010808500220404113882915de2be45788b9f1412331c30280b7004a0bac73984850df600dc05686b903510096005808502720094015843d006d004600289591d1e3aca007c005000e2564005800f0df611f4014802f080e068c0a28147010a20a45778af915e22e7c5048cc70c0a0bac73980b7006e314c05c80ad0352098c39283e92365003e00780f508820092007c00518a6001e0028959001e1bec0d180070042007c0a2800b00220214062847d07ba00cc05c82270512198c6914033800a11f4759401f800a11f437d89591526049439a8bd90bfa17ec1e84011828e0042007c0050016001c01083dd12b2003c0a281470c5a02140098025027200ac91d822718f2348c5778af9173e361429f8036801f001c0108011003e003c08080fa801f0014005801f004a001c008802102720214015862d07ba2564007868305ea0c8439985a9152a1b3c53080a909b211640ef85851c06348a007c01f000e0084008800b0c5a00941ee8c330272021401580ff044e31e421583fd001e348a010c00502a63d62008c00512b2004435286b112ee3eb439a4007800a256400580210df611f40628029028a051c0e7882515de2be45788a09198e376410a8c8d034600bc1ee8085221a22845d38e731ada1814434887d17ee2c1446089a7151e021c003402f800a25640a98cd68053001423e86fb12b2002c54987350b9600a41c485b10bfa17ec68388ee8053001433986710047015c5fb4021800a25640108101028a05a45678b9b01f6204a010c1cf00160084316882515de2bb45788b9f1956331c10a8c8d003e009409c820304ee0a2c21180ed13162f0c0f190bf0b51004e002801280431104010401f800a2564009c47b01ea129a008c00512b23c6a007c307002100160118029000a004c007801f0dba00bc01988070fea04341c9808902fa017c025403999920112019c02f003e1b740148013000a00e404480230066020c4908c4f077e0f2c2128e9700d632d403f8ac116562c3c543804081070efc1e58b3b182201ae2128cb5233a1c5418c8380806700bc014808d148230940448023000a003c009801f0dba0e4c02f803322da30146278a451c8e10c4212806b1d2e32d4045807f161e0a3c1f082cc80d700bc00f86dd011a29046028921189e29246088a451c8e32ac6128a43173e02240118005001e00a4009839300be00cc1d08877010601aa046c013005e125a045ce9701a62e24098832e80ff008c002800f0052004c00f86dd005e0e4c02f8033196a2cac4c48cf702fa00e42f085a309ae2c4c0c7819f01c6053c01d807f0af62a0c5458a85173e26740a884c120b604c45c4407f8072) (q (ReplayFast.packedGroup 6 0x1c0108bbd044e000a01ac005000e10c4212800107ae005400d8e97093a304c15f40218862109421c8001010a00d401e802113a2281466d8605000e000404282e1060a3a5c0228a948043001401e86830872009c0038437007a00041eb8085003607ac182842508623a5c010898914d6064c504801e807b1094218802b800e000404283d7003600aa01ac005128e10dc0178edb003900be0038005000202141eb80150036035c2ef8af9093a3614634402b8e322b1c5608d85186e336c0f480210736125a00cc3a317020062010c0070002021421b83d7002a00d4513401d800a005424580eb102604341a18d53178e3d546c583b51a0100060028007002a0074010827102a611f400d802f00022bdc608870f0d9e00f40a0814f005500f6002815308fa0a1c10e8b7d094100ae2508b7d07ca08740154001800a00740108553039e348c002801d02a6005423e80eb005e000478a892b1aa607141f881e0805f00742208020803b001c017801d07b6005400d84370082048c02c803d157a2b1c5608abf173e361461b8cdb1bb210e42128431213e3a5c65a89dd13962624581817500de01cc03d8323114e04c416d8993042e169c2d282e10962228a01ec007000a01040918437003a006c1ae83390e3225240b586831d2e0e3c01e4041805e00741ed8041158e2b0461b8c1f0716125a020c00707b6005400d835d1b3e01d418c82290dae16a457c8af1139a361461b8dd9213e125c2238186807b001400a824706e100ce2c184b9082100be002801d002a122c0758127086e10e400086cf005e204c0b581e11aa500be003801b0e2e2afc6ec8ac1183e2b1c61b842507b63a14066818a803b001c00e801b1762089c3fc882b15f22bdc61b8c11057e127c74b402d84fa001a015c24f070e053200ec015003a1b3c000802b17610006002812701d6122c143821b043a0002015c007044e006c12b80ff063a15b417d401d800e006c38b8ac1183e035c5d84015800e00740158835036600541ed801b0dbe0f046de8ac71582112422984311b0a282466d8065010a194a015c007003a06cc00a83db07822b1c55f8c371bb200bc5b18007000a007409181b3002a0f6c00d816b178a319c8228fc2802b00745de8007005a04e400e81b30056006c0428015060a0b840198a9524763a5a019c007003a06cc01583d7005a114c00d81b11e52273c0f44015800e00ac042802d02721b7c00e81b307ae114c00d8711157a2b1c5608b9f1b0a339c5048a8719b600540f582691e5210c425c84ef046a108c21283131d920b2a016c01d005600bc5de805b005a1a0c018c005129e1562016c007010a00740d983d7003604245638ac11b0a282466d8015146613bc016823305a213fc3b6898c805f001c00e8bb6805b001c042801d03660f5c00d86df0e222b1c56084751b0a282466d80ef01fa28cc03182d080572ec400ec007003600741518006803b001c002801d044e006c6178271129a004a014c007000a1a0c138804e803b181c0034015800e006c0369248801f205c04e400d80ce001e002800d028a001c4aa86fb002a00740464007800a00340a28955003a001c35c8083001d001e21b8006803f01e45d9401d8872001a007c005001a05144aa8041121a1bdc3198734800f0014006814512aa001c3f381011735003600387f9000a003c00680070fce122c00e810308820076002800d001e1bec24580eb051206f40e0890d029e280a007c0070ff2001400680070fce089c015800f003a252c03486b901ae2bc400f802905220b648938a9080530014007800d0016001c3f3802b003a252c03486b9003e0f6406b8af11bb22be45048aef173e1fc43f58227053e1cfc57f8425086202a465a80e3029e025401d885300fe0e8444d401f800a049c0258481024204a4093816d053a066c08981c70132053c0d0805d1c5d003e002802b001a2544327801d0d72003c3988d0f1f5a215c797401d801a0a0a007c005001a193c4a8809f01221cc47d68857015900360028007001e00344ac87f903450056014801e801b001c3fc8005001e1bec00387e7091600341ed8437013618b406b8af11bb22284434808b1285003600286fb091603ac1448287000e1f9c4a88941128619fc210887f191219042d8800d03ae08bc359400f800a001c00e8005002a003c1ed80070ff21fac3f880431fba12ac22484390862035c12c894b011232d457c8af113f202145048cc709d9005600387f9002a2bc406b4015800a003c0158127002a18b41ed8dd91146211421c894b0d722422015c005000e10dc00ec9590ff2004a007c005000e254400787f902b210e435c806b0e62401c7d6400f801e001c3fc84370061003e0028951000e1fe421d8012800f001c015800f003a0514016843b05c90076002800f0056254400e82550066024c35c890d18ca070443f83fb090600ba00ec005001e00ac4a88033003a1ae43338641043e235c858401d800a00cc00786fb0056254400e848b01d6045c1438289121a08740e58c8911dd0076002802b12a2003c0198047009202140e7800710562bc466380b71ce62be45048aef173e0f5c6fb85891d3e181401e81d70d06028400e84dd044a0b6422182950b521cfc5c482f911921ee201ec005009202145788cc7016e39cc5768cab001e00ac3068641007a) (ReplayFast.packedGroup 6 0x169c8c184d7158e2b046738a8717f23d24011c57d036e0b6c07b8e968037000c0038009003e1094218801b00462e7c01481390dbe00b4038807d09ba138c27a84f1195a1c42016c003000e002421c801f084a10c400d8023173e00a422981390dbe00b4130829305b200bc5458ce7141226747a48deb04221ffc86f402f800e001417e81390dbe12e400782770afa2c9c40284db119e436c516402d800e000400180090872007c21284310036008c5cf802908a604e436f800b1afe25ec54a89bb15f63a5c0c78851054e00ac0078a8b150a339c04081511e922a343ff880521b500ae1298291056500a600380030862109409c86df0016169430d83070e22138c5638ac105b6339c5438cdb1e9208644ec89db2062003c03e84ee8047000c00381390dbe002c4f48a0115062af47a484b917de1c4430d8c0b0afa13cc13c401b800610e400f8431084a014c1df8019157a2b040038cdb150e007c00481390dbe33dc65a800f1606094c14884ef0b7221441594009800610e4002800d129e002c76d80090002007c006800b00360fec42c8197071a05b405a401f801a2ec200dc005000e0034409894f178a02cc43f888106e2236445780310cda1c0a00bc0070006000431383cf078633dc51389cb001e0b6428084f7007e135c0dc400f89724134019400d80020014003800d014e005c13882570026001c113800f0036308424c401b8006003c1148af9186e423474b4017800a000400680a7002e002c00d8012802f089c61080188027059c31d801e801b00040018007072a002c0098017002a0034341827114ca0554010835f011e04ea010c001002a29940aa817d179238fc090400d800e001400082270016004c00a800f002e1fe44168af718222bc46638aef173e189c387800d0d9e04a400d817d03422f242418121043a35ea00ac0010332005200bc0050002001c007800b002603ac113882f15ee3044313848b002e09c40be9082802f1c640034013800e000c2ec800f800e0004113800b0026005c13882e100421b7c00787f9027216f4016400f8002001470289470ca2003c6878bab09223e8445f400f800e0014702894709021e3c00740178002000c0098651014e002c00b80190872007e000817d003a00546da4017802e2b02009c0070006004c00580d715f22bdc61b8c11003e0c141708021063e467454a8e968043001c002800104e21a0c0b3817d2282025c00e8014803f001c00180010026035c57b8c1115e2331c5778b9f072a002c113800d0c1e006400f835f0276038c0a7803b0845007e00280010026035c57b8c110032089c5778b9f15e2331c006860d0016122c07580c10036007600081990b5605f45898096803710e400140198d9a001a006c00716221c3c36886d7001a108c07781e280271e6c0028001000e002c09484030c92089c1ca80770ff220ac57c8ce7003218348a0801304e2059c36f9226803300040038003040e08140d580150dbe2fe200ac001000a06547cd81572191004e003822700160e546528076801b13dc2b48224801710dc001c00b0003001400a800308fa006400280070002004c1ee80030036089c4178af11bb2228c422800d129a497c00280070002004c1ee8227105e2be45048003002a00340f98589129a006c5788dd9114221a4451801f15ee30445778b9f141e11f438786cf0da21b5c7328bf711aa0c6c3b0801d13160bbc07784c7083d00762d485c3109a0894157873e803304048474013800a001c00a800308fa006c3808019177a004c0148c5302b21fe400e802100561b3c252802307d20a1c0a680a3070e3b3a00ec007000a000c3808019177a004c0ac87f9002a00a400d801d0d9e3e6c01586bf062900ae0038bfd1f61007600280030e020074011c0050006005410e8b470835004e0038019177a006c00987f9063900860028e04802700140018701002500660028003002a1c0400c81a4803b001400a800308fa008a00cc005000e000404280030e02006c113802902b21fe46918aef15f22bc45cf8a09198e181417584ff0a02085464684ef008a02dc26c88a709ba107c077832303c6289c5c988cd0f71000e003843700020f5c00d800308620074010844d213e14241c98a45060a0b8436b8c091bb216a445089c300310086003801d084a000c21b8001002a3a5c4ee835d158e00841708217005601e403680d306462e2409880568057001c01082e11d2e0c1454a800306ba2afc6ec8ac7141236142128431196a2c0c000843907ae006c0f48e530be62da444e4021800e000c74b835d158e267455e8b9f141e10c42128cf7003a0004010807900da034c1918b8909a6131c0988ec9130a20141964021800e000c74b835d158e28246c28abd173e26242128431196a0074000843707ae006c0f58e531d3e3a2c39f82af09c500760038005003a000421884250006005421b83d7003603ac0c6822701ae1074578849d073a447a00ec007000210c42128003010a00ac18282e1003a0084513909f1c923cd2010c00706ba00e454a401d800a10c421284390006005424580eb005e204c0868949003a354c83e83b70ef6222a001c00700020f5c00d8425086200840018bbd044e1fe401a882b144e2be42268c7c806b001c11387f919420afa001c439006a0e3c01e8683000500f600291948007))) (q (q (ReplayFast.packedGroup 4 0xa9c74b4015800e3b7400440118006109400380030012003c1ec8627087210c400a86df00221c5c6de830505c22b0455f844f19b6376474b8cb511462a5458180a510a500560018001000a003421c89490016122c07580c1003a1afc2354011800e000c002800d08722524409810d0012003c1ec86270dbe00646de8abd158e2b0455f8445089e2e7c5048cdb1bb23a5c58888a1064621a40088fc3006e0c4c030400f800610940038003001e005400681230012189c005843902d6006c36f84530e2e36f45638ac119ce2a1c66d801717f1006e00280010252006a00ac0050002003409181290016046409c81b5002a053c08381bd03422f242418121043a05fa00dc02102fa120c58980dd0292292a007c003000a00340918813087225240b5800f178a35e4620400f80060004002800d0246002c4a4816b16262f140254009800a000c006894f0016002421c8001000a0054028805f02ce05f424183712282025c0ce8d28801300345de80070006001421c801f08621094004845302721b7c00d8683060a008c0138009196a33dc58188510056003c545899d20b61ffc8264023800e000c1708431084a114c09c86df001627a450a8a8317f23d2401484d7004500a600382e1060a187c6cd8f328037001c0018425001204e436f800b0036) (ReplayFast.packedGroup 3 0x3e40088fcf0099004e0018019087200460028001001e029c0058012801f000c00380090c4e003c1ec8011084a10c400d80150466094c189830f1d920b344ff8a07184a30443878017065215e4195401b8036291455f801c8037000c00382e1060a10c421c80110012003c1ec86271c8e376445088a300360a9c43980af0599006e00380030012003c1ec86271bb2228c66382e1060a10c421284391d2e32d400d8a94803b000c004800f07b2005c24b401b9606135c02a8b68802f000c0038011001211340684015800e000c0088009001e0f643138015157a2b1c5608abf173e282466d8dd9162200941888323059a)) (q (ReplayFast.packedGroup 1 0xc14170894901f2004402683d90dbe3f3c09c84531b7a290430889e7184a2fe47a48d9b1fad004e0028003001a003c09f800900262b1c61b84391292) (ReplayFast.packedGroup 0 0x2800700060004006800b0012003c09f801304e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok697827 : (runProg 6 (evenMask 217) (s697827,get4 s697827 0) p697827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  intro h16 h22 h24 h30 h39 h40 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u25 := Z1254
  have u89 := Z1255
  have u94 := (R u30 Z1500 30)
  have u103 := (R u39 Z1977 39)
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
  have good : Claims4 f s697827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u39 Z2804 39),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z614 u80 80),Z3509,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1439,(R u105 Z2208 105)⟩,⟨⟨Z159,Z3032,Z159,Z159⟩,⟨(R Z771 u80 80),Z3680,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1594,Z2326⟩,⟨⟨Z275,(R (R Z3206 u94 94) u118 118),Z275,Z275⟩,⟨Z1084,Z3848,Z1084,Z1084⟩,(R (R Z1844 u40 40) u52 52),(R Z2429 u103 103)⟩,⟨⟨(R Z405 u80 80),Z3321,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u25 Z1298 25),(R (R u39 Z2001 39) u40 40),(R u116 Z2661 116)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2839 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z652,Z3555,Z652,Z652⟩,(R u89 Z1492 89),Z2237⟩,⟨⟨Z182,(R (R Z3077 u52 52) u64 64),Z182,Z182⟩,⟨(R (R Z932 u81 81) u86 86),Z3729,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,(R (R Z1653 u80 80) u94 94),Z2354⟩,⟨⟨Z305,(R Z3235 u64 64),Z305,Z305⟩,⟨Z1162,Z3867,Z1162,Z1162⟩,(R u39 Z1874 39),Z2467⟩,⟨⟨Z502,Z3341,Z502,Z502⟩,(R u25 Z1356 25),(R Z2080 u103 103),(R u116 Z2677 116)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z702,Z3614,Z702,Z702⟩,(R u30 (R u22 Z1520 22) 30),Z2261⟩,⟨⟨(R u1 Z206 1),Z3105,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z986 u81 81),Z3761,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1737 u33 33),Z2375⟩,⟨⟨Z331,Z3261,Z331,Z331⟩,⟨Z1197,Z3896,Z1197,Z1197⟩,Z1929,(R u113 Z2507 113)⟩,⟨⟨Z545,Z3418,Z545,Z545⟩,Z1400,(R u41 Z2124 41),(R u113 Z2724 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2991,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z744,Z3652,Z744,Z744⟩,Z1571,(R u41 Z2287 41)⟩,⟨⟨Z244,Z3145,Z244,Z244⟩,⟨(R u116 Z1028 116),Z3801,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u39 Z1782 39),Z2392⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3304,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R Z1250 u86 86),(R Z1973 u118 118),Z2575⟩,⟨⟨(R Z586 u16 16),Z3451,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1417,Z2170,(R u22 Z2752 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z618,Z3515,Z618,Z618⟩,Z1447,(R u105 Z2212 105)⟩,⟨⟨Z163,(R Z3047 u121 121),Z163,Z163⟩,⟨(R Z775 u80 80),Z3686,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1598,Z2333⟩,⟨⟨Z286,(R (R Z3210 u94 94) u118 118),Z286,Z286⟩,⟨(R (R Z1093 u81 81) u86 86),Z3854,(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,(R u116 Z1854 116),(R Z2434 u103 103)⟩,⟨⟨Z472,Z3326,Z472,Z472⟩,(R u89 Z1323 89),Z2068,(R u116 Z2665 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z2863 u24 24) u40 40) u52 52),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z659,Z3561,Z659,Z659⟩,(R u30 Z1504 30),Z2241⟩,⟨⟨Z186,Z3082,Z186,Z186⟩,⟨Z942,Z3735,Z942,Z942⟩,(R (R Z1658 u80 80) u94 94),Z2363⟩,⟨⟨(R u39 Z309 39),Z3244,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1169 u24 24),Z3871,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u39 Z1885 39),Z2475⟩,⟨⟨(R Z510 u73 73),Z3363,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u89 Z1369 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2958,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z718 u80 80) u94 94),Z3618,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z1556,Z2265⟩,⟨⟨(R u1 Z213 1),Z3113,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1003,Z3765,Z1003,Z1003⟩,Z1753,Z2379⟩,⟨⟨Z343,Z3292,Z343,Z343⟩,⟨Z1232,Z3903,Z1232,Z1232⟩,Z1941,(R u49 Z2527 49)⟩,⟨⟨Z555,Z3427,Z555,Z555⟩,Z1404,Z2143,Z2736⟩⟩,⟨⟨⟨Z147,Z2999,Z147,Z147⟩,⟨(R Z748 u16 16),Z3658,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1576,(R u41 Z2295 41)⟩,⟨⟨Z251,(R Z3154 u121 121),Z251,Z251⟩,⟨Z1036,Z3821,Z1036,Z1036⟩,(R (R Z1812 u97 97) u103 103),(R u39 Z2399 39)⟩,⟨⟨Z385,Z3308,Z385,Z385⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u39 Z1988 39),(R u49 Z2589 49)⟩,⟨⟨(R Z590 u16 16),Z3462,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1427,(R u41 Z2181 41),Z2789⟩⟩⟩,⟨⟨⟨⟨Z35,Z2820,Z35,Z35⟩,⟨Z633,Z3534,Z633,Z633⟩,(R u25 Z1464 25),Z2229⟩,⟨⟨Z174,Z3055,Z174,Z174⟩,⟨(R u22 Z896 22),Z3701,(R u22 Z896 22),(R u22 Z896 22)⟩,Z1605,Z2341⟩,⟨⟨(R Z296 u86 86),Z3226,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z3858,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,Z1859,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨(R Z483 u9 9),Z3330,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u25 Z1342 25),Z2072,(R u116 Z2669 116)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u116 Z2871 116),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z670 u73 73),Z3581,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u30 (R u22 Z1511 22) 30),Z2247⟩,⟨⟨Z192,Z3090,Z192,Z192⟩,⟨Z946,Z3745,Z946,Z946⟩,Z1725,Z2367⟩,⟨⟨(R u39 Z316 39),Z3251,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R Z1173 u24 24),Z3880,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1896 u33 33),(R Z2484 u80 80)⟩,⟨⟨Z519,Z3393,Z519,Z519⟩,(R u89 Z1379 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2969 u57 57),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z723 u80 80) u94 94),Z3633,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,Z1560,Z2269⟩,⟨⟨(R u65 Z226 65),(R Z3130 u57 57),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z3773,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R Z1762 u97 97),(R u39 Z2384 39)⟩,⟨⟨(R Z351 u103 103),Z3296,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1236,Z3910,Z1236,Z1236⟩,(R Z1948 u40 40),(R u49 Z2531 49)⟩,⟨⟨(R Z564 u73 73),Z3436,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1408,(R u105 Z2147 105),(R u22 Z2744 22)⟩⟩,⟨⟨⟨Z151,Z3007,Z151,Z151⟩,⟨Z762,Z3666,Z762,Z762⟩,Z1583,(R u105 Z2308 105)⟩,⟨⟨Z258,(R u30 Z3165 30),Z258,Z258⟩,⟨(R u22 Z1046 22),Z3828,(R u22 Z1046 22),(R u22 Z1046 22)⟩,Z1822,Z2405⟩,⟨⟨Z392,Z3312,Z392,Z392⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u39 Z1993 39),(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨Z595,Z3467,Z595,Z595⟩,Z1431,(R u41 Z2185 41),(R u39 Z2793 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z2834 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z643 u9 9),Z3540,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1485 89),Z2233⟩,⟨⟨Z178,(R (R Z3073 u52 52) u64 64),Z178,Z178⟩,⟨Z903,Z3708,Z903,Z903⟩,Z1637,Z2345⟩,⟨⟨Z300,Z3231,Z300,Z300⟩,⟨(R (R u22 Z1118 22) u24 24),Z3863,(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,(R u116 Z1864 116),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z498,Z3337,Z498,Z498⟩,(R u25 Z1352 25),Z2076,(R u116 Z2673 116)⟩⟩,⟨⟨⟨Z87,Z2876,Z87,Z87⟩,⟨(R u30 Z681 30),Z3601,(R u30 Z681 30),(R u30 Z681 30)⟩,(R u30 (R u22 Z1515 22) 30),Z2257⟩,⟨⟨(R u1 Z199 1),(R u116 Z3095 116),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z967,Z3756,Z967,Z967⟩,Z1730,Z2371⟩,⟨⟨(R u39 Z320 39),Z3257,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1184,Z3884,Z1184,Z1184⟩,(R (R Z1919 u97 97) u103 103),(R u49 Z2490 49)⟩,⟨⟨(R Z536 u9 9),Z3399,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u89 Z1383 89),(R u41 Z2120 41),Z2705⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2985,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z738,Z3644,Z738,Z738⟩,Z1567,(R u41 Z2277 41)⟩,⟨⟨(R u65 Z233 65),Z3135,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u116 Z1022 116),Z3778,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u39 Z1771 39),Z2388⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3300,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1246,Z3916,Z1246,Z1246⟩,Z1959,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z573,Z3445,Z573,Z573⟩,Z1412,(R u105 Z2151 105),Z2748⟩⟩,⟨⟨⟨Z155,(R Z3020 u57 57),Z155,Z155⟩,⟨Z767,Z3672,Z767,Z767⟩,Z1587,(R u105 Z2315 105)⟩,⟨⟨Z262,(R u30 Z3177 30),Z262,Z262⟩,⟨Z1058,Z3832,Z1058,Z1058⟩,(R Z1840 u40 40),Z2415⟩,⟨⟨(R Z401 u80 80),Z3317,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u30 (R u25 Z1294 25) 30),(R u39 Z1997 39),(R u113 Z2614 113)⟩,⟨⟨Z606,Z3503,Z606,Z606⟩,Z1435,(R u105 Z2198 105),(R u39 Z2797 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z615,Z3510,Z615,Z615⟩,Z1440,(R u105 Z2209 105)⟩,⟨⟨Z160,Z3042,Z160,Z160⟩,⟨(R Z772 u80 80),Z3682,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1595,Z2329⟩,⟨⟨Z277,(R Z3207 u94 94),Z277,Z277⟩,⟨(R (R Z1089 u81 81) u86 86),Z3849,(R (R Z1089 u81 81) u86 86),(R (R Z1089 u81 81) u86 86)⟩,(R u116 Z1847 116),(R Z2430 u103 103)⟩,⟨⟨Z459,Z3323,Z459,Z459⟩,(R u89 Z1317 89),(R (R u39 Z2002 39) u40 40),(R u116 Z2662 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2840,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z653,Z3557,Z653,Z653⟩,(R Z1497 u94 94),Z2238⟩,⟨⟨Z183,(R (R Z3078 u52 52) u64 64),Z183,Z183⟩,⟨(R (R Z934 u81 81) u86 86),Z3730,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,(R Z1654 u94 94),Z2357⟩,⟨⟨Z306,(R Z3236 u64 64),Z306,Z306⟩,⟨Z1163,Z3868,Z1163,Z1163⟩,(R u39 Z1875 39),Z2469⟩,⟨⟨Z503,Z3351,Z503,Z503⟩,(R u25 Z1357 25),(R u41 Z2085 41),(R u116 Z2678 116)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2890 u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z704,Z3615,Z704,Z704⟩,(R u30 Z1523 30),Z2262⟩,⟨⟨(R u1 Z207 1),Z3107,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z988 u81 81),Z3762,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1749,Z2376⟩,⟨⟨Z332,Z3262,Z332,Z332⟩,⟨Z1198,Z3897,Z1198,Z1198⟩,Z1930,(R u113 Z2511 113)⟩,⟨⟨Z546,Z3420,Z546,Z546⟩,Z1401,(R u41 Z2125 41),(R u113 Z2725 113)⟩⟩,⟨⟨⟨Z139,(R Z2993 u121 121),Z139,Z139⟩,⟨(R Z745 u16 16),Z3653,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1572,(R u41 Z2289 41)⟩,⟨⟨Z247,Z3146,Z247,Z247⟩,⟨(R u116 Z1033 116),Z3803,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u39 Z1784 39),(R u39 Z2396 39)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3305,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R u25 Z1256 25),(R Z1974 u118 118),(R u49 Z2586 49)⟩,⟨⟨(R Z587 u16 16),Z3452,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1418,(R u41 Z2172 41),(R u22 Z2753 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2815,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z620,Z3521,Z620,Z620⟩,(R u30 (R u25 Z1448 25) 30),Z2221⟩,⟨⟨Z165,(R Z3049 u121 121),Z165,Z165⟩,⟨Z883,Z3688,Z883,Z883⟩,Z1599,Z2337⟩,⟨⟨Z288,Z3211,Z288,Z288⟩,⟨(R u30 (R u22 Z1100 22) 30),Z3855,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,(R u116 Z1856 116),Z2435⟩,⟨⟨Z474,Z3327,Z474,Z474⟩,(R u89 Z1324 89),Z2069,(R u116 Z2666 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z660,Z3575,Z660,Z660⟩,(R u30 (R u22 Z1508 22) 30),Z2242⟩,⟨⟨Z187,Z3084,Z187,Z187⟩,⟨Z943,Z3739,Z943,Z943⟩,Z1712,Z2364⟩,⟨⟨(R u39 Z310 39),Z3245,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1170 u24 24),Z3872,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u39 Z1886 39),Z2478⟩,⟨⟨Z512,Z3370,Z512,Z512⟩,(R u89 Z1370 89),(R u105 Z2101 105),(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2959,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z719 u80 80),Z3619,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1557,Z2266⟩,⟨⟨Z218,Z3119,Z218,Z218⟩,⟨(R Z1010 u24 24),Z3767,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1756,Z2380⟩,⟨⟨(R Z348 u103 103),Z3293,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1233,Z3904,Z1233,Z1233⟩,(R Z1945 u40 40),(R u49 Z2528 49)⟩,⟨⟨Z556,Z3428,Z556,Z556⟩,Z1405,(R u105 Z2144 105),Z2737⟩⟩,⟨⟨⟨Z148,Z3004,Z148,Z148⟩,⟨(R Z749 u16 16),Z3660,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1579,Z2300⟩,⟨⟨(R u22 Z255 22),(R Z3156 u121 121),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1042,Z3823,Z1042,Z1042⟩,(R (R Z1817 u97 97) u103 103),(R u39 Z2400 39)⟩,⟨⟨Z386,Z3309,Z386,Z386⟩,(R u89 Z1272 89),(R u39 Z1990 39),(R u49 Z2590 49)⟩,⟨⟨(R Z591 u16 16),Z3463,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1428,(R u41 Z2182 41),(R u39 Z2790 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2822,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z634,Z3536,Z634,Z634⟩,(R u25 Z1465 25),Z2230⟩,⟨⟨Z175,Z3056,Z175,Z175⟩,⟨Z898,Z3703,Z898,Z898⟩,Z1606,Z2342⟩,⟨⟨(R Z297 u86 86),Z3228,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z3860,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,(R u116 Z1860 116),(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R Z484 u9 9),Z3332,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u25 Z1343 25),Z2073,(R u116 Z2670 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u116 Z2872 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z671,Z3582,Z671,Z671⟩,(R u30 Z1512 30),Z2254⟩,⟨⟨Z193,(R u116 Z3092 116),Z193,Z193⟩,⟨Z955,Z3746,Z955,Z955⟩,Z1727,Z2368⟩,⟨⟨Z317,Z3252,Z317,Z317⟩,⟨Z1177,Z3881,Z1177,Z1177⟩,Z1905,(R Z2485 u80 80)⟩,⟨⟨Z529,Z3394,Z529,Z529⟩,(R u89 Z1380 89),Z2117,(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2971 u57 57),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z724,Z3637,Z724,Z724⟩,Z1561,Z2270⟩,⟨⟨(R u65 Z227 65),(R Z3131 u57 57),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3774,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,(R Z1763 u97 97),Z2385⟩,⟨⟨(R Z352 u103 103),Z3297,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1237,Z3911,Z1237,Z1237⟩,Z1949,(R u49 Z2532 49)⟩,⟨⟨Z565,Z3437,Z565,Z565⟩,Z1409,(R u105 Z2148 105),Z2745⟩⟩,⟨⟨⟨Z152,Z3009,Z152,Z152⟩,⟨Z763,Z3668,Z763,Z763⟩,Z1584,(R u105 Z2309 105)⟩,⟨⟨(R u22 Z259 22),(R u30 Z3167 30),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u22 Z1052 22),Z3829,(R u22 Z1052 22),(R u22 Z1052 22)⟩,Z1827,Z2411⟩,⟨⟨Z395,Z3313,Z395,Z395⟩,Z1288,(R u39 Z1994 39),(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨Z599,Z3498,Z599,Z599⟩,Z1432,(R u41 Z2186 41),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z2836 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z646,Z3542,Z646,Z646⟩,(R u89 Z1486 89),Z2234⟩,⟨⟨Z179,(R (R Z3074 u52 52) u64 64),Z179,Z179⟩,⟨Z923,Z3712,Z923,Z923⟩,Z1639,Z2346⟩,⟨⟨Z302,(R Z3232 u64 64),Z302,Z302⟩,⟨Z1148,Z3864,Z1148,Z1148⟩,Z1866,Z2463⟩,⟨⟨Z499,Z3338,Z499,Z499⟩,(R u25 Z1353 25),(R Z2077 u103 103),(R u116 Z2674 116)⟩⟩,⟨⟨⟨Z88,(R u116 Z2883 116),Z88,Z88⟩,⟨(R u30 Z690 30),Z3608,(R u30 Z690 30),(R u30 Z690 30)⟩,(R u30 Z1516 30),Z2258⟩,⟨⟨(R u1 Z200 1),(R u116 Z3096 116),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z968,Z3758,Z968,Z968⟩,Z1731,Z2372⟩,⟨⟨Z321,Z3258,Z321,Z321⟩,⟨Z1194,Z3885,Z1194,Z1194⟩,(R (R Z1920 u97 97) u103 103),(R u49 Z2491 49)⟩,⟨⟨(R Z538 u9 9),Z3412,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1392,(R u41 Z2121 41),(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2988,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z740,Z3647,Z740,Z740⟩,Z1568,(R u41 Z2281 41)⟩,⟨⟨(R u65 Z237 65),Z3139,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u116 Z1024 116),Z3780,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u39 Z1772 39),Z2389⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3301,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1247,Z1965,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z575,Z3446,Z575,Z575⟩,Z1413,(R u105 Z2152 105),(R u22 Z2749 22)⟩⟩,⟨⟨⟨Z156,(R Z3023 u57 57),Z156,Z156⟩,⟨Z768,Z3674,Z768,Z768⟩,Z1588,(R u105 Z2319 105)⟩,⟨⟨(R u22 Z263 22),(R Z3179 u64 64),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1068 u17 17),Z3842,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R Z1841 u40 40) u52 52),Z2418⟩,⟨⟨Z402,Z3318,Z402,Z402⟩,(R u30 (R u25 Z1295 25) 30),(R (R u39 Z1998 39) u40 40),(R u113 Z2616 113)⟩,⟨⟨Z607,Z3505,Z607,Z607⟩,Z1436,(R u105 Z2199 105),(R u39 Z2801 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u39 Z2806 39),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z616 u80 80),Z3512,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1442,(R u105 Z2210 105)⟩,⟨⟨Z161,Z3044,Z161,Z161⟩,⟨(R Z773 u80 80),Z3683,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1596,Z2331⟩,⟨⟨Z282,(R (R Z3208 u94 94) u118 118),Z282,Z282⟩,⟨(R (R Z1090 u81 81) u86 86),Z3852,(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,(R u116 Z1850 116),(R Z2432 u103 103)⟩,⟨⟨Z470,Z3324,Z470,Z470⟩,(R u89 Z1318 89),(R u39 Z2003 39),(R u116 Z2663 116)⟩⟩,⟨⟨⟨Z61,(R (R (R Z2861 u40 40) u52 52) u64 64),Z61,Z61⟩,⟨Z654,Z3559,Z654,Z654⟩,(R u30 (R u22 Z1502 22) 30),Z2239⟩,⟨⟨Z184,(R u116 Z3080 116),Z184,Z184⟩,⟨Z936,Z3732,Z936,Z936⟩,(R (R Z1655 u80 80) u94 94),Z2358⟩,⟨⟨(R u39 Z307 39),Z3237,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1166,Z3869,Z1166,Z1166⟩,Z1880,Z2472⟩,⟨⟨Z505,Z3355,Z505,Z505⟩,Z1366,(R u41 Z2086 41),Z2681⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2946,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z706,Z3616,Z706,Z706⟩,Z1553,Z2263⟩,⟨⟨(R u1 Z211 1),Z3108,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z989,Z3763,Z989,Z989⟩,Z1750,Z2377⟩,⟨⟨Z334,Z3263,Z334,Z334⟩,⟨Z1199,Z3898,Z1199,Z1199⟩,Z1931,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z547,Z3424,Z547,Z547⟩,Z1402,(R u41 Z2126 41),(R u113 Z2726 113)⟩⟩,⟨⟨⟨Z141,(R Z2996 u121 121),Z141,Z141⟩,⟨(R Z746 u16 16),Z3654,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1573,(R u41 Z2293 41)⟩,⟨⟨Z249,Z3147,Z249,Z249⟩,⟨(R u116 Z1034 116),Z3806,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R Z1789 u33 33),(R u39 Z2397 39)⟩,⟨⟨Z382,Z3306,Z382,Z382⟩,(R u25 Z1257 25),(R Z1975 u118 118),(R u49 Z2587 49)⟩,⟨⟨(R Z588 u16 16),Z3455,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1425,(R u41 Z2173 41),(R u22 Z2754 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z621,Z3522,Z621,Z621⟩,(R u30 (R u25 Z1453 25) 30),Z2223⟩,⟨⟨Z172,(R Z3051 u121 121),Z172,Z172⟩,⟨(R u22 Z894 22),Z3697,(R u22 Z894 22),(R u22 Z894 22)⟩,Z1601,Z2338⟩,⟨⟨Z291,Z3222,Z291,Z291⟩,⟨(R u30 (R u22 Z1103 22) 30),Z3856,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,Z1857,Z2436⟩,⟨⟨Z479,Z3328,Z479,Z479⟩,(R Z1340 u94 94),Z2070,(R u116 Z2667 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z666 u73 73),Z3577,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u30 (R u22 Z1509 22) 30),Z2243⟩,⟨⟨Z190,(R u116 Z3086 116),Z190,Z190⟩,⟨Z944,Z3741,Z944,Z944⟩,Z1723,Z2365⟩,⟨⟨Z314,Z3249,Z314,Z314⟩,⟨(R Z1171 u24 24),Z3874,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u39 Z1887 39),Z2482⟩,⟨⟨Z517,Z3385,Z517,Z517⟩,(R u89 Z1371 89),(R u105 Z2102 105),(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2960,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z720 u80 80) u94 94),Z3620,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,Z1558,Z2267⟩,⟨⟨(R u65 Z221 65),Z3125,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3769,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R Z1759 u97 97),Z2381⟩,⟨⟨(R Z349 u103 103),Z3294,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1234,Z3907,Z1234,Z1234⟩,(R Z1946 u40 40),(R u49 Z2529 49)⟩,⟨⟨Z557,Z3430,Z557,Z557⟩,Z1406,(R u105 Z2145 105),(R u22 Z2738 22)⟩⟩,⟨⟨⟨Z149,Z3005,Z149,Z149⟩,⟨Z750,Z3663,Z750,Z750⟩,Z1581,(R u105 Z2303 105)⟩,⟨⟨Z256,(R Z3157 u121 121),Z256,Z256⟩,⟨(R u22 Z1044 22),Z3826,(R u22 Z1044 22),(R u22 Z1044 22)⟩,Z1818,Z2401⟩,⟨⟨Z389,Z3310,Z389,Z389⟩,(R u89 Z1273 89),(R u39 Z1991 39),(R u49 Z2591 49)⟩,⟨⟨Z593,Z3464,Z593,Z593⟩,Z1429,(R u41 Z2183 41),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2828,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z638,Z3538,Z638,Z638⟩,(R u25 Z1466 25),Z2231⟩,⟨⟨Z176,Z3062,Z176,Z176⟩,⟨Z899,Z3704,Z899,Z899⟩,(R u30 Z1607 30),Z2343⟩,⟨⟨(R Z298 u86 86),Z3229,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u22 Z1114 22),Z3861,(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u116 Z1861 116),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z496,Z3333,Z496,Z496⟩,(R u25 Z1344 25),Z2074,(R u116 Z2671 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u116 Z2873 116),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z676,Z3587,Z676,Z676⟩,(R u30 Z1513 30),Z2255⟩,⟨⟨Z194,(R u116 Z3093 116),Z194,Z194⟩,⟨(R Z960 u17 17),Z3749,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1728,Z2369⟩,⟨⟨(R u39 Z318 39),Z3253,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1180,Z3882,Z1180,Z1180⟩,Z1906,(R Z2486 u80 80)⟩,⟨⟨Z530,Z3395,Z530,Z530⟩,(R u89 Z1381 89),(R u41 Z2118 41),(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2983,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z736,Z3639,Z736,Z736⟩,Z1562,Z2273⟩,⟨⟨(R u65 Z231 65),Z3133,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u116 Z1019 116),Z3775,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1765,Z2386⟩,⟨⟨Z353,Z3298,Z353,Z353⟩,⟨Z1244,Z3914,Z1244,Z1244⟩,(R Z1950 u40 40),(R Z2548 u52 52)⟩,⟨⟨Z568,Z3439,Z568,Z568⟩,Z1410,(R u105 Z2149 105),Z2746⟩⟩,⟨⟨⟨Z153,Z3016,Z153,Z153⟩,⟨Z764,Z3670,Z764,Z764⟩,Z1585,(R u105 Z2313 105)⟩,⟨⟨Z260,(R u30 Z3168 30),Z260,Z260⟩,⟨Z1056,Z3830,Z1056,Z1056⟩,Z1833,Z2412⟩,⟨⟨Z398,Z3314,Z398,Z398⟩,(R u30 (R u25 Z1289 25) 30),(R u39 Z1995 39),(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨Z601,Z3500,Z601,Z601⟩,Z1433,Z2195,(R u39 Z2795 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z2837 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z647,Z3543,Z647,Z647⟩,(R u89 Z1490 89),Z2235⟩,⟨⟨Z180,(R Z3075 u64 64),Z180,Z180⟩,⟨(R (R Z930 u81 81) u86 86),Z3716,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,Z1641,Z2347⟩,⟨⟨Z303,(R Z3233 u64 64),Z303,Z303⟩,⟨Z1159,Z3865,Z1159,Z1159⟩,Z1871,Z2464⟩,⟨⟨Z500,Z3339,Z500,Z500⟩,(R u25 Z1354 25),(R Z2078 u103 103),(R u116 Z2675 116)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u116 Z2884 116),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z691 30),Z3609,(R u30 Z691 30),(R u30 Z691 30)⟩,(R u30 (R u22 Z1517 22) 30),Z2259⟩,⟨⟨(R u1 Z201 1),(R u116 Z3098 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z970,Z3759,Z970,Z970⟩,Z1732,Z2373⟩,⟨⟨Z328,Z3259,Z328,Z328⟩,⟨Z1195,Z3886,Z1195,Z1195⟩,(R (R Z1923 u97 97) u103 103),(R u49 Z2495 49)⟩,⟨⟨Z543,Z3413,Z543,Z543⟩,Z1394,(R u41 Z2122 41),(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2989,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z741,Z3649,Z741,Z741⟩,Z1569,(R u41 Z2282 41)⟩,⟨⟨(R u65 Z238 65),Z3140,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u116 Z1025 116),Z3782,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1774,(R u39 Z2390 39)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3302,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R Z1248 u86 86),(R Z1971 u118 118),(R u113 Z2556 113)⟩,⟨⟨Z579,Z3447,Z579,Z579⟩,Z1414,(R u105 Z2153 105),(R u22 Z2750 22)⟩⟩,⟨⟨⟨Z157,(R Z3025 u57 57),Z157,Z157⟩,⟨Z769,Z3677,Z769,Z769⟩,Z1589,(R u105 Z2320 105)⟩,⟨⟨(R u22 Z266 22),Z3187,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1082,Z3845,Z1082,Z1082⟩,(R Z1842 u52 52),Z2424⟩,⟨⟨(R Z403 u80 80),Z3319,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u25 Z1296 25),(R (R u39 Z1999 39) u40 40),(R u116 Z2659 116)⟩,⟨⟨(R Z612 u80 80),Z3506,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1437,(R u105 Z2200 105),Z2802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u39 Z2807 39),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z617 u80 80),Z3514,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1444,(R u105 Z2211 105)⟩,⟨⟨Z162,(R Z3046 u121 121),Z162,Z162⟩,⟨(R Z774 u80 80),Z3684,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1597,Z2332⟩,⟨⟨Z284,(R (R Z3209 u94 94) u118 118),Z284,Z284⟩,⟨(R (R Z1091 u81 81) u86 86),Z3853,(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,(R u116 Z1852 116),(R Z2433 u103 103)⟩,⟨⟨Z471,Z3325,Z471,Z471⟩,(R u89 Z1322 89),Z2067,(R u116 Z2664 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z2862 u24 24) u52 52) u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z658,Z3560,Z658,Z658⟩,(R u30 Z1503 30),Z2240⟩,⟨⟨Z185,Z3081,Z185,Z185⟩,⟨Z941,Z3733,Z941,Z941⟩,(R (R Z1656 u80 80) u94 94),Z2359⟩,⟨⟨Z308,Z3240,Z308,Z308⟩,⟨Z1167,Z3870,Z1167,Z1167⟩,Z1881,Z2473⟩,⟨⟨(R Z509 u73 73),Z3361,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u89 Z1368 89),(R u41 Z2090 41),(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2957,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z715,Z3617,Z715,Z715⟩,Z1555,Z2264⟩,⟨⟨(R u1 Z212 1),Z3109,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z997,Z3764,Z997,Z997⟩,Z1751,Z2378⟩,⟨⟨Z340,Z3291,Z340,Z340⟩,⟨Z1200,Z3901,Z1200,Z1200⟩,Z1932,Z2522⟩,⟨⟨Z548,Z3425,Z548,Z548⟩,Z1403,(R u41 Z2127 41),(R Z2731 u118 118)⟩⟩,⟨⟨⟨Z146,(R Z2997 u121 121),Z146,Z146⟩,⟨(R Z747 u16 16),Z3656,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1574,(R u41 Z2294 41)⟩,⟨⟨(R u22 Z250 22),(R Z3152 u121 121),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u116 Z1035 116),Z3808,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1800,Z2398⟩,⟨⟨Z383,Z3307,Z383,Z383⟩,(R u25 Z1261 25),(R Z1976 u118 118),(R u49 Z2588 49)⟩,⟨⟨Z589,Z3460,Z589,Z589⟩,Z1426,(R u41 Z2174 41),Z2787⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2818,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z622,Z3528,Z622,Z622⟩,(R u30 (R u25 Z1454 25) 30),Z2228⟩,⟨⟨Z173,Z3052,Z173,Z173⟩,⟨(R u22 Z895 22),Z3699,(R u22 Z895 22),(R u22 Z895 22)⟩,Z1602,Z2340⟩,⟨⟨(R Z294 u86 86),Z3224,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u30 (R u22 Z1104 22) 30),Z3857,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,(R u116 Z1858 116),(R (R Z2456 u40 40) u64 64)⟩,⟨⟨(R Z482 u9 9),Z3329,(R Z482 u9 9),(R Z482 u9 9)⟩,Z1341,Z2071,(R u116 Z2668 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z669 u73 73),Z3579,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u30 Z1510 30),Z2246⟩,⟨⟨Z191,(R u116 Z3087 116),Z191,Z191⟩,⟨Z945,Z3742,Z945,Z945⟩,Z1724,Z2366⟩,⟨⟨(R u39 Z315 39),Z3250,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1172 u24 24),Z3875,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1891,(R Z2483 u80 80)⟩,⟨⟨Z518,Z3392,Z518,Z518⟩,(R u89 Z1378 89),(R u105 Z2106 105),(R u49 Z2693 49)⟩⟩,⟨⟨⟨Z113,(R Z2968 u57 57),Z113,Z113⟩,⟨(R (R Z721 u80 80) u94 94),Z3632,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,Z1559,Z2268⟩,⟨⟨(R u65 Z225 65),(R Z3127 u57 57),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3771,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,(R Z1761 u97 97),Z2382⟩,⟨⟨(R Z350 u103 103),Z3295,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1235,Z3908,Z1235,Z1235⟩,(R Z1947 u40 40),(R u49 Z2530 49)⟩,⟨⟨(R Z562 u73 73),Z3434,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1407,(R u105 Z2146 105),Z2742⟩⟩,⟨⟨⟨Z150,Z3006,Z150,Z150⟩,⟨Z761,Z3665,Z761,Z761⟩,Z1582,(R u105 Z2307 105)⟩,⟨⟨(R u22 Z257 22),Z3158,(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u22 Z1045 22),Z3827,(R u22 Z1045 22),(R u22 Z1045 22)⟩,Z1820,(R u39 Z2402 39)⟩,⟨⟨Z391,Z3311,Z391,Z391⟩,(R u89 Z1277 89),(R u39 Z1992 39),(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨Z594,Z3465,Z594,Z594⟩,Z1430,(R u41 Z2184 41),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z641 u9 9),Z3539,(R Z641 u9 9),(R Z641 u9 9)⟩,(R u89 Z1484 89),Z2232⟩,⟨⟨Z177,Z3068,Z177,Z177⟩,⟨(R u22 Z902 22),Z3706,(R u22 Z902 22),(R u22 Z902 22)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2344⟩,⟨⟨(R Z299 u86 86),Z3230,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u30 (R u22 Z1115 22) 30),Z3862,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,(R u116 Z1863 116),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z497,Z3335,Z497,Z497⟩,(R u25 Z1345 25),Z2075,(R u116 Z2672 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z677 30),Z3598,(R u30 Z677 30),(R u30 Z677 30)⟩,(R u30 (R u22 Z1514 22) 30),Z2256⟩,⟨⟨(R u1 Z195 1),Z3094,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z962 u17 17),Z3752,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1729,Z2370⟩,⟨⟨(R u39 Z319 39),Z3256,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1182,Z3883,Z1182,Z1182⟩,Z1907,(R Z2487 u80 80)⟩,⟨⟨Z531,Z3397,Z531,Z531⟩,(R u89 Z1382 89),(R u41 Z2119 41),(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2984,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z737,Z3641,Z737,Z737⟩,Z1563,Z2276⟩,⟨⟨(R u65 Z232 65),Z3134,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1021,Z3776,Z1021,Z1021⟩,(R u39 Z1770 39),(R u39 Z2387 39)⟩,⟨⟨Z354,Z3299,Z354,Z354⟩,⟨Z1245,Z3915,Z1245,Z1245⟩,Z1952,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z569,Z3443,Z569,Z569⟩,Z1411,(R u105 Z2150 105),(R u22 Z2747 22)⟩⟩,⟨⟨⟨Z154,Z3018,Z154,Z154⟩,⟨Z765,Z3671,Z765,Z765⟩,Z1586,(R u105 Z2314 105)⟩,⟨⟨(R u22 Z261 22),(R u30 Z3176 30),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1057,Z3831,Z1057,Z1057⟩,(R (R Z1839 u40 40) u52 52),Z2414⟩,⟨⟨(R Z400 u80 80),Z3316,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u30 (R u25 Z1293 25) 30),(R u39 Z1996 39),(R u113 Z2612 113)⟩,⟨⟨Z605,Z3501,Z605,Z605⟩,Z1434,(R u105 Z2197 105),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z2838 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z648,Z3553,Z648,Z648⟩,(R u89 Z1491 89),Z2236⟩,⟨⟨Z181,(R Z3076 u52 52),Z181,Z181⟩,⟨(R (R Z931 u81 81) u86 86),Z3726,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,Z1650,Z2349⟩,⟨⟨(R u39 Z304 39),(R Z3234 u64 64),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1160,Z3866,Z1160,Z1160⟩,(R u39 Z1873 39),Z2466⟩,⟨⟨Z501,Z3340,Z501,Z501⟩,(R u25 Z1355 25),(R Z2079 u103 103),(R u116 Z2676 116)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u116 Z2885 116),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z693 u16 16),Z3613,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u30 (R u22 Z1518 22) 30),Z2260⟩,⟨⟨(R u1 Z205 1),Z3101,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z979,Z3760,Z979,Z979⟩,(R Z1736 u33 33),Z2374⟩,⟨⟨Z329,Z3260,Z329,Z329⟩,⟨Z1196,Z3893,Z1196,Z1196⟩,Z1924,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z544,Z3417,Z544,Z544⟩,Z1399,(R u41 Z2123 41),(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2990,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z743,Z3651,Z743,Z743⟩,Z1570,(R u41 Z2283 41)⟩,⟨⟨(R u65 Z239 65),Z3141,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1027,Z3783,Z1027,Z1027⟩,Z1775,(R u39 Z2391 39)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3303,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R Z1249 u86 86),Z1972,(R u113 Z2557 113)⟩,⟨⟨Z580,Z3449,Z580,Z580⟩,Z1415,Z2169,Z2751⟩⟩,⟨⟨⟨Z158,Z3031,Z158,Z158⟩,⟨Z770,Z3679,Z770,Z770⟩,Z1593,(R u105 Z2321 105)⟩,⟨⟨(R u22 Z267 22),Z3190,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1083,Z3847,Z1083,Z1083⟩,(R (R Z1843 u40 40) u52 52),Z2427⟩,⟨⟨(R Z404 u80 80),Z3320,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u25 Z1297 25),(R (R u39 Z2000 39) u40 40),(R u116 Z2660 116)⟩,⟨⟨(R Z613 u80 80),Z3508,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1438,(R u105 Z2207 105),(R u39 Z2803 39)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p697827 ok697827)
