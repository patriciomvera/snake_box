import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s700286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528037642281) (lf 57349) (lf 57349)) (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416622121) (lf 1638472) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527523827993837576)) (node (node (lf 40133852274697) (lf 140203907735727) (lf 40133852274697) (lf 40133852274697)) (node (lf 52228882882575) (lf 3490079) (lf 52228882882575) (lf 52228882882575)) (lf 3825655847) (lf 6510207053)) (node (node (lf 42334217805837) (lf 66528440295481) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351717) (lf 3342661) (lf 1351717) (lf 1351717)) (lf 1532075) (lf 136904298930377)) (node (node (lf 7600842271574514024582) (lf 9445881521099733975230) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 828759099802173576) (lf 3211625) (lf 828759099802173576) (lf 828759099802173576)) (lf 9371810785588751483038) (lf 6510338141))) (node (node (node (lf 4630814725) (lf 16040943819) (lf 4630814725) (lf 4630814725)) (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 97318524526737) (lf 129206509478091)) (node (node (lf 110511187370117) (lf 7584194609) (lf 110511187370117) (lf 110511187370117)) (node (lf 8191210140627843104918) (lf 3506473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9076653869361651826838) (lf 6510157841)) (node (node (lf 112711552868493) (lf 2056315) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229469349) (lf 3178833) (lf 125906229469349) (lf 125906229469349)) (lf 16980123821) (lf 1126021967398912154)) (node (node (lf 97317584773261) (lf 70926889590881) (lf 97317584773261) (lf 97317584773261)) (node (lf 129204227498123) (lf 3178869) (lf 129204227498123) (lf 129204227498123)) (lf 12953460897) (lf 1153045214430691488))) (node (node (node (lf 1543626759) (lf 62129722466349) (lf 1543626759) (lf 1543626759)) (node (lf 10671595675) (lf 3178773) (lf 10671595675) (lf 10671595675)) (lf 132503030800529) (lf 100344827939107644646129676)) (node (node (lf 5033287691) (lf 68727329300533) (lf 5033287691) (lf 5033287691)) (node (lf 35736342732825) (lf 3506479) (lf 35736342732825) (lf 35736342732825)) (lf 66524816023577) (lf 102762974726248130400518164)) (node (node (lf 43431850270727) (lf 68727732084829) (lf 43431850270727) (lf 43431850270727)) (node (lf 56628540203047) (lf 3539287) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211759) (lf 15101304989)) (node (node (lf 46731190509573) (lf 141304358904001) (lf 46731190509573) (lf 46731190509573)) (node (lf 11611234469) (lf 3473785) (lf 11611234469) (lf 11611234469)) (lf 11953940565911115702276) (lf 107598678076773038304034852))) (node (node (node (lf 13356032135) (lf 69826572574767) (lf 13356032135) (lf 13356032135)) (node (lf 10537361549) (lf 3522841) (lf 10537361549) (lf 10537361549)) (lf 3825639445) (lf 52232104501263)) (node (node (lf 1155085) (lf 66528440148023) (lf 1155085) (lf 1155085)) (node (lf 123705863954577) (lf 3522871) (lf 123705863954577) (lf 123705863954577)) (lf 136902151184537) (lf 66526426882121)) (node (node (lf 87420906365063) (lf 69827243728991) (lf 87420906365063) (lf 87420906365063)) (node (lf 31338833174537) (lf 3514795) (lf 31338833174537) (lf 31338833174537)) (lf 106115691372719) (lf 52232641437727)) (node (node (lf 47830836387863) (lf 3162371) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524510351) (lf 3539325) (lf 97318524510351) (lf 97318524510351)) (lf 12027736550504451858438) (lf 16040911015)))) (node (node (node (node (lf 1106053) (lf 108807456308923179341512744) (lf 1106053) (lf 1106053)) (node (lf 48929945346057) (lf 3358983) (lf 48929945346057) (lf 48929945346057)) (node (lf 62126769446959) (lf 1966192) (lf 62126769446959) (lf 62126769446959)) (lf 119310502109321)) (node (node (lf 79791760605864921497911300) (lf 131407411798191) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 86441664369572614550798350) (lf 3227941) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7986405399) (lf 7583948873)) (node (node (lf 81000834017453136196747268) (lf 113643749955258445950812216) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 29139809902597) (lf 3293511) (lf 29139809902597) (lf 29139809902597)) (lf 12819325083) (lf 136354476007576)) (node (node (lf 1140973581) (lf 2105473) (lf 1140973581) (lf 1140973581)) (node (lf 25841543503883) (lf 3244397) (lf 25841543503883) (lf 25841543503883)) (lf 11806208975238511067168) (lf 123710025212121))) (node (node (node (lf 11074084997) (lf 1126030764498567338) (lf 11074084997) (lf 11074084997)) (node (lf 7969822190145161576584) (lf 3293453) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132503030849705) (lf 15772278987)) (node (node (lf 110512261177481) (lf 16175186096) (lf 110512261177481) (lf 110512261177481)) (node (lf 1318945) (lf 3260715) (lf 1318945) (lf 1318945)) (lf 66524816023607) (lf 12396716473472877395984)) (node (node (lf 112711552966797) (lf 1702428837122228282) (lf 112711552966797) (lf 112711552966797)) (node (lf 125906229436549) (lf 3293521) (lf 125906229436549) (lf 125906229436549)) (lf 16980025501) (lf 53332555767837)) (node (node (lf 792713258540826760) (lf 70926889394241) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1417261) (lf 3309941) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 1892581))) (node (node (node (lf 4764917767) (lf 68726792233005) (lf 4764917767) (lf 4764917767)) (node (lf 12550660251) (lf 3293461) (lf 12550660251) (lf 12550660251)) (lf 8855301943827497320592) (lf 121509793800333)) (node (node (lf 80396297311661228071944203) (lf 13724936101521842143284) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 53330676293661) (lf 3195187) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184567) (lf 5973401623)) (node (node (lf 25840603750411) (lf 14020102025499227619436) (lf 25840603750411) (lf 25840603750411)) (node (lf 100617059377319) (lf 3178845) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956079) (lf 139103322218701)) (node (node (lf 10182981046451145187332) (lf 141304224751809) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11611185293) (lf 3187075) (lf 11611185293) (lf 11611185293)) (lf 125907840311429) (lf 134155788124324))) (node (node (node (lf 22541129293831) (lf 69826438291535) (lf 22541129293831) (lf 22541129293831)) (node (lf 14832378013) (lf 3277083) (lf 14832378013) (lf 14832378013)) (lf 11363716797751741415444) (lf 131406606491851)) (node (node (lf 24740957888523) (lf 65427854778423) (lf 24740957888523) (lf 24740957888523)) (node (lf 123705863938201) (lf 3350935) (lf 123705863938201) (lf 123705863938201)) (lf 9150449853405433594008) (lf 66526963769429)) (node (node (lf 113810124972175) (lf 69826975227999) (lf 113810124972175) (lf 113810124972175)) (node (lf 57728185999369) (lf 3228003) (lf 57728185999369) (lf 57728185999369)) (lf 140200686117039) (lf 12913288357382309134366)) (node (node (lf 30238650327047) (lf 3227907) (lf 30238650327047) (lf 30238650327047)) (node (lf 131403384971431) (lf 3441023) (lf 131403384971431) (lf 131403384971431)) (lf 127007083520135) (lf 1108016365720617126)))) (node (node (node (node (lf 1089541) (lf 7315742795) (lf 1089541) (lf 1089541)) (node (lf 84628054144109948558278664) (lf 3490055) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 62125695672361) (lf 118760746303624)) (node (node (lf 110510650499207) (lf 140203773255855) (lf 110510650499207) (lf 110510650499207)) (node (lf 105014166282383) (lf 3211559) (lf 105014166282383) (lf 105014166282383)) (lf 12416639127) (lf 7583948817)) (node (node (lf 95118293049483) (lf 141303956283609) (lf 95118293049483) (lf 95118293049483)) (node (lf 55528357404677) (lf 3162443) (lf 55528357404677) (lf 55528357404677)) (lf 16980123835) (lf 2056413)) (node (node (lf 82208726765350394861289480) (lf 70927023841345) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 58827831894059) (lf 3309935) (lf 58827831894059) (lf 58827831894059)) (lf 96718788228421268019740704) (lf 141302345474265))) (node (node (node (lf 13221601413) (lf 68726792478797) (lf 13221601413) (lf 13221601413)) (node (lf 32437673631771) (lf 3293455) (lf 32437673631771) (lf 32437673631771)) (lf 106114751766697) (lf 6241755211)) (node (node (lf 7379454317793297612932) (lf 2007157) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 53328528793629) (lf 3440941) (lf 53328528793629) (lf 53328528793629)) (lf 35737953542185) (lf 6241853525)) (node (node (lf 7527046286980775231620) (lf 140204713140411) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1368103) (lf 3277139) (lf 1368103) (lf 1368103)) (lf 1135012671697354908) (lf 68725718556749)) (node (node (lf 1220629) (lf 70926084087873) (lf 1220629) (lf 1220629)) (node (lf 59926672416781) (lf 3228023) (lf 59926672416781) (lf 59926672416781)) (lf 55531042054213) (lf 7315726437))) (node (node (node (lf 10134560903) (lf 1957999) (lf 10134560903) (lf 10134560903)) (node (lf 51129237020685) (lf 3277079) (lf 51129237020685) (lf 51129237020685)) (lf 483383) (lf 120960038027404)) (node (node (lf 13624254603) (lf 138555110105268) (lf 13624254603) (lf 13624254603)) (node (lf 53330676293649) (lf 3326259) (lf 53330676293649) (lf 53330676293649)) (lf 106115288703145) (lf 7986667591)) (node (node (lf 43432789794823) (lf 17249050875) (lf 43432789794823) (lf 43432789794823)) (node (lf 1035927981531660455) (lf 3244383) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823216705567) (lf 1826911)) (node (node (lf 99516339658901) (lf 141303956250849) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026049810471) (lf 3277179) (lf 61026049810471) (lf 61026049810471)) (lf 47834058006599) (lf 7047274567))) (node (node (node (lf 40134925950983) (lf 110621361578709332567834702) (lf 40134925950983) (lf 40134925950983)) (node (lf 1302559) (lf 3391773) (lf 1302559) (lf 1302559)) (lf 16443187381) (lf 131405532684431)) (node (node (lf 24740152582149) (lf 140204444672183) (lf 24740152582149) (lf 24740152582149)) (node (lf 106113677861009) (lf 3473729) (lf 106113677861009) (lf 106113677861009)) (lf 1531963) (lf 66526426865689)) (node (node (lf 113811198697611) (lf 115457138711704186097745982) (lf 113811198697611) (lf 113811198697611)) (node (lf 89464347826477860678582280) (lf 3391845) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866527) (lf 140202833862863)) (node (node (lf 10256777044239291965446) (lf 3293443) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8781505959783715651726) (lf 1179664) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 5973286983) (lf 66527500754985)))) (node (node (node (node (lf 4630585349) (lf 8255266859) (lf 4630585349) (lf 4630585349)) (node (lf 119307280507029) (lf 3260681) (lf 119307280507029) (lf 119307280507029)) (lf 62126769446953) (lf 1486230763086635018)) (node (node (lf 84122371432581) (lf 7584211053) (lf 84122371432581) (lf 84122371432581)) (node (lf 122606218043535) (lf 3375401) (lf 122606218043535) (lf 122606218043535)) (lf 16577454263) (lf 7584096333)) (node (node (lf 95117487743109) (lf 1153058410315284664) (lf 95117487743109) (lf 95117487743109)) (node (lf 10773348927599370608644) (lf 3293515) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 12953493677) (lf 1826971)) (node (node (lf 97316511015049) (lf 70927023743073) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816082665643) (lf 3457393) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744817) (lf 1153045214564942040))) (node (node (node (lf 1105927) (lf 62129722662989) (lf 1105927) (lf 1105927)) (node (lf 1270031589472165898) (lf 3440913) (lf 1270031589472165898) (lf 1270031589472165898)) (lf 132504104607917) (lf 7315628109)) (node (node (lf 2885787659) (lf 66528306045013) (lf 2885787659) (lf 2885787659)) (node (lf 35736342749201) (lf 3359023) (lf 35736342749201) (lf 35736342749201)) (lf 66524279119913) (lf 7852499029)) (node (node (lf 25839664226315) (lf 17114816699) (lf 25839664226315) (lf 25839664226315)) (node (lf 30239321546759) (lf 3424597) (lf 30239321546759) (lf 30239321546759)) (lf 1564735) (lf 12839366271999003951132)) (node (node (lf 29138736029701) (lf 141304358969585) (lf 29138736029701) (lf 29138736029701)) (node (lf 90673421184014633310388236) (lf 3375481) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 11953940565911115726917) (lf 7315693637))) (node (node (node (lf 11208351879) (lf 69826572574823) (lf 11208351879) (lf 11208351879)) (node (lf 10478164982626875817996) (lf 3408153) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1532087) (lf 5302181903)) (node (node (lf 11476885643) (lf 69827109511271) (lf 11476885643) (lf 11476885643)) (node (lf 88521357598865) (lf 3473717) (lf 88521357598865) (lf 88521357598865)) (lf 136901614280873) (lf 1777753)) (node (node (lf 81605370723237347941498886) (lf 2089087) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1384489) (lf 3408225) (lf 1384489) (lf 1384489)) (lf 69823216607263) (lf 69825498701903)) (node (node (lf 98966516703364) (lf 9482770506747171700928) (lf 98966516703364) (lf 98966516703364)) (node (lf 91277957943850287122169894) (lf 3391869) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630151012359) (lf 6912794663))) (node (node (node (lf 22541666164741) (lf 140203907735783) (lf 22541666164741) (lf 22541666164741)) (node (lf 52228882915351) (lf 3359007) (lf 52228882915351) (lf 52228882915351)) (lf 16443154597) (lf 1071978770998050958)) (node (node (lf 42334217707533) (lf 2039929) (lf 42334217707533) (lf 42334217707533)) (node (lf 7084274890716363292816) (lf 3178821) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8254873643) (lf 66526426767385)) (node (node (lf 113811198828687) (lf 141304358756543) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716705222793) (lf 3359079) (lf 101716705222793) (lf 101716705222793)) (lf 140200551768223) (lf 14966972575)) (node (node (lf 100066162573463) (lf 3391749) (lf 100066162573463) (lf 100066162573463)) (node (lf 26941189365801) (lf 1376296) (lf 26941189365801) (lf 26941189365801)) (lf 57729259970569) (lf 66527500738633))))) (node (node (node (node (node (lf 90117) (lf 62129453998121) (lf 90117) (lf 90117)) (node (lf 31337759301653) (lf 3490053) (lf 31337759301653) (lf 31337759301653)) (node (lf 26941189333009) (lf 1671244) (lf 26941189333009) (lf 26941189333009)) (lf 119310502125765)) (node (node (lf 40134926016521) (lf 132507191861423) (lf 40134926016521) (lf 40134926016521)) (node (lf 86440483642843358226989070) (lf 3522847) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 7986421815) (lf 7583948877)) (node (node (lf 80999653353768227677749252) (lf 66528306077785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29140078370853) (lf 3211591) (lf 29140078370853) (lf 29140078370853)) (lf 1532059) (lf 123709622395033)) (node (node (lf 1187857) (lf 9445881521099197104318) (lf 1187857) (lf 1187857)) (node (lf 828759099802157192) (lf 3309929) (lf 828759099802157192) (lf 828759099802157192)) (lf 9371810785588483047582) (lf 6510338137))) (node (node (node (lf 78582687194285503361908741) (lf 16040943787) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7969714099905612644488) (lf 3195149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132503030849709) (lf 113813212455051)) (node (node (lf 110512261111941) (lf 111225898279995991999184944) (lf 110512261111941) (lf 110512261111941)) (node (lf 8191210140627843104910) (lf 3522857) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1515577) (lf 7583899665)) (node (node (lf 95118293049477) (lf 69827377979499) (lf 95118293049477) (lf 95118293049477)) (node (lf 125905424130181) (lf 3211601) (lf 125905424130181) (lf 125905424130181)) (lf 16980123805) (lf 1810525)) (node (node (lf 97317584773257) (lf 70926889590849) (lf 97317584773257) (lf 97317584773257)) (node (lf 1053944579064430763) (lf 3195253) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 17248559281) (lf 843877))) (node (node (node (lf 2617368583) (lf 68726792429645) (lf 2617368583) (lf 2617368583)) (node (lf 10537361547) (lf 3195157) (lf 10537361547) (lf 10537361547)) (lf 132504104607889) (lf 121509793849541)) (node (node (lf 2885902347) (lf 68727329169461) (lf 2885902347) (lf 2885902347)) (node (lf 53328528777241) (lf 3522863) (lf 53328528777241) (lf 53328528777241)) (lf 66524279021593) (lf 6376071255)) (node (node (lf 25840603766799) (lf 68727732019293) (lf 25840603766799) (lf 25840603766799)) (node (lf 56628003266567) (lf 3178841) (lf 56628003266567) (lf 56628003266567)) (lf 35738356211743) (lf 16980353229)) (node (node (lf 46732801187861) (lf 141304358772929) (lf 46732801187861) (lf 46732801187861)) (node (lf 95119232770189) (lf 3506553) (lf 95119232770189) (lf 95119232770189)) (lf 125907840344261) (lf 16443547845))) (node (node (node (lf 7305658333200028598407) (lf 62129856700463) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 14832345243) (lf 3162395) (lf 14832345243) (lf 14832345243)) (lf 3557072917) (lf 100949364644899552838074382)) (node (node (lf 15944059559947) (lf 69826975162455) (lf 15944059559947) (lf 15944059559947)) (node (lf 123708011454623) (lf 3359035) (lf 123708011454623) (lf 123708011454623)) (lf 136901614182553) (lf 48934106505241)) (node (node (lf 96216999387271) (lf 69827243728959) (lf 96216999387271) (lf 96216999387271)) (node (lf 57728185999399) (lf 3539297) (lf 57728185999399) (lf 57728185999399)) (lf 106115691372703) (lf 69825364418591)) (node (node (lf 30238247673863) (lf 3187075) (lf 30238247673863) (lf 30238247673863)) (node (lf 105015240155279) (lf 3359103) (lf 105015240155279) (lf 105015240155279)) (lf 12027736550504854511622) (lf 16577781959)))) (node (node (node (node (lf 1138821) (lf 108807751456828358694338600) (lf 1138821) (lf 1138821)) (node (lf 48929945329673) (lf 3383707) (lf 48929945329673) (lf 48929945329673)) (node (lf 62125695688721) (lf 2031736) (lf 62125695688721) (lf 62125695688721)) (lf 118760746303684)) (node (node (lf 79791760605869319544422404) (lf 140203773452495) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 86441664369572614550765582) (lf 3260709) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 93696104730989123407757334) (lf 5302198289)) (node (node (lf 86321394720907) (lf 113643749955258445145505848) (lf 86321394720907) (lf 86321394720907)) (node (lf 55528894308389) (lf 3342663) (lf 55528894308389) (lf 55528894308389)) (lf 12550758555) (lf 136354006106264)) (node (node (lf 1140973577) (lf 70927023841401) (lf 1140973577) (lf 1140973577)) (node (lf 58827026571307) (lf 3309933) (lf 58827026571307) (lf 58827026571307)) (lf 11806492703664705568816) (lf 141302345490649))) (node (node (node (lf 13221568645) (lf 68727060930667) (lf 13221568645) (lf 13221568645)) (node (lf 7969822190145161560200) (lf 3326221) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106114751783057) (lf 13893197963)) (node (node (lf 110512261243017) (lf 140753663541424) (lf 110512261243017) (lf 110512261243017)) (node (lf 18144022470681) (lf 3309867) (lf 18144022470681) (lf 18144022470681)) (lf 31339772715033) (lf 12396716473472743178256)) (node (node (lf 6346382602072256233604) (lf 1702429936633856058) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 810742502202318980) (lf 3162451) (lf 810742502202318980) (lf 810742502202318980)) (lf 16979959965) (lf 68725987057741)) (node (node (lf 792721505079378060) (lf 70926621089889) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 24741897609229) (lf 3342709) (lf 24741897609229) (lf 24741897609229)) (lf 1613893) (lf 1925349))) (node (node (node (lf 4765048839) (lf 110016824881924623630630988) (lf 4765048839) (lf 4765048839)) (node (lf 1286173) (lf 3326229) (lf 1286173) (lf 1286173)) (lf 8855301943827363070096) (lf 120960038027460)) (node (node (lf 9597722763) (lf 139104933028069) (lf 9597722763) (lf 9597722763)) (node (lf 35736342700049) (lf 3227955) (lf 35736342700049) (lf 35736342700049)) (lf 101717107875993) (lf 6376054855)) (node (node (lf 43432789794827) (lf 14020102025499227619420) (lf 43432789794827) (lf 43432789794827)) (node (lf 96218610196615) (lf 3244381) (lf 96218610196615) (lf 96218610196615)) (lf 69823350956063) (lf 123709890863261)) (node (node (lf 10182981059645284720644) (lf 141304224686305) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 792728653582860428) (lf 3195259) (lf 792728653582860428) (lf 792728653582860428)) (lf 125357748953220) (lf 1892455))) (node (node (node (lf 40133315338247) (lf 69826438291503) (lf 40133315338247) (lf 40133315338247)) (node (lf 10537312397) (lf 3293467) (lf 10537312397) (lf 10537312397)) (lf 1515701) (lf 131405532717199)) (node (node (lf 42333143932939) (lf 13798705064517816729654) (lf 42333143932939) (lf 42333143932939)) (node (lf 106113677893777) (lf 3375425) (lf 106113677893777) (lf 106113677893777)) (lf 9150418326558640242840) (lf 53332287332377)) (node (node (lf 113811198713999) (lf 115457138711704186634747998) (lf 113811198713999) (lf 113811198713999)) (node (lf 89462576903014139050622984) (lf 3260771) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117023) (lf 15101321423)) (node (node (lf 47830836371463) (lf 3252619) (lf 47830836371463) (lf 47830836371463)) (node (lf 7010555477762724118670) (lf 3473791) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 126457260597382) (lf 66528037642343)))) (node (node (node (node (lf 872488965) (lf 7315742763) (lf 872488965) (lf 872488965)) (node (lf 84628054252200188107210772) (lf 3178761) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737416605713) (lf 118760746287240)) (node (node (lf 92919001325703) (lf 9372026984762366017710) (lf 92919001325703) (lf 92919001325703)) (node (lf 122608365609119) (lf 3260711) (lf 122608365609119) (lf 122608365609119)) (lf 16577405111) (lf 6510190665)) (node (node (lf 112710479093899) (lf 136905641107641) (lf 112710479093899) (lf 112710479093899)) (node (lf 55528894275589) (lf 3195211) (lf 55528894275589) (lf 55528894275589)) (lf 12550774941) (lf 1810587)) (node (node (lf 88520417992845) (lf 70927023808625) (lf 88520417992845) (lf 88520417992845)) (node (lf 58827026554891) (lf 3375473) (lf 58827026554891) (lf 58827026554891)) (lf 11806492703664302850080) (lf 123709890961569))) (node (node (node (lf 13221666949) (lf 68726792478765) (lf 13221666949) (lf 13221666949)) (node (lf 32437539397643) (lf 3326223) (lf 32437539397643) (lf 32437539397643)) (lf 97318390276241) (lf 6241755205)) (node (node (lf 1138699) (lf 68727597867109) (lf 1138699) (lf 1138699)) (node (lf 18144022437905) (lf 3457325) (lf 18144022437905) (lf 18144022437905)) (lf 35737953542169) (lf 5973385285)) (node (node (lf 7527046286980976582788) (lf 16980599019) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 30239724216359) (lf 3293523) (lf 30239724216359) (lf 30239724216359)) (lf 1135012671697289372) (lf 51132995575837)) (node (node (lf 15944596496389) (lf 141304359002361) (lf 15944596496389) (lf 15944596496389)) (node (lf 59926403915789) (lf 3252619) (lf 59926403915789) (lf 59926403915789)) (lf 46734143692805) (lf 7852597349))) (node (node (node (lf 11208302727) (lf 69826572574827) (lf 11208302727) (lf 11208302727)) (node (lf 10477894764999764770828) (lf 3293463) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 168229171806260) (lf 120960037978252)) (node (node (lf 10403045515) (lf 136355885383860) (lf 10403045515) (lf 10403045515)) (node (lf 88521357631641) (lf 3375413) (lf 88521357631641) (lf 88521357631641)) (lf 106115288703129) (lf 5839052823)) (node (node (lf 43433863536647) (lf 16980599029) (lf 43433863536647) (lf 43433863536647)) (node (lf 1035923583082487942) (lf 3293535) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 34638307647519) (lf 53332690001999)) (node (node (lf 99516071190661) (lf 141303956250817) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026049810447) (lf 3309947) (lf 61026049810447) (lf 61026049810447)) (lf 56630151028807) (lf 7047274535))) (node (node (node (lf 13745036271621) (lf 140203907735787) (lf 13745036271621) (lf 13745036271621)) (node (lf 52229017165851) (lf 3440925) (lf 52229017165851) (lf 52229017165851)) (lf 1482917) (lf 1071978770998051014)) (node (node (lf 42332338626565) (lf 140204310323383) (lf 42332338626565) (lf 42332338626565)) (node (lf 123705863905425) (lf 3506497) (lf 123705863905425) (lf 123705863905425)) (lf 4228341787) (lf 66526963769417)) (node (node (lf 96217938911367) (lf 115457138711701987074490430) (lf 96217938911367) (lf 96217938911367)) (node (lf 89464347826477860678565896) (lf 3424613) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015642808479) (lf 123710025097375)) (node (node (lf 87421443301511) (lf 3318163) (lf 87421443301511) (lf 87421443301511)) (node (lf 8781505959783715618958) (lf 1245208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 4899528713) (lf 57731273269289)))) (node (node (node (node (lf 1409392645) (lf 7181262891) (lf 1409392645) (lf 1409392645)) (node (lf 119307280507017) (lf 3326217) (lf 119307280507017) (lf 119307280507017)) (lf 62126769446929) (lf 1486246156249423882)) (node (node (lf 92918464454789) (lf 7584211049) (lf 92918464454789) (lf 92918464454789)) (node (lf 122608365592727) (lf 3408169) (lf 122608365592727) (lf 122608365592727)) (lf 12282290327) (lf 6510190609)) (node (node (lf 112709673787525) (lf 1121531563521802424) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517413531813) (lf 3342667) (lf 99517413531813) (lf 99517413531813)) (lf 12953493661) (lf 2056395)) (node (node (lf 97317584773263) (lf 70927023743041) (lf 97317584773263) (lf 97317584773263)) (node (lf 96218878664843) (lf 3482023) (lf 96218878664843) (lf 96218878664843)) (lf 141300197744801) (lf 1013431976714764448))) (node (node (node (lf 1543577607) (lf 62129722662957) (lf 1543577607) (lf 1543577607)) (node (lf 1270046982634954762) (lf 3457297) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 132503030833297) (lf 6241755149)) (node (node (lf 5033271307) (lf 66528306044981) (lf 5033271307) (lf 5033271307)) (node (lf 53328528793617) (lf 3408175) (lf 53328528793617) (lf 53328528793617)) (lf 66524279119897) (lf 6241820693)) (node (node (lf 43431850270731) (lf 1144052860663447738) (lf 43431850270731) (lf 43431850270731)) (node (lf 56628540153895) (lf 3490133) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244527) (lf 12839492372788570325020)) (node (node (lf 46730922074117) (lf 141304358969569) (lf 46730922074117) (lf 46730922074117)) (node (lf 11068532859376786292748) (lf 3408249) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 11953868503918762827780) (lf 7315693605))) (node (node (node (lf 13355835527) (lf 62129856897103) (lf 13355835527) (lf 13355835527)) (node (lf 10478164982626875768844) (lf 3424537) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12483739828) (lf 7449862223)) (node (node (lf 13624369291) (lf 69827109511255) (lf 13624369291) (lf 13624369291)) (node (lf 106113677910169) (lf 3522869) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280857) (lf 53332287348809)) (node (node (lf 87420906365067) (lf 70927023726687) (lf 87420906365067) (lf 87420906365067)) (node (lf 31338833174565) (lf 3440993) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405487) (lf 53332689936415)) (node (node (lf 1237015) (lf 9482770506747171569856) (lf 1237015) (lf 1237015)) (node (lf 91277957880799342247591950) (lf 3416479) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 12027736550504854519879) (lf 108203214782563847118569510))) (node (node (node (lf 40133852209157) (lf 132507192058063) (lf 40133852209157) (lf 40133852209157)) (node (lf 34636696870927) (lf 3408159) (lf 34636696870927) (lf 34636696870927)) (lf 16443154581) (lf 1071978770998018190)) (node (node (lf 24740957888517) (lf 66528440393833) (lf 24740957888517) (lf 24740957888517)) (node (lf 8265006124671624773784) (lf 3227973) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8254873627) (lf 103972048137830297584173128)) (node (node (lf 6420178585566483398790) (lf 140204578889967) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 828759099802173604) (lf 3424615) (lf 828759099802173604) (lf 828759099802173604)) (lf 7084410014100092207262) (lf 17114587295)) (node (node (lf 100065759912070) (lf 3416479) (lf 100065759912070) (lf 100065759912070)) (node (lf 35737416622125) (lf 1409068) (lf 35737416622125) (lf 35737416622125)) (lf 7047159881) (lf 66527500738601))))) (node (node (node (node (node (lf 90119) (lf 66527500509225) (lf 90119) (lf 90119)) (node (lf 48929945346069) (lf 3514795) (lf 48929945346069) (lf 48929945346069)) (node (lf 62125695688745) (lf 1687630) (lf 62125695688745) (lf 62125695688745)) (lf 110514274869385)) (node (node (lf 40134926082057) (lf 140203773485263) (lf 40134926082057) (lf 40134926082057)) (node (lf 86441664234464075638292494) (lf 3178789) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 3691307031) (lf 5302231057)) (node (node (lf 81000833945388945089052676) (lf 113643749955258445950943320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741763391493) (lf 3227975) (lf 24741763391493) (lf 24741763391493)) (lf 2056379) (lf 136904298930329)) (node (node (lf 9346855575561) (lf 9445881518900173848766) (lf 9346855575561) (lf 9346855575561)) (node (lf 1400875) (lf 3391851) (lf 1400875) (lf 1400875)) (lf 9371806279240076607646) (lf 6510321753))) (node (node (node (lf 9463472261) (lf 16846250155) (lf 9463472261) (lf 9463472261)) (node (lf 7969822190145161576596) (lf 3244301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751783081) (lf 15772262603)) (node (node (lf 92919001391241) (lf 141303419363505) (lf 92919001391241) (lf 92919001391241)) (node (lf 8191210140627843072142) (lf 3195179) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35737953558569) (lf 7584096273)) (node (node (lf 112710479093893) (lf 69827377979451) (lf 112710479093893) (lf 112710479093893)) (node (lf 125906229502117) (lf 3244369) (lf 125906229502117) (lf 125906229502117)) (lf 12148121757) (lf 53332555767885)) (node (node (lf 6493974569610265067656) (lf 70926889525345) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1053944578930204810) (lf 3228021) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 17248559265) (lf 876647))) (node (node (node (lf 4764852231) (lf 68726792429613) (lf 4764852231) (lf 4764852231)) (node (lf 102815008776331) (lf 3227925) (lf 102815008776331) (lf 102815008776331)) (lf 7084346957107568115856) (lf 112713566560397)) (node (node (lf 5033385995) (lf 64328208916533) (lf 5033385995) (lf 5033385995)) (node (lf 35736342732817) (lf 3211569) (lf 35736342732817) (lf 35736342732817)) (lf 106115288719529) (lf 5973401671)) (node (node (lf 43432789811215) (lf 68727329366109) (lf 43432789811215) (lf 43432789811215)) (node (lf 10847144912192706764806) (lf 3211609) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823350956087) (lf 14832738461)) (node (node (lf 46732801122309) (lf 141304224751857) (lf 46732801122309) (lf 46732801122309)) (node (lf 11611234445) (lf 3539321) (lf 11611234445) (lf 11611234445)) (lf 112713432342661) (lf 16443547813))) (node (node (node (lf 1122313) (lf 69826438324271) (lf 1122313) (lf 1122313)) (node (lf 10805813397) (lf 3195163) (lf 10805813397) (lf 10805813397)) (lf 7852171301) (lf 131405532717255)) (node (node (lf 24740152582155) (lf 69826975162423) (lf 24740152582155) (lf 24740152582155)) (node (lf 88521223381137) (lf 3391803) (lf 88521223381137) (lf 88521223381137)) (lf 7084382990303170461848) (lf 66526426882073)) (node (node (lf 113809185431687) (lf 69827243663455) (lf 113809185431687) (lf 113809185431687)) (node (lf 57727112241161) (lf 3162467) (lf 57727112241161) (lf 57727112241161)) (lf 140200686117047) (lf 69825364353055)) (node (node (lf 47830433718279) (lf 3195139) (lf 47830433718279) (lf 47830433718279)) (node (lf 131404458762415) (lf 3383707) (lf 131404458762415) (lf 131404458762415)) (lf 127007486189767) (lf 16577781927)))) (node (node (node (node (lf 1138823) (lf 1925227) (lf 1138823) (lf 1138823)) (node (lf 48932092846101) (lf 3424519) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737416605737) (lf 2064508) (lf 35737416605737) (lf 35737416605737)) (lf 110514207752328)) (node (node (lf 84122371432583) (lf 140203773452463) (lf 84122371432583) (lf 84122371432583)) (node (lf 105014166282391) (lf 3309861) (lf 105014166282391) (lf 105014166282391)) (lf 12819308727) (lf 7584096335)) (node (node (lf 95117487743115) (lf 113643749955257345633878072) (lf 95117487743115) (lf 95117487743115)) (node (lf 55528088969221) (lf 3424585) (lf 55528088969221) (lf 55528088969221)) (lf 12953542829) (lf 1827037)) (node (node (lf 1140957193) (lf 70927023841393) (lf 1140957193) (lf 1140957193)) (node (lf 58827831877675) (lf 3260783) (lf 58827831877675) (lf 58827831877675)) (lf 11806492703664705568800) (lf 123710025179297))) (node (node (node (lf 10000375941) (lf 62129722712141) (lf 10000375941) (lf 10000375941)) (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (lf 132504104607919) (lf 129206509461643)) (node (node (lf 6198790635083801870468) (lf 140753663541424) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 18144022470673) (lf 3326251) (lf 18144022470673) (lf 18144022470673)) (lf 66524279136297) (lf 712789)) (node (node (lf 7527046280383705464964) (lf 140204713140459) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1026919682362613892) (lf 3195219) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 864793395117523100) (lf 53332555702301)) (node (node (lf 792721505079378056) (lf 70926621089857) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 59926403964965) (lf 3162487) (lf 59926403964965) (lf 59926403964965)) (lf 55530505183301) (lf 15705358564))) (node (node (node (lf 79187223900077411688054791) (lf 110016382146554406048989228) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15944730714125) (lf 3211543) (lf 15944730714125) (lf 15944730714125)) (lf 450613) (lf 990904631520952460)) (node (node (lf 10403029131) (lf 139104933028021) (lf 10403029131) (lf 10403029131)) (node (lf 53328528744465) (lf 3277107) (lf 53328528744465) (lf 53328528744465)) (lf 136901614297257) (lf 7986733143)) (node (node (lf 43433863536651) (lf 14020102025499227553884) (lf 43433863536651) (lf 43433863536651)) (node (lf 127005338443943) (lf 3277149) (lf 127005338443943) (lf 127005338443943)) (lf 34638576082975) (lf 139103322218653)) (node (node (lf 10182981059645553156100) (lf 141304224686273) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1433647) (lf 3219847) (lf 1433647) (lf 1433647)) (lf 125358017388676) (lf 7449944167))) (node (node (node (lf 22541666164743) (lf 61029808201775) (lf 22541666164743) (lf 22541666164743)) (node (lf 14832345237) (lf 3326235) (lf 14832345237) (lf 14832345237)) (lf 12416622757) (lf 131406606491847)) (node (node (lf 42334217674763) (lf 13798732086115580952630) (lf 42334217674763) (lf 42334217674763)) (node (lf 123705863938193) (lf 3408193) (lf 123705863938193) (lf 123705863938193)) (lf 9150449853405433495704) (lf 66526426865737)) (node (node (lf 96217938911371) (lf 115457138711704186634747966) (lf 96217938911371) (lf 96217938911371)) (node (lf 89464347826477860678582308) (lf 3309923) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911243935) (lf 17114603743)) (node (node (lf 47832447049751) (lf 3260675) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 3506559) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 126457663250566) (lf 62129454243881)))) (node (node (node (node (lf 1409359877) (lf 8255299691) (lf 1409359877) (lf 1409359877)) (node (lf 84628054252200188107210760) (lf 3211529) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 62126769446957) (lf 1663051)) (node (node (lf 110511187370119) (lf 9372022478413690945710) (lf 110511187370119) (lf 110511187370119)) (node (lf 87421577519247) (lf 3309863) (lf 87421577519247) (lf 87421577519247)) (lf 12819292327) (lf 7583932489)) (node (node (lf 112711552835723) (lf 141303956054201) (lf 112711552835723) (lf 112711552835723)) (node (lf 10773348923201055662084) (lf 3244363) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 16980074669) (lf 1827019)) (node (node (lf 97316511015053) (lf 70927023808609) (lf 97316511015053) (lf 97316511015053)) (node (lf 10994736881380184383498) (lf 3408241) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 17248559295) (lf 141302345474209))) (node (node (node (lf 13221798021) (lf 59930564993069) (lf 13221798021) (lf 13221798021)) (node (lf 32437673615371) (lf 3375377) (lf 32437673615371) (lf 32437673615371)) (lf 132503030833321) (lf 7315497029)) (node (node (lf 1006739467) (lf 68727597867093) (lf 1006739467) (lf 1006739467)) (node (lf 35736342749209) (lf 3506477) (lf 35736342749209) (lf 35736342749209)) (lf 66524816023605) (lf 7852466261)) (node (node (lf 1171471) (lf 16980598971) (lf 1171471) (lf 1171471)) (node (lf 25841275035655) (lf 3342675) (lf 25841275035655) (lf 25841275035655)) (lf 1135009372759752860) (lf 68725718556701)) (node (node (lf 29139004497941) (lf 141304359002353) (lf 29139004497941) (lf 29139004497941)) (node (lf 11068262641749675245580) (lf 3277175) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 55530505150469) (lf 7047258149))) (node (node (node (lf 13355786375) (lf 62129856929871) (lf 13355786375) (lf 13355786375)) (node (lf 85837127537679366701088780) (lf 3326231) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1499317) (lf 1695823)) (node (node (lf 11476787339) (lf 138554908639412) (lf 11476787339) (lf 11476787339)) (node (lf 88521357631633) (lf 3391797) (lf 88521357631633) (lf 88521357631633)) (lf 136902151184565) (lf 7986667543)) (node (node (lf 43433863667727) (lf 17249050845) (lf 43433863667727) (lf 43433863667727)) (node (lf 1035927981128999046) (lf 3318163) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823216672815) (lf 69825498701911)) (node (node (lf 98966516727957) (lf 141303956119745) (lf 98966516727957) (lf 98966516727957)) (node (lf 61027123585063) (lf 3342715) (lf 61027123585063) (lf 61027123585063)) (lf 56630687899719) (lf 7986864231))) (node (node (node (lf 22541129293829) (lf 132507192090831) (lf 22541129293829) (lf 22541129293829)) (node (lf 17044242358287) (lf 3473693) (lf 17044242358287) (lf 17044242358287)) (lf 1482901) (lf 999912930287337614)) (node (node (lf 24740957921293) (lf 136356019617974) (lf 24740957921293) (lf 24740957921293)) (node (lf 123708011454617) (lf 3522881) (lf 123708011454617) (lf 123708011454617)) (lf 8254906427) (lf 53332287234073)) (node (node (lf 113810124955783) (lf 141304358887647) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716168335525) (lf 3457381) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833775) (lf 140202833862815)) (node (node (lf 100615985504407) (lf 3326211) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959233624260750) (lf 1277980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 48933166964745) (lf 66528037642341)))) (node (node (node (node (lf 2483134469) (lf 109412288176133265261412394) (lf 2483134469) (lf 2483134469)) (node (lf 119309428007061) (lf 3391755) (lf 119309428007061) (lf 119309428007061)) (lf 91882494582086001678942224) (lf 1486246156383641610)) (node (node (lf 110510650499205) (lf 7584210993) (lf 110510650499205) (lf 110510650499205)) (node (lf 7010483411371519295630) (lf 3424553) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 16577388711) (lf 7583932433)) (node (node (lf 95118293082253) (lf 1153058410315055288) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119098552453) (lf 3391821) (lf 95119098552453) (lf 95119098552453)) (lf 16980123829) (lf 1663131)) (node (node (lf 88520417976457) (lf 70927023611969) (lf 88520417976457) (lf 88520417976457)) (node (lf 129204361732267) (lf 3506545) (lf 129204361732267) (lf 129204361732267)) (lf 12953526433) (lf 1153045214564941984))) (node (node (node (lf 2617319431) (lf 68727060930637) (lf 2617319431) (lf 2617319431)) (node (lf 1270046982769172490) (lf 3490065) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 106114751733905) (lf 7315496973)) (node (node (lf 1812062219) (lf 66528305913909) (lf 1812062219) (lf 1812062219)) (node (lf 53330676293663) (lf 3440943) (lf 53330676293663) (lf 53330676293663)) (lf 35737953443865) (lf 7852433477)) (node (node (lf 17043571204103) (lf 2072701) (lf 17043571204103) (lf 17043571204103)) (node (lf 56627600613383) (lf 3359063) (lf 56627600613383) (lf 56627600613383)) (lf 35738356244511) (lf 15101305037)) (node (node (lf 46732801155093) (lf 141304358969537) (lf 46732801155093) (lf 46732801155093)) (node (lf 11068532859376786243596) (lf 3424633) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 11953940561512800755716) (lf 7852564549))) (node (node (node (lf 11208417415) (lf 62129856897071) (lf 11208417415) (lf 11208417415)) (node (lf 86322065875085) (lf 3473689) (lf 86322065875085) (lf 86322065875085)) (lf 1482805) (lf 6375989263)) (node (node (lf 13624500363) (lf 69827109511223) (lf 13624500363) (lf 13624500363)) (node (lf 123705863954585) (lf 3359031) (lf 123705863954585) (lf 123705863954585)) (lf 106115288604825) (lf 66526963769431)) (node (node (lf 96216999387275) (lf 70927023726655) (lf 96216999387275) (lf 96216999387275)) (node (lf 22542605918217) (lf 3473761) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405471) (lf 69825498701855)) (node (node (lf 17044108140551) (lf 9482770506746634698944) (lf 17044108140551) (lf 17044108140551)) (node (lf 91277957943850287122169870) (lf 3441021) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12027664488512367419398) (lf 16577847527))) (node (node (node (lf 40134925950981) (lf 132507192058031) (lf 40134925950981) (lf 40134925950981)) (node (lf 52228882915343) (lf 3440927) (lf 52228882915343) (lf 52228882915343)) (lf 1499191) (lf 8781650092016033906830)) (node (node (lf 42333143932933) (lf 66528440393817) (lf 42333143932933) (lf 42333143932933)) (node (lf 8265006124671624773776) (lf 3260741) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11585104751532957843482) (lf 103971162662587912732344344)) (node (node (lf 7600842271574581174410) (lf 9445881521099734106334) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 792726454291169416) (lf 3539303) (lf 792726454291169416) (lf 792726454291169416)) (lf 9371810785588751548590) (lf 140202699514015)) (node (node (lf 100066162565254) (lf 3424517) (lf 100066162565254) (lf 100066162565254)) (node (lf 26941189365777) (lf 1425454) (lf 26941189365777) (lf 26941189365777)) (lf 5973286921) (lf 57731139051561))))) (node (node (node (node (node (lf 141837671120900) (lf 108807751488355205487820872) (lf 141837671120900) (lf 141837671120900)) (node (lf 31337759301641) (lf 3547567) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737416622097) (lf 1835104) (lf 35737416622097) (lf 35737416622097)) (lf 119310502125705)) (node (node (lf 79791760533807327459983364) (lf 140203773485231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 86441664369572614550798358) (lf 3195173) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7986405415) (lf 6510207049)) (node (node (lf 81000834017446539126980612) (lf 113643749955258445950943288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55528357437477) (lf 3260743) (lf 55528357437477) (lf 55528357437477)) (lf 12819325099) (lf 136903761928345)) (node (node (lf 26939175854093) (lf 9408965512754617893054) (lf 26939175854093) (lf 26939175854093)) (node (lf 32438747504683) (lf 3457387) (lf 32438747504683) (lf 32438747504683)) (lf 1581121) (lf 106390194929471084095537184))) (node (node (node (lf 10000343173) (lf 15772246187) (lf 10000343173) (lf 10000343173)) (node (lf 7969822186296669536392) (lf 3260685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 97318524493969) (lf 13758980235)) (node (node (lf 110511187435657) (lf 17181843694) (lf 110511187435657) (lf 110511187435657)) (node (lf 8191210140077751713934) (lf 3244331) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35737953558553) (lf 12396716473472877428808)) (node (node (lf 112711552835717) (lf 68727732002875) (lf 112711552835717) (lf 112711552835717)) (node (lf 125905692565637) (lf 3260753) (lf 125905692565637) (lf 125905692565637)) (lf 16980025517) (lf 68725987057749)) (node (node (lf 720655664502898824) (lf 70926889525313) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1053944579064422538) (lf 3277173) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 106115288670369) (lf 194620672491620))) (node (node (node (lf 2617434119) (lf 59930162339885) (lf 2617434119) (lf 2617434119)) (node (lf 10671579275) (lf 3277077) (lf 10671579275) (lf 10671579275)) (lf 8855301943827497320616) (lf 121509793849485)) (node (node (lf 5033517067) (lf 13724918087123332661300) (lf 5033517067) (lf 5033517067)) (node (lf 53328528777233) (lf 3162419) (lf 53328528777233) (lf 53328528777233)) (lf 106115288719513) (lf 7986683991)) (node (node (lf 43433863553039) (lf 114852675792889672658419804) (lf 43433863553039) (lf 43433863553039)) (node (lf 10847144912193109417990) (lf 3293529) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738356146207) (lf 16980353181)) (node (node (lf 10182836931263069331460) (lf 141304224751841) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11879686285) (lf 3162491) (lf 11879686285) (lf 11879686285)) (lf 125907571875973) (lf 15369543845))) (node (node (node (lf 13745036271623) (lf 61030076637231) (lf 13745036271623) (lf 13745036271623)) (node (lf 10805813389) (lf 3244315) (lf 10805813389) (lf 10805813389)) (lf 7852171285) (lf 113813078204559)) (node (node (lf 42332338626571) (lf 69826975031351) (lf 42332338626571) (lf 42332338626571)) (node (lf 106113677893785) (lf 3506491) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433594024) (lf 53332287332425)) (node (node (lf 96217938927759) (lf 69827243532351) (lf 96217938927759) (lf 96217938927759)) (node (lf 57727112224777) (lf 3195235) (lf 57727112224777) (lf 57727112224777)) (lf 106115691307167) (lf 12913288357932668993614)) (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (node (lf 96218744414351) (lf 3408255) (lf 96218744414351) (lf 96218744414351)) (lf 113812943986823) (lf 15503777959)))) (node (node (node (node (lf 9262121092) (lf 8255283307) (lf 9262121092) (lf 9262121092)) (node (lf 84626873552489231146975240) (lf 3457287) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 26941055115281) (lf 2080894) (lf 26941055115281) (lf 26941055115281)) (lf 972888033719779464)) (node (node (lf 92918464454791) (lf 131407143362735) (lf 92918464454791) (lf 92918464454791)) (node (lf 122606352326807) (lf 3326245) (lf 122606352326807) (lf 122606352326807)) (lf 12416639143) (lf 6510206993)) (node (node (lf 112709673787531) (lf 136905775554777) (lf 112709673787531) (lf 112709673787531)) (node (lf 55528894341157) (lf 3457353) (lf 55528894341157) (lf 55528894341157)) (lf 12953542813) (lf 1810635)) (node (node (lf 3288473613) (lf 70927023841377) (lf 3288473613) (lf 3288473613)) (node (lf 32438747488267) (lf 3285391) (lf 32438747488267) (lf 32438747488267)) (lf 11806492703664705503264) (lf 141302345490593))) (node (node (node (lf 11074117765) (lf 62129722712109) (lf 11074117765) (lf 11074117765)) (node (lf 17044376608779) (lf 3260687) (lf 17044376608779) (lf 17044376608779)) (lf 132503030849681) (lf 1679437)) (node (node (lf 7379382255801213173892) (lf 17181843632) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35736342749213) (lf 3391789) (lf 35736342749213) (lf 35736342749213)) (lf 66524279136281) (lf 22683500628)) (node (node (lf 7527046286980976582794) (lf 17114833147) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1026919682631049348) (lf 3227987) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1135012671697354924) (lf 68725987057693)) (node (node (lf 792721505079361672) (lf 70926620958785) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 59926403964941) (lf 3211639) (lf 59926403964941) (lf 59926403964941)) (lf 42336097181701) (lf 1876069))) (node (node (node (lf 9597689991) (lf 110016824868412175078228012) (lf 9597689991) (lf 9597689991)) (node (lf 51129237069845) (lf 3227927) (lf 51129237069845) (lf 51129237069845)) (lf 483381) (lf 112713499443340)) (node (node (lf 11476770955) (lf 139104664461493) (lf 11476770955) (lf 11476770955)) (node (lf 53330676293657) (lf 3309875) (lf 53330676293657) (lf 53330676293657)) (lf 136901614297241) (lf 6376054807)) (node (node (lf 25840603750407) (lf 14020102025498824900700) (lf 25840603750407) (lf 25840603750407)) (node (lf 100616656707719) (lf 3211615) (lf 100616656707719) (lf 100616656707719)) (lf 69823216705583) (lf 139103053652125)) (node (node (lf 86321931657349) (lf 141304224555201) (lf 86321931657349) (lf 86321931657349)) (node (lf 25841409253391) (lf 3244411) (lf 25841409253391) (lf 25841409253391)) (lf 1630279) (lf 7986815079))) (node (node (node (lf 40133852209159) (lf 69826438094895) (lf 40133852209159) (lf 40133852209159)) (node (lf 8117288054694580748428) (lf 3375389) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12416622741) (lf 122609439662223)) (node (node (lf 15944059559941) (lf 140204444672231) (lf 15944059559941) (lf 15944059559941)) (node (lf 123708011454621) (lf 3440961) (lf 123708011454621) (lf 123708011454621)) (lf 9150449853405299277976) (lf 48933972287513)) (node (node (lf 113810124955787) (lf 115457138711704186634616894) (lf 113810124955787) (lf 113810124955787)) (node (lf 89464347790445215167578120) (lf 3342691) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866543) (lf 15101321375)) (node (node (lf 10256777044238889312262) (lf 3285391) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8781442908838841073806) (lf 3539327) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1646665) (lf 66527500755017)))) (node (node (node (node (lf 2483101701) (lf 7449960491) (lf 2483101701) (lf 2483101701)) (node (lf 84628054252200188107194376) (lf 3227913) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737416572945) (lf 1486246156383649867)) (node (node (lf 110512261111943) (lf 1974385) (lf 110512261111943) (lf 110512261111943)) (node (lf 105014031999119) (lf 3326247) (lf 105014031999119) (lf 105014031999119)) (lf 12819292311) (lf 5167980561)) (node (node (lf 86321394720901) (lf 1153058410315284696) (lf 86321394720901) (lf 86321394720901)) (node (lf 10773348927599102173188) (lf 3260747) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 16980074653) (lf 2056415)) (node (node (lf 88520417992841) (lf 70927023808577) (lf 88520417992841) (lf 88520417992841)) (node (lf 10994736881380318601226) (lf 3441009) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 106115691323553) (lf 141302345441441))) (node (node (node (lf 7231862348606289805445) (lf 68727060930661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10404224882845128286218) (lf 3408145) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 106114751766673) (lf 5167947789)) (node (node (lf 1812045835) (lf 68727597867061) (lf 1812045835) (lf 1812045835)) (node (lf 53328528793625) (lf 3522861) (lf 53328528793625) (lf 53328528793625)) (lf 31339638497305) (lf 5973385237)) (node (node (lf 17043571204107) (lf 17114816747) (lf 17043571204107) (lf 17043571204107)) (node (lf 56628003282983) (lf 3391829) (lf 56628003282983) (lf 56628003282983)) (lf 1135012671294636188) (lf 68725718491165)) (node (node (lf 46731190542357) (lf 141304359002337) (lf 46731190542357) (lf 46731190542357)) (node (lf 11068532859376786292772) (lf 3309943) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 55531042021381) (lf 7852630117))) (node (node (node (lf 10134610055) (lf 62129856929839) (lf 10134610055) (lf 10134610055)) (node (lf 10478164982626875818004) (lf 3375385) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1532085) (lf 6375989319)) (node (node (lf 13624270987) (lf 2023543) (lf 13624270987) (lf 13624270987)) (node (lf 123705863954589) (lf 3424565) (lf 123705863954589) (lf 123705863954589)) (lf 101716973658265) (lf 103367511432038939215052822)) (node (node (lf 81605370651179753903570950) (lf 1153060609606975708) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1035927981531652230) (lf 3375457) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823216672799) (lf 53332690001951)) (node (node (lf 98966248267908) (lf 141303419248833) (lf 98966248267908) (lf 98966248267908)) (node (lf 91276186993368266130636814) (lf 3375485) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 47833655336967) (lf 7986798631))) (node (node (node (lf 40133315338245) (lf 132507192090799) (lf 40133315338245) (lf 40133315338245)) (node (lf 34636696870935) (lf 3490077) (lf 34636696870935) (lf 34636696870935)) (lf 2007221) (lf 1071970524325265550)) (node (node (lf 42333143965709) (lf 139654554501302) (lf 42333143965709) (lf 42333143965709)) (node (lf 123708011454609) (lf 3547567) (lf 123708011454609) (lf 123708011454609)) (lf 3959775259) (lf 66526963769369)) (node (node (lf 113811198697607) (lf 141304358887615) (lf 113811198697607) (lf 113811198697607)) (node (lf 92919941079177) (lf 3539301) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833759) (lf 17114587343)) (node (node (lf 100615582834823) (lf 3350935) (lf 100615582834823) (lf 100615582834823)) (node (lf 1450033) (lf 1294366) (lf 1450033) (lf 1450033)) (lf 57729259986953) (lf 62129454227497)))) (node (node (node (node (lf 2483200005) (lf 16846282987) (lf 2483200005) (lf 2483200005)) (node (lf 119309428072601) (lf 3490059) (lf 119309428072601) (lf 119309428072601)) (lf 97318524526761) (lf 13893214411)) (node (node (lf 92919001325701) (lf 7584194665) (lf 92919001325701) (lf 92919001325701)) (node (lf 8191075032088930599054) (lf 3457321) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 16577388695) (lf 7584096329)) (node (node (lf 112710479126669) (lf 1153058410180837560) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905692598437) (lf 3359055) (lf 125905692598437) (lf 125905692598437)) (lf 12953428125) (lf 2056347)) (node (node (lf 97316510998665) (lf 70926889590897) (lf 97316510998665) (lf 97316510998665)) (node (lf 102815948431499) (lf 3539313) (lf 102815948431499) (lf 102815948431499)) (lf 17248559289) (lf 1153045214564909216))) (node (node (node (lf 4764803079) (lf 68727060930605) (lf 4764803079) (lf 4764803079)) (node (lf 87421711769739) (lf 3522833) (lf 87421711769739) (lf 87421711769739)) (lf 132504104607913) (lf 59928551661581)) (node (node (lf 2885804043) (lf 68727329300565) (lf 2885804043) (lf 2885804043)) (node (lf 18143888220177) (lf 3457327) (lf 18143888220177) (lf 18143888220177)) (lf 66524816023593) (lf 7852433429)) (node (node (lf 25839664226311) (lf 68727732084845) (lf 25839664226311) (lf 25839664226311)) (node (lf 30239724199943) (lf 3424599) (lf 30239724199943) (lf 30239724199943)) (lf 69823350956091) (lf 16980386013)) (node (node (lf 29139004465157) (lf 141304358904033) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686315) (lf 3449251) (lf 11879686315) (lf 11879686315)) (lf 11953940565910847266820) (lf 7852564517))) (node (node (node (lf 13355901063) (lf 69826572574799) (lf 13355901063) (lf 13355901063)) (node (lf 10537361557) (lf 3490073) (lf 10537361557) (lf 10537361557)) (lf 3825639461) (lf 7449731087)) (node (node (lf 7453250302387237781643) (lf 66528440279095) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106113677910161) (lf 3424567) (lf 106113677910161) (lf 106113677910161)) (lf 136902151184553) (lf 53332287348761)) (node (node (lf 113809185431691) (lf 69827243729007) (lf 113809185431691) (lf 113809185431691)) (node (lf 57727112241189) (lf 3490145) (lf 57727112241189) (lf 57727112241189)) (lf 140200686117051) (lf 69825364418639)) (node (node (lf 30238650343447) (lf 9482770504547611443392) (lf 30238650343447) (lf 30238650343447)) (node (lf 91277957943850287122137102) (lf 3473789) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 12027736546106405347334) (lf 16040911047))) (node (node (node (lf 22541666230281) (lf 140203907735759) (lf 22541666230281) (lf 22541666230281)) (node (lf 52231030431771) (lf 3473695) (lf 52231030431771) (lf 52231030431771)) (lf 4228325431) (lf 5302231113)) (node (node (lf 42334217674757) (lf 66528440295513) (lf 42334217674757) (lf 42334217674757)) (node (lf 8265006124671624741008) (lf 3293509) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1564859) (lf 103972048106303450790821912)) (node (node (lf 7600842271574581174406) (lf 9445881521099734106302) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 828755251310133384) (lf 3178857) (lf 828755251310133384) (lf 828755251310133384)) (lf 9371810785588751548574) (lf 1843297)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 62125695688749) (lf 1572928) (lf 62125695688749) (lf 62125695688749)) (lf 7047028745) (lf 66528037642313))))))
set_option maxRecDepth 524288 in
private def p700286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x301443f8c089a3708b45fb870d1a353476292851308b5346e15082a302c207ea110cc07036203841268bf5045a322460689a917e209bc3918cc5016e006c5f98cb9020a040c667884904e2344436c822109e609fc11d878714c62d644f189fb14822f640e38d1988ce253a110c2211a2f1184233858d1a2733044a74d11844a08ac02881fc99df26e46054c81803602dc1268cc5036203845fa822d04de1c8c5ff8c89181a301c4d4853909fe116c22e852517f634546048d1117e233bc138857f0af6344c4dc8d0d1902302a68ac415107e163c57689fb17b225344a784fb195d344e0d880e1049a2fd411684ff08b614945fd845d0a7232246068bf104de1c8c66280b7003632e40828849044134460d880e1049a2fd411684ff08b614945fd847708ba14e46038bff191230344d48bf104de1c8c66280b7003633bc138857f0af61c343878745180621241108d0d1902302c48f8d0f0eb630140b588910cf1343e36c878716ae2d7c5058a0514f22bcc145858f026a0fdc0d54c8189821bdc2c68aef15e627fc5028a5b16be08543c380650eb632040d34d0d84f2342e10182051a131634683c78715e634165b08b5e844306c45f981c71482278c4f08a63000e08ec01c84fb03fa25341108bd9014a27ec5fc8aed081a163a681c4fb047534062c78cff973233f65cd8af099f7085467ccaef19ef2efc52d4cef836203841268bf5045a13fc22d852517f6117429c8c07191230344d48bf104de1c8c66280b700362fdc38687450472300c5318a671092278c4f58a21148227a466781cd000e07fc35f803903f6253c14f8bd902ce27ec5fe8aed07f6163a66acbd913f62bb45ac858d041a1e1a662c24d17ea08b40d880e1055209bc6628bff0a3e2fec66a8cef057603e4603874b180533be1268bf50362038411682a904de1d046774aa3940e2a8a67aca0717c133ce5f28be299e3249411d8a6713d62b2c5978453037a1aba677cbf119aa093407082a9198a2ffc05b801b180e0adc5f98cb9020a338e6038ced19c606ba676c44319d71a646044ce98db21bcc1158ce7814e3002672cbdb17b1338e053869318013376227823a99ab09345fa81b101c208b41548cc517fe146c287845b04de2fdc66b8bf30e82301c1668c0717e206c411682a901c209345fa826f198a2ffc28d850f08b62fdc2b18ce319ba124466a4ce397e20aa4070824d17ea33145ff851b0a1e116c5fb856319ca05846714ce597ee06c45fa822d04de1c341514ce3998a2ffc07082a90b462fc45fb815b02d2003c670cc0519bf1a1c0d7809d813a300266ec5630b52110c604870d045a0a8c0b4868d1809336e4c08c0e987b30f45ec4cd98ea21d6415181691809335e2b181f519ab1c341504cc5836203841268bf5045a0aa41378cc519a71d1c6064cd18132003a662c2a9049a02dc00d8cc5180e0b3c15e82d1199e32e65128cb913d6113c52281c6999f2fc45fb8c07127a161c0d880e1049a2fd4116826f016e006c0828103075233244f18a41038e117429784ff199b1c3415181690d023012665c90d12121f3c4764cc994c608e2663c96f12e21f544754cc5836203841268bf5045a0aa4661c74104dd33065ec8bdb15d932fe576858a997b123422d4cbb814a2fe23dbc94b129a1edc4634cb9944232de4f18cb594c608ea659c9ef144d32c64a6894f124a119c657c6bf195b08ec0e68cab94c632a65e48a40994f14e42a58bf702ce0a92652c5c50c25328e4d3858e9943124c2468980993f115c22c84e4993b269c39f8c0c99371dbc64cc73f0f39325e389879c992b1dc4448816b0cf5324e428885f19020fc2648c2f3045115d62b78574991724bc6454c238e9a0bb46114c8f8e021842646c7711122260a645c76d13053226294851708b5321e1108bf2926325f44c289310aeb15d422d4c85836606dc622c007188a1aba641c69d0d062fc4640c16b180931fe3b6879c98ab1a543418c01180a1dc44488c5498fb058c0ae800e98f704d40b582890eca301263cc45315922b2c4f389eb15222a9c63c83d907ba0d1414087d712e531e61ca87a510320d144b8828107bd31de1c7814907b931d603f8c7397f210d44574c718b12151c5fe842f18cd31be22088ae98db0c1c1b3835d0fb61e9a635c887111a1eb2634c7710e021e62633c8811159319620a89a70b25318e459890c98c329d4559cb9b1565317e30986110b8617143d685e9001d316e4a7890d18b62f6262ec5ed0ed61cfc3cc4c5b97b62eea2b4c56917f931665ed8b1c98af05ac0d44c558bce19ea629c8ab181131465b687a6989f0e1c1ee4c2d8e5e30b46128b2b17922e82626c7710f31312e3db87bf077931265468c47800e27cc4f84c459662310e5c789ec9883235c61fc97d181d134626284d108b530f65ed8b58987721e44564c3990ee2ff261bcbdb14e130d64408c0e899b1364266845a985f1ffc6174c33935a20044864c318c4a1942617c9ad121930b639486ae985726c420a859298530b845f8489d913222741dd4c278e021c146008bf3010a085a612c6b91191308e38089c70f413086086839b0795307e3108650983b127c47a4c1b898230540558bf298331064204834d97f20d345fe4c178c46003a60ac4a3097e0dfe1bf8bf89827170c3294c118d1a30140b4867a89072434482848311d9) (q (ReplayFast.packedGroup 6 0x6a40b58bfd07f62fec0818d1d144211f44f18d3d175a332a563cd4f199e006c05b824d198a2fc40708d5718122cac4dc83f70f0e2d7c5028af30b1a151c56349b99aae30241fb84c11372302a595c6df041a2cac6ac844d08ce31946074d5788321a345fc8d57180931962a58cf118c9356637b8c0b07ee26e64dc88ae9a9f093405b801b0e4e1cac0828a21144a278c4f58a63148a33726a6c3f718de2fe42008c6717f9352604282149a5721e46954d15849a2fd41348220958f2ff444088a891430fdc5f88cc5049a006c0708d490f0e2b1c5ac8b5f08ce27ec5028bd915e6253c2c688a10a96151c6048c0f1a2a2ff26a4c3f70eb609e413f8d4d180a16345fc8aef080227fc5fe8a5b02d6085403281a8958f02dc3c38b5f140a2bcc2c684f30a96150c2298c0f158e353c6a44d4d87ee1d743ad8c0f180a355c6a68c089aaf0fdc204869f17fa30040b580a903513556692823b1aa72cbc6a8cbb314cd353e34c8681181230146a6c9b91a9721fc4564d47898212f46058bf9138a31ba667ccc5049a02dc00d8d470b262bb44fd8bd9199e1b7c595844d089e119c4a7894b0c7a203c6788105125628845e3cbc9178d333e662859315e628145af824d016e006c3c3827f1a8a08ec6678a630c7a35264f18a2102092cae37581cd1482278c5958d249a8f129c259820d1a46351627d84f30b1e2bb457989fb140a2f645af894b0f0e1d5c69e4d43958e114a6a0cb2b165e34fe4f189eb1482299c66eccdd039934f623386bf1a62073269dca471a73310c0034d0b8eba152c2c78d0b1a6f2bcc1458a81940a2a0269ac54303d20a2a699c6b7039234c63578a4117922caa697c223092208aa696c87d10ee1eb2664c5930b1e11842798cc89a432f2453140ab81562fe211bc5930b1e129c25984f31a4208da693c9a90dd608342c98aed13f62f64693844f046e299c4f58b2f1a49349e0e68a411492278c4f98a63175208dc27d87b69a4b1b7c37586ae99fb32bc2c74ceb83b60852674c1cd09f61afc4a54ce3973628ea657ccfd147508861268221036203845fa822d04de349c34d8c069903281c57a4221849a2fd46038bf10442148c287851b181a116c6408989134a26844c78c091816303c22184c90aca16a2640c24d01c208845f88cc5016e006c6578c8099a701b419a821506e2333652e8a9f97362a7a657cbf5036208b428f8bfb0a4630341378723180e1d146018849199a167c6698c0b19c61bdc6758b5913f62f644a6894f09f622dc6574ce399a6302c0d88bf319d233ac5ac89fb17b225344a784fb116e3322666c1b117ea08b42918c0d0a3e2fec137874518062124388870d0a1e146c22d8723180e338c5f98d2d1a5e302c37b8ccd1a4a32845ac8c0f13f62f646584d2f9a5a13246664d2d981a1c8c24685650932303c3ae8cb117b227ec5ac87870db21bdc676c91d1815338e5fa81b1045a09bc3a28ce3180533ae3c3875d0d32303c4e08c0899a7274c6754ccd99da16a2656c9e316561aba640c0e1049a08845f880b7003632b408281b117ea08b4137850f0a36116c5fb8563199a301a110c1b101c209345fa822d04de301c110845508b232046694d2b90e61eb2692c7870ea234946754d298ea234946044ce197ca2ae2640cbff17e203841268cc5016e006c49e852f0752040c5108a25197232b44f189eb13c2298c5228007007232042a38bfd084206ac0b58ce118f93206640823a98cb31942c64c81935206c45fa822d04de1c8c22784fb039a1bac35f894b17b227ec5768b590b1e16343c383f7097a1d6c0d581af17f230140af809b8136003a61ec4f3047508865ff824d17ea301c6448d1d044211ac29784ff187a3202632caf519ea252a61ec1b101c209345fa822d19123474235852f09e2128c5fd8c0d17fe2fc41378723198a02dc00d8c3d03fe13a42728c651092349e3a28c0298cb26a4667854b0a86151c6078bfd084e31944fd8bd9129e119c691c23b1a43114c68dca6717662b2a632caed18ca302468ac9b918cd333e2c68d1715da27ec5ec8caf129d30f61268bf5036203841168d1d17f6322460689a904de1c8c66280b7003632e40828849199e09fc11d8a6313c629040e381c908ce1adc4a78c3d0f0d333e68b8cc9838e32de65b8a40990306c4070824d17ea08b46448c0d17e209bc05b8cad199e07fc68d422197fe32041104cad9442278c6644221849a2fd40d880e1045a34745fd8c07191230344d48bf104de1c8c66280b7003608840ff8d1b195a13cc2a1827f0e8a08ec6018a67109227ac5658b2f08a6119c0de894f0d5e2f6436f89fb16b21e1a687cb9b173132b60d88bf5045a09bc0ff8d1b1a3a2fec6038c89181a26a439187451806212468b8d151812343c66a8c0f1372302c260858d15da27ec5ec894d129e13ec45a8cac99ab26a4658875d19a9343e0d88bf5045a09bc3918c89181a301c4d48d1d17f607fc68d87451806212468b8d1518121c443868d0d1a4a343c5fa8d1d17f632246068d211a4611dc4684d258eba1d6c6078c0510fe260a691cbf5191230344d48d1d17f6212468b8d151812348448e88b108ee253c46a8bd90f5227ec47b8aed1306163c44083fb17f9348642489a9123e302c26086f70b1a2bb457989fb140a2f645af894d19621e1c4908c0f0ea21d6c34c89831a3f) (ReplayFast.packedGroup 6 0x71c20e8007027a335403386bb14461abc5ff81050efe33146a784b3039a29144f58b4b1aa718ec39c4d4f83c216345758aef141627fc53c8a5b051632de3618214838f33545ff81c7098232dc60541c792b233a45fb8ccb17fe0414662824d17ea02dc6a7853909e6150c2a38d2317fa11742338d4517b227ec576859307ee106c209841718122fec5fc81c71a39353e1268bf51a1609a46748bf719aa332c5ff8105198a02dc00d858d15da27ec5ec81c90b1a2bbc4ff8a5b1a66353613a81451a9a0852699c58d15de27fc52d8aed13f62f645758a0b14f20794106c6d9041a08de3a8879883cb085413c81e48393093405b801b00ce001c4f089e913c627ac5208a67046e08ea0e3cd330692124c0e381c89a9b301436c8c4c996f25646748bf719962ffc662824d016e32dc27985430a8e348c5fe846108ce35145ec89fb15da164c1fb8c67083630226a2c94b129e203c495823b1a832f4c69bcb5514d534ce440876d130932de1268bf51a1609a4665810501c232dc693cc030ca21c5468bc61f0f323014380868b1801345625384b31a4613ec1d882370d5a292c3db89f7175532de6658bff198a09345fa80b701f22fec68e847d1a2a302441e841b1a2e163c65b8d229a2b09345fa8ccb01f22fec68e88f119aa2ffc6628d0d0b1a2bb44fd8bd9020a1a14602887f0ee225f4490863d1299343625e8c729a1704141268bf5045a06c40708cc299d304141268bf5045a06c407082d719853356082824d17ea08b40d880e1199f2fcc1748cc2999704141268bf5045a06c40708bf105da330a664c4ff08b532f636c879e997311ac27f8cbc996f2bb427d89fb17b22532106c20d040a34dc2c642ff95d608865f28a78831f04d40aa81ab085e2ff2082c24d17ea063c291810482132ebc47541058442063c0848989020a301c60689a5131e302417f8c0e996b08ec638cd530d5d31965fc834917f90bfe3478c0510fe0bfa0c7c109020a301c1268bf501c22ffc4d4818e987b0cd41eb4ac7893e07ea562c9e9000d159620e80068abf157c2b2845a94db2734457423989e6118469141e5847207944f18a41046e348c2308215144f0774502c007047624c66a889e8821308840848bff020a24c460349b990ea21ec3d649318b42169435288ad915e302239dc50f0a36116a23fc23b078327dc536423983be08e414542ff8b4222b211cc47f042908de2278ce883cb278465a800709e6077409e828a82130414603824d17ea0384084818f981a1a6c3478c03180a1d3c5634109820a063c1108587020a060c08481ff05fe09c46038cc5049a02dc00d83c10e4e288c20e86af0472349400381e514c6019c11b89e315de29044ff81cd14b61cea1e0c2210b0e04140c1810903fe0bfc1388c07198a093405b801b046e2bb45778af313f627fc5028bd914b62d7c1e08787031a1a3c11c8a6314ca299c4f189e713d629045a789e9165e001c49886af0ed21afc4a58cf1094e078c10a49318d5a1b3c0e6873b88c208521e0c6f71a4d0426082818f02110ec627d8d3d12950726440857507d9071e1e0837a821309345fa822117e60b4c5fb801b016e32e40828c07198a33245758a0b14f20ec434d8189021207243ae81c6839333245798a0516be2bac5058a7907621e1c0e486c91a65071e6648aed13f62f6413f87831a8a08ec5318a6b13c627cc5208bd3038e119c68b894b106624aa0e4c78705161adc2798cb703910ec63938a23083a0724357800714821d5c09e81eb13c60a2c5318c3c820b08846038cc5049a2fd405b801b17e20b9417582d517e62ffc5fb83b1131226c44d4899d181230346078c89158a353449881051442278c4f0800703ba1cea498c6811143301443f88a68e7731bc5fc84bd00da085452d89ff15de31c220ec6bb13c234fc4f443b1849a2fd41108bf105aa2fdc1758bff05ca2fcc60380b700360ec420e863b0d76041439d8a27171e2d3220ec24d17ea0384603822117e20b945f982eb17fe0b545fb83b1181a14ac662893107ee355c60489b91142303c3ae878716be2814579841c9263038468a8c071262302434c868d175b300c595cc05158f187c3284931849a2fd468a8c0704422fc41728bf305d62ffc16a8bf7076230346628931181e1d742a58d0b0b1e2bac5798a0b140a2f8c5af87870db21bd437b8c011816271445388af10a210bc0d1897117fa184449081550fbe255c60288cb10ea1eb2498c24d17ea0ec46068c890a562fec2948bf1198a02dc00d89b518de2fe425e859315d62bb45778af3141627ec4ff8a0515722abc52d8bbd16be2b143c387510eb609e413e827f0eae301410a8d3d10fe01b400389e113d2278c4f58a2114ce041411d863d09ee0edc1b3835d121a0f5c6058bfd11e224c2562c9b50db21bdc60588f1123a245c24688cb12a634ac4bf4a238d76350220ecbfb082a30241fb89b9181e152c2c684c1083926e64da8d4c91431bdc20ecc0b138a22ba1d8cbf1198a093405b801b01c2353c6678d5718122cac4508c0f0eba152c66a87871a1a18f41d88b5716be04145058a051442288c53c8af313c6279c145858d13c22b1425e8007029e1072450c01b016e09346628bf11a9e333c0708d5718122cac1fb8bf512b226e44508c0b158e1d6c13c827f0eae30142c68aef13fe296c5de821500ca))) (q (ReplayFast.packedGroup 6 0x2ff213dc675180909de0468cd0849b0584007409b811e026a11cccf316ad08de1c280de841b26044c187dd183906160d581af02b63342082c1b101c208b41268bf5020a06141778cc283cb0fdc2158443087a2ff46048bf910c2061e40088a2830b04141268bf501c2332c0c38d0b0f2a0614606852b13962fec60480f91806194434881c98c3e30120c2c24d17ea06c41168187020a342c16b8bf719aa2ffc665823918161bec4c48cc5016e006c1068c0f0a9616340e48aeb15da2bbc50589fb13fe29e45ec8a5b030a353c50283b103ca1bc465a420d849a2fd40d8822d030e041468582d717ee33545ff8ccb0472302c37d8989198a02dc00d8959137e302420d859315da2bbc4fd89ff17b2296c10684f304ee150c69184671a8a107450280070dca08da106c18713122ffc0d8822d049a2fd40828ccb0472302c37d8d0b198a26fc604841b0b262bbc4ff8a5b030a2bb44fd8bd912b20b5c5fb8cd5016e006c0e48d4f140a0ec469e8d44830b09345fa81051a160b5c5fb8cd5036208b45ff8ccb030e08e460586fb1312331413a818504f60854372820c8df703842608cce88c334745fd4239830e26246658bff020a1dfc662824d17ea02dc00d88f9138e27444dd8c0d1812303c20d823905d20b5c5f98bf70a96163c5758aed15de072450589fb13fe29e45ec8a5b08c233d46a786a3140a0ec40f2823b0d6e1bec5318bc9168511860c3898917fe33141268bf5020a08e466589d11812106c4dd8c0f05ae2fdc2a5858f05d22fcc4e38c0d11f202dc00d8461144508e66658bff020a061c4e88c09083626ec60789c7181a2624662824d17ea02dc116801b0362038413787230e96300c07c883d17f632c468e8bd908fa27ec57685930472163a0e3c6851141061e522824d17ea041407081b1045a2ffc0e38cc305ae2fdc66a8ccb198a02dc00d82691656302c4d18997135a30346078c090a563224294818717f611f407c8c0318d2194c5ff8bfb0826303c0c1858915de27fc52d887f1aa6355a43fcaeb14162c7c55c86510c2a303c0ee8279000e27944f38a91115e331c45383590852214443f8bfd180a0f7c33187d906892cae1268bf501c206c41168105198609a46658b2b020a2ffc665824d17ea03840d8822d038e330c13489911692303a634c54717fa22044534b4998d2300c5a48650998f22bc45388810889307e60f8c0498d31a1434b8c68830f061413d81870b122bcc52f8d4c948b02dc1268cd517fe129c2598d2309e2130460581c717ea041407081b1045a330c6658269148a2cae606852b17f603e46934a4597fe130460582690946038449e89a7181234345fd852f01f211dc6018a45123d27ae6708a348acb0fdc20d88ac846f019c10a420d99962ffc66280b7003604f413a8185030e001c2c889ed15de27bc4ff8b3114b6085435b86ae838f342c6748bf719aa332c5ff8105198a09345fa80b70036038413481c7181e152c11b8c0b098216345758aef141627fc53c8a5b198e1594606852b17f603e4601820d04020a2c3b28b2a841b152c260858d15de27fc5de8a5b15d6282c5f18d4f1a7a0834486821503ba09e400389e913d6299c68b8d0312e1345e428889b1a2b229c6044565999633546748bf7049a2fd46858269046e302c5ff84c1038e303c2a58cc50b1a2bbc4ff8a5b0aca331e66280b7003604f413a8185000e08544f686e50de227bc4f1cb310d5d08de5ff8ce917ee071c607854b049a2fd4685826919aa332c0828cc5016e006c47c89e30b1a2bac5778a0b13fe29e452d8cf51a2a3034644847d198e02041008c0105161c0411b4cc78a96163457789ff14b62bac5058be31a9e083410a81dd04f2001c4f289e913ce27ac5d78a671a06331a68acccb19aa33a45fb81c7181e2ffc2a589e3198a163457789ff14b633d41268bf51a1609a42b2c105016e006c68a81c995da27ec5ec824d016e006c0338565039134566a78a051a6533d6662824d016e006c09e8275030a001c10a89e113d21adc69f49e391f22ffc6748bf7038e303c2a5824d17ea342c1348cd51996041466280b70036038425384b3040633d42958bfb082603e42c78c0315d6282c53c8be313c60a2c3a88799148b291432849e39a4613ec09e827d000e25bc4b889e113ca1f544f189e714822ebc0e686ad11d533d65ff8cd511f233a45fb81c7181e152c6658cc5049a02dc00d8c0d08c2288c2c7841b082630246868bfa9447080c2a58aeb15da282c4fd8a7917b20a2c68a8763140b1aec51186ae88c3332c5ff8cc5049a02dc00d813d030e001c2c7841d15ea33d468a41c7849a2fd4685826919d22fdc66a8ccb17fe041466280b70036071c606852b19122fec23e84131a2e13cc13b8d2308c2164c57789ff14b6355c0338a049aaf085436c876d0f31345e070801b016e0934662810517fe332c66a8ce917ee2fd46858269038e303464485290a562fec20980f91a2e300a634cc0118d2301268bc58f15de27fc5de8a5b08fa19443298b491816345c6a9c0811802170c49788d312ad345e26089591a9a353c69e820d1212085448681dd0f9e001c47689e5179a2eba5a4c76d1a2d2916380861f18021a2c60241c7820a1dfc12680b7038e1aec52284f30476298c4f18b491aa52d2e5e18a5f96c2297a522cce917ee332c05b801b049a) (q (ReplayFast.packedGroup 6 0x301a3b6cc0f0eda301a3c6c78d180d1de65fb877918091df66028c0f0efa2fda3bdcc0f0ef62fda4bcc979181d0a4e1498bf685330a645fb478f8f1e301a3bacc07181e1dd45fb4d0b980e342c5fb476f97ee1dbc60347a18f42301a3cdc79b180d1e663cc8c068f3f1e7c6034c2197fa2fc46108bfa915322a4604452f8b0e24f41d4852e93bb24f43bf8587112e25644ee49d9927a23e42c38959112e27624edc93d12b2161c3bf88f913b5326e5fb8c0d1936301a216cbfd17fe10b46044425884a2ffa215cbff17e210ac5fe42e397fe2fdc1718c06937b302c60789bd17fd27565ff8c0b13aa301a21fcbff181210fc5fc444398122fc42218bfe85ef2fc460382f717fd2226444888f0f590a761528719053904765f8811d17f5377e4a7894d116e24942294983977e2ef24bec983093225f23a7cc0d0e9e300a212cbf9084a2ff26eec08300fe3004381c70317e5376e380879e9bb30bd4381873f0f41187e3bb861f0cf1375e23181ca9bab1d2438182f50f41374e0a38d0c89ab1354264845a9ac7236c46c85e10d5e358c5814dd1916a22cc6ab4c99939632625a5c8b5036e1bc45a54dcf94e22f6c52c4b4b842e2d2c4864dcd8d5e364c598833d1a712b0e19b8335165519d63118674940f281c5614dcb8d7237260db825a9b8f152c6e2c1450eca0a2a6e1c6210ce937060c8825b00fe06c4111c22317e528f65b08a3c9b7f36e4483890509761bc45684dbd929a253c6ddc9251b7322d445b8ad09a8b032c6a24db78e7a1e726dac1af023609340d64ad195a2114a6d9c065070136c61c0837b00520cba6d7c3bb077a0e1c1c58303060e31a26d6c64b0c0a19da681c4bf0b21131e2638d0299cf1a6c3498ce717e1363629c85471b0f0a745fb450d9b0e143426844ef9b1a16a2276c4ef08aa13b26d5ca0714c136a626489809b4f08c41178c349b4b07846c44da39b26253214fc29f17ed0a861508bf69b43275c171879e9b3f262c6ac4ca999522c426cec54b0ae5366e18083729b3313c468d823d037e24c24fdc9fb045a29c412c40ab81562fca170c2e102b606aa6cbc1e10dca08526b4c8431ad1298e5318bf6982f351460b4d95926208f2052c2c1058a2fcc0528bf09b27248c6214d1b88a6346c11e478993461e226a8c7a7047a35445b44d918a9225c26c7c6af1ac62a426c6c5631301353635783951a9a2cba6c5ca4515dd36263578b31171e07744f680068ca704843294d859b0a361e2d485190abd361626389809b07268c25f85929b03194c6014d7f81a2003a1f9c3f317f935f64f080068163002c00680b09af732bc0c845739322163a2b6cbfd0ada15ca6bcc4cf09b6116a6a9c2b91aa528fe5038a3e9aef028c04b800e87df0fbc5fe4d758596101c2a48d70923f247c6054d7393ae27445ff84c1181535c637c8997042e33e42c843f587ea2ff268ec11d1a3935be19888d70941289e1458a27051124c649880069adb2ecc4f44d6b83be077461a4d699166253a6b0c8211151347621d8d6093df27bc68e4d5d9aba162a6b3c1f11acb1abc5268d63979a2cb2595c7a71656001a6b0c2ed0355357e4cb858d1abb28846ac4a978ea21d943cd82d717ed27de4fb8a969ab72b245e68a4c9ab325c44b989231aaf236c46c8c429aa7151c1444d4d97662a9a211c4231811352e1a3845315222f345644225844a08ac0288d45804a003a04fc093013e003a69fc22517e51dce16e87730f35310e35787a718862cc269dc9d1122d34ce3ba89829a63260c6074c1d9322164a3c4cbf10f123072693c8490779348e199855507bd34361c3854f07b930765fb8bff05c61dbc3ce47898f1234324c0c50d0a32116a3c4c78917ee2ffc1718c031812348c605873f181a262c607856b0e221c4c4c18981054221e460e4d238e021a5c6004d0d97ee2ffc1718d0d180533d628e851108b6134467a4d1d96d61e9a68bcb690f4d3436342879f1a171dcc6024d0389a6116a67ac5630b511fa619887e899d306ac0d7815b013533563ae854b0511292604a80a1001d27ce4f98a489157050c0a28c0517fa220c21188aa95a32b4435789f71669334644188aa999f2b3422943e9886a0fa260fcc17180921de21a839b10ee21f460f4c178ca619440158c16930b26146074ccb95d6163a61acc3508a514ae2958c0c98af109c62b4cc782d206a2126c15b049933164448bfc9987281c541441d883a0f7a4fac00713ee27d2658c1fb0539222e4458c0e93cf279c5814c6f8fc21eb22b9c57308b531a622987a7159a310e5c78b6a961f05a43bc8678883b107455c4a0194022c3a5c6c9ef17192d2616a8b48986b001c6218acc87e30fc45fe4c1f8f5a0c7c1e54b49847e09ba4bfc97f181d2cae4f88b5516d9288e60f8c02923b152c2a38a22844f1c1c48e8611044e127c2f381fc963f0b640b481a6961b0b640b381a494f331bc5fc4a6385b20612522cbbf16190d2620f83f307e20d241cc845a89e7001c2798af8944730d45fe47478e8e2fd21f4c87d10ee1eb418f83e906f528866798aea941734ec0e549ff8c42193a453c16706920d2c45348af88a627dc56848a783f60a9a1f4c3e90795228635b86dd10ff34c40e546fb97ca2c7a29bc43b1a9514ce0838007144213ce5e489e0883b2f945754185830a02340d743b18a6e115c299439d873a) (ReplayFast.packedGroup 6 0x45e5fa811717e106560ca8bf0834306845f8410b97ea042c5f841139806044c5fa42df97ee2fc416f8bfe85b72ffc5fb82db17e50b765fb8bf305ba301a16ccbf717e20b645f942d797ee2fd416b8c0685ab2fd45fb82d517e10b4e5fa8bf705a62fca3c9c793180d0bbe5fa8bff05de301a173cbf517e60b9c5ff42eb97ea2fc41758bfe85e32fc45f982f117fd0bd65f98bff05ea301a4ebcc0718522fda0cec19d17e1064e0c98bf084cf099c5fa426584ca2fd2174cbf517e60ba460342e597ea2fcc1728bf085e7301c5f982f317e10bb66038bf505da2fc23c5c78b180d16562ca8bfe92a3254460647918f22301a2cfc59f17fd25d64ba8c0e93a730246778c0e9377302c60389bb181d271e6058c0d138e301a4dbcc0f180e26dc60649d1981630244e98bfe939f302460589d1180d27166048c0b138a30324d9cc0f181626cc60649c9981630344e48bfe936b302460789b5181927366048c0d139a2ffa4e0cc09181e27045ff49bf9812303c4df8c069397302460389cb18191e5e3cb8c0693872ffc60689cf180d16962d28bfe92b32ffc60389d7181123de5ff8c071386303a385c8f90bde07fc385432b86b20ea4195432f87520cba099c3a90496060c3178132912f2ff463e8bf088970ea41ac8183112e161c225412f84960ea43178183025d0bf6125877f04e2060c2c382fc9127320c5fe465592b223da2f5c5ef0bd517b632a85ec879b0f3444b8959112524f66078c6b17f9235649e88d491a723e446946778cee3012645cc0d181e322c60343ed87da2ff262fcc0118be300a44ac3cd0caa256444a493b927a256449d4987930e303a646cc0f17fa30146468c068a6324f412585870a610bee3bf824b03fe161c13882fa84df09bc5fa43a587520e921d1c3cd07520e8a1cec39d17f50f861f08bfc87430e845fd439b97f60e6c5fe439f873e2fea1d3c3cd074d255e4ab8c0c87cf0f9c5fe437586ea2fe21bbc37717f10d2e5fe834b17f10d561ac835486af0f341ab434f869e2fe21a9c3cd06b20d4a2c2c3cd04e225642c2435186b20f341a848f591f223d20fec27103f907e60ff827103f107ee0ff81fa83ab07fc12581d48a6b092c49e83a90a6915d6607857517f90ec649e858704960ea41d844e583fe161c1ac84e491a324f447c88d089d323e40ff858709d113ae47c835903fe13aa273c8f906b2161c2734515981a14545fd439997fa0e645fd4511981a14445ff49399272303a49ac935181909261248bf68adf303c2b78bfc8aff161c4ac82710afd0f8e1f18bfc8ab72ff42ad8bfe8ac32ffc2b08bfc8b030f3413889590b0e160214dc29b17ed0a361468bf685230a445fb497792ee303a14bc29717ed166e2cd8bfe8b3316645ff45978b2e2ffa2c1c3cd04e225642c385828afb0f342c389590af915ee1e6858704e215ea2bccc0f17ee15e45fe4571981e15c45fb456b97fe2fdc2b58c0e8ad32ffc2b48c0e8acf2ffc5fb856717f9158e5ff856317ed15765ff855d17ed0be6125858703fe060c13882f88ce719cc602467b8cf6301233ec67d180932566038c0f17e22ff464a8c0498232fc46088bf68b93172460145c39806170c60045c59806171460045c78b8e30024efc8f9112e1dfc4ac858713bd31ee5f88c7b17f9324e5f88c9317f90e0e1c18bf8845708ac5f9422984522fca648cbf3180e32445f845a98b522ffa48dc91b1815246648c8c0a922f245c605460f8c1e3002306c60d1801184e3098c008c2318446004c8f981630046478c068c17182c6004c1b9802306c5fc43cb87962fea302c6051801025e600809717f102a66008bf101522fe2050cc0101422fca10dc21b17e5029e6008bf1014e2fca04ec09d17e102665f8809917e5028e60080a317f1067e0cf8bf0832f065c5f840ab81563002047cbf1011e2fe20d1c1a317e102b61ac81ff030602b2057c18303fe17bc057444786b2161c1e683a9112e111a196c359065913b61ac858711f207fc2764c27980e309c60546438c86300a322c645180518b63168c048c4f189c60146258c4a300a315c62b1809188e6018623180904c61d4824b0c5e04c2095c24b0752060c095412d875218bc0c1812c82f70f34138818302f505f61e68271030619540be41a5834a2fc2151c2a317ed0a9e1538bf6854b0a945fb41a7834e2fc20d6c1ad17e119e633c8c048b9b18bc2e641d9849607620ebc1ff03ad172e2f785ca878f0f1c5fd451f97fe2fec28f8bf48a4b2fd42928bfa8a572fd42958bfa8a4330345ff852117f50efe1df8bfa82472fec0918bf4823b04745fa412198062fc40908bfa878b0f145fd443397f62fe42198bf0883f2ff45fd841f17f110e65fd8bff0872302221bcbff17e210dc5fd412797f6049c601411997e204645fd442197f62fc42108bfc83030f3432a8271030105fe1e682710caa060c0bf4449879a225c2c3818307521122222c3cd0b0e0d640c183a9088906ae0d58bf0835306a45f841af835e2fc2092cc03024a2fd208acc03022a2fea087cc03021e2fc208dcc0302362fc23a7c74f17e9191e3238c028c931924601474d97ea30343a68c068e7f303439f8c068e87300c3a18c0c8e7b300c39e8c068e93300c603874918191d1e3a38c0c8e8b300c3a28bf484d309a45fa474b98062fd43a58c0692ab255460647958f2a)))) (q (q (ReplayFast.packedGroup 6 0x30046bb8bf8814b02945fc4bf597fe2fe46068cf517ed2a5e5fa8a97180d2fc66038bf517f62fc468e8c089373300c60b8c048f1330046018dad180918be60289b91811060e0c1862f0f12301a677cc0f1a563022658cc07181234ec6054225844a2fca0ffc1ff19622fda2b6c56d17ed26065ff898117f533a66d98bf88a1b2ffc6078bf90a1a2fea639cc0918e62fea329cc0317e2194c5fd4ce797ee301c6998c0e85c3301c5fb82e117e113be5fd8bff09de2fda524cc0114922fca1d4c3a91b622fe266fcbf7180636d45f844c797e6131c5ff409f97e6027c5fc4cd997f62ffc6078d8517e51dce6038bf717e61dcc60245ef99ce2fca1accc031b863012058c3590bde07fc0584cd79ac23022668cc031b6e301a43bcbfb17fa302443b8bf887d32fec5fe8c0907d22fe21a4cbfb17fa0d245fc48ab97f622ac604491d923a302260fcc1f1805026e5f8809b17f109de5f8827717e52d265fb8bf516922fc20c2cbf317e206145fb48f997e22fe46748bf6841b303c47c820c93ff30144ff8c02998f30145fb8cc717e1315e6048bfd19a23012587cbf117ee2c3c6024a6397e6298c5f84ac783fe2b1a58fcc0517f22fc462b8bfc961b2fcc5f88bfd161a2fda453cbf3180a2fc458f8bf684e32fc45fe8bf717f207fc45341e597fe07945f8424d97e209345fb4227981630146008271044e2fca29bcc0f180a30245f8853717f533165f982711a21063e604818f17e132f66048bf11a8e303265dcbf717e6335c5ff4ca598063294600455f97fe157c607473b97ea1cec5ff4ca7997a301a633cc0f17fa319c6044ca19a5e2fca230c46117e929b66048c0d14da2ffa0e3cc09038e303a64fccdf17e132766508c0e8b0f0d640ff8587193d325e5fe8ca717e132265f88cd917ed320e64e8c0698eb302463a8bfa9117222c602488f980a223c5fe488d981e22345fe4879981221e4607487d981221f45fe4c7f998a3012442cc05110a303a443cbfd110e303a61ccc39181121d66028875181121ce6078873181124de49b8c0e926724cc606492d981a24b4607425f84be2fd2136c26d17e925ee4bd8c0e91e723cc60748ef981e23bc605424197ea09045fb490f921e302a467c8cf1819232e60588cb1819254e4a98c0c852b0a545fb43eb87d62ff2478cc0b11e2303a294cbf50a523032466cc0b119a303228dcbff0a362fd20e7cbf3039e2fd20e8cbf503a22fca0e9c1d317e507ce5f981f317ed07d65f981f517ed132e5fc84cb17e519c63388c048cdb19b460245e598021794602492f981e24bc6064891980a2ff44488c0e8aef303c2bb8bf69227244c60544dd97e62ffc26e8bf8899f302c2678bf289b3302c26c8bf889a72fcc2698bfe89af2fcc26b8bf889b7302c26d8bf289c7302c5fc84e317e5132660584c917fd13866058bf309c22ffa293cc0d0a4e2fea28ccbfb0a322ffa28ecc0d0a3a2ffa63ecbf519123032291cc0d17ea148c5ff426384c62fd2289cbf50a262fea28bcc0d0a2e2fd2287cbf50a1e2ffa2cec59d17fd308e6058c01181a2fd45f88c23180d1c1e6008c0b0e0e2fca193c32717f50c7e5fd831f17f10c8e1918bf8864b0c945fd432186422fe21bdc37b17f10df61be8bf886372fe418d8bfa863b2fec18e8bf887030e045fc44c597fe13145fc44d197f213445ff44cd981613345fc4c5597e632ec5f844df98162fe426f8bfe9877302461d8c0e94f3302453c8bf08c9f193c60141f783ee2fca2f4c5e9180119be6038c0f18aa2ff2048cc0101222fc204acc01012a2fca049cbf301262fe2046cbf3011a2fc2122c24517ed091e1238bf6847f2fd411f8bf68ccf199c602452d8cde30120aecbfd02ba2fc20b1cbfd02c62fc20b2cc0502ca2fc20afcc0502be2fc20bbcc0502ee2ff20b8cbfd02e230120adcbf102b62fda0b6cbfd02da2fda0b9cbfd02e62fda0b0cbf102c22fda0bacc0502ea2fda0b7cbf702de30120b3cbf717fa059c5f8428f851e2fda125c24b0b0e0ea42964771980e303c3b88c048c5318a46024621980a188460146658cca3012334c669180919ae3358c048bcf30042f38c0482d730145fe816b17e121ee602887b181131ae68f8c0e91073014604888317f905e66028bfd02f22fda0b4cc0517e205a45fb4881981e2ff44408c0887cb0f945fe437986f22fe20cdc19b17e106660cc8bf0884f2ff45fc842717e110ee5fd8bf108763022218cbfb17fe10c45fc442397f6108c5fe442997fa30242148bf8888330245fc844117e122964528c08885f2ff4604842f17e110f65ff8bf1087a2fe221acbfb181210d45fc45a78b4e2ffa2d1c5a317fd16862d08bfe8e83301c3a08bf4986330c460141c98392300a62ecc0718ba30323bbcc0f0eee30123b5cc050ed6301a121c24317e919463288c028c97192c601464d8c9a300a609cc011826300a626cc07181e31346024c29981e31fc603479d992e301a3bfc79d180d087610e8bf28e0730043818c06843308645f9421f843e2fca304c6091801181e3038c008e0b302c603870517e5180e3018c008e033004603870118151c260ff877f11f21c22488c9111815245648a8c0a82532fd4601812917f5047e5fa8c03023e2fc21e1c3c317f509ae1358bf487930f245fd426184c22fd2088cbfb02222fd2086cbfb021a2fc212ec25d17e9) (q (ReplayFast.packedGroup 6 0x2bb45ed8a71155e096c12c81b30d320484087883f001e0eec01c8dfe864b0b7c16c8c2d0342275c0ce82a908ba0c945de83c515ea2c764ed88ac95eb1cbc4d484bd049a038457a8b1d001e02cc086840d1c3a21242c98de515da1ebc5ed8a71155e2f6412d82590776253c0db84f7118e08f46fccd2117412c7639789a9097a00e470484010a92164c5768aeb15e62f6c5f28b6114e22c7455c8b5f04b609643c381b3036e1a4c34087510eaa37e42f386af10a2379413d860d16662cc43d786150b562d545c7864116da27b441887a7000e0cdc05e83de8f7b210c3de894e9c131a046e6c88311512bd639789a90db21b7c37a86eb0c222bd4086800f0d02179a57ac4bd01c2103409888490b2602cc5768aeb15de2f6c5f28bbf14e22abc5ec8add153a096c12c83bd077625340d9820504160c1c27b8dcd06e2364c68d87cf0a8a122a1e2cbbd0f621cbc4d484bd049a1bdc704810d001e384c5b18af715ea360c2c684010a7222041e283f09c271e1c34986810ea2179c70a4e0982620344340877d18d619e25dec3b102411ec64e988ac864b0b7c16c8c2d097a11cc0d089d701c20aa46028e091c2638644e286f7064a0484087800f0b2600e45778bbf14b62ef470f88a9180a164c5798b6116be2bbc5df8bbd15d62f945f18aed17b62abc4e288511bd618bc68887591b0a15243c389731a5a1ca446e8daf101e355c62587b1121937ae4678dea9c3f1bdc0428805042a085c48584890daa06dc6b3432593ae38644e282df033a068470983251151387639681310b2603445798dc31c372d845af87869c3306844564e13936a22b2704c989115930b60d089d705be30b44c489b1115930b66168b6315ee2bd47044da98b9a1832616c457033a275c16c81a108e636a412682a91c261e1c3a88c2d0d321a3434f810f001e385e2f38e0e985b06840ce82a905be275c22b82d908e636a4709878708da1d441268e0915da2bac5778bdb17ca2efc5388aaf1572296c5de8c2d0696003c08780d10d02220c33c4e13833a275c16c81a108e60b7c154872d021e003c7048aed15d62bbc5ed8be5177e29c45578ab914b62ef4616834b08d936a637b8e0a985b0934070845508ae11b41988c2d1b521cbc12c822d1c161bdc3c387511c26018402e82a70a7215f470a865b0d0219741ef83fb02413856635867a9c27003c1ab810f01a21a043f3827a985b117422b8c2d1c1713341c14c2d9c16003c0308c2d0ffe38463848610985b1bdc260890b121a00e42048c2d0f0e1a7c34c868d0ea2383e13d8e0d8c8a1832705c699021d30b6070872f0e5a1ca40908c4b119230b45d186d5179a084c10a8a1503661a7c0444e0988e606844eb819d05be0aa41268e0908da0e0c25185930b1a14e470583fb0696003c08780cf07e21a044414e0b849a04346078121001e1524030868118d61df433d4e098706128c2c98c2b081204346074e079a2222a2702ccef1151380e3be86789bc70fec6f14e0181a219e26ffc4f7018636526fecbdb155d37ee1c48ac29bf31d642f38db49bef271462949518fe2242a192cdad133a115422b88ad1bee379446789510f920c94194813302620b6412686930d020034066860d110619b42be81fb054d254639684bf05923014018852712a225542c9813115e603440668b6116be1e1c3a887209bef1bdc6fa82d9006204cc2934df58db21bcc3094dd585520b4416482bd1baa06ba6f9c2af0edd061615482d105920b3c15e808d030937c636c86f905e61e826f6c705123d3796340862e830b36440c24dad9bca37b26d4cdad115a272c4548da91be137b645688a91b5a272c6f886a11bd936a61908da89be31a3c3174def86620f7a6f6c8cf064237ae2e187c89bd308b41444de7824a003a6f2c8ad13961a6c6d64de38a92163a6f0ca0717dd37761a68dda9b5b36b453c4ddb88d611cc1bd4dd988e211e41bd4db793ae0a926d6cdd90152272c4da88a91b5a15246db4dad9bb231544e582cf0152271437c84c11312026c0478c050b222bcc5b08b5f1b5a1e1c39186930d0e043c60f4dad939626d44548dad0eb218bc190846b06f537666d6846c9bab06b408b824c9b871d443ac875d02d219e26d6ca7908aa272c6d680a9011e22a43f083571b6f1a1c4414db58eb21d740b48db09b671b6437986109b631d443ac867a9b5b11cc6d4c46b0705368639187869b23042c08b800e9b0b21bc6c84d798a8e163a6bbc1d1190d35ce11f82a29ac31a4c4e5446d86fa11b41c04d5b8232225a602cc050a4d351e16c81ac9a770fdc4564d3397f20e0a697c5e70cf52da63d38b8917662da2696c99711b225ca695c1db00c5347e5de8bbf17d1303e08c809b181b003c1a5837c980b11ac6024c0b8fde242a602c40d082a104c1fd83f7115a272c6028d1111060c841c1868701512b265e68ac908a5301e0f78d5b08a530161fb84151151300e34c868117fb18bc68a4bf788f6075a444cc0511122ff214ec29d17ed25f64be8c0e980337746034bff980e302c6ed8c0097e72fcc6068c01180e37645ff461f9806303c30f8c049933300c6068bff180e2fcc6ea8c0089ab302c26a8bfe981330246038c99181919d6601867518092fee5ff8bfb1b52302a68ecc091ae6301a688cc091a5a2ff267acbf31af2302a60bcc0917fe2fdc6d08c0697f3) (ReplayFast.packedGroup 6 0xea66ec83a8992f152464b4d538286354a54bc759152d36761578d9c91431bdc4504cd5857a335265dc2db1975329e37b8ca698ef153463b4c33897e30ca2b0c9c31d510b9e17385609ca710cc7294e4185ae3902286c4310a193b1e4e38c9a97e7270c5f94ec5937630a269dc4191a75322e4db8c8a98631d0c6184ec3884622b26eec4291bb93b0621488ac94f326d453c4ebf938a29e25a4c10b169128161278a049bab10e45364c21884230820c2c1851ba9375e00f8dd6990726c46414ebd8ace0fc275dca63021e09da75cc24104dd3ade0d8826e9d6b364c4b54eb382ea003a6f3c1131bcd3ac60e7826e9d5f05bc0074ead8666359a755c8b712113aa639f8ea09d4f0f441b64ea586660dc2751c73d1d430bd471d4d899b2e362410a4e9f870e2b3a74ec30306e53a6e0f0875705153a6646d89729d2f16a474ac511098d3a4e197837c9d23076c1454d6d800e35b45e74aa5979a2a92747cd57121535664c58e771ab12a0e36c86f30f3d29c62f6860e94c30aac7448787046208bc5ac8b6317b62bdc5388a8314c23a3612d828b04023a126acc98b1aae356468f890a9d1701e41828a9a9d130964144822114dd22762ac898b05561e1c44e8b5711b221ac5f1cbe517c53a1e0d9825a9d0b0aac10a821703be07740da81b3186936f64c58dbc9c3b22d45054ddf91ba242a5f1cbe312e52f665af811b021e225c5b5c27703592d7e0d781ab02ba09da566c70b0f4122764c582ab0dee1d74397878716b22d8c5ab8b5f17b62bdc5f28b6117b229845708b3d1786253c4a688b3116a248c6c98d570f4e07845b28b6b0dae2f245c78b7f159a377c25785571b2e242c24583650bee20222b0c89d0a1e131a2adc5610ab63872741c7031c65293e5d98a4e995332a430e4b1197922c42740c501074939fe0b8800e9cfb024c73dc34b070139e645983070ff60ef43e08ab1177e2dca73bc38b124621944b88de107b939d62e2860c9ce7236448549e78f4e17844f38b669ce32c245aa8a949cdf0cdc6344e6d8fa61e9c4048b6517922dfa735c337066631a244ec89d0b5139a62b0835495fb15a41f64ab9971e2bf2557c3fd081e28dc51a8bdb17ca2abc55c8e679a4636ba732c60d06fa11b42e2832e9cc707243394e319c6218723f4c8d70fd1398645a8d929cbb06b472e81ae9cbf024404e824d001e04340d54e5391f2394c72ec1190499395672c8277035a39540d74e5b8232003a72cc10d02be06aa599cb330d5d395e3b8867a9cab04640b2800e9ca706b40d5810d013539460ef82149c9f13741c04e4d9a1605d433d4ce98ff6318a4f0c2151b2e085c0ef81dd000e27844f28bc9179a29045d788ed121222dc45a81cc97f701fc67444ef85be2fec2774e0b8636382a725cc37146d29ae11e839714d62d54555440f881e01fc0c84e49881e064255bcaf7156d391e18387fd1535391619b83709c8706bc0d680cb026200240c04a9b95360ef26fdcdfb07b939063a08e3f8ede1dfa71ec7411c771dac3bf4e398e821e8271bc7010c2538d61c383ba9a4f0c0c6934acf959e114a719c60b0c2601542f64e3193ea2c6a717c1b5036e231a716c02502612a6e1b98aaf17b62a6a715c1650bd5350e5e48d429afb2f246be4dfb87be0e2c6fd4e299a7e076411480271a7d389e17a87a08fc71c1c70b87e319d938960b786789c471c143d04e198aba3862710c5111c3b147422d4e198ac6116a70bc60b0c2200ac2e64e138eba15640a182889c1f0c0c1de4e0995de2a765df8a9c9bff24bc4ab4deb8c22184c3ef87c70f5937963e385ca9ad7194441380dd074f14041d34abf97362afa6b2c62f1151351618083ca8c4318844144d258322019435086129927019404084cb070131b6395872f025130b623c87c5065d30462ad8c10985719ec38a86769823158422d4bbd97f20df2283c3ef07e6141c1d24b998222048c0074b3187da0fac688831f07960df452dc04f1a890ea61d487c506f528ee0ec8c8693db35940f7489d8ac21cea44cc04f001d0f16032808300fe0a4a192c2b3032228dc51d8bdb173629c453f825b04b20a2c0da81b3045e35aa149c7070c210a3e2bc83f4851b275c192869908ba0aa416f89d705b230b425e832508320f1423981a1049a06740708121021e30ac0078aed15d62bbc5788bdb17ca2efc5cd8aaf1572296c54e8b99113a1e144f6868d0d3e179c598829300f20a341b68899051d0a4e4eb868d05be26c41dd88a3070a214460882930efa2db64308c9291331a7c346845511320eb45b68779182237ac4444b6d8d1a10641a883d90fc215243be8c10851f275c34f868d0bce0674031828f1c1d0a36198835d00c60ef41da828d105e20ec1c28dfb07d52cc610a837103b627c6198806293db200c34689e98bce07243bc827a913b12f46158aef177e2a745768bdb155e29c401c89b10832038412d825903662ef4417883b113a08cc4f4820b1a4a2ccc5aa8b6d159e1e9c22987ed1bc927a625e8c2b13622bcc5b08b5f0f0e1a3434f87511c2d22765768bdb14e2096c0db81b304b22bcc5b08b5f15de2efc52d8aeb17ca2de4557800713d227b44f88bb3171e2d545338b3116da08f469286af09ee1e1c36686cb0d9e22741da8c6d0429379619d8370977b00e40708dff07752bd6533823c878b26c4070872f0b26))) (q (ReplayFast.packedGroup 6 0x151c74d89e313de0e2c43383dc9d2711b47494f3983be07341094f378eea1dfa79acb09176d3cce2e28f209e4b00ac79046498c92048478a8f249e63151c2008289051608bc11889e315520e5461e83d7066627b2797c9bf11593cae2a384011a0527fe76a802913fe0e9e1d383ca92eb05a470146498f623c1c3248f270e463cac4568989137e0614454888119de25d44bb83fb0b86164c5768c371e42038408f811b1dd209641268091045a0a9c796c05f0c193cae78e86870e793ca6116829e9e4f130425f82d918aa337a324cf150c923c964548cef1e47170c790c70f0c9d3c7e2e18cee9e2b3c5478ecc6b11513c661fd84bf19d2242c4868dfb116a21c45c689e290e31f544388833102a25320aec1af0356057404d46498e463c1c3d8811f02363ba432386491e32024445689bf1e2e1d443ad8c6b1dbe19e278bc8ad137e262415788a91bea220478b87869e370abc7878af31a0a37d43c34f19855e3c546358edf18a619e433b8989137e1d444bc80610de61e1c1f98f1796c632047894f15915a1a1c4df4f13855e3c461fd8d789e1f10346c14f0d9bf601f4785c30506e5134e11184d303b13c2655c8cce9e0f27044564f058eda1e62781c8f705ea30a2780cb1915553bfe4fa8b1b0c3517665b085d915893bf626289809df71c543bf4ef98c4a317a77bc34d06f93b560278ed49deb232c2e540c982920e2411780c915820f6a779c85d10ae3142778c7290d5d3bbe2e1864a8f13292406887889ddb05dc5bb4eeb801200340954ee98236043c0074885911622143d64ee796662edc4754ee5856e1e1c5b18cc31dc70a24145822f0462077c61a4ee187be0dc454e8abc965b20ec1838b2c9dbf05940af800e937b1d0c5d6450d937a143276ec76b1db7072413d4ed98e7a1e8276bc1ab035e19ac0b2815f0c9e3b56015800e9da702740488197001e188c32786051da31c3413d4ecf835606bc0b2815f1d9b02740074ecb8c4619ac04d81a89d9306ac0d7815f0135392e5f28d809bcb360460f87c700a60dea40fc6650c9600c42e1881e9ba71c044ea87989aeb36e46df8b33178a2b3c25d81b508d1345e4cf883711662cb64518b2d172d207e3ef85e70f5a003c40f80cd0e4132663328e0c98df03bc0d981911c96096a607ca5904212f961c183810f8e31ba5edc4df07052f363b58bcd03921cf4328864b019600c40074bcd80b6398a5e5c1c90ed619e256bc231124a2b5a5e4c6e5177f236c485430d9666278c628830d1a712ece39e865097631dac33d86790bce188c007873d174b17146c04ba38b8a2e6e0e4864e824f0454093800e971f383433b4b87806a37925c2c1c90c9e19442e285c30e1a1c44339805b0bca003c3d680d50c412df62e1860c96f719445bcc70d0cf12dae1788b6a96ef179c5bac1c90ced2dce1788e5496e305dc1f980610cf52dbe3a2865096cf13046ba41c793a6071a5b2c3fd1ba52d560868c0e8307267c0c14ae993863262337c6990cdd28ce5748a3294572ba45154a1b95d2286a525cae914952a3e5748a8e955b2ba45564a5595d22952599cb5516652d4e5aa8b52968f2d545a34b2996aa2ca258ccb5516312c265aa8b0895ff2d5457f4a3196aa28c2514cb551451294e5aa8a52964f2e3c5934b17971e2c5a583cb8f160d2a2e5c78a8a945f2e3c5174a19971e2862554cb8f15512a4e5c78a9296c32ecc68b4adb97662b6a229cbb308a52b165d98ac496832ecc5d84b3f97662e92582cbb316092bee5d98afa95132ecc5444a179766285a573cbcd15cd2b665e68ad8800f2f340034b3d979a2f2a589cbcd17452bde5e68b12950f2f345434a65979a2992521cbcd14852b965e48ae489172bdc245446995ee11a256fcb6115bd03265b080c8809b2d8402649fd96c227f253bcb6114ed2cee5cd8b3a966b2e6c59a4a099736282259ccbbf16712cb65df8b2c95c72efc5714add977e2b72569cbbf15a5283e5df8a0e94072efc50149e5977e279240ecbdb10391f065ed87c08d832f6c36044fd97b613f250fcbdb143d28365ed8a0c80472f6c0114b3797ca2cda570cbe515c12b565f28ad495972f9456549f997ca27e240ecb8510392cee5c3881c8fb72df43ed4b3996f61f6a59bcb790fb51f065b887c0966b2dd43e04b2f96ee1f02596cb730f811e9e5b787a695cf2d9c3d34ae596ca1e9a36bcb410dad2b8e59f86d695c32cf436b46c1966e1b0256fcb3b0d812b7659c86c08d5f2cd43574adb965e1aba56ccb2d0d5d13f657284fc95af2b9c27e4ad595c613f2245cae109152b4e56f848a95972b74245446995b611a250fcad508d12876569846894232b642344a0f95ae11a2229cacb08a5032650f80c8941b2874064404d94220132504ca0f0099280e506804c93f32824026402393f2008a4feca03004527964fe8022800f2794003417f94c6043416c82771cb905f60bf800d02f931e62ac8c789abb26446ae47e38f521f8a6b8c4c11ae1353e15a8d4e9cf3211473c4ea99366255a4f4c17513d12cc62148b309aeb02046ba4daf87f236ba6e9c86f1ba5303e2138c0e830726240c14c7b98f6059a613c6d9184d3a6e15b8e9a9cbf156c74b4e139cbe39726f8c2bb1c25324e0418c9299131d74644466f912619ba6e3c2b91b8d306e25f8c1a9bb31bcc6f8418f828a063a64fc68f193d) (q (ReplayFast.packedGroup 6 0x15641fd89ff1ee613042c88aef19ee3da47b78a9d15d633847bd8f77132e15641fd84c10b222bbc67b8f6f13062bb46728dfd19023dac7b68f751b12078446d8bc90bef17dc36b4f7b93fe3dec76b4ad58ec6265c2ac858d15d62bbc4c1890d121623744b08dd11b7208c41c88ad49daf048445688a910ea3b5c31787951b0219443e38623074d3dee7b486490ec627fc7bd80e102363ba476f8f831f0b3e047be4f8385e602340d64f81932e3c4c577898315da30dc2608f751eff20cc4228c0b036e1cd412d4c0b9666355c6058c509ef727fc7bd8f7d939622b27bdcf690c92265c7898aef19ee27fc7b984c11ede2a745758ce107f61d8c7ba8f77906621147bb4f79921a37444854f7793fe3dcc3248559115222b44288ed70f2a19447658805010a0dc46fd814915853dd67898aef19ee2bb46728dfd07f63dac7b68f710d5d3dce17981af0356026476f4f7189823dbc4fa806f1b113dbe0d9807b042d3db61c480e907753dae45a8735129d3da64ff811f05da1d2c0d781ab009e307a7b3caff17513d96158872f1ec7096412d822f19093d5e0f085d111b62b8a4ffc68713fd3bd64ab8ef50c9527fe7ab89ff1dd200e408f8121021e046c0708edf1ea22dac3798dcd1ec319247a8889d14d93d764ab871b0c9522762ac899505621d74397889d0f0e20cc4228b5916ae30dc679825b04b206cc0db822f1eb727d46cf886b0f4d3d5e3438dcd1eae3d2c4ff811f024219244ce8f1315e634145758cf315da37f41fd854b056203843ae86f30f0e1ca434388a910a218bc4b989710f5e355c1c58f59901e0eea7abc9ff023e04843248ee9007203847a38f498d0e37327a3c72f133a152c158875d07f63c4c5768aeb15e630dc6fe8ce519e6341412d82590f0e08c411786f30dea1b6c3738cad13c61abc5208ba11a72375c0df83bd115e1edc4228d9310d63b9647289729c8b12ec683c1b5042d29864b989711b3e237449281b714c2333a4ffc68713fd2896456872f138927fe6e68a2514da19242ac8a251ea21bcc4ca89ff03560bac17882a9035201943ae872f0f0e2d8c5ab8dab19e622a4428862f12e625c43d788dd11b2248c4928d9f0f4e06dc4578a618976085a512cdcd0c9226744ff81ab055206a45128f4b0de629845b18c811e56315404782fb0e9e307a530ca250c9226744ff81ab055206a43ae87870e46341c60f8401011d289651289ff03560aa40d486490eba3b945798d0514c23912772c6490a9606ac15481a91dca315420085729dcb19244ce854b03560aa40d482fb1eb6023c1348c1e9c8b19244ce87870e4634f66c086511446188c454862f0f8e0e9a512ca251a7a1bcc7a54d3d93fe06ac324854b133a289469e8af31a0a0fec15481a90eba341c3c34d3d87f60aa47898591197a0b92683c6490a9601943918d81115a307c2d589c50072023404784c11ae220147958aef19ee2a7452289831b2e0dc41b98601121a0cdc3df84630bc630945898b02944b27fc0d581a9144a298637a8277011a02643118c1f0c9e172c38687a90bd609ea512c649055226746f18af31a0a2bbc54e8cf715d633cc1fd854b00ca1d7451287870e461c9c60f808f115212f4428862f042a25cc4b887af03c2364c3e78e44944b26741548c5505ca10343978d070ae527fe3438d3d026a19240af8edf02ca05ac008855913fe06bc1548f4716e60bac37a85210c923d444ca8b730eba3d243c38b6319860a24145822f03ba3b9456284bb144a041c5304f479a7a057c76f816b13fe06bc09a8f591eae3d2c3918649133a0aa4008875d1eba2bac579822119c234143c386f505ca3d1c200831d09c60e0a7aec99d055215647ae82e51b3a163420084a31ebf0c741c14f5d85f609a27adc401097a16427acc649133a34f40af8edf02d627fc0d782a90eba1bcc7a18f570e461e1c5b18c811e5625546394f578ca219ac4544f5599023caa7a9c0090016060278acb6319023c4269ec6871e2a29b478a8f5102be3d3c15b8edf002205ac0b281350c923d2469e4f5193a222b27a7c2f104ee06ba69ec5590eba263c379878716c6330c5ad89831b563a6c7a682eb035e3b2403288050986085c69e890c9e9b15643ae898f0f0e2d8c661828b03be077474d8289113a08c47728db9097606d423483b314c13d26391872f183e0bac0d74f159e2a3d247a5c9c511593d260b583fb030a19244ce855902be1d743798f4b04ee06bc1728f491e253d2e3798185098216447a4caf31a0a1e1c3918bac9e2b05ac1fd81850c92267476f801102be04d47888aed15d62bcc6fe822119c2341466a8f151e823d1e3248559030a1d741458cd5133a1cbc11787870db61b9c4f18d39008e0f7c7a2c85111513c562ac875d1cee1bd474d8f150f0e0e24702872713c60f74422886b13dd3d0e58e86489e8309dc79fc2e5035d3c5614586f51d3607743c38d390e4e278a702c389016e0eea324c7b11e2a22b44df8e050c92046c0878ee9049a02440d682d9115221cc78bc70918bd34be635877d1a5d381678a8f070f620614324811f023604847748091115a26d43978f3f1e821d6c7028f169e8331ac5bb4f3f81c226bc0c988971dbe015c788875b15da2bcc61b8d0504b61e1c0d886d90dee088a702c5c31c093cf6239832c9e770c141de46499e2a19246098e0490cf) (ReplayFast.packedGroup 6 0xa2c1448d8512e634b40ee823112463a1437888ff061a0dca7bdc8ad01223b3c3ca8c1e9ee301ec0a581a9035e22b43ca87970ca23d5e06b8ef89e870bb43a58ecf035e06ac04880a7013a06040698ae384de27c623a81d6829701ec324875d132a052c4568f43139a3d5c070811f0236043c77482b10e5e225c01c809116d61bdc3c38b5916b630dc12d82591eca06cc0da8231045e078446d8c47159e2b8c23e84af0aae2b4c2e781f913e13d5e7a1807b029622b44e68649132a1d742698ed30e460aa417882eb0dee1e1c5b18b571b5633cc7ab8065012202a404e800f098622a40598e8510a215447b4c92512e13d5e0d48f33112d3d0e03d814b0c921d742a58f4301c2047c08d810f02423ba444b8091035a0bec7ab86d91eb13d8619883ee9eb322a461c8c5e9eaf02443248185132a22a44288c391a22317c3d7821f1cfa12fc206858d15da2bac5798dfd19e634144b989710f0e1ca47a6cd5710323d627a1c64900f6052c79fc8ad13b625542694ed3835e2e8e0d5889d813a225a269cc131c0d052e03d86490296038408f811b021e048477480390122227476982f116d62e8c09a805710de134c36c8a6d1deb0ac44ca875d0e5e3bd43c344d389a608a277ac2b10ab21d74397899516b22d8c5ab8c3719ca281c6618cf304b60a2c4b981b10daa237464389ed1b7a13740e088451daf0fe46fd4ed3913a052c7748039023e048407086f71ec1392e4ab847711a5227603d814b1dd2024401c811f0562048408d80e10c92265444e8ba3163a36825d1cee90122046c76f85e716ea27fe5be862e913b26547898af31a0a2bac6798ce104420fec15885590eba0bec37b81ad113a1e1c09a8edf0e52335474d886f1b0a2ccc11883dd17a60e2c494414b80f6052c4ff82f1160f029c0d749ff960e192403d814b13fe055453686f7056215644ca875d0e5e1e1c5b18cc31b560a24118822f115a16940d780650152130c7424b6f8ab20ac43ae89950dee1cbc3c38b6319860a2c0ee8e9b16b230dc7a680fb1ec92c1e03d814b13fe0bac0d781ab0122060406b8b6e93ff3b3c5d68ed303522e8c76f414b8c9215644ca875d00f606140a5815510de27fc58380a7035e06a458e8da11c9610047958aeb1dae08846708cf30dba1ba41ee8d8510323cc276bc86f0ab226543ae8aeb1dae33cc74c4e4b8e8622a432880d719ae317c10f8e4a9daf21bc0aa8559132a1d745758af304421bec6798d05051625cc3c388dd0e461ca432889ed0c2a012602486629b4321bc0aa85590eba0fec7898aeb04423384679828b07ba0f7c6868d8512e61b54023838b090a24a40f78a5517a92c1e0c282fb0dee06bc0d580910152060479580d715e619446828da093ff01ec4ff80a71e7d27fe0a58f430e9e194430a807b030a192429584c110de05542ac89950eba0fec2c88aeb0442338437d8cf319aa0a2c74d83dd07be34343318d2d008e0e242fcc23b0bc22c1c534414b8c9222b44ed89bc80f727fc51389ff0be601ec4ff86490296038408f811b02423ba444b8f831dea3df43b28997055e152c260858d15de1be47ab898315da30dc7bf8f70829719244cb854b00f627fc76b82af1ed21d947bb84c10df23df42c68aeb15de2bcc1108cf713063d5c7b7814b05120a2c2fc8ade829704d40a8814b035234e40328217036e278a56fc289051608bc11881dd03be27d47428db90d5e080456f45f9845e08c40ef8e851b7217e44864adf8e6a2b7a7bbc2f316bd3dc63b282af132e152c26086f90b1a2bb45758aef19ca088467b8f571ed61abc7b88f7582963dce11782889ed327fc5d9c1c917653bd603d8dcc9daf0bb43a5815d17b206bc0d580b11daa3602746c71d04dd2cd63a48ef480f727fc03d8a27939e22b203dc9ff00f617ce4ac88ac8b673a24118822f15da2bac5778c37044233dc746407b93fe01ec15482af056a047c3a581af035609dc06b865080f7192476b886f02aa1d944cb855913fe01ec37c86e10dda0bcc2d981af023e04847748f1307f600e4575822119c20a2c1ef848513d916ce43781550eca265c2ac806518aa201425f84011e563b845758335066608844f6828a80f7192476b886f02aa1d944cb855900f6038408f81211dd23c4c1fd803915da2bac5788dfd04423384679828905160f7468683df1b0a34b44b9822f0daa0e2c24285f313da07bc5268b3d000e2b9c49485b30ff20c446258653908a2cd22f9c9971e262bbc67b84c11f023dbc6b6892880f73b5c4ff864900f6194c7be85f305e606bc0d5827701ae0354513864e8be7265c260886f02aa1d942ac858d15d62bbc11086fb19e633dc144828b1b0a3dbc118822f03ba248c77f8e850be6198a329c74b0ca635ae6b58a27970e0f2a03dc86f02aa265c2ac83fb00f60bcc0d7806518aa201425f8f2b15d62bbc6708a9d06e60c141838dfa80f70fec43781550eca265c2ac84c10b222bac577822119c233cc67b828b07ba34341ef8d2d03ba077c1c4807b1ede3a146238085152a0d1203dc997098216445758221051208b4176874b144e09bc03d81b11ae13b5e4ff8f69056a1be476b4f699ee6046c7748edf1f053b5e4ff8ed71ef619244cb89ff1ed2038408f811b1dd23c4c76f8aef19023e0c67b898309823e140f088db179217de2fb8d969ed327fc7be8649132e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb45778dfd19ee2a744c182150b82038408f810f1dd239140db809b007220144858373121a2f2446e88d9060e07c46d78a4d16262b9c41988c88b832bbc4c18aeb19c20fec324854900f63c9c4cb89d703563df447c8135049a05a4674801109df21bc6fd414b82963d221bdc0fb1d0d052e0a5807b0cea0dec4e884ee86f719d4090814b00f63a64324899d030a152460f82d506f6100425e85911e962bb45758aef15e633946708cf71a0a1b4a1bdc07b0c9219d4090899d183e0b542a4818502963a6475f85c10e5e2d645b18b57186e3204679858d0946129c259837b0eb236144928acf1452327c04d80b31a36096412b801b020d327e0d48383063a09321bdc8a91d7e048403d8cc710f618bc04d808f063e0f2c1bd839f06ae1154298467582963d440a5807b1d3219244ce81850a920fec33a84bd0d0e16440b488ad15da2bac5778af3138a33946708cf71a0a1b4c08f8a0185aa06aa369c0850dea085c10a872f1ede06d40db87870eaa2ccc4f18ba90f6e25944928acf03c6348c1998d39017e0f6233ac3fb0c9215240c2899d029601ec74c86f51d7e378c5768aeb15e630dc6708d050b82038408f8ee9163a1cbc01c878704b609643aa81b313c634e44548389017a21441ee45c182963afc0c28649133a01ec74c86f511f20b5439787870ea21d640b48cc70136023c3118e250cea21ec2f5414b80f6052c16f8cdf0b82059c2b381ab021e0484774805300a20fcc1f58d871872142e28583a48b83052c03d82df183e0484343864900f63a640a582df19be01944ca8c1f01c2047c52d810f01363ba401c805507f2327c31787af10a2130c40282c30dea36c45398ab117d23e1c5e28bc1154636ac50083711ede08547228217066606dc6b3875511b61b4c4b986010a9e3c242e04f8789862654485890d1792387e46c88dd07f20b0c58e8daf1aae2ccc1c5883317520ed418188c89b63130c16189951c3d327e26188050586265437a8c531b6227343978b4b0f0e2d8c5ad8aa31b56260c1b8821512162f242438d66983f06ac1268c9f02d1052e324899500f63a6479381850296307c08f81211dd200e4765840d0b262bbc70fccf71306387a765c07b02ce3ba4090810f0236047c74c809b0696337c146856d07e60fac61c83a508b23aee27483809d330b6475d8cde983f19240a5811f024226540c28de315de260c67b8ee9007201ec7938e1f030a052c070811f024219244ca8de315da30dc58e86f300f63c9c5778cf71ede260c5758cf319c237f41fd86870a923ba401c88a910a218bc3d78c1f0fde3b2c3aa8e989d972ccc6058269151a0e2c22683170769307e4858bc911ba23641344b1d836e1ca412d426998162ccc1c58a95068a0f620a5c6871b9a22b4324807b04d21a1c379814b05aa06144ca89db115201ec66380650c9215245318f270c5e1ebc58e8401183e2bbc6814c1f900a33dc54e89831c8a3dbc10b81b7121a23245d58373151e0c6258ececb12aa1942134c07b0c921bcc793814b05aa15245318185132a0fec2c8868715d62bbc5798cc719c233cc67b89831a0a019410a8e451ae206dc4548b1d0de62654428862f0f5e09a43c389730e46237446d8c1f0072359a134c6f3132a1d545998c0b152a2ea43d2838b11920f741ec8909121a010424388050689052e0d5868702d101ee324807b02963d442a5826901c2047c0908ee9055e00e404888ad115226244e789c510a23e1478985730b1a10342518e7a9f0b1cbc3ae8aed15d62bcc61b8cf31a0a096c4b987870d6e1b1c56c8f651f032d1437f426982963d44513807b04d23b4c7c28f81014d3e160a5807b04d23b4c7b887071f030bec3a284d284d301ec0a58269014e1c1c14981a9194a016c76f88a91ef71f7c2f64269830a19244ce854b0eba052c03d826905f63b3c0d781ab031e21bc7a98065012202a40078401097a02cc2c88aeb15de08846708cf319ee335474d83df1a4625cc11887d71dce1bac7424269830a19244ce854b0eba01ec0a588ad11522714428826900ca0244054809d001e100425e80b30b222bac577822119c233cc67b8971124a3dfc0aa8cd51d36348c7bd4f7f8c4618bc2e1864e84d321440c2899d0a961d740d781a9026a3dfc134818100b2016c308860d0db224542e187450702194420084bd104216443d68aeb15e61f2c1108ce119e6341474d8d2312e61e1c3938ee684d3035c134865095ef26742a5875d07f6163c575822119c233cc66a8e9b051634341ef83dd12e6077c3eb838915ed3dfe76f86711ce93dee6788d55042d2bde11d88eb1682299a0a5c14b0be6052c03d8af7115a3dec08d810f1dd2225c04881ad0f2e3d62434c8691a593dee0a5807b15ee22b4769879509a53dc60d48b07994a225a57bc649132e152c0a5807b160e047c0908ee9055e0fec789803915d62bbc1108ce10df633cc7b8876502aa21bc145828912e634b41ef83dd1a1a1b54117838b15ee17846b189e716062c2c45c800714aa0c447bd848503dd3dee26081df036e283c5644af78cc61aac30d8af716453dc67748091023622b476f8f438bce06b43cb8610960f052c03d8f4305e62c1a7a1c07b02963d0c7be82af0c92265c2a584c11ee216340328091015202745758aef001e10041108cf319ee2a740598d97115221447bd876502aa) (q (ReplayFast.packedGroup 6 0xa8a131c5030a6a09841318d8097cf11dc23987c895eb0b341638b9a8b73348c686872f132a1d546dc894b12ce37ec00181bf1a3508e639789950a72386422e85b90d5a1b7411c45b98e5e26542dc86e91b3e2f9c5f78aa31f7116e639789950f0e2fa45ac8a9d1f710d6e29c8e1908ba0d6c5398ab117ba096412d8f8b060a07041da8adb070e2bd21adca9d13063ee455d8be70b7227d469c8b1b0d5e186445a835b121223644b087a712960e2c4198b3b17bd0d6e2568ccf124a0e1c4a583d917c20d6c55b83b48b732a7418285b90382096c53a8ab31e120ed4256838707160f3c45787a70fe20dba2dcc305153a2b6c6568a6715f216e44f28e9f156a2acc53b8bdf04b208f422889251b7a25b44a588331ba13ee661b8dfd19ca096412d8e9f1f1734e443f8a69116a3e2c11e4e9f860a070478483b5166612b474f4fb799c233cc6fd81bb1b3d3ed61fe8abd147237ec078819099bf18bc2e18b9b19be3ece31785c31bce179c7d8c7090c152fa64ca8be916b6367c7d7c7270f0d08e66cf82390f0d3c26784836a9f5b130c67b8a9d1306085c10a8ead13ea34e43578a51116a3ea60f888dd12113ab618281bb1d5a0daa5cdc62f0b8637746f38b9a9bbb02542e043219e4a22a4428801b07fa21ec31785631f56170c7d38de70c260b1c384871309ba0c847d4838116c60cc41ab8a071bba32ea7d5c0970b813ea63918f250c5e170c43d8995015613741c085c11bea18341ab87870ce219b424a849b0eba1c4c153459b853e166c15345638c5e170c7bf864f17f2199430643218036050c09a88a90156137416d85c10642158c6f34fa78b863bbc6c08c9999323e963118bf8815f376c1a580ae86eb13fc1ba4fa38a8a16427d0c38507b93e7e29f8ace9f3b163c2c985450a7e12c4457435f86be0ed27cdcadb195a2e245208dd71f330ed41de838b10953e5e52681ee9f2b27b45998e9f1879341e25b8d069f270f0458d456d8ada05b41f84f9183ea31f26eec55907bd0ea624a849907522462598c3890769294e4788e20873b0f0c1be4375873214141e58b31063e0c741ba834b069a34443d6800f14a6035c41440af863611ac6ee847707960e0c1ce80af0f5a00ac3e443e7863a0f2c28083e708da14c2529c3e906920fc418d839b013e0e0a2bbca5303dd15c62b8857708b53e3e11782589f1b0f241c14f8b924a252a7c4c9c118a519a64fa8d390d5e29440db86689f0f164c2c784b5095214f46674f7b91ae242a7a6c24105453d260fe8c86988b0dec58e8c449e7f22dc79f4ef1915e3bc279fc4b912193c9e1c589ee9e4b1a8400d4f2183ea1cea78bc1f3001d3c261e783b49dab22dc765c925124631a275fcdfd077938763d587a9112936c639386ae86431374454832110ea2f94335864e8ac73bac4548383070221ec017812b06ae03342b1849b1b0d19a610b84af03e20842190c4dd05b622a41c183810c5e1f1c19183210c9e19a4311800f03e60d3c152855d08b52fd64e68bf499bf1d146c04cc7896a333a60fc2a50a120a7a512cf211b0119260038a9089a7252c45b8e1c865721147b5414b91520e0c03dc31f0c5d01265598af0803701ec0a589ff13ae01ec0a589ff05be0b541548e990c92012400d80e10236043c0908ee9033a0a3401c89e9115a22a44e28851018a3d646888911122a170c3e4860d065601841c040c58e5e1d644ce85491bc62bb45758af3186e1bec6798d0506f62c7412c89730f0e1b1c36c89e30c2234e42e7814d018a198a00dc14b003622a42698f231a21006e0a580490c9201ec4ff82df133a0b541548e990a9222b451288a9138a214460f81a9012202a404e800f080212f40598f7f0b221d645768aeb15e630dc6708cf31a0a36144b98787124a1bac3638b3315b6278c533823d04b2095c00d81b51a722b3c0a98d22983f09340b48161032e17147bd860c809301ec0a589ff05be3a640248c1f021e06744548c391e2d327e4b88f4d12e5307e324807b029627fc16f80491e7d27fe66f8091013a3ba412681aa809319244ca807b1e4e06142a489ff024201242c649ff8c9215240c2807b1e4e3a6437b899507f616445768aeb15de2bcc61b8dfd19e633dc682804901c2047c7748b1d13fe307c3ac886f0f0e361469689730e5e237446d8daf1666203c5e989291aae0e1c18383b4983f052c0488b138b8222a24ffc14b012200e4324899500f63a6437b88a910a217043ac897311ba236c56c8d67142a08541098015011117062f389fe8093052c03d804905aa337c0d5809d049901265798d0515de33dc5758cf30df619242a4818500f63c9c74c86f7132a052c2e080650122027410a8217001e06dc45488511efe1d643c389730e46237446d86511ace18540a980488b8301ec74c86f70c9226540a581a9198e09343ac85c50f0e1c8c6c0414b80f6052c4eb85c1139e28a639e8e3e8b83052c2e085f28ceb1d2c6c045c180f63a6437c814b0cea275c66f80650c92265c79385c102ce06ac08f8ee91d960b0401c8805081a164c5778cf7153a260c10a837112162f2424288d903e20d1c5498a508ceb01ec4eb8cdf02420b840d5824d1daa3c946c045c18c92152403d8f27132e3a6437c814b07f619d4160811f0b82162a33ac3fb0c92152403d8f27132e3a6437c814b13ae337c03285911ae2) (ReplayFast.packedGroup 6 0x3df4456836500361a2c1b28263139e201400d8feb082612fc6c18aef153a2bac6708aed1ffb006c209836501060dcc183830506e237344548549066a21446fd8139079e27d47e48b1b1066248c30c881c9ff70d144fb8b1a9ff3248c4a64ff7828615640c88fb5146a33dc6708f6f1bf50d96131801b1fd60d947fac2b9058a0b2c3a58ff38e063fc616e8f089fdf0b5c784c76f0f35399636c87030f2e085c38e8eb68d4f0b5c36c87030f16194e10a82410ca50d96353801b1fd6104c13188a9115a26244e789bf13960d947328d1110fa170c33a8fef0b262bc46718f0900ca183430987030bda0d2c1c0846d09d211642974f099e1206427f7c4a31a3a39f47d84f09826a0514675861317f21cf46c080d10c9533ae4c486d90e061e2c3cb87910982192c2c9871d15de0a7c67b8cea9ccb214420985491bc6051c70e8aeb15e2338437d8cf319c60f7c1ee833107123c240c880651cca11b41be87df065e00242f64f09866238740a3885101c203d407886750e96194430a8821112a1f2c3ef8e650c122a5c4b9866311ba012c324c64906890d967f58263115a272c4df89cf11522144353801b082612fc6c18aef15e233dc67183651a2221f42e186751fde3c2233ac0e101ea19d2784ce49026a051439e864b0ede1c7471986d90e061e5c10a865383b60a7a1b2c4131b062bc46718aef153a2bac67084bf0a92051c5b283df07ba348c19a83891f7a3c240328c0100ea0d943098dfb0b5622cc3294f0983220dcc07887fb1bf51a9e7f5826300361a9c15482b9058a0b2c685874b0e061e6a5e6cbcd17951a9e13188a90c5e1a9c39e8fa68d4f006c13188a91e1218bc2e18dcd0d4e3fbe0328c010c253c2607080f516471d2c5d646a784c622b44e78feb097e26244df8de315e2338c5778a9d15da37f400d8413032204fc09c86a71646001c1828f089fdb0f3c1b54feb84c617ca7f4c2a9055a0acc3a58fe78e061e827f2cc0100fe389e39e8e26980f15643b2814707fa392451a8a39044233846798a9d1b8a2d941ef8d2307ba25cc36a804707123ef41b984b90986301a7f1c2e314513f861118ca103f93f7e09a81431c05098e13188a89fbb2b6c5a84fdb8c1a292431187770ce5098e00d82630d1e31aa1aac49506a90fb61f8805907d93f6638486129fa7171473fc1771cfd098e7e982629fab29a411e4fb181563c962f6860c878b355c48342639b9a006c34783c51e4a098c4568fb113890f161e28fd38d1e006a7d5c4a31215393e49284fc95eb02ac72743c59fa6098c792801b115218bc57a85c31faa3d442038549144a038409385730bce3eac57883c51faf338c0c84fd59e4a098c7d8c8a9039218bc2e1864f024e179c7d88ddc9fa7006c0a181351e4a098c4548fcf8c5e170c3bc81c91f9d3f466e782169f9f193c13d85e7024d3f362ac89729f9727bc7e581ed199d3f2e4f78d93199e23744b74de19bf637846cf4fc199c23f027e4c37306e20c1c5614fc7940e0ed41ae83d69f8b2a045f64a41932a28d46718cf316ba1e1c36e86e91b263f144b741cb9a8629040e54fc591fa252a7e1c6e90dba22843578303166227d27e0ccf307ba25c41c2892110513efe5f08bdd140e260c6748dfa8b731d543ae872f132a28dc51a8c3719ca338412d82591f5216e4435896513de252c45a89e29f7b0c141818c349f770c146234fa9916621144a7493187fa38140c88e35077a00ec11d801712611fa61ef87e912e53ab609a814318e31de433d426384c6006c1fe8f25115a22a44c489d1138a0b442a4858f0d1e158e5798d0515e2338c5758cf319c22bb46728dfd186e214431785c318e23ab45cd85631dea03842074ead87fa2bac67083dd07120f7c5798d0515e2338c6798aed19ca37f461b80f50e5e0644692803d0db23e14756878698e318bc2e18851026a050c3bc8c711dea379c76dc5e71db53bd63a28bac8ac7158c7d58de698e304e409f814307fa03d4397825b04b23ab44b989710f0e249435b86c718e208f2756c72f04b2096c3aa8c450e0e184c055878114ce08f449283871c6a25b44a583d9076a20cc3eb86bf06191e0656d81c11589098e00d8f25115a22a413189cd0d1e15241688851132a0ff431785c31096183430580650db21e043a78b9b1f4e36042608d0301c2379c5758aef15e22bcc01c8cf319ee2a744c18ce31a0a085410b8191028604e475689730f0e237446d86bb1acd3ab64ca87551d5a27d469c86af14a21afc7d447818c5e170c425860d00ca0b444ca83fd01ea1e046bd8de2909719943a18eee8f0326541688de315d633cc5768dfd01ea18bc3d7854910a2337c3c08d2d12e625c446e8daf101e2d845c4884a99bf18bc3a18fa68f0304e409f899505a2378c577898315d633845768dfd186e03d42a483fd097e1d544ca87810f06096c6228f9b0d7e070c0e0890d121234e446e8ccf06bf0e1c1af83d884c7006c347826297d30f7c5b7cabf14fd09b6135826d0ca10c8638a865084c73c944548cdf1e4a22a445689db0b2a169431785c317ce098c74f85590eba006c5f487af15ea21441fe80f50e5e14d422c8b6f1bba3ee40c88d2500ca1b640fe832100d23bd27dcc995146e28d46718dfd19e62d7464f86e90f0d3a7e2e18779054605d40b786710cd6003c30680250c9d2fa609a81430ef2))) (q (ReplayFast.packedGroup 6 0x37340bec26312b2272c0358129024e038400d81ff057226fc2a58989080e050c2c78aeb15e2088467086fb19e6338c0c88065162621bc3b2817d1b8e0f7c1ee82891b0a076c1988231045e248c03183950b9e2aac3318b190c3507fe0ff816d003609246c08bfb0d163732057c8a9015e0fa41cec4e908b214c2124c01b04921a2c0ff8dcc849307fc035812702e6092413189cf12b2006c675806500fe0d2c1c0846d073a0fac703c48d09d133ae0ff826319d61e5c5fd8d3d80d6049c08a8f5900aa182a675c16d04c63c240ff806b024e05cc08a816d04c6256400d82490596273c3c58bfb0c9633ac38e8417053e2fe47964bfb8b86381a0ffc16d04c625644e782490982006c16589bf131201ac20385490b222bac67081ff025236045fd814710de0f741c283cb006a324e2928b6785ae075c75c41ff803605b45b381ff0d162fee0358d3c83ff01ac0b6826316ce19446c089591396006c20389cf049213041658989137e15242c88af119c62bbc67b8aeb19c22bb467285c30b8a2eb40a3886f07be0f741988385079611cc298832d08b213c428184ff09d22fec1c08191012e2fe407180ef01ae07fc3c782a703b6083c128900296cf098c4ac801b080e273c12484c1059626244df85490b222bc46718aef13062bac6708aed186e01ac070812700724034803879716ce051c43783df03220f741988065010201fc039846d07021844274805f00b611f424682a7045a094c0da820b20152d9e13180e1201a401c3cb806b024e00e44ac89cb0036101c4e7824909820b2c4c489bf0a9216445788ce315de33dc5758cf31926020437c8b671ede064410a81b7027234e472688a910a218bc3d78a609c9b1b3c4f14c938bce324c726500d84c61dba803c06b024e00e4070826312b2006c20389cf049213041658989137e15242c88af119c62bbc4c18aeb19c22bb461b816d0f361b64803814710de0f7c0c883dd06620194600807308da0e04274847d091a1244150822d04a606d4805d00915220d1446c87d312154026003838f1591401e0ba8edd0e16179a801c1b51d620e545538ac5067e114a758c92310262532649c62f0b86182a124c2630ede092400d82630e7a400c16e879b05cf1a2c381424984c601ac124874b025236046b58ff28493098c4ac89bf0a92006c20389cb139e01ac162857315de29140b682490d160b9a1b2c7510f350b9e1318ff284930b7468587730db21c0c0e4864b0ca216ac5c3812702ea07cc152829f1dba09242e7806100aa15f4649837d100a18020b6c2630e7901ae131801b00d605b41b289bf1e5e0b9c15682b30e963c0a173c26300d605b41b289bf1d6105b60358263003605b47979007055a0acc173500784c601ac0b68eb1855228a20b6c06b0552098c00d895905720b14165874b1fe21d2c803824102da05cc0078de71d61401e3a5878b04820a7c10c81f31bce09ba801c1791106342c7fec1c90cf13cbe15482b9058a1d2c71f436586ca22b2631c2a91d460afc159874b09df342c3bf43659152098c1b2806b0036256415c82c509de1a2c131874b0c5e342c0e486510c96379c3e38175201113be131801b00d62564162874b1396152416582b9139e26241fe83650106201425f858b15d62bbc6708a9d13060dcc1b88305060e0ccc6318f2f028e13ba797c3fd0ee61b64485890d0392236c6e88db91bca21946864c6386ca098c4e7880500360ff40418959097e26242a489cb0b162bbc54e8373060e0c145758ce115da21446fd81471ff901ae1318f2f00d622b20f1c9f503c622ba3fcc7f918c501ae1b2801b0d1601aa7ffc323070501ae03588a89fd7104c6f18af119c63eae0c88de5826a050c33acd0b0cf109a61ef818986620df2035c3650036062403b806b010201947f5898904c6220c6f18aef13062bac67085490c5e1ebc43d8851139e3ffc209873d04d219d41ee83df0bfe17f41c4838b066227d43d3838111b23eaa33ac2e9026a050c6858edd048217ac02f829e84d3220c43a862f10f621441b282630036400c3e38be506fa132c198835707be01640a1900683133fac4c482631396220c6f18aed0c5e1ebc42889cf06ca006c0c487ef04d2038407a80e501e219d43a585c90ca21854311800f007227d43d3881d871620cc491881c84d33fac4c482630c5e220c6f18af119c63ffc00d8413032204d40a18d0b0e7a09a46f287c703924026328827b1bce0154030837c9bcb0724325426984c60d947f589891106378c00d841315e2338c0c8813502861cf443d900683133fac4c482631106378c5788ce315de260c5228aeb19c2152431787af10a2273c7ff801b08260d946f2826901c203d407280f10cea1d2c3e385c90ca2188c007803913ea06241ee83df07160cc43d3837d11b2024c37c890a84d33ffc7f5898904c6272c4418de315de29145788ce31bca260c5758ce10a9218bc3d78851139e006c2098365032204d40a1813f1a161cf480482d70f361b64485890d11b2237446d88b504d14026131887b06ca006c803c1c91a164016328827b1dd617aa801c01b0c9636043118eeb1372003c191900186fa0e0c24783569bcb220c43a862f1fd6098c00d841306ca128c68e900101c203d433a874b1bca2f92800c191026a050c39e87730db2072476e864b0b9e16ac3004fff84c6) (q (ReplayFast.packedGroup 6 0x2e3e5998b8d97a624a25b4c2c91bc62bcc6828aed186e1d6412d878703621b6437b8da115ed2d3e3ac886f12e225cc46e8daf101e236c01c814d169e1ca464f830d0ff62d461da83cf06d9092601c82c913121cbc3a989d30a921d64437857315da2bcc61b8d0504b61e1c0d886d90d0e184406282488ea71cbc16484bf1e1e2bb45758aef15e630dc6fe8ce119ee341412d81b1169e1d4c3c386d90dee09246d9475384b208b412d80390ea21d6c3a9829f0546000c1c481db03e614e47e183d7076a0d7410a4b4f84b606c40aa814d0ea61e1c36c86f715ef07cc111475384b208b401c87510ea60a7c62281f294831a3c29447698ff60c1c3e04529803622944c480e107ee0dd43b489b5138a152429486f30d420654220811f097e2014164859315da2bac5778af31bfa33cc4c18d05121a242c62589110ea23ff2488c7870e52355c4328c9e8a531da44e28375003622945208445126624440658a5b0c2218342e285c30e1204ac00780590a520cbc1bf84cb18f924ce00d88a51482179c2f281c91bce1d0c3258eef0b8a1eb40958933019e1882488cb8f1f4a19da3b4c3751312038400d83f70ed2274c2a489110d420654220819f0342047c774872f059215cc01c8aed15de2bcc7a38c3719ee341412d8259036208b449881db03e61bd4527c4bd1a9124c614f87510f0e1b6437a822292230dd43b489d30a92006c452898901c20fdc520844505a2378c5768aeb15e22bcc61b8dfd044233846718d05156e293c0c880651222398c14986110ea21de474d80670db20a2c6f88f650f0e24c457b8727108a21ac62149118392179c2f28de7122204ac06780cb0cf21c3438b8eef166318843d6491183921714652802f0c96244448a87c906fe1c443d683310c420e141eb4a4f803622945208143026a07243bc86788ed30dd400d898901c20fdc4ed8a4f0de61a840ca84410342047c77484bf100a1cbc164859315da2bac5778af3186e37f46728ce11306341412c8ab71f52242c4868787045a1b3445a875113c62b6c70a8b8d13de2d4402f8871066e1da46c6827d07bd293e1ba89db0036229452787771cc5293e1ba89db003622945208b31149e0b444c480e107ee179c2f281c91bce1cbc5a782fd0a8e3c4c5768aeb15e22bcc61b822119c6341412d828b03221e1c0d881db00ca080436c8222969f379c39782d10efa380c7128a5b02561714017864b1bea1c443c38b631902163c2c985391836261c24e83569663006c4528a4103923f7a527c3750036229452082d1088a276c4c480e107ee1d4473185e70bca379c39781c91fbe19e40658a5b02f604ac00885c5194a00bc32587110e12293c29c898711ea132c24e837e949f1d4473185e50b1e2bb45758af1186e37f46728ce119c6096c12c8191149e2adc5898005007a0f5c1c283870c4208f43d68d370f922f4c458892b12952c4e0458a151486001c6eb8b30956f0e2c41983ba949f1ab445a8f6b0ed2252c4198b4f09f62cf44954a41832a067c77485e7171d2076432881c8d8322d436041ff8eba15643c38b6319860a2c5ab8cf3140e2d646728e771f5207fc0be8dfb070e22dc45a886b1f9521364358b2a8b730c1c1de43758b46006a131c389188d07fe55b8fc682db1cbc51b85b919ca3ea40b6417d83fe1e1c5ac8b6316b633945038983129637ec4af817c83ff07fc6fd886b10ca25a44b28c511296311c5ee838913060f5c4828363121107fe55d8abd19ca260c4a5896102fb24141b4890882db28dc6728fb910d6290200dc01b115902be3ba82dd19a101ae17a8cd88037098c00d817d02da02bc3a58d8100d61a2c5fd406b84c626fc0b6886f00362564203806b02fa02bc3a586510c2a36040ff81450eca0ae42a589cf131222a466b8e1d112a1f2c1ba884d09821644575822119c21bec6e383df0cc6077c0ee81e1068a1a2c43bce710bc1213600d806b1312098c4ac89cf03fe26fc2a5817d02da02bc3a58d810ca221bc4548e1d06ea335c44a87df1ad60fa638180ab0c210dd620381450572340c5758ce107ba0e1434583cb0b8a149419640af803607fc0b68263137e05f44ac89cb139e2624035818906ea22a4688884d07d221dc1a5831f015e2ef21f4c1ff0036098c4ac82b902da05144df87650a9626244e589cf06ea13042c68aeb04420a241178dc703ba33cc434806b031205f44288d11109a25c43d7887712461e9c007801113e90dd600d806b1312098c4ac89cf137e272c0ff816d031205f4454884d07d20dd426b8530909b006c035898904c625644e789bf139607fc0b681891a221ebc42887650572152c20b84bf1a0635745768aeb116a1cd46728cf31296253c434892316d221320c4c1450eca0ae42a5840710de15cc575822119c233cc6e3828907ba0f7c6c28973008e1214118822f1246236c1ca8aa7149e2b1456d81ef00e61cd4637416d82fa05b45d6417d803605f434581888b67172c325446f8f2a1e44111822908de07620c4cdcd02fa098c4ac806b01c2006c0ff82b9137e152c4c484070286163c5758af119c2338c0c8806501061a2c0c4424980be088a0c4c8a910a218bc1ef831f031105f600d81ff0492051413189bf0eca05f44ac89cb00d604a407082b90a96273c4c488a910a234443d785c31a7a1b6438184c10b1a357c39a85b28493) (ReplayFast.packedGroup 6 0x5b6347816d0d42187a310d005019604aa30fc0931a2a18bc3a1861e82db1a840b644c998d63452166c0cb02f50b1e3bc8241053d05b60b682bb059a0b1c6f3868f06b705d4124416d8d1e05b20b9c095052505b60b9814302da024c68a8851003610fc07083f718d618bc4c7875d0ab2170c1ad807f09921d1430fc1c91ddd13263978e8904620c921adc4e10e0e33b469288d717c628d20b9c68f02e50a9e19b836a82e705b40498d15003610fc21c887b18d618bc3bc81731bce05d476d41738ef2170c3d7898f10a203841fb8eeb0e5e05cc03f80ad0392184c3068eef0db2173c338871303fe076c0fd8ac70992246445882a7032231bc51b8a3519c633946708b5d129637ec4b38786854f1cbc4c7813f02720a9c3aa878716b22d5c61b8dfd15c20dec55b88e316550a9e6228c8514e633dc10841ff854e165c14f41738ef2170c270870719da182c3098655103e29240668cba82db1a3c0b981431342006c21f8439012603841fb816d0dee01fc261840f146a28e467b8983042e33a468a885118d61d742ac8fb682db05b40498b9b1a2905b6397801b087205cc0a189a1087e024c07083f71a2a31ac31785590b8605b47248d2500d201d436c81fe82e71a3c0b98de702ea09240498fb31a2909266ee8b7682e71a3c00d84391dd610fc0b980ad02f908e64c1890a82fb024c68a862f0b863f620b9c17305b6006c21f8439012603841fb8d1518d618bc2e1877902fa3494305861302da19c45248539019a0a8a0bec5c30f5e214416d872f13421b640e4864b0e263a7c29c8e1908ba05b4724806900ea05f46fd88b51576378461b875510fe096a0b6c9a1146e05b40c5cdfd156d05ce09c813f05b6006c21c843f012603841fb8d1510a231ac31787af0b86062c30980651492033474f82390f0605ca0c5c5c30f5e214409c813f05b61b640e4864b0e263a7c0c581738e5e268411c875506b5024e00d8093085e0924345861f0036024c217842d1fea006c049842d0846187c4e58429139e12fc4df8249085e22944c480e107ee360c5768aeb15de2bc46fe822119e6260c67183b10e96379c089803902e605143b2854b1b8e174c207886903b6019460082e90446184c62f879b045207442d58645101a139c73c89ef0e2e11f4528882903de0e1446d86c90776242449f896e82e7006c1fb8093085a10a4211842f0c3e273c4e583b11bce1d2c6c18aef19ee12fc0b98ff300fe1a9c7f740ad804a02b230fc01b012610bc34782488ba735ec787424984922902237c6e1177d0b9e45a86ed1219092600d8093085e108c45282490d4224cc1738de702ee2dd2173c01b0126108c124842f0d4224cc4528eeb05ce19dc0b88a5b1cea04aa173c01b0126108c124842f0d4224cc32386450c4626e430642498036024c21786a10492274c00d8093085e10b4168842313120fdc173817702e205e452d8de702561d746ce872f194a2bcc1f1c6d91c350b9e00d88a505ce2ddc6f342e78036024c21784230852229477582e7004a02b42378a4885cf072433b86790bca0b9c301870d0c950b9e3098ca50b8604ac3d680cf0e2e1882124c01b012610b4211842f05a210a4452898901c20fdc4ed84bf1e1e2bb45778af1186e260c67186a105ce103c0c88eed00ca01a403a8de70e5e0964124817102f20f8c095822f0b8a34e47ed8f1b1bea072429687570c96278c38888b5130e235c48442498036024c124842c88df188c5bc878885cf006c049842d026a09264ed88a50c3d024e04983c70035024e00d88a5131203841fb824912b2273c4df89cb0a922d3c43780930882067c0d0811f02363ba425f80390b162bb45758aef1bfa338455b82e71a460f7c1ee8d0d066e0e247de8e67108a37ec4f78ccf116e06fc50742e781c226242a484bf0b162bb46fe8ab715de2a74575803910de0534173880516a20c141838c47158631442e9846e8cc31d443cd86d9121a22d43fc42e7829a055407089890a9212fc2c58aed1bfa2adc5758cf3186e2bbc01c886f05ce0b0439e866110d236144b988dd1b5e21144a18bfb04b519860a68155130621bc3a8875f0cc21e6c36c8ce91f5a01e46238ac318a21fc4237c8d9166d0b9e0f9846f1fe5024e437898901c20fdc0a3844506561d2c6f3811300720b9c69e80930d16336269ec14710de1524165858f15d62bc46708cf319c60f7c1ee886912e606441c488dd19d701cc3244cd98a921c0c3098c5f0c8a3fcc7e082b915d63c42173c03906561d2c0a3886f13121d7c54b86d919ae0b9a131c263159d335e2a482cb0982163c5758aef15e233844c18ce307be0f740c8838900e6311c69c8a9513c622d448488d911ba0d12195c14710de15244c482c50b1e2bb45758af1186e37f46728ce119e6338c55b8b6507be0f740c8803d07121a2c66b886912e6237446d834515222b641958ae699af0b143b2875f19ae01cc69c8a6913c608f439a825899af1d943a8873d0e060b743cd47f98ff23a3a60dce9104452fee0db81b31eb52f766cf8bbd90d631425a7c2491483006c4528bcc8a5306dc0d98d391c99092600d898901c20fdc2948a4108860654220819f0342047c77482c9049226d44e285490eb221bc6f184bf15da2bac5778af3186e37f46708cf3153a34144b8897310d2237446d8daf101e2d3c6868b690e52)))) (q (q (ReplayFast.packedGroup 6 0x12d46f3812710a20314070801b07ee290415481c1149e158c214887d1a22170c7928065015a174c0a282dc949f0aa44c583f70eca1d7c16e84c10b262bac5788ce119c6293c214865d081d293e4c583f7028e152422283dd07be06441c4803d00e6335c4fa86f10d5d070606280931fc61d940e04a41896a379c0938851018a024c070801b19a21d440e08f2f0ac610a443e8d110b863a0c4dcc0ad1e49158e4c583f7028e15242228de31cee2bb45758af1186e33946708cf319c60f7c4b98d2d131e064446e88db108a00f41a28f6b1b1d07064c580c50126038400d83f7087e10b47f18fe5028e0ab42ac8c071c9239dc3f887fb146e28d43d38dfd044233846798dc516ca348c1ee83df1cce37ec6cf89730daa36e445783ad06c6070450f44b59bce049c00d88511316031404980e107ee220c31787af02da158c79785491bc62bb45758c371bfa33cc55b898f0ea212d4668498f9316367c4b889731a5a1cd449288dd0f4e096c0e188ae896b262c6f18af119c62bbc67b8aeb19c215244b382dd0286064468683dd07be01dc2ff803d0bfa0e2456a8d39096a12a466749678a92020437c8d7109823dbc10a8191036e3934488c13f027234e22b1c0c5003618bc0b687af1106379c09388511316024c1fb8c631d4610fc04086f9098620145a5856312220b8c42549118986050c2ac8d5890971dac66845639bce318c75184c30102262c4028b4b0f5e049c07087510ac60b8c668456389861be4040898b028615643b1840f1f6a28dc4c18dfd156e302a0b6cde7024e170c0b680250256188c39e8eee82db1834336873d103d03160628563012634540b68cef0da7232c323c7431bfd05b6062809302da34542b1801b0876110c08f8ee90342067c2208195085e191c34382c905a22bcc6828aeb19e615244ce88510c5e232c369897112e6248446b8957122e1c8c42546d385920b445778cf70ea21d743698911053e0a94284857d12671154125491183b6293c0f94647803605b42178443023e0b2421d82d115e634145758cf319c208845768c370a92267406280931a2a21442b18ee9021e06840cf8441032a03841fb86470eb236143a189731242255c23b824b09e2140c27f89110e5224cc0aa8da11a460f7c74d83371dcd24ce39482c905a22bac6798549133a1d644b98d8515de33dc6708aed1bfa00e46c381db03e6017c65e86110db2084c0da893111c623947784931836a24c447384531b5e2f3c407892892633214773814d1a45244612d87870db21adc3638c5f166620345c646d38db21bd40f9829f054a08a42848cf4818b024c06286d30f0334543a9c68718d51b4e062816d023e1cbc00d84431352158c21d82c91dd2043c0d0819f08820654217809301c20fdc68a88510b8233bc43987af0b86317c30686d90e0e017c25e859315da2bac5798c3719c2341412c837b0f0e08b432e8d8d1bf503160b6811f0e5e006c22189a90ac63ba401c843b059206840cf8441032a10bc07083f70a920b445768aeb15de2bcc61b8ce519c233dc682825904b608b40d880c51e8e24c40f986bb897a1b4a062c01b02da10ec221811f05921cbc070842f05a22bb461b825b036215244d485631dd200e40d0819f0126345442885c11f0a03143838af68ac7158c00d83f702da110c08f82c9135e110425f859315d61bec77481a1033e065421780931a2a1aec63586871a2a33bc63588510b8618342e7805f0e86192c30a87150e3a0a7c0aa875b0cc51aee2b1801b07ee05b4221811f059210ec4d78441097e164c5798d0515de260c5758cf315da37f461b8ee90342065421780e10a921d4c379880508de242c4868c4b1c3e24443a8875d03e60a7c116825304b21aec7cd4753803605b421784430ac6024c68a83f7023e0b2421d89af088212fc2c98aeb19e63ba40d0819f01c2191c3ac8d851c3a2da449087231c95158e2b1801b02da110c4d78ee9023e06840cf8441032a10bc21d809301c20fdc3a984c88ac7006c0b6843b07ee110c08f82c9135e110425f859315da33943978fa901c210bc6fe8ab715de260c2b1816d0036067c7748443135e047c0d08441032a10bc21d809301c20fdc3a985c11a29158e379880508de0b9c605425d9a2a344446585c31eb905b6347816d11060bf20bec25d190d05b6350816d0126006c0be81291bce111404b8d150d1e17020bec68f02f90b464ce8de284930a2c0ee8ee282fb05b4168835b133a152412487810126345466f816d01260b441ad899d0a9209243c08c731bc62bb461b80e11a2a18bc7d3872304b61ebc4288b1d15e2338c00d83f70ac605f42608d5d00ca2fe43aa8191016604fc64247818126038400d83f7088a12f403f859115e2338c0c8813511563f3c68a435b98d60bf60498d14849305b4049824918e60b4405586470e5e03844ce8de315da30dc12d825915e634145788ce315d633846728dfd0a92006c1fb8d1510a218bc2b185c31bea1e1c3ae875505fa06441ef83dd002a00f41c48b1303863e2a17ec13f02721e04533823d089e0e1c7c5801f076909260b685490126006c1fb8445022a049c524835b049222ac3ae82fd00ae191c4ce82d101c231b42b98aed15e22bcc61b8ce31a0a3704425c6d90f0d1e2678f8d148ddb178479a88ea8c8f345431785c31096183230fc4ad1d49) (q (ReplayFast.packedGroup 6 0x24c070801b07ee28a412e876502da110c21d842f0882047c77489910a9636740aa82af007239dc5768aeb1bfa08846708cf305160a246868d2307be25cc1178fbd066e1b541de88eb05fb21144f78bb484bb1cf4762416d82561a2c056412b803602b4062809310f6212c0d0812b0e920724325876b0062099c31083c68257006c04980c500ee212c0d082a9110631ac42880ad01c20fdc0958435087204a409380830a9226442b9803915d62bbc5788cf319ee338c0c888ab02721cf416e8d0b097a1e6461386d9036606dc10a8d391c9a321436a89728257006c04980c51096068431787af110631ac42880ad01c20fdc0958991166e0ec46f3412b85520fdc21f82ef05c60bd404185590286064451b8a3519c630dc6fe8ce1156e343469183df1bf60cdc18281b306f62abc3d38945115e12dc50840ad80ee0314049801b025605b468a80ad05fa13643a4825d078e068422285a71dd6099a2d3c7010e921e646f385a705f21dba2d3c70101560a4c3ef8c5c85fb024c06280770e021db417e879889b3006c03b816d03420aa409580c50e02024c07083f710a202b426c8435084604a408a8127028e152401c857315d62bc411086fb19c606440328c7500ea184462f82dd0b9e20343b282890cc608bc77f44d9818a01dc380809305fa1e6426c8d110b861c5432544d9818a024c03b870105fa1e643a8801b025605b4056899110a206841548e1d0a9211146f18aeb19e625cc46b8cb119da0d6e26c88d485fb031439e40ad83421c0421f82f50b4e2bdc67680ad0fba17b4308416d818a1c040498ed88257031417e862f0b8205b47744077818a024c03b835b0e9234540958c6b0036024c0628c2903831a2c0d0412b80ee024c062835b1a2a21e46778c6b11021d2400d85ff0b8606840e0864b01a2099c1e38eeb025611140518f2486b701dc0628093003621cc5b48443023e0d6c057891d1a2902be16082af015d247667787af10a2006c2208805088612fc21d81a1085e031404980e107ee2d945768aeb15de37f46708a9d156e2dd45bb891d1e192dde3ba8cd096eb05540a68b51015e0c140428fc896d321cc03b868b06b52d964d18f110b2613040574873812621cc68a4b4f988e2f4c6288a41925622cc4a449b98eda3342439c077018a024c00d876d19a20684062809300ee0d6c43c8cef0b861db466882a910e62204070801b07ee051c0e089a3137210d408a84bf0b262bc4671819100ca300462f49b98036031403b835b10f233bc2e180930eda33440e089a31102051c15487af10e6214407083f7088a26e40068eeb012e1d2c16b82e918be1834325891d1e22130436c85cf0c2a2bb45758aef1bfa338437d8983156e0f741ef86631cda0e1c3b0890b121a121c6dc49b99f623c9426080651af6164a0e0c43f05ea2bdc4dc4077818a024c00d81c100ee06842ff487d924222c44ab4077803601dc1e3868b012603140e085ff00ee2d3c68a801b148210a443e8d110b8638cc38182671dd626e2520cf2f132e0fdc2a484451bc6051c70e88510e9203845758af119c233cc67183dd07be06441c4803d1c96248438b896d0f32236446e8ceb0e0517fe3a4877f0e2e1c544ab8e4b0f86192a03bc0c501262d3c79789970382345442880e100360fdc441862f1482293c2a487af0bfe01dc1e345ff85ae0ba40a184c1010235ec2c840778a9203140498f2f132e038400d83f70b1e2bb45758aef15e237f46708cf71306338c5b282dd028634341ee83df032217fc2fe8389071600f403b8c471a72314446c8341198e242a5b2c01b088a0fdc26086f901023dbc0c88e45027e04e46238a8d17160c5c7cc4b4f812603140e08d1510a2038400d83f7087210fc2168b4f0d162d760a38ae91fc63f942618fe90eca15640c88a351472088467086fb19ee2a746e2828907ba2d9469183df1b2e0774061838b066e3ef41b987fb16c2279c58a861b0cc52d3e00d842d087e10e404980c503823454428874901c20fdc3178ea118c61ebc261807f14821be452782ef1fee0b8a527c7491c75290604980c51a2a18bc2e0816c8383024c0e08d1492cf0aa44378a4f0ac50706062809301c2006c1fb88510382110c21d842f0882068408f8cd1096b262c2a484bf0b162bb46fe8ab715d633cc61b875112e634b446e8daf108a37cc4c741c190a212d44b38a410d160702520c98b018a024c070801b07ee0aa457b8a41084604a40a38549031215cc16e8af118ea3f5a520caf7055200e44c580e107ee3bac16b82e9149e05142a5858f15e2338c2078d3d085107064b384b510a2262c0628093003633440e08a41084604a40c4876e94830314049885103823cbc66887510072006c4c580e107ee3bac3a587a10e0613043b787150b2605143258af10b86338c688840f1a790706062809319a21d444c580e100360fdc21c843f085a3f8c7f281c1028e3fa42ac8c070e9639243fd87a1146a28e436c870319ee130c7db821692cf12d4428898b018a024c070801b07ee220c31787af0b8229041548af70a922cdc21a8129097e020c4028d0315de2bc467b898319c60b9c0c88d5f1156259c16e4b37855203847758de305ae0ba4578814301023f5a57bc4391dd60bba520c0c50126212a2e0c0c50b82179c52d8edc896b12d43458a4095ab0c0c25c83729483) (ReplayFast.packedGroup 6 0xec421d4931849a029c16c81a68ddb26d4376491d8e3630fa3a7c68f0bd301dc5d680190eee01dc00c8c6b0bd21d3a3b4c7c917ce23423a7c01918d61da438786728ddb01dc68a8cef0b861d0c6c042fd80322704021c0771a2a33bc2e18a248033006c00c842f0d1e010a0a6c5c31a22345205dc8831a29010e00c88830086345200cc0770036284422182fd01761a1c3a780771422247432886151b02006400d84430a92267422080bb10de1d6402183f71a2a171441088950f961f7c0a68293197a1644575822119c21bec67981531b0a25cc490895717ee31f423e893102aa3a6c376866292630b5475c4293814e0a4a0a6c04300321d3c68a80bb00ee284448e8651104222543ee87cb0036110c2a4899d088210ec437875907ee378c5768aeb15de2bcc6fe8ce119e633dc68281531b0a25cc4908957119a092c278814d197a161c67686d90f0e1ca4498821309121b54773493190de0944498414d8e9e006400d8a110886267421d814d017524763a7874282a7054c422c33507bd05366d082d902991d3e508801b088601dc42282fd85520af416782c90e9e006c50882fd0885053603b814c908b02ec3438845003202ec437875900362844221899d0a9210ec6f18aeb19e625cc46b8af31a0a2bbc67b86fb19c21104021807707ee345460986511b02208444a86150b8a1f2c48e86d919da245c23888d4923b267443787590f0e1cbc393891d0cc6348c3688ee6923b04d40aa82d5034e019404880a7001e12f410b81b11691211600c80bb10de1d6400d8a11088626742a4843b1bc62bac679897311ae2bcc68280430e461e1c36c8ced122e11c446a8e1d1a29006605d868700311d3e328891d1b01006600d8a11088210ec22180bb008601dc1fb8019108a0aa415e82cf0592029c3a78ab9834e36042e2824c908b00642a4899d0eb2340c5758cf31b0a24844228c131c9521163a18019897e15244ce886f0eb2162c5768aeb15de2bcc6708cf3153a260c6828d8509b221a44b9892311ba374400c87fb15ee35743d382a9059e22bc0538303141e069c0e287c1826a37ea00cc97311b6243437489e31b3e2ae442283070f820dcc00c85ba95ef12fc4ce87fb11fe3ebc6af4a118d1e02ea43cc1b515a120ce0a48cd48ff3073c116826e8c47229c31182768d770b940d340bb817617c603b8bac817702ec3a145c988d6092a11fc30706e502ee0218d150ff2010c2f888790036110c21d844100ee0fdc43d80bb0c5d04ae11f829e817726743a286bb03921c4c386864f0b923b7c13d85eb001a00e4455812b1e8e2cd405d8b1b0c311fe62f8801b088615243a1801b0882110c25f843b133a0fdc2c58aef1306010c43c88050de6242c46e846f15da339439182e71b7a20cc3fc48799a2a01dc3178f7f0b86193c332860d0fd302447664509854a0a7c284857c8dcf124c32a45f18d4217c236dc9091cc225b22f8c0430be23452312cb1918a117c603b8f230c5d010e03b801b114a010c217868f0d420dd65d6870f0c9e3f4c5bd40438be21a1c03b80431b020dd44e885f10d1e171431282a9057a0b3c12680a7034d189600d8077008636042e283f713120dd44e889c50be21a3c6098651087621bc3ac8549114a378c5758af319c233cc68286db0e5e189c00785770122180c31287ad0fd204d40aa82d5034d1b6e2e287590f0e1b643138577801e024477c40438be21a1c02142fd85921d12021c01b00ee26241ba89d1138a17c434784410876229402182a9057a0b3c0a6c0a70e0e21e2021c72307ee1a3c3ac85491bc62bb45758af31bfa33cc6828d850f0e2484491886f0eb233cc4b986c70db2136467082210e261c3c32785c50b860bf4007809118be3f04414814d070a010a17ec6c70166010c1c2882901be1eb409a815b0f960f7c691828b1dce23ac02386eb0aee2eda021c3d907ba010c19983371f7a23ac17e83b68be301dc5088bac82571524164872f0ae61aec5758af115e609dc1108ce11a0a229c3ae87870db61b9c2fd85f10bfa1abc59a8001000a053c19a8d35009a04ac2588f94955f076c1114a1186ea27444e2801b155e28442a488a5131201dc1fb8745059215cc5798d0515ed2cd67a380e9166303ec4fa46bb859215242b98af31a0a2bbc67b8aeb19c22bb467286ba95ef1c8c38681c9161e19e46e1864f03323b7c0b2819b0f0e00cc36c86f51fc12abe3508a1180ee2eb400d88a500ee17a43b4870d1cc51da603b85e71e66003a2f4c6230c9e170c3868b7b0e2219cc06a85e516610dd600d807706ea276c2f4842f0d1e26f22f4c5e90d0e1da248ec62704ee069c12680331d191da61ba89db00ee26f22f4c37513b6006c452898900ee0fdc3b48d810ca217142e18bad0d1e110443787590a9230c438a86270e3a1eb400785e90122184438488ab057a3cac0aa8aeb19c233cc3f448ab849a07cc16c829e90f3069c439cca504991da61ba89db0e85188637b80a71b65153e2a783871c9d17064928ad08b4f22cc422876889b3153c7b443c791fe3ad20e0c37306e20cd47de416d916a251a095ca9f1f9221941c5892310662cea062c6d91ef502b6118854d0511024e55b8c4280ef024c68a80ad00ee0314049801b025607040b681a083831d2477d877f0c9600c438b8b34825704ac056801b038204ac4288077018a))) (q (q (ReplayFast.packedGroup 6 0x151c220801907ee265c437876502a625cc434866311b61aac2f08b05164906261798fe681d303a47c7414793ae28a20a2c01b0086110c22084bf085e10ec00c807707ee262445289bf139615242c58aed15d6338437d8cf3028e0bb43a586511b0218540a285ab0b8a20742d3818910de063c3b2815312e621a433188db13cd051e00d8043088610bc00c89bf0a9226241fb8441097e10ec4e5858b15d61bec6708aed114a01dc39386511b0218542d585c5028e062443785630b4e0b0425a806500f21f040d3456390de068c4eb87970c221d940aa85cf0cc512d600d8043085e00644df8077114a1c9c6c085c5031221bc0a389cb088615244c483f7088212fc21d858b15da194430a881d0b562bbc54e8cf715d633cc1108af30ac61e6c2bb8751096a1dbc059897301f6063c6a78adf11fe3f222b1c01b008610bc00c89bf00ee22943938d810b8a06244378147088615244c483f7088212fc21d89cb0b162bbc4c18cf715d6338436c8609042e33a40d381b30f81062676f8bb0828f006403b865105e6029c3818f57034d010e3a2868b00850396789859309820b72071c9971bc5010e00d83f70b2e1d1400c80e51e5e038c214843503121c9c0a0814d028e010a29fcab71c6a0eec1c48b4e828f13042a38147132e21bc3b2859115d608846708cf31b8e0a2468683df07ba21a40ee81df07120d1411d8d37152906260c480e50085062607180e50e4e01dc0c486511b021c6c2e18e4a8313006c214874510de10d407a80190b2e0394797872712ce158c3a8877e829b0ba47f3414185ae38fa071c0e301ca053439380771b01038e00c859701ca3cbc3a2872700ee006c1fb84451b0219442e186150a7e265c2a480e31a0605040c48aeb0eca04ec67989211b0914fe03b87891b010cae6778d1481c7170c222899701c61c6c09dc9570a4e234a072c0e50d161d12072c01900ee1c9c00d86510c2a36044df89890e8a165c1fb813b01ca10a421a81470a9221bc0a282b91e221d94575822119c21bec6798dc707be198c4348973008e12141a286d110ed05162e28ff30ede2d9c16b845708aa15f4120862705420a8c078c057001d039609d801900ee1c9c00d8d810ca218544e589bf13121d142cb84bf0312108c19582b9028a152c3b28f0f15d62bbc578822119ee338c6e382890a7e01fc6cb840f03ba03c407281051a72085c2fcc6f113c514fe1748703078f1c543cd432b897e3fcc7f782cb00fe3c3c67c8e6483130fdc0a384450a9221bc0a082b91e561d94575822119c21bec6798d5302a60f74331897309b221a406186d10bf105062e28c931fe504ee00c89cb137e1d142cb801b07ee0cac00c89cb0b2e0b1403b8727003636042d58651137e26243a283f701c6108c07a8e7902763fcc38181450ba601943138ef8827703d41628d8315e2338c5778a9d15d633cc25f807f081e04ec0a0865f0cba062437886e51aba151429f8fbd06e61fc41e341899b062bbc67b84bf1a0e085c0db81b31aba311c2a28f9e81c70fdc1628d8315e2338c577898319ee2bac6798ce1097e051c2a4886f031207440a98ff300fe064407180ef1a72219c37886e513c5219e5288ce9042a298436781f08f03214468a474f82ea3aba0c4c9a3088a0622195c429086a03d419545978e4e1d3c2f8868b003201dc4ac8d810ca2006c4dc85c30b2e1db438d8cef1a611d4e1718f368e9f1c9c00c895900ee19443a782ef1df51d3e00c80770e4e1d3c6c085ab0ca2185400d842d0e8a10fc4ac843907ee1a2c15680f50ab21d940a3886f1fca2d74724898b1cf228d473b8c0719c21bec67987f102a6198c4b986d113cd1d3e00c89591fc51d1639385f089df0b8c277472780321cf2376c07f131603d42ac814318de103c51b8a35186e37f46728ce104b63ea40db8dfb10d6024a350c1a7039e3b7a311c37106e60cdc1838c508bd31afc233887e890724bc4bf41d18a820ccc1ef401983a2006424189b50f0112263e186468907074400c84830bd234544e986870036110c00c807709120af416786228913006c2218441097e074440286f3087626a4217801907ee360c5768aef1bfa33dc54e8983121a0b9c674890b116e1a840428217042a0dc41b984890daa0cd419b830511da2ebc5218ae7000e07340748ab68d43006c2218441087610bc00c80770c462eb400d83f7003207443798805135212fc6c18aef13060b9c35087448c47188c4ba46a1897e26a46c18aef1306242c5798d050e5e1e1c3668ce915d633845768ce51bfa30dc2a38b3313c62e4443886a11e320f7c07d833701251a860a4814f04fa34e407d82588d1f261438b897e8bd31a840e8448383a200643a94375916a120a0e8c01b03a20064440842f00ee1a3c1ba41d180320744376452f8e2a247217ec0a70e0e184a0e8c2fd1352006c3a78441087617a400c807707ee28445128d1513a612fc57b86511b02171458d82bd02aa151c3ad8f2b15da2bac5778af31bfa088467089831a0a0a2414581d10dee1e1c674872710ce21b419b83de83a308b415e89a9014e0b940d3826f01ae07442bb852f0db213c428284ff0f0e1c544c3872711ae24244a288b71c0a08ec5338adb03da114a58dc2d5049a24c40d38091001e27c45a44af794221d12512ca11003201dc67787451825284617e801b0e9e) (ReplayFast.packedGroup 6 0x110c00c8bb716ae2fdc5fdc6930d0217bc5df4bf785621cb43c34be790d63f325dfcecf035a045c76f4bb799e62d744ca8b9105e2110c00c8b9b176225cc435816b0bde06b25d8c2f1088614e42ac816b11062d7c1f880cf16d52e6e340801897232d7422180190dee0adc5bc8989139a2704395875d0f0e2d5c3408cf311b222a44288fcd11052de622188ac8753137c1d48e2096ef211c6214b75908620c43d34b69986e2c725b3c4e11a7e08ac028849703f92d9617884e10b512d762218f5096a3055476b4b4f887222b24b3c16903590a564d48567021a259c14a826a9693038475f4b3b82d23b7c0b281d31e912cde6238ef2966b2fa41454b1b88aa125c51d4ae185e22b82135cc8708ea00b40ec826a961b1dbc1524ae18856397a370c5a9092e33222e8c6e10ba2236c5704b0580920ef257bc705139e284456fc70d0f3d2b5e6d382af04ad2b364e38a958e7e388a530c73d1fe128961578a249487271c3a48e22944b0a0c17f8ca29423273c3d049a988422c324c3c10d1cb510762c7886308390a560f98295001e04640d2496782ce2c346c3810d02323c5a4a2c1690545247619383a691a7234c13781cf18fa09340fa829e91a7364408b88aa8d271a4c44ac69f0031098e1c3826290ef232c4ab486d89ee030c61a45178a8e055414444fd929a2acc5ef449194ee2bca241c75d0eb631aa130c9b71851089640d861d1e020e5a0fbc9af1a05044e4d78f2a81071d1c63e851704c209ac291852b04ce07dc04184831942089408985ef0d3a272c3d044838e8e04b40fb444b826e34e21e8c76f053d020e251848f0922132c246808314b6088c096c3d100321a8c35287028107104c0708d87057204b46c681430b122bc46718e4900ca020c111870307a208d63528018825b04b46f38235019e003c012822307a31a6c34b8702846b0fd41f5844b0d0a220a096c009001a04b400c844b07d60fcc41183a483ef31f423e82670a56148c13582610a2e042c08b8d91023e09dc0fb8223190e128c67a848f0926132c246823507a2225c03184fd0d06120a27ec89710ee10bc61c8e8107d5120e2f38695110621da1e8c86d081a1b6401c80e109fa36340318d870b162bb45758aef1bfa338454e898307a205540a485e7100a24345a88c4b060a3ef41c383d9077620d456143d1881a162c5778983153a2bac6708aed1bfa1b6424185e7100a0f7448683870712312c1e88dfa90db26244d789970cc113f60708135049a3b7c2418989135e265c61444838a8e10342c58aed15d62bbc6fe8ce1153a0f741ef838707120cdc6d788471bf60f44340870287a3201403e81c0846b1b64070885110da08d44da8482846b21444368877081a00e44cb886b10ca1524437858b1dbe2bb457780631b0e37f454e89830bce36bc4028847121627bc3d3895f046a0f441d6836c846b37f41da8305060627d4667823509f921de44b842f07e521b6428840d108226b44368877112e0fd43378d87070a152c1dd80490b1521de20688631b5e3b7c6fe8d8d197d21c65ca8dfd077521b642e88590cdd1696430885f02f1142e2b385210a223884436850b0b461694352816710e2126c14e487187e60fac41183a5019e06aa285c86d0a161a94215450b90da388429086a50ace059c16f8871091e12441f983eb1b0e208c28548718ace10ac16f85a890db1dbc4e182e30e7e1dfa3e0c49d0fca19523c4c2e31a160a8a3a2c5e7001d142e06c850a8e4f265c2a58d028e2b1bc40e6468b83be07746a546578eaa2cca2fdc69b003104ae0b7812a8be3340c2c884350156128c0a545778c3e0702245c333091512b62f380970c2101de256833311ba2b4a021c7130545006e3808f048033006402189cf1a2a00643458043139e1c9c2bb86610036110432b8085028e10bc2f8815500ee36042d5843b08863b1417683f70552151c25e858915d63384579885119de054c1ee81d10f5e0e241c38dfb1f7a03ec0d989fc8aef15dc00c80430e2915de00c8043139e1a2c0a3801b085e1d140aa886f0e4e158c2218547088210ec03b83f70ca23bec2bb88210552068c17684bd112a16243ef8aeb15de323c1108ce119ee2a740428289015a348c1178e850bf6070238ac9cf1a291aae25e83728d171d1434586578032010c4e787270e021e6403b83208b2f1dac3cc432580fe03d42ac82bf1c920c9451e838715ad063e0778e86828b3ac45614043803201dc00d83f70086110c2178441097e0514402818f0e4e37643a285970cc202146c085ab18520aa44eb82ed0a8e05542c48aeb15de088467b8a451a0e3dbc10a860103ba195c771466185e630a22cbc745031e051400c80430e4e006c2208805088612fc217843b00ee0fdc4cb854910de158c3288577010a2b3415489d705da03946b8815515d606d40d98ee104420cd4771457785e63bea2b1c7510eca275c3bf44b585e638ea0c7c01b008611040a28805088612fc217843b003201dc1fb8989137e272c2a4858b15da2bbc4c182e70e4e19446c086150b5620742d3874510de35743b289d70cc10516021801900ee05143938189031e0bb43bf87150e32193413785c513e1063e00d8043088600640a2872703120b0422084bf085e01dc1fb8c130ca218540a385470b122bac67086fb19e60cac39385f10036010c21781550886)) (q (ReplayFast.packedGroup 6 0x2bb4672872b02062534424843b090622a2081c0190e562edc15e8021131212fc2c98aed19ca35a45778983153a33dc6fe89db0bf607a43ab8483050a040c4a78339018222d45998bd30d5e1bfc628892b0fe213e448583bb0fae03fc076837100da27d237fc8b50d5e292c45b8819124e0eec6dc810101fe3ce219cc9890bf62edc01082bd00321cac0f48483050a040c3ad875713b617bc19c41038206006219cc019097e164c5768ce51ad22bbc4c18a9d15d633846fe8c37129e22d445b8b3317a62a3437f8db91256150c40a8819067223ec3de8333085e22a23decad307b209e4217816b0f790ce6485848706711bfe54684bf0a7a249c27c8c510fe2242c3ea87d706730f641b8836d02d6005c18c8cb507750a163c181e980321cac5db82bd0042262425f859315e634145768ce515d6088461b89db0bf61e1c34986810dee1ba436e85ef0dfe253c48188fd03d20a1427d86af1b7228cc2a18acb05160ce419980bd02b10a161428287026a151c21787bd835a06a417280e104b107a65778a9d15d6088425f86af14361ef46dc848503d20dc41b68017010d1ef6228853d09f627b402082888dff006431e8831109210ec72a82e504b208c4364cb3317a624aa010c5fb13122edc15e8019138a274c395854b0eba301c5768aeb15de2bcc6fe8ce5044233846798a9d1a0a1e1c34986810042335414586c9044a248c49282a708761bfc4a788a910a2220c1ee83df01860cdc1ca8aad16e91bfe49186c90d6a2ccc56c8b450dfe12f40ef82090b8223042328c5106d61f4c1b942a780321cac424894f0d6a33245c84225803225c44a6885102072124060c43b115100864c48bb7057a274c3ae8019138a1cac6038af31a0a1e1c575822115da33946fe85fb19521bac36f8cc9087626245db82bd13a61d7400c89c50e56301c5798d050f0e32a436f86eb044a1a4c36c868115de2a745758cf315da339462c854b0bf6040c010884311522144441897112e6053c0a48d930f9e1f5c357836d06e2005c4fa40218e5632b457c80210006030432087bd0b7d00866568af915b62c543578a33129a248c30e86410b561ef430985bf1b2601940008021054e0562081c989138a274c6038aed1bfa3394575822119522edc15e875d00321cac5798d050f0e1bac36f8cc9044a04d4340869315de2a742a585fb01c202d431e8ecf035225344a782fb00ca249459986af1aaa2e0c5158a33050e040c0ef81dd003a2b3c0ac836b06e6230419b880699931d745db854b00321cac15e8849129a253c4928b330d5e2ea41e08cc7020203fc076823b13ea07741434cc79a4e312c4634ca9826a00644e2872b176e0af44e9875d1312301c5798d050d261a043c38aed19ca31646fe8c370bf617bc17e82930b56179c66381ad03520b94070803104b2096c007822f0d6e0434424894d077a19044918ca91bad331e2fd8019138a1cac4e98989180e1a4c17e85ab0bde04d43408aed19ca31646fe842f0876053c0a48849129a248c65a83bd0c820c147184cb581c2040435d4225826a00644e2872b176e0af44e9875d1312301c5798d050d261a043c38aed19ca37f461b85fb094a12c425e85ef05fa0a4c2f38225085e10ec0a78149109225344928c93959e3ef462380ff077908960d681a905ca0384018825904b6003c11886b7021a2b3c42489f3044931be21d8e54980f274c5db854b13120af42c74bd7895639425dfc0c309ee32d25dbc5fb0aa1112e09e844a97232b647c04a71870a20a2112cdd70779031e063822492c708c412c455784aa09e4108406f80de3a120e0c3f9038115462a889cd16f115465ae8b91176e2efc158896300321cb44ca8a710aae128c5eb8bf716b22d8c61b8cc3180e12bc25d8c6f16ea22bc118855104ae080c1434c6f803233942578c62980f2e445ae8bb7177e0ac44b1855709462f5c538844305e2128c00c899517ee2d64672869300321cb44ca80a7035e06b46038009005a04646378f48980f1a0476f4bd788861b6437b86f305e2029c5d8c1af12d706b4078c22b0452032c01680f092c70064396899517da33cc68287870dee1b743798bd68aaf2d745c88a71176e2efc00c82b1132a110c2ab86d90dee1b7437982f1014e2f5c0d781ad04421a0409a82f117623b7c145802d155d155e00c872d056226545fb8b5916b633944c18d6919ca30dc00c89630aae25ac48488dd115221444b88d9f124a22bc0e18c6304b618fc360496b916a3d146cf496399ca00645ba87a71246251c45a86af11b63d144b545578aae154445788b71296258c4844bbf80322d745c88a71176e26545bc89cd0e56110c1758c07177e2d646728c92997f06b40d580911b2132f67678d91012205940d64cbb90ca367a649c73b0a3e31be23e8c6d9092318a603c6f7180d2efe3c386930d020adc0538bbe98c735a44a68ed5129d317e4ca8b5916ae3394679894f1ba225ca61ac85118a5301e37980a7035e301c0d64bb788863c1a5c8c4430eba120c7c44a7196ba110c53888d91e0d29c62218f0717220bc43e58b5d088626545db86d90dba1bcc05381ad035e301c1588bd719e62f9c0b5889702c600c45384bd785e2110c05381af01c206b45368bd714de006439586811caa3b7c4248011129e17a412d4c078de6364402d8620976f2d744ca8b9105e2) (ReplayFast.packedGroup 6 0xc43064417885222a2010c019082e1a6c35d887b082e28143068031006a008438488a7100e06bc629821f03d20e0a403c4170042281430680310d7621ec38488a7100e1102010ca050c1a1aec43d8417006a002c01087790eee2edc519854b040a1102010ca050c1a1aec43d8417006a002c33d867302d605a45db854714660fdc2208021040a23bc2974a3398a607a448a8d32882f28143068031006600d42d5887b0d761c04381876b0cf619cc30a870f0e3a27b4260841702d20ad451981af0f2e314a519c01907ee10ec0cd826f0efe040451544178e061c0443d89ed0982002c00480190596105c03f8a33080e05ec47e80f7115210d468a8a2b8032272c50d873710922bb462c8640882f21ec4f682cb0982002c0048417145605ec519c4291ded28ae43d89ed026a00640bc88fd080e28aa20bc87b13da0b2c2608135082e0062502c87b0d76002c00c806501422fe404e8027004a17ec38084c30ed619ec33981350e1e1c744f682cb082f105c50288fd145703dc0c88ce315e2345450dc9890b25281620b8135003234543cb89cb137e09bc6ce80f71af527b64ac8d14924f272c68a48fd85ae09ba421c9891a29201e0f48d148d771844015860a8673260c577432b936a1322142cbb7057a0a145b18c810b1e07a41fb8205176e1004633428583d22edc69d80190d361aec0f48bb7057a081414284bd06721bd436c809d0c26171c195433980322edc15e88fd15de33dc5758221002200245fb87870d361a4c6c886390c76027440a8339026a06a4217814f029234e45238a6913c607841438cdd04250ce6575822115da37f415e833905111aee5db82bd03d20a1457582210012006434d85ef0d762fdc3c384830e4604d46f487bc87c707a426442a78012073c24182e5026a306a102cbb7057a07a44ce820504422bac142cd3b0b1d08163ae8bb7133a07a415e8019054e0a2c34d8d3b102a0f8c080872d0b1e2bb45798c371a0a096c5fb86d9040a0a121f1c019176e0af44ce875d054e3354145869b0d2602740ed822d1086201c3de81cf05ca2bcc39183e30445210e00c8bb7057a00444ce875d054e3354145869b108610bc0f488151a7612f474d81dd0b222bb45758af31bfa338468288fd0d5e2efc4fa83d707ba02dc19b886516ee0ce2421c019176e0af44ce875d054e1a6c0048d9103d21a4c340809d1a76002c0d48f4102d612f42c88aeb15e63384682884311fb1c94375878690872edc74d8cd5177e30d41ee4815887622b2403c00b04ee073c1728c87094616323dec0091b22073c172826e854f0a9c09a875d176e267400481e9057a006434d86930bde34ec24186bb17ee2d8c64081f70e0e0a1235dc6d903d20a12241cd910d750a1600c85ef0d260a12153c1350eba2edc4ce81e9057a006425e86931a7616445768af31bfa339468284830e561e1c34d86d90dee1b7c04e8613006206a4153843a89072edc15e899d097a07a43498d3b0b222bcc6828aed1bfa04d43de804103c2120a3fcc42f1159120e3ae8bb7133a004400482bd00321a6c241809d17ee1e1c6c8852b0e4a18e431d81a90d5e0eec217838913e91ef60f48bb7097a1a4c15e899d1a7616445778cf715e634145768dfd026a1d74008800900321a6c241809d17ee1e1c10a852b18fa364431c863b00da11f40d483bb077a10bc18182628d4305244fa448380321a6c04e86d9050b184c2e38c028213077c0f08ac90211040e5db810308020fdc61c88a883d32e6c5db81030802220c1fb88a8820717ec4c48bb7057a006401084bf020626d42a5875d03ee2bb45758aef15e630dc6fe822119e62a7468281e9085e10ec1428b9b09061e1c39187250c7218ec35087bd19aa0a1c020814903c21abc4fa830500f23fb41dc47bd857a1d742a581f715e634143c38aef19ee2bac679822115da37f425f833904ea02f410a821300ee01e450288db17ce36ba19cce9b06711d6e2f38e108d431a4c4528bb700320b942f786a1034e364437fc5e718551a861728135032a3b7c3fc8cd489071b6437b86f30c420b9419dc0a70bce3f846c886a084cf3b7c0d341e980321a045db8021057a040c4da854b03ee2bcc6828aeb19e608845768dfd186e1d742fd8989003207a41428267026a057c0b28cd51b223d0437b8e9b0f0e18e431d872506732efc1dd42858eba2edc2a582bd00321cb45fb810112c61bdc37486dd04b609641178b330d5e278c5558a4b1bae0ef41da8847106a327c4f7886b072d099e2fd801904ce0b945fd426783d22edc01082bd020626d42a581f715e634145778cf715da37f43ae84bf0bf6262400c86f70f0e1a4c31c863b0e4a099c04e828484cf32f413381a8850b0194048800f01663cec6c441e98bf62edc01082bd020626d42a581f715e634140f4852b0eba262400c8bf70dee1bcc2f781a9021a046400785e70c4107a608185fb176e008415e89b50a9607dc5798d0515d63384110875d1312006409a816b1dbe335414580110a562fdc11786f70dd21b7479886af10ca27d402383de820700643958bb7004212fc2fd8989057a164c5768aef15e630dc6728a9d1a0a35a4081894b129a22d44188849087607a43c386810c7a1bdc36e8e5505ca096412d8b33046217a46288db9003e005419d836a83d317ec00c8989176e0af401084bf0b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c4689402793da1dac53886030042179449380110016002400c80271492184c2d585c7006600c43d6880d0c5219e409a817b0ee60b742e981790e461c44115822319421e7c07b82c5080e128c0ed8989137e273c50d854915da2bac5778c3719ca338412c8d6907c222a44148435070a139c03b83dd07ae11744358ac313de08cc66743e194362bb46fe8019109238d45158e05047a3e4c30e417b8ed618a433c8927003205ec7f082e90e6e0a44424841311520f8468a8829131226fc4908d9d0a4b33044a6441793f62bb2148c4231151009e3b58a710c0600842f289270016002400c82cb052222a468a83f7086a108c4c489bf139e347403f85491a062bc4671802702f6050c33c81910c5203dc3d685c7064e1f2429288d0804f0b2c2a48d0315e2338c03f80270c26171c01980310f5a174c31480f71f55009e16585491a062bc46718aef13062bb46728c59186e01fc0088027004a174c07b873704b2096c0c88d69017a379409f84170c2a27d4642864117921fc45ba45d38e82090447e4417832218d46f2813f02721c743878d7d11fa2be47b585be852329c4165876b0c0600842f289270022002c00480191092104c07c841700ca2fe40138025097a301c2e982910cf218a438e870f0f5a23f43cc87af0e6e286c4c489cf15da30dc6fe8ce504b20eec7b580c309ee08f42df8afb14cd174e00c80f9082621241658c1b1346174c7878143026e04f45768633188e37f4672894d15560eec40c84f9072d306e3b589cf17fe306c3cc4c07803203e4209884905961dac61a8c390cf204d40bd8e49146628dc4e78c371bfa31643cc8c07077530e625e801901f2104c42482cb0c2a1c3c3cc8989139e164c2e98aed15de04dc09e8c5919ee27d43208d970e621aba61ac4bd003203e420982cb0ed60a4433c86150e3a1c3c47e8a2b0f310a4620982cb0ed6006409a866714660a444e78798882f29c400c80f90042179449388490ed6180c00886130b8e1eb43148679082e05e414887991fde26fc39b8c3485231dac33c8179003203e442487230e821c4461a89bf19ce0a443cf4c3588260b2c2a489910ae63fac5768067186e37f412c8e351eda365220bc76b0c5219e4005800902f6105c3cc879f18370be43a044178ed618a433c8135003203e420982cb131226fc68e854b0b222bc4671840f082d301e39187410c82258c0634a718c0600842f289270b9e0044004809d0c2616ac2e380330f5a18a43b58679161e301c0608b0514e22562582c2f31fc129c63148b0f056a1dac33c816b0a8e301c4c483fb0b1e2bb45758af319c222a46fe80191092273c4df876b0c5219e40b584410336169c3cd8b050e2229c41dd4c0798a6066c3cf452f8e3614bc4be88f497ef0fdc16584c11346164c5788ce315de260c5768dfd088a2adc1c481431ef206443da806718920c5a5c1c01901f20fdc1098217007601fc2148ab707123de462387b517052f9e3b490008c071c0c38080210c0e1b6449385cf0022002400c88a91a2a0fdc4c489590f2e34744df8603087610bc22085490b162bb45758aef15e637f46708cf7130633a4582876905820ad45c8cd9102d2069a582c01901c203b40d3813502d237ec43588650f4e2b0c4fa81dd00da01323b4cce91092349c55b83bb1c6a0ef47bc83890fe20d9c3d381e30429180e68a89bf0e0634744ac898911520fdc38080210c06181c36c85e5124e004400c82cb0ed210a421a854901f221242c88aed15de37f44c18ab707760ef47bc83890f6a2c140338c4717072a34628831711b23aaa582c7031a3a25641658989137e15242c88af119c62bbc67b801901f21e5c3b586d916ee3fac0c8866702861a9a3b4cd1512b20b2c3c889bf1a3a1e5c45483f70ed61b64493800918022c14070802f16ee2e642e981350cf218a43b487ac96ef25641658d1d00321cdc50d8aed15de2bc461b8cf719c6096410a8191045a09d40ed8135053d2c161658d15131222a41fb800b0012006440387ad0c5219e409a8a33084605ec2a48d0315de2bc467b8ce3042e06440d880f71d71201e0818301064e03e44248b050b25040e01b87c908f62342010c6bb0042040c380876b100e19cc31487ad0b8e18340148769124d28ce07c85d2900f040c35d876b0e061c0451988070db2002c004801910a231ac441862f0f5e171c306806517f20274014840309862ddc4c58b8317220b2c2a48d0315de2bc467b8ce3042e08542948e3d0e823994137827b02f609025c8c4030ed600440058009003225643bf8e3d0e1e1c4c15f80f704f604d40bd8191146a28e46708cf7042a076c15085391bf62d3a5c1c98b0986100c3d786d9002200643cb8b8305c60bbc2ac81430f9222b439b88b1087221247df894e97070aa44c584c3080615246818aed15de2bc46728cf719c6085c10a852905ae050c6cb8bd7032218ec31e8dbc8a53152407b81b70322357c09f81390a512dde26184030ed6006460489cb055222b43e488b10b42265c2a484451a062bbc5788cf71306338c10b82151212236c46e8b7705ae03dc0db8191027e359a5bbc2f90a55040e00c81030c5e171c306869b013921de4e28876968b2edc2a38204820717ec0818c2a946700cc013860c8207008404e81690c1a171c3d688a91a2a040c2204a058b8e18a43d64807804a) (q (ReplayFast.packedGroup 6 0x2c45488830c5e21d448e43e18cda19c41944271897a164a010c027024600842fd827086a713042c84329853e125c1514325853e0a8c191c49703f509c6004809d05aa2e42010c123004e00840058009176e09c44ce875d0a960a145fc81031b22110419281a884e3009c00c869b024609c40058027001236447a083e3088109c60138123004217940058009003213240f489d317f21a6c6c88441163e400401a8fd8809b07740368335029e0132091c02700421794081809d024609c45db82fb064610bc1f0844084e309c463583291a2909c6081809d02d21544013812305860064080899d04e222b421783531bc6124458e43538206027401085e502d20d4c3098027024609c43848551133a1b64161801902021cb400883f7085e11046f18549097a2bb45758aef15e630dc6fe8ce1153a341412c87870eaa195c4f186af145e0f0423b8849108e20d46018781119631443e48dfb066e0c0405e815700da0daa138c103013a05a401085e506a6184c0918271004d154622182df0359139e26082c302021cb41fd8de315da2bbc5798c371bfa260c682825904b61e1c0da87550cae1abc5d483c108ee211c41a88c91aae242223bcf6d1c6a08f2138c9890db20b0c00c81010e5a1c244e289d1122a212413888830c5e378c3d783fc84e30064424877902d20b0c04e81010e5a002c33c86290e3a1eb43d783fd1bc610bc28381a904e200bc25e8d3284e3378c60e858d081a14e413843fd85862bb45798c3719ca341458e825b129e1e1c32b8ba91c5d0d4e2e3862f0f5a1de431486788653009c0918103013a00842f28c6b13a625d43848a050c25048e081809d00320404013872d00421794008800902460b2419483f7085e11041a983fd02d2229c16c8031005e184c17e8c150db226bc2c9877915da2bac5778af3186e37f46708d0504b2096c3c3822d053e0a8c0ed81f509ce11dc1d889b489cf14e44c189af0eaa15f403b85e909e2242448688d912d21fec6d78dfb106a02f46a844778ef231ac2978b0e87fb040c1948441085e009c1f0cb4507c50ca60138103013a00842f2800b02f60c8c19281a9006200bc309821f1a6607a46298c6b168a220a192c67111510c8e00481ad035e19c40b5802f18a607a4800417b82d2351a091c55108860bc44b341038bf6009a014c6571752331a013c021001600640138c6b110618bc43a866d0f5e171c23883e10ab205ec1598143024600a471b832307fa0ca439b81030dda1d8c19243299812272c17c85a111590c8e091817b07c2002c013862f0b8e11c4010866d0646302417c8dd48647009c31783270b8e00843e4888310ea19b43d7800b08e20f84635855902f6048c0148e3708ee2342014c01901ee050c15988510022002c0328bf9005200943038403032228d46708dfb074e229421c82f90f3d048e013888307c205ec0a1800b0c5e171c23882b318d615643d780210cda21d442880110032048c5fc8029004a181c201832301f237ec4f5840e86470e9c45282658e821e62091c02711060f840bd8143001618bc2e38471056631ac2ac88510c2638dc36c83290f2e0bbc2b284c1132e16445758aef15e233844c18ce307ba0f7c0918323064e099401b432390a20f7c1ee85c70f5e00446fd838b0646139a091c5c70f5e03840178123081e0e2c273ce6d121a22c43e44329804e18bc2e386130db238dc005847107c205ec159888318d61564010866d0bca00440048019181238f44c58959114a347420388070b220384017812315da2bbc6fe8cf713062f9a0bdc021004e19c4004809d02f60bb46c881a682f7009c31785c7013a184c36c8e3707c2002c23880210ce219b44418c6b0bca0064155817b0f2e1e4c17b881509820fec4cb80e302022bb45778dfd19ee260c47e88ad0342139c19487c51297255c282824a91fb004400480190ed211041918be682f7006460481a7035a262c39b8119005e110c789884902f50f8600580270c5e171c23880210ce219b44418c6b001200641f0809d13ae38dc60481a7035a262c6c88119005e110c16087371092038c0bdc17b0f910f8600580270c5e171c23880210cda220c63585e50022002400c83e105ae302471e898912b2273c4528d1d05961524203859115da2bbc6fe8cf71306233c36c8607100e03840178be70245233e16b86698e821e6a238ca490e06184a1f0c01901ee009c31785c7004219b44418c6b0bca00441f08737020611c419387c91162180c4ac8b4e8c07100c03f82bf132212f460e8aed15e230dc6728ce304b2252c0c884fb027e04e46ca4471804217940138c6b110618bc33683e1020611c44e78701182e174e22288ac88e300842f2802718d6220c317866d07c2002c00c812f020601fc39b82bf01ee171c33880110986174c4ac8c1705c613bc303871308e20a8c1948e188ba72124201873701ee038c5198aed027e04e461b8dfd1a72096471a8fd488e3184c01b86d903623f4412d4103804e18bc2e3800b00322fe41918e3708e204bc0814471886a052c3e4847111a10f8600c80f70b8e002c0048c0913960b8c62e8565115a181c38083e1086a0c8c09784e78f9200dc46781d487c30afc2a484c1132e16445788ce315de260c67b86d900223004222821503220c9c02081390f9219a445888db121108ce39f879882f7) (ReplayFast.packedGroup 6 0x64069895903d21a6c16f8e1281a70254456801901ce05bc04a80d31152039c0b988ad0a92262420085f115de04440328aeb19c22bb46728c3710a2008400c870313960b84308800d016619b43388637064e1cdc0328549080201d403480f71a72311c12c825b14d22aac0d8818505ba050c11883dd1d620e520c2c22d1fc2328411e82a309e215f20b9c2a9030a395438182c50bd104460738095004205cc38182e102220c9e1798e5485c3003c52481458bce1842088c095115a05cc4e580d3115215240738989080217c45788ce315da30dc00c80b3028a038408880d1019603340c88737027e050c12c825b1a160b7413d829f05460f840ed857d00ee36620a2c8ad13961c0c00c876b0c5618dc07b87370322096409a8143045a09ec16e814501bd05ce04a88ad01ce0c9a0b7c1e902e5039e04a80d31152152420088ad13120084170816f1a062bac0738aee82df019403f8edf03520434007875b02dd0b8615482c1059632f2073cce110a2034c25f85490802025445689890042006467b8a9d01ce0b840f481850dee384c68182d515e61cb468284cf0166003c3f4875a85c3008476f862f0f5e0254456885101a612fc2a484010032272c5f882c10ae61cdc5768c3719ca05bc059810d05c218b46cb83331b7a20c456180fd1d0d05be76f800f0fd23d0a073c62f0f5e214406984bf0a92100404a88ad1312008400c82cb01ce340c5768af1186e338c2fd89cb02de003c0ba8439059603dc39b8529032202f412c416f812a22b44c480d30a9217ec4e584010596340c5788ce315da30dc00c862f0f5e214407384bf016605bc21c85298e6e0b2c07b8191027e063c12d81b70a5227d410a86e50d5d10e616b86a70bd1034e04a88ad1312008400c89d1139e27140c284010a9207a43958439097a16445758aef15e6338467b8a9d1a0a034c2f3800f02de22a4428869b0166384c08682d50352019426786eb0dbe18b419a8333190a359c107462d87b20dac1c28d44899f1e1c10b82150eaa321419a804107bd034e04a88ad13a210044c489cf030a152421c84bd0b222bcc6828aeb19c22bb461b8019138a1cac0f4802101a61b643c387790d361d546da81691c26214413d82d50c56003c3f480390352038412c825b190a030c05e83dc81a7025445689cf003207a4308860b1c2e00643e387790d361fa40b48e13033a034a21cc095115a273c193c1e9003205ce34d817e81a709ec06e83ca812b008400c83f7087610e406980950e0e0f8c2a4817310a218bc43d88a50f5e0c9c07982b90286133c2f3866d001e31745ff879901662644174872301ee15cc5768aeb15e233946708ce307ba0f7c0c88eb100ea2b0a267c7070c161f0c6f68cb1099e19520b9c09501a6008468a89cf03d205cc2f3800f0ef216863158e2482e700840b9800f02de31c21f1cc6b07c5025604a832718d626fc68a44d382ea34ba1cfc16f1ae5025621d80190d3602520a2c2a3073e0f842be40958872265c25f80d308760fdc01080190e06051468a89270dda03dc1628a1b0e6e2bb45788c3719c6096412d822d0362134c2d085e7012a18422d0c76b0f561c0c007862b1c4a37940c880651fc21e5439085051275134e21c85a1124e034c376843b003203dc39b82c5097e34541fb8a1b15da30dc12d8af119c6339438180210f5a18a42f3800f01660e843168de510520644490807500d2134a376c7030c6f0ba42f446299c2e00622f4c76b0cd1051606988a5028a05b61748e3c828b10ec0698703114a03cc0a1862f0f5e21ec4288439132e15241fb8021003203dc16285f115da2bac5788ce519c2338c0c883dd07be019403a86110bce3174007873701660512079cd0b05ba1e7a069c43908760fdc010801900fe0b2c25e832701a62144635862f10f622942a487af02da03cc07b86290b22039c5758aef15e2342c6798ce3032204d413d86370db21c0467b80f7032204e410b82150b8e17a231bc70f0f3118a64c8899711961c04658891f0c07124c272c46b09c903ce3d78e3d05ae039c4c8852a81cf050c2a484bd059601fc2c88aeb15de2bc46708cf319c6348c1ee83df03220cd419b863b01e6039c31b8d3915862ed41c88819199e25c44b6876311d6278c37888bd037a2b720b6c7af0a92214425e82cb00fe0fdc2f386650cda19c400780b302da1b6438089971a062bac5778af119e633dc6718217042a171c2f48b9904860efe1df80de8bd303dc642813f0321171e46d86cf12e505b62a484bd059601fc62e87990f3e264439187410b2203dc17c8aed15d62bbc5788c3719e633dc4c18ce304b2096c0c781910c0604fc6428d3914d22e9c11e8e2f08a21b9443340d3864e10e425e843b05960fdc0108019108634544e589bf139e15242c88aed15de2bc45798ce519ee338c2e385cf0bce003c059807f0ed618ac7128de50cf2365c026819101a618ec31e80f701e61d0469c872113c624840b645c787ee10e425e843b05960c9c4218d15137e15242c88af119c62bbc67b807f004200643b58c2b1d5a19cc06b81910e1e003c07080f7009e399430845a1804200643d485e50ed630ac2e6867301ae226430643e393a63452193c5fb0875040e18e90008043008401381030bf60462148c8830521040e0108102806f171c193803682070f8c081843a87c7))) (q (ReplayFast.packedGroup 6 0x293454881ef0f76064403f82090402081c1a287d30fae242c5dd8bc5186e32041a982530a3d1eee4c98861081628e46718a3d153a260c5788b9d06a630e41a2807f098620041b988a30f762d8462887a717122ccc457884f0de23cfa61cc7d30fae36fc2904c3584760a0a603c0f70a3d2fa63e981dd03be311c3248be78fee314243cc1b710f12e463808596804b1a94351869d09fa1cf43808bad004a18443dc8bcc804b296c0128b810c8a18145c84b818c96182c068874490172b9c5c0880a97231dac13d4b698e02049c56ec5e70c22182c3b58a5b0c8a09ea564c3df07ba27d449d804709ee0a0a4a1c9fb04b103be07b82ad0002218420585590286266c7888aed15d62bc46fe8ce119c60f741ef819107160e2401e862709ce2b0a000c001055a0acc5f3400389fa18da000c6a5000600040398b98800300044cd840b0ab2050c480869d00061a943a584fd1709000e000899b081615640a180ef0006240667e819091fb2aa41ca40038d4a1a7400184fd0d461d2403a8073179a2eb41f487b98ed6207a001c0ef0002266c34e84fd0d46000c00886a510c2102c2ac81431b3a2bb45758af1186e37f46708cf319c6343c1ee819100e6005c00a812d04a6096c27b87350f72227c17083bd022a2eca3dcc8a3113220fc4a1839512e22a9c3b18ada80031a9400082f5025a1a7427e886687230cc4351833711f900060008b6901de1a9456e89d513862624430840b0ab2050c039891d0366064451a8a39147a33846798cf7153a260c5ce83dd07be1ee41c88ac90fae25b427c8dbe80032da407786a515ba27544c4869d09fa0004430840b0ab2050c3f587f517221cf43ed890105e92e463528add13aa1fd43f58b6901de2624351800110c2102c2ac81430e062406039891d0366064451a8a3919c233cc67b83dd12020f7a5b4c6a50d3a13f43518861081615640a182ef0e962da41ef8ac1147a17a4381807317212da635284fd0d3a1d2c430840b0ab2050c5f3807316d20f745608a3d17212f9e3528b9989fa04b431b4b698d4a13f434e8add13862d143a589d5131221842058559028601cc48e8b6911462e7c51f8b9183222e160708bac96d31d2c5d687f50fa601cc0008861081603840948191071628d451c89ef19e633dc4f181bb12012d163a5883f15f304a45d64901959220041a28a9115ce2b6440c86f112da240410b4add89fa1a9456e8af585de38f256ec4fd0d4a1a7475180730d4621842058559028603bc0c88a35147228f46708cf3173a0f741ef8add13062a7467b81b310c215644c9891d0f72264c0d98ac910c20e443e987d712e625b43a8892109f236fc3a4879912ae1b6445889048f731fd445187b90f76279248ec8db12390e460d98ac9000600041c888010986228c10b837310261bc41864ac9890212141074391868a2a445738ad907221bc47228ac895bb1a943b587c494e3083c10b86f11b49292607b852a945f0f2c1cc853094571d245d64a1b99c2332a502c9bb0e7a006a312c6250c35189e6be8a130115150e6c086510b8a189c007453d8a7a150c6674a018b561cf46c049fb8e6a2cca2dec4af09762b3a279c08100ce13cc2de4967842239140ee8da6927f0774145493b87ba0f7c1ca8aa716c20d0c5624933803220ac41b88610ab2263449d8da5126524ee5e28bef1666355c546896d062a24fc4928d75095e241a499c5591986281c14183dd0462353248ec76303c225cc7e2828a846b3dac6d140f781ee08d407084fd176523f62188af4809b1e9c62889f51612176c02648d18e06219a44cc82b10a6228a436cbc913c5219e3b5860e90531c0c307c73d0f3502862e280a10c1d205e18c8807951e1e9a3edc76b0f351f466cb8b328f931c044ea8e268f8b1cf46e9476997d20a0a3adc8d90fb51b4e1eb83df102e0e52353c7d1007e2caa348c82b1ff11a1628a845a8c5b26cc36945f19196245a11ac0f7046916e65c286788b430f7c1ee8333066a21b48048f970505155e0db86f10aad166e440842318a514a625f84bd0e0913f634886850031139e41d85b887471164499432782362e920b7c0190d361a042f781690aa1044649284fd1c69039e3bc862b048e19e406f8875074500a62fd8529004207a43a785a1064e034c1fc89890032039c088816f097a166c0148101138a26d42c986f715da2da4273416f8e9e24c4053817b01a2229433c402982220064424872b07f207a44c484bd0b262bb461b8dfd19ca25342cd810104b200a471a8ab71256350423b402993120fe425e859315da30dc00c8101163a1cac4248ce5129e37f44ed802902dd166e00682d5064704ac191839e8053040458e8028822300340f489890032110c4e689d113820b7c0c28173035604440668c890646166a073c0e70b4300840f4874f110631c401085e7001e220c0f485a10a5307a43bc44cf877601242c940e7804207a43a78327001a17ec0738443059e0b24053848288731ad44a7432783d2034c0108019064e22942fd87e9035206b409882d4864f008437f800e830b029c0bd41739b2228020b7c0190e5607a44c483f9020204444e884bd183a2bb461b8dfd19ca09644a784771bf2331a088c1010e560fe437b84c30f0e2d645b18b5b186e37f46d5898306f61da2073c2a9035a32f416180a681a7025478e8095115a) (q (ReplayFast.packedGroup 6 0x2a045c98aeb1146204c1b085c70c4e00ec25d828b0b621d4417a860e86c3204c6818ae9107e2d141ca80f7154e06440348ac48683020412a869d004a264c00086a510c2102c2ac814306820e2c409881911462e545cf8b93172e33946618a07190233cc4c184fd12da121c46d86a306c20cd42d08d0313ea2ba43578f3f1b721ac44a3436187220fa21a0c08104aa1a74012899300021a94430840b0ab20d0401e8c4715560e54351803d13ea2c04623862706662b0c1b08acf107622ec4518b2d172e16ec4c186b312190d0620581430b8e0d045cf45c78816050c27e88a30d4604b41a18191146a338c6708af1097616c4574883f106e24ea2d8cf1311fa3e1a25dc74b090b0ba43ed434381c203dc5914341947e0c560c880f71731041619a83331586311c69c8ccf155612e41a18394810309540128993000221842058081070e0e2c18a8341020a01fc2618ac306873f2441d8a9d172e228a1a0c1430ab221840128993123a000420587eb0fea2fa462887a71a6e311c033833f115e0d0452e8a5719c608842d843418976083c0de8b32820b0c54040838b070e0954012899310c2102c2ac81430682019c0238343020a34dc2428b9f147e330c2d8c191050603dc11d4485862a0d0419f8047081600944c9886100ce00e404083870286156448e82550d3a000435284fd114620fc1d7874903222eb451a8a391bce088467b87d3050504162de8c511076228c5cf8a3f1b56330c082819086830c54040838b070e050c2ac8861004a0954000840b188e16f424284fd068112164fa8c47132624743248c5111ba20ec45186af172e1bc411c4341862a02041c583870d3a00944c986a510c2102c3d187d7090a20fc1a088a31a1e2f02242c5bd17a6264c4308559090a33cc2abc92912d912163a48aeb17720d4c48589c30db2165a18ac08107160e1c12a802513260004430840b0ab2050c1ef8ac119c22afc51e8b9317d60c54451883f075e20ec0c88067188e2f4c6288929071f23644b6431590c2050c205855907be2b045408abd004a264c48e80010ffe1fac3fa8ae718a22c0c623806703ba37142ed8a028103050c2ac8861004a264c48e82550d3a0004352840b062a16c42ab80650102019c03f8c4713ea10c4585838f157a2b046708a0719ee260c5408b9309fa0e442ee8bcd090a171c3f587f50c1a31444068efd17c9171e4c988a3113220dc3ad8c50890b0e442188c470ab221844c9891d0b8e1214451438f84aa00042ab8067188e2aac2d8807f08621a9434e808100ca0c540a1855910c200944c9891d08160f7c1c78a5f150213f41c88485109e2e4c5cb8cf3130624cc324845111ba0e5440c896c92671e8c3d287d7068213e44b6484f90c215641ef89931146226441b85c7127631445dc84f90fae33cc4b6448586622b1453387eb0c220e0432486d90946114424282130506321411d438f866216c42ab807f086209540008067188e1a9434e808100ca0c540a1855910c200944c9891d08162e745f68bc309fa0e442e388a30fd61fd430883810c921b64251838e8b8f15644308993123a227c41588370a3e24cc62886f1116a1f5c48245578b62218420585590286171c560855707bd171e51e85c68aaf16c40a1840b0aae28d42e3cc070321155e2d883150286156443080251326247412a8001081608846038191146e28e461b8cf70aae13dc28f85c7067e1f4e43c8a7112ce16f43ddc6f11665171e6238c850b7a29c22abc993123a0a0c14481dd13ea1abc28f87350aad16c618a80250d3a1a9427e85b0820b0a0c082820e8b63276442582f907271d2c57c438f91ba1b6a18ac1430ab221840128993123a095434e80010d4a102c3a48a490a4213041a98aeb15de2bc46708cf719c6343c1ef819109fa019c03f8bad188e04a43b58b8b05f21e6c64286d90426121432487a30f4a1f4c42788a284ab1a74012899300021a94430840b0ab2050c1c4839301860e3c05c825507be2aec55e8ac119c22afc4c18a3d15022bac5f5819109fa0a0c35185c707220c542d883530412081c7bc8520862b0e443f588010fea2b9462889ef07d22a1459981df0402081c18a8ccf117a287a12ac0b907260e24002869d004a264c3528861081615640a18255146a295c5dc81910d4613f403283910f761fac40087f50c222b9c4f783e90db22a4448e834513c62374240848512121afc10947bb8d4a1a741c4840b0172050c12a8a350d4613f41c88bb915d62e4c537838f01860e4c012899310c2156445185b1123a0d4c28f8521106e250c1a0c5bd18a20d043eb8acf116e241a2d8c0b903220194351812d0c210e462f381271765095605c838f01860e4c1c4800501661a74012899300021a94430840b0ab2050c1108cf3050613f42e384850f76402456c88bd07222b9c3fa8a8703de2944549834509720c2c12a8d170b5616c423842558172030c2b0858f15da2bbc61b8983121a1adc358825517312a1e3fa88bd09761bc44868bc5178232046878353114620dc2904391800200140a18559018608841418485004a1a741c48393071e02e467987bb201221844c985c715b22cf4543840b0f461f4c19b87d7062a25b44948b8903de294450c8bbb19c62bc42c7839097770644351808a971322f425d81bd1b7e287c5dd47bb890a21844c985c70816) (ReplayFast.packedGroup 6 0x5c69c4209990a0054313418d8b1e2bc4671819115da33946fe8c370e6e06344248f6b04b6321400a8b1280e700040028201055a00642ac8851041201cc4ad896513da163c5768ce5124e08de39b8849129908264288001000a0804156855904422bac104407390a2001410082ad000215640398dfd15da08264f680e3932e163a039c005055a050c2ac8289045e0a2c42880010402006411b844d041201cc07189ec80e707740f08c8501ee0ab45768af1186e338c12d81910e6601cc6d2420990d62144000800504020ab400c8559041203bc4cb858f15da249c67282438e6e31b211bc005055a050c2ac8289045e0a2c4288001040203dc00c823701de265c7898aed15e230dc67181910076090c3138015124e0ae639b825a84870ab40398248846f001415681430ab20a2411780ad051621ac43280f700020064104807f081e07840ee81df190a092451c8fbd115e27942da87a68413050c2ac8001000a0ab41008865046e214427e8208846f00644e5818d12b10826104844518a5082638182f50ed61e7a100c0010bf5001600080190d3613f400240ef92b2022e21f88ac80cf1d040a64005800215640a180810572101c0028989139e019c6818af119c6022c077418d880e03e44248a3307760ef4034807507120c1c4268dfa81df020415c80190286034c07c840f0c6d022e203801918020e440694067800200144e589cf1312020420382b9003215640a180270dda34741a98aeb15de2bc46708cf719c6019c04586d90f221e5c077860d0b9a1eac3e3818d040222a41be88511bdd080615c8559080e0d4c5788ce3028606440398aef130633dc5768dfd0002006421a884907760ef45c1846317ed06363c58791003203840c680f91cca10d413d83cb01aa0e9a077c06517f2064410b824301c23ada045c4070032184403281910722038421a862911520c7c4288fa10795019e2ac80010102101c0028989139e0ae4376835315e2338c5758ce11a3a009c4e580190286179c00780b300ce01940c8839101c210d445488510ce21994121823707b9019e2f385e50ab2101c15c835315de260c67b8aeb04422bb46fe80010032050c03d80f910920e4471a83bb077a01cc0338301158a40045338c35040208245c1407b8bce179421a88a900f64002002c08b1c7a0ba40008081080e0ae400c855902861d341c9899709820c545758aef15e23384679898319c6001403f819101f203ba002c01918e603e4013819100ca01cc03384310db2120430685cd0f5e1f0c3c0895707ba0f7c4908389071639b4002838f0c9112060138c730bce249c00787810c5e02cc1ee83df0f5e0e2c73680051ce61922218c7990c2219b449343939c7a0ba400083930101022e71e82e90002020404583938e02306a1c8c0f91201022e0008081132238f41748407057215640a1831515da2bac5778af11bfa33844c18ce30ed6099420380190db2022c0c880f9068731cc077c0951159022e2608991080e006463a8073031a019c03f884907762adc1de83891ef21ed46238e6d18a21f341ef408192b22bd2000c6a500020acc1568b98804b236c3b18972800b2374240890a80031a8c27e840b0ab2050c430808107ba33845758b93158228f434e80251326000435280ef000a1fd4451883714920644032839107261d245d6812700721dac1a1879913860d4c7c38a1901150d0e38183530a410016352869d09fa102c2ac814310c202041ee8ac1147a0d0c07784fd0d3a1a940328391000a0e4e6008610800b1a7435284fd081615640a1886101020f746708025132610c40c680ef15d62aec0008393000a2ecc09380390c4e27d448e835309e61abc64286f10a42121639a86c0840f019c6424005800a102c2ac814310c202041ee8ce1172600944c988a309fa2b045408a3d157a260c55d869d000208bc5068289050620443b18617162a285c5b08adb177623643788207121510c6352869d09fa1cf45d686a50d3a03bc27e80650722184476e80251002156420589930286218404083dd19c22bac1f4835308621b64033891d1582227c3f58abf17d62a0455e8983157633940008129024e01641be83810602128c26885210db613c446e88fb090a08bc1448961129112166238c85143a2b3a077c4fd01dd0d0e1a18190862b0ba41a982ee81df102c4308025132615640a1808107ba3384352869d15d62aec6fe80ef0e962e1418a43618e961c0c2424315862a0d041a98b9886830bbc4e18e3c81df102c2ac814310c202041ee8abb1bfa1a7435280f701de1d2418ac83f077503be20585590286218404083dd01ee0c54352869d158228f4077840f179a2eb43b58c991dd60b3413d43158d4a1a7439e8bcd0f722eb212ac7f51076228a040c69d004a1a9404082550ffe200438183e909fa0e4439e863701df1a9438180ef05ea13f43ed42558d460d0427b844f09e2020412a869d004a264c00086a510c2102c2ac81430e060c541b08a6f17262bac51a84fd1146163c17a8ae9098e2d1407b8253032206c4032822a86c315641108ce105121d8c2d043158e06102c0a180ab06c20c5451a8ce304422bc4141858f03b60bd426e8228862b102c0a1831486c3189c01e803b0ed10d0604082550d3a00944c980010d4a2184205855902860d041ef8ac119c21a8c27e812d147a)))) (q (q (ReplayFast.packedGroup 6 0x2b6c4718b60854f0f641ef8387017e0eb4494836f179e01e4562418b854e2eb40e482a70922029c0708ee9021e048408f85e718563b7413d88510ea21de438b8777052618346d985c311120ac4314801907fe266478989df0bc22bb40c58e4a856300641ff899910a22004158882f071621c445142b1803217845b582b10b46392a1accd1f12e50ac6158872f107e0d62314c43d16d517862ac801913320ac478989df15da2bac7258c3719ca33cc3978fa9131d0a9e24881c90e1a1c4c33c827b0bce3ba432785c50b86003c44482a701bd12460538edf0b8a183476f85c50236199c327437598a227bc5998bb506e90d664d285590eba218462f8786861307247688bac854f193c2e180190b7209ec44288230fbe0f32113c68d1dbd0286050868d044e05ac34986990922072463f86790e1a288a113c68d01421a4c34c84911dd231fc77640a1893e02842718c550d261a3434c870705260bf424885c30bce3ba461889dd123e089c23d88d484cf10cc0d441ef8d3e1c1a0dfc433035d0286349868d0d321c1c05381bf0c5202840f782e504cd07be1ac849f13620af47ce8aeb0442127c18486930d1a1a64248880d037e17841ac8a55014e21843ae854b13620af46798971054e114427d80ad050e053c0f7449185260bf42f285c30f590a9e430875d0a9626c4679897112e633845568929179e2d0456d863707b20e547898491054d18de19b833311d50a9e39488610eba152c4d882bd088e3c4c5798d050f0e1adc12d80e101f606a44fa8135108906fe2f083590d26029c38386990d1a21843ae849f0a9626c415e89dd1f3a2bb45758ce504423384679897312e2136446b8923054e1cbc18481bf107e253c4588916861308bc41941bf955a0e541ee83d9029e0cdc19989f51dce22bc0df8309118612c450f42a785ca0a9c13345e186b20f04430875d093e152c4d882bd0bc23e745758af3044233cc682897309b21b54363828b050e1e1c0a4872f0475178634c868d0d2618a41494359893e152c4d882bd1a021a4c34686990bc2029c3838861093e26c445183590c52184231ac4a506661644704836c8c53179c77489bc86b31a4c34c868d0392226441f883702421e9c5d6864f0f96170c2e287ad1dbe2dec411870d0e260d6406f87448bc31fb43fb829305fa1e9c2f285c3101a1eb224fc4990b46127a133c11f04cd17760708135034d161622888e7171d125624a8350893f126422184e105e216142ee8707014e157c1148ced093e07f400480570bc21a640d381d9023d1786270870705e2029c1148ced093e07f402b800d0012126421b85e10f9204c40d345dd8d261772313c81b0712186a2eec5dd0bc31c141788e388bbb1c142c284e105e233b4714849f05e238a42ee81d9001207f22eec2f11989161627082f108aa11d42af86930e0a33122afc4e105e21c1c053822a89330bc424c855f16ca11d42c28b668abf177424c84e105e2275423a855f0455177605385dd0d2627522eec0a705e212645b2847516ce1a4c382449989320e3c2ee868d13a9177624c89d50d2613841788707014e25ac767449989321616382855f8d261c1a24ccb651822138427f855f0b0a126467645db91922ccc5d445d38c3a2c6477941c384b6070c12c45c78fb2279a0e1c23d1a36299c0e18ada8b77149c3424115873604541e545118e8624bc75444d594a626cc28884d51231117e20882c308be0c1407d81b30b7629d452e8253042208c40f08ef08b7710445598a9f09ce0ef41da836f105e0e1c737445f860612dc6838ccd06e501ee22f807a848b091422d40058d4600122d8c7df0bd516be643812b053e073c75945a18f520f32279c475190d1346115822903a63c5a25dc65512350e964bf856915fa0fcc06a88250749121e63083bc89031e9c46e88ae88cb0e5c218caad0f4d10b602f80570cf90e4e47b84fd025a0e463b8879e871f2edc4ac42b3976e0aca1a1c0ab07050aee0038c47160631442f088b311b61b1448242b392b20d0a156c2ad05760acc5cc4343885a22b218ac3050b5e2792185c45106661b4a103c72304b1080625b830b06e5001634b801880030004002418d90ca2ef203dc30f08ca0f1203ac99706a5001600c8697000901ce1ca8027988e2aaa002c00104020014203840301dd00160008005040203dc15680190ab2050c27e802700e601d44c489cb12b21cdc6ce8aed15e230dc671825b04b20644117806501a610d403d88a907d2214448e820680eb000427e8027068501ce4e78342804f13f40008005040201cc4e78701004e01d40c680ab09c6089c48f847b03b10636000820100e601d4077870109fa306a03ac005040201cc00089cf09fa03dc15681430ba601d43c0840f13d60c5203ac2f50ed62ffa039c005040203dc1568001003215640a1807315762b046708c371bfa339451e8aeb0322038c077840f00ea01a45f98737131621246938f6b04b63db4505407380e60c544cb818c862b15640a183dd07120e2c68683df09fa0004002820101ee0ab400c89ed01de18bc6918335066e3ef43d787a71bf622bc03a81bf032228dc6fe80230c6a36ba0c6c559028601cc1ee838907160f7c0008005040203dc15680190b1e2bb45758af1186e37f46798ce3004a064401e818d139622b4222820904b618e439983bd13c6) (q (ReplayFast.packedGroup 6 0x228c44c883718a22c240228a010c01011602285e30d961b444b94045809601141ef40b98242080c027888b111e1f2c428813502d23b7c3358011079a02e43a486508173156400c83ad15da2bac5788c370442338468783dd1146226441b87a71592194411780b9040d0f363358edf0242080c21b82f7035e00ac32743ad8a9215ca1b7c121009e1f840118065010a10cc1be81a9063a3b7a1b4c43705ee06aa1b1c3df07ba0cdc793434782d610840d4432f8a8e10241578ca286130d1c153c9f70f4d09861b88373066e118c00f881684a33f743b34211803226ac4d28999136213540fcc8cb1109062e67f88a2809f07e401180190316013c02a869f1db9062e0e4802300323ba40c541f98392008c00c81f902363ba4090811f1dbe00e4184826104063e0c76e876b0e7a173c02f8061054e0944215821107990946179879b0e0a1b641fb8c9704a2163c2c582af094614a460f82a5084e2c6c2be425184a20fdc428801915da2bbc5788c37148a260c68788a304aa20bc32585ab170e172c30087ab182a0f342378c2f1216109c1f28c0b0d721afc45e88dd00fa2b5c152426180462254774811b1dbe07243bb827b00c2017c448811f02422144011801905e61cf47628cd104c23c0c4cf8977107e0a94157832e861307e408d8edf023e048477481c910a2008c00c82031dba1dac39e805f00c20d8c1608309110a22441b4832f107e192c4db848886d300644d389ad0c590cbe20a80e1065e2bb45788dfd1a1e0ef445183010ffe200c1be81a11d890cbe2c78f130a7236da184c1f9024200641018363082a3ba408d8edf1dba018439e876b023e03840e4885100460944153830911462e545cf8dfd19020cba1b1c73d0ed6008c17b879b0e162754668432f8582163c1388de3077614e4213838507d50c260fc82030ed60a9c01181c902361cf47748edf1dba018412885cf023e048400c883f0c9616ac5c385cb0f560f3412780850612271c4e186f9058209c46c586008613008c08d81c90e7a192c2e587ab0f863ba476f8edd00c21dac08f8121021e33444ab81a105ee275c49a83a31d0215fc1f542a7803226244cd82f719a1094600c864b10062e1c2e5837d0f560f34213424f884e0df2108c7ab0b65080e44a802283f3072401180190317194434f873c804716e40e480230bce17943388ee90ca2193c38985c50b86003c3d6882301bd032625e827119f2085a026c8191255008e0268edf0045013604e8e74804707242dc818b04f61d443b587790eee008c054860d0c22170c3848889009a047c184404d8152184430680c901c2013409040c9834e06a417d843c809b00641ff85c30b8a02a44cc88511dd2013421e84df070611cc197404d8072156436c82b71e262bb45758aef1f0a30dc6708cf319ee2c747e68971074607e4031833107b2206427c858512522f3c56d845303c206d425982128047072413d87770e2e1c343bc876b0ea216e40c580190cce0c240708ee90242047c048860d0c2216ac2e1870911120a9c44485590032104401c8999056e2144011804d01920a1c101821314b2295c67b8dfd19e62d6c4b887870e521cbc2738e21075a11f43d2880f1b5d080e1178559056e06dc1278c850f0e117c5b188e7091503262ac80190822266415b8a7d04422a0467b8b5717da084c10a878712e20944397880f06c5013601188890ab200e415b88510032076c0ef81e100c60cc43f087ad101a01341018f65042203240db87f70fda310a101c411133229cc53a8369153a2acc181836d113e0ef2026c1e103be1564208899904ea08bc11883df190a0dbc55e8ac10fee1fb467b804d00f23a12011c8890ab20064208803913320adc42884b70956008c0ed81e10406018c19887e10f5a20341b48f650422032411887f70fda31a21b4ca6f186e33846798b5907b225c43c384f91de1084615b82528047156401c801913320adc0118287042220fc4178363913e0322011c4ab096e08bc1188da71f7a01e40d98023181d084625584b7080a29fc53e8d0f157e33dc451836906c6084459a83d90366053c1314251849e09441438a7b14fe37f468783bd06ce228a333c6d90c22024477483088b73072433385b90cee179c77486508ccf1c34333467d86620dc2333cffd0b733b7c04e811b0b8a183429686670b7119b646e8aca8c530774669445f8f0e2d645b18c371b5609641bd845e8bc30ffc5768aef15e237f454e8d0f0bc1185e18383b68bc30edc75388a2892303ec7454487860a03ec243837a88bf08bc6d38da5036a084a1b7c2c31f7a0db45508a5f1a0a3a14109878700f21ca46d242a785f6111c0d640c9803226641ff80391392255c71088b108fa2cb415386eb0dbe2ccc4f18c51162e0cdc30b80c9190a34e403c830506de27f455042a78ab200644cc82c307fe00e422f8a6f14e629d461b8ce119e62a746878b5912e2228c3c382a70e520cc469583ac88bf156400c899905860ffc01c8b1d08be0eb42488b931145117e1618b1d00320ffc01c81db03c2018c4f18331162e185c0648da5188a01e422f449185862c742ac83ad14ae2d5c3c3849117de330c143824f0422084c03c84b71b4d12462ac83ad153225c44b982b1179e24a427d8253050e06cc53f8abf054e31dc56143ad844233cc143897112e608c44948bcf0563) (ReplayFast.packedGroup 6 0x23dc3a945d7801222aa035c8f700d50576213815c838f071c00c428d851a0b520c1c9a10305172e12288ac81df2edc077416f848a05ba015c0050055091635282448b63078c3d34035829600d228cca1b07b914561cd83f08a270af46bc447388e60f2a286c3310a0721842e5414b89b6052a279c5b104f51386382879e89b700ac05343bf931226c46418e2280571a4c34a868900550e8633f8018857309346c3414b829600d621d8035102a05fc12ec1e9139d052e0a584e1006a1064122870505e60e844d3825d004620f420e82b909b62bc468783bf114621844dd8390877f09740118035048a1a541798705077e323c2f38987114e069c58280331dbd136e27089a70e0a128c2c5832f0a9226ec079425d82960e8412282f3006a33d412e8683024210740d3851309330bcc76284e10a92269c20c84a30b162bac1108689093109761228741048a107412e814b09c20e844d3824505e600d420c84a30a92162c57582210d061a2409081a709330bcc38284db09c221cc15787651ea607f40ec8aae84bb0914179825c883b10841798f771ab606b212ec68304b90e861d0814a877f200c71b43a18a2a33d215cc14b0a2633d214ac92b039f27bc5e8414b8296073c122c68d0b65073e0a581cf087600d40f488ac83fb151c0aa828a82970bcc57b82f30e0a08ac0d88c9103b6073c24f814b006a106456681fd048a26ec136c76d0f3d09164d382af0a9636745768aeb15e230dc1108d0f048a038415c8120848b069c0d7813508420a2c4308765114620f401141fd90060bf4149803300be076422a81fc839f0b640e78705192207cc4c38245048f10ec0d74245839e0b64382822b192207cc4c3824503e6261c34488a6848b24c401982fc83df26ec3ba879e839f052c16c81cf049a07bc16c824508ea08aa122c2450d0e1c1a122c1cf049a0b640a5826d0efa091427982d9039e09340f9800f021a0694123862b077d09162b88a3b054607cc0fa8245001d09b60e7824d05b209b422b84550a3211d464381f30ef2003c0868247135215f4151426d849a0b640a581ef947607cc007810d034d073e08c81cf03dd089e28182a283df0b6400c843b0d0239520e9c1d3190d073e34688a6816f096c12b80b70479052e172814b0876089c0e7822b03de1c12113c2e5023a069c0a5843b08423b7c12682e5044e1c14648822b00ae060406b868304d9052e17280df823a06ba01ac43318aa138c01a801901421a0451340a18866052a01acc55086600d42718f8c806b00d405083a1052a037c2718c5508660e0419881af05520bcc16c81a90a8e26c409a841d1dbd0286178850c806b0e8406f84e318aa10cc01a81a5049a0284382822900ae0e0424d81fc8743138c62a84331ebd00d601a82f2852b138c62a84331ebe10cc62a84e301be178c17980351cf6225c007810d07360a542ba83f1127a0c7c1e542958636180206fc4e30866175c24c84e318aa10cc1c085d7052a10cc60c8c650696180418e831f0636225c00787ad08b60e8428184ff01be20841f8460189c6315421983828bc7138c62a84330bc606947af88968bc7138c2198499821a046473e800e852b138c62a843309320bc414a45d789c63154219840909320bc42eb8383063a0c6c1268e190539175e0fa89808b97214442f8e7f07dd16f639f8e3a8b7338d463089628b671a64011458580da053c0ee833513f1154e208848709ce16fa255c1b504b5122e2a984ab03be122a011c02300321a7c0154573919a144226ac4470a55122615a859088f31bbc0db821688c712f404282710dc6078467d435b855e0d6c51241eb80e20cd40f585d7141100ae0158bb286df215c41588a286b71b3c144426782d6109c0d6419b936e1d243bf402b8056046c76f8bca8173095464f404f8df23de2025c7e706f900ae01180190d3e00aa01ac0a105b100ae02787df006a3b7439e8edf023600aa01ac19b0046006405c804b10061ffc02787dd0f5200d43ca879319da0d6c48b4035809e1f7c01a421188f22352101c12104cd066e01180190172012c3ff804f0fbe1d244e38e3b006b3b7401180190172012c401804f0fc23b7c3358193032e066c326803506f902e6027888b003208444c6899b0ed60bdc05c404b84061cf41b7804b04060bcc015436f809e1f7c101836e88bf10f476443cd886e2dca025c04f111e008c00c804b07ee102420283ff02423b2434f82f68057013c3d480231b02194433581a70056172a025c04b023e080c5914207907e3404451404b809e1f7c445888f10a20064101804b040e1524160858f15e2343c451883f14560dbe76e811b1dbd081e0258203009e222c447885100460bdc10383cd06de270c527436f803220fc4518b9517262e5c6fe8cf313063db41b743cd93aa212a1b7c36f003220fc67285590df200947b589e316662c5c2de8619103a3de21b7c2310a9d081e101804f0fbe05a476e40b98e92270c3bf404b8406048402582ab058205a41b4404b8242080c027888b111e1f2c42880230032012c36c86f90dde1b8c51580b905ee275476c40b98a920eb45768aeb15e233946798d0f1146226441b8ae518a22b9c6c98ba113f62ebc4b687b7089a23aa025c36f0242080c027888b111e1f2c4288023003202e41b4854914560eb45758aef15e233846798a451a1e))) (q (q (ReplayFast.packedGroup 6 0x7120ebc00b0e821dfc38c826f0a36075a135c1171ea6069a096c9d505d60e843808e38810f1d04762403385d610f40d7811f0d0603ba005c033025a0a6c09682f1010e002c12288f70d0626e212fc24511ed026615c8396801704b404382f10016097c47b802b013101ae495861d16322f4a005c12d05e2002c26d81ac801704b476f815f1e9e00b40058087025a0bc42cf806b048a02663b887030f3d01ae34a8022801704b476f809902ca09ac035800b05e200cc3408f4908b214d215dc30506d909ae04382450e823c0a035c087025a10dc122806a84c7253c4a688b7116627bc667823109ea0a22082c5ad0b4d021e0058033025a127c178802b048a029c38182bb04d6008c1e680870856224c0d640878822008c41e8801014e267c2ac886111462e545cf8dfd1546281c08286671a4e38d414e814f0292021c1ec83b906663ef2043c0231bfa349c17a800704c62854043861e85eb37f479d429d8822267c41e880110c2228c5cf8a07172a0f741ef8d2304520cd473582630b6a169a082c8610822200409a8edf07ba0f7c1148d0d00220e2419a8105000e2854043426b825a00ac05382450e060aec0058033093e1a0c13581c505390aee09682f109ba10f45d8429d825a0bc421b8121035d0716202880110be267c37788a3172a2e7c5c98b970df633cc4c181c484d704b4178842b17b1071650387650ab205540a98fcd09b200944b88e7707ba348c46c8dbb071207143318d6313ce0aec2db85a6838b0e247de86271dfe2c542298adb09720714234400b825a002c2218245053906964008929179e2b145b08adb117216dc343400b8a460bd401983931d2a04b417885950a3a3884370800b07a20e842b0400b814e12341358009001606940c08ece85eb00cc09682f105ea3a5a1e8c033079f09145db4393806604b457082f5871e09144e14159850e0a2c117815885b70e5415ccaad17a90a762b0802b0d062ba214dc38f16f10a660a48fbd06da0f3c1dc425f825a090e1228442825b04cc09642298716215c1ee41998462094a09bc13d026e311a0b7c949129a1ae439c412d825a0bd41c9412d89fa00cc000800505ea0acc34e88d0806700cc0cc812d02de1b7a113c8b5129d086e643825f0b5d07fe65d8bdc833305bc019812d12b21aca096c12d0067089c26382db006607fc0cc844313a216a20ccc0330332089c26382db0056029c2af822903ea11d422d4199806606620ffc03303fe0a6c16d816f13aa13820ffce1908ea0b6c11384c7006634fc0ccc16f0e0900ce0b78199006605fa0ccc4370067175401981ff07a20b6c0cc82410e820ae439d419985b6089c263855d0a6a11d411586950e0500ce0ff82db02de3a640198199161a0f440b78e99087a20041fb855d133e008c2158863086e1bbc4518b9f154600cc032861f15aa029c5c98cf3172a339416d81db1e42086c39e8f6b0c1e3c0c3a8855509b22b42019c3d102de3a6421e880107ee15744cf80230856218c21b86ef11462e7c5038b9519ca2e4c0ff8227098e0b6c39e8f030dd6090c7b581a7026a3434691803303b607d414c845b0f3611743818acf0aaa2cca019c1a7049a1cf4643876f00660a8438e864c84873ba40f98161053907fe0b782db044e131c70c85510ace0f442b588610aba267c2ea81ad0ede0fdc2cc843d086e1dfc3cf88010dde1d0439e87130e06228c0ff8b95172e076c67280770dde090a2eac4db07a1090e12187371b7a236419b85d5167115460ad827703a50f4611384c705b6110c38b8e1902de298c1e88a5b03a50f464ac844314c60b6c2a88b6b019a0f4414d821b0f3d1c5e2218227098e0b6c2d4816f12b10ae60fa87bd0571168e69084768abb05bc2ae42978e3e1c5c15041d3852e074c126455d93860b6c64d422782de1dbc2d1855d05b6089a2d1c5a3025a168c0b4816f07421c0a2d1c16f0ede1d140ad816f05b61d4c078879f0b463d3a3a9c16f05b6167c3cf474582de0b6c3b7879f02de1b7c4ac47439afa284a397ce6b06e11c360bc88831d791bce42888611a611bbe424883f0031009e01383968dd70bd4120876f1e420a846bb8e188dbf1a7427e873d0ee51b6e4008f0a8dab1bf46568b4283e3258c43c825a8077084c10b803b03e114ee1c3853b07b91b46465891e8d970cdc3f8837089630b3c1384049896210342c980491c1d1b162178c5311021d6444146c18876384a04ac8ad012a10d2359c4fd01e51aa616b8f4c8687138c1a140b9932602e2352cb290d511a8e59386a88bf72c843544583964a1aa21d0c02b074104ce35285fa825f04bc00581328b03160422c858287fb1cbc1fe42bb93160aea34fcb7713951a6e1fc8e66846b262c11a4697857a3682348c98b18c503961fd80e48d1b0fe47e44463856a118a31ac4010c690d8e1fc8362840f269c103462387f2188a344c98b1ef11a1e2088b2c84930aac124431580fa0c52342c2d511a51a0622a8b3a858f0b4c163467f9ac20062338c441144d07ae0a781ea8cd721843c0466781f232d2273c41109cd108e34d8bfa812b02542114621931a1a422e8c98d113115563af85d080ef155403b46198de61882246c48d1635063e15f818e83a310040e843d185ba0f42089c2bd0225158e3ac8562815f0b24057460185862c721dfc9ad077d03c652d80f08bc7) (ReplayFast.packedGroup 6 0x1cfc005829b0e221c3c3858c3f0cf219cc4778e2a852f002c12f88610ad60a5c12282e284bf218412f429790c2218c3be88510de6261414b8ac70e3610b213fc9d51fc509f6122802b0e0109ce17b843d0b5107e639f8771125e09cc0fc890f1d5107e64d9891903f230fa139c9131d5108463b889b30465005601586c304e61b3c13f84b3046208bc3b0875704fa1d8c366875107ae0cc42cc8aef19ee0cfc00a84a3097a130405487011376131c3cc891f06fe1f0c108873e802b08541098015007a369a19fc333094e0cfc10a8213002a1d0c044459999461cfc4db8c4d0e0226b41a943d78966008c356859f0b3a333c45783d715522eac6708aeb194616622cfc4a715962bac2c444b3836a12cc1098cf90b11167601186ad199e22bc5548bd51756013429285998e7e16644db8701189916664d684c106a62bb45758aef1bfa33844c186d31212040462588c88a4b1cdc4d38ca3107a14922cac6ef02021cdc61b8dfd19ca096c12c83bd129e1afc23b8cab1bad15de4e58c9a8ac313dc0618d1a8abf21842138b6c8abb273c72045538e6e0b1412d443f887e3d422a8c70514210c5607f83148a9f03ec024454d92e21f544b7404b80420b82004c009063a012c80045458152109c2638ca50352170c774834b1d2514d64e288148a4727143fc451d885e32fa048c0910a3709145cd44f58696025c1c044dd90c60f721a4c57506910f0e4c38b5506960f0c1f544db81522c1c10144cd90b621544f7409182660242246c4510a8a155a23ac5bb0be2124c368441f8c22040e30985e509ba22a2065c41f02ee0d2c1c0837d099a0c7c1cc888907dd024636c86f50122032c37a86d902060914234c029012911661f883ef0cf61f9c1aa4103930e040a0cfc41908121232081c43301522c7c30881a90bca040c76f40cb848a032a048c0910289032e36c86f70dea0a7422c8475033e11a436c86f70dea0a7422c84750042067c2f3800f019603442f2802909b6184c09984411b2206b417d8b0f09bb18bc44187c72001136e37a84da833f18440cf84db805204cc054419f915a04cc0cf44c78152184a25cc4a71f4512360548b1e88d3104436c86f70dea12dc395829d059e123448f8469122d123637788b1129e0f8c68a8be11106320416844698dee1bd42f2846888eb104414e86f50dee1b64099824508ea271424684b78bca0f8c5fe86d10dce17c2246c0210c22182c054848d11961732246c9c5091911d609986f50dee09143c2829d0db21bbc23a80a9081a00a42588aed19ca253c458848d923e180c48b448b81fe3cea23ac29d0dde04cc37a86f7048a008476f87850db218440d485e507ee110401484b115da33944a788b1123e245c234c4930caa0f8a22cc99d13620f8a208c24500310f3630586bb0e9e1de413d86430c8a2eb21a0c7ed17cd0a7612286f713a204cc5bc412d81be0dcc09683708537127c0eb829b0822002c0f282ab0046040439b86ef053a0f344cf8341172a30dc6fe8c5919ca258c07483bb1ed608dc06388190c820e5c2a98aff15550f3614d824505ee275422c8bfe868305ac215849f0dde075c2088801133e228c122885105ee3b3c0d687e901220344067867707de0fc42f28e68853b127c37781d703ca002c15580230e6e0a6c2088487020216e414e8ab1156a37f45598a9d14ee2e545ef80e9048a0bdc1a084c31002267c6b48577114601b459b434193aa11d45ff429d8536091424f81d70536104437781e51eda002c15580230e6e121c1a08c47029e040469385b905ee11a44308559053a275423a83cc88d30bdc24f81d70536104400581e5055623dc3b88bff09862004653862886830a6c0f281d7093e008c00583cf05ee0fe408086ef077a0c1c55b8c5105561cdc2dc8d27159e2f4c7798341131226344cf877117fd0d063f682ab02021bbc39b83f90b72228c5ca8b9f19ca122c11b88e51255090e07f80ed188d07961758cbd08860794122824285331df41cf424393aa38f20f2c023093e0bac65e8443108210ac1fb81d70016130c40082431c7a0d044c488f710c207945ca8b9f17262e5c6fe8aa3140e33cc4c1848d0ab212dc14c81351a1a0f7c1ee8d23053a0cd41c48fbd15aa3cfc45b820b08d10a662ac8e3d131220040118841197a0fdc0d380e11b2217a46938e3500721b6414e890b11ba0a6225bc55910c2200403287e906e60dc430f86db01660c1c19a8fbd1dae136413e854e891b0bac65e8e3d0b3205a4120878884870bac1218cbc83af10f40eb82eb1979075e21e80a9091a3b7c0eb81ac893b12743f28356891b127c09184b7005e123422f44b7801202a421e84b705ee3b3c13380312002179430644b7801610f40548bdb096e099c2ce8382896f002480085e50e121aea24fc43707a2075e16f81d7091b091417b44758d321daa22cc5b30ed50f467678e5902321fa476f81ac879b10145ff877f098620044c98ca70e7e228c5ca8b971bfa260c55b86888773179c0fd43938fda1fdc3d341c5823e06ba019c3cf053600cc0e283a10151071617583a10a3e1a0c3a582f105ea07144e185fe85eb275438087a085e323dc4dc42b98a9a313a06fc4b71d3900ce1758033086e037a019c033023e1a0c14d41d7871e22b2096c3071cd500ce1d0803305d609ac09681af0886075c4e188f70d06)) (q (ReplayFast.packedGroup 6 0x10440518023022a16cc0548c8f0b9e0a0c08f824a85070ad400c899b08121d940aa855910c23c4c575822119c21bec67981fd09ba0f7c3318fcd03be077431387d71ff5092e2d980a9191e0bb412581a684ff03d40a582b50032266c08a84090146008c3b281550ab2218413f848915d608846708cf30a2e07f426e83df1f9a361427b80c303c218dc40c8baf154a0e5213fc0a3024216cc20880a90406323c125c05b0a85052e2d984110e02028c0118115003216d40a582f3014e092c22381af035a071424c80f0849716cc38082f30f36029c27183e91922017c774832081eb16cc20887010146275c78440a3822a006400080a3048a09fa05fc679103e09ea051c4fd0b66104438081150a92000400c840b10c21dcc68580bf05961e6416b89c719462bb45788dfd19c6028c03f828301ea2adc10386ef1c920d041de8f6d027e3eea051c115000210442d98701017e0b5c3b982cb0032102c2a48d0b0f32271c6518aed1bfa092c1e685e5050611245d680f50dde0ef41809001014618145c042838b662da45d6424b8b6627a208ac24b022a16cc20882f70e7a0bd2125c41109fa1cf408a84110b6627545c841518b66281208ac4110b66281400c899b0c5a152c14180230eca217c2088151022a106c2b98aeb19e625cc46b85b31846271c2da870119da245c2c388cd0495045620887490b66048421082f918260c9c6c08527094e0cb408a41518506054408f828682a30a0c1ad841b0dde006420a802310be18b43b2899b0a9616cc1578d9d040e2bb45758dfd04421bec6798971124624941a0839316322ab47ba839702a20eec1db85cf0cb203ec181824905250546556861b072e198c1dd815116610a1e141835b08361bbc00c84150046217c31687651336152c2d984110e020bb432682b50912081c5768aeb0fda37f41108cf312e225cc491892506820e4c69b8aad08721fa4059823b072e0a1c1db8303021110e62d98644883716cc2088701015215121adc283003216cc20887010c5a052c17c835b0032266c2a5802310be1d9420c848915d633cc4b88925124625cc5788d0f15de2a7467b8aed19ca12f421085b3083601943f480b31d0a1b1c2ad88a30f9e1fdc1a08d9313f610e22adc019113e366c08a441b884204842d98f7086b7108409085b305da2e8c0e242f98b66104438084da850713f42d984110e020a0c3a489c70b2d0a0e2ad8019083618b4156899b0a961bbc2c78aed15e237f46728ce305061a0407083bd09ce0c0c18282f91bce0d6c3f68367032204dc5d48c51124618844a48735118d0d6e377841b055a152c4cd858f15da37f41de830509ce2bc46878ce315d6088461b82070ba221643d38c51026e064403489f5045e03a41ad89fa85f316cc20885e702ee3b72141c62d0b6610443808665050602ac17c8866850716cc2088e3705062f32340c411176519962d98701095a1d2c6f38bac8ab713f42d9841116d22eca212c4250ab616a22a2cb070a89195644e81ae8c9b047c2d98707014e0b94322cb07034d18b62d984110e0218b44eb873d1e1118b627e862c8c8716cc16f89fe8c5b16cc0bc84110e022f2c444873d079a199477746299dde2222307c1630359182e1008ba687d71c2c2f443e782a2311a1bbc11f0c15065e090860b08660f9c090815d0c1610cc04d81970736308423983770a6213fc1f5460b85da05721f3c20307ce225a0ccc9e3199e06dc0cc409990320262301cab718a1089e6d882270d5d1776377853b0bba38d22a0c4a90a82162a2f0c2dd145117560618a6a8997132c26b845a8b6f215c42e87a6886310c41ca45b3805600622b9c019083216d4244854b0c5a15cc2d945b585e6290a244c4bd091116ce2ba893d191502fe685879a816b02fc05a83ba8b5f1b1c4b945a7815a2dbc15c45a58ede1aa22cfc0650d551676428885f0b4a19e22b0c9a7098230745768af119ca343c4a78f6b1166278c11a82010ac116660c582708ac31fac45145118dde30dc6fe82590ac20eea253c7e90b8a225c0d4430b934e36742a5876510be2f8c57542838b862222100c85310b227ba00dc2d9128900562a3898319ee10141ea801505120a0c3a881e11b4a32142c48aed15e230dc671825706161c8c39a87290e661ae4358802318661d944d98c270f3100562a3840507aa311c2c48aeb15e2338468780151de60f7c1ee8ac31026228c01589891362269c4d6899b04fa084434187490035005620285470b122bc4671830b15d633845768dfd04620f546238aab0402129c199835d1b4e06d400a8a0f10760ef42f088b1118222ec080899b0a21129e1b683070da50f5619a806d06e10c2e03f80f7032108061b882010666333a00ac4bd0a8e10142c48aef046208bc0368c4713ea2aac18586d31b4e0d7450788c50d5e369400a828a861b0a2414181e10ecd0a5e4db892d046630fc4be88f50e01097e430886310a2097c14b824507ae0c3434e886110c61dc401587c4861b129c005885110c6218412f8297048a0f5c03f840501ee050c0c88a39153a33dc51a822110ba215c4cf84c310022d2c6cb837106e60f5419a82511ee60c32253c85110c6218412f82450ee2129c3a4802b1ba624bc0e48c3f12fa19cc2f288f4894f0a5c428886310c2097c122869d07ad10b63b8823287af1dc417b879f0efe) (ReplayFast.packedGroup 6 0x25e0bb84210242028c00c88010b6606a403287e906e20e6c7b040618066022415780a3003226b40bb801d004616cc20880a9084e025c20a86ef020e223449e85c30c26183438185ed00c213040b1837d0b2606a41808b4915d9041e04b86ef003210540bb84270066022415780a3135a104408380e11dd2058c1a58f8307de13041c284ce820f05dc21385b3015210440d4873d01b30c9c44b409782ee10440cb40898066028c00c89ad02ee0074208877503360fdc2138421100212fc3778089058209c45768aef15e237f454e8d0f012e028c00c81770336109c400842107ee00742bc816708221dd44eb82a5054616cc06c81a701c23ba41dd805d070a0a3a06cc16700ca1fa41b880d906620a3a044c41113ae16cc414401d8b6610440bb810f003a00cc08381c90556008c3b2801910be028c4c9854b098210540718aeb15de2bc41108cf3153a343c7ba8d2d04aa02240a8882f18a208c40368079188d08c60518019100200cc01182ab1eea2b5436d83e7049102260518033039200740bb85b30152109c04481a91dd20d2c1c0846d074613a2044c0330046041c3b281c90556152c00e80a3003210540718aeb04423dd45778cf7098205dc2d98135112e31ec1458011046236940ee80070de228540448e84803b05dc208801d0e920a0e2d9812108420c9c1b08d81112e129c0d48c211e7a02a20e4c1770046041c3b28411003a1d2400c885f0146264c01985b30016029c179854b055e10745ec8415084e038c40084bf02a22bac577883b105e08846798a9d064e3dd46968973112e314446e81a71dd200e418482bb188d041e208801d0e92008c00c885f0146264c019850b02ee275c0b3819b07ee109c2108801020e0b041388aed15de2bc461b8a9d1306343c12a88a3105e072478480330582028c25f80191002264c36c8c331216372c6ab41c981c20ecc2cf81a6820f1044083411588221d24083c5b31fe500762d98411003a05dc0838115038a043e17b842b0392043c774826b8fd2183a0e4c5b31da5071601982ab00461d94377801910be028c2a584c1082a0c2c10388db0fea158439a8d5e822b041c0bb801d0dde008c019841100160bcc1578151084e2f62083c1770066007437780230032217c0518993022a066c1fb842708562004160818b1b050076011801910be028c4c980330b6610440bb812108423ddc0cd82ab0eca07142a584c10b1a2bb45758aef186e08846798cf7130600944b9897111ba248c009898f0fea20dc34481510db2136a009c0a31b762494019802303361d941558f7500263a1437889e30b8232cc0da8a1f003a041a009c0330046066c1558f750242019400981a90a6604d449f41c5884204842d9841105ee19541b4419b882216cc4eb89fe82ef13f4011416f91b2120208fcd3910d9045620880a30032002c4ec85e0817f37f46d7402382de008c019811f08221dac39e8bad022a3bac05f4175862e1fac403416f8b66104439e876b175a0724141874f0b8a192a08fc41103921cf408f412990b2228a093c6e51665009e118822f004d04560e484110e7a008c2d981270bce3b743398115050d047e2d9862908222f3205fc2cd082216cc39e8bad039202fa04bc851114500ce04b811f09fa025c6f3811f082216cc2f3803305de0bc408a8edc824b33dc54e820f06e2037c34540338b66025c6f385e7024a04a408f80e1006610440518019135a05bc38182cb1dba04d43a78177081e32bc795416f882216cc04b8add1bcd025e04b84110e960c8204bcef508221d2c2d980970e0613f41768651064e27c474641518032106405189ad1002152c42f818b1a05052e30481a6812f10443a5879b09fa0bb2019c41102ea025c17782f10066047c6f3800109fa05440a54033812e104417782f102ea3bd401984fd06ed00ce0008032812f025c0cd816f023d066e04b8751057a05d415a80a3003226b4208874b0b66066c2a3840906a62bac11081c50a2e08b427e80a905da09ac57141c58822008c00087708337025c208837702df13f40a8c4110ed5025e0ba85b302de047c6f3809709fa179c0a58e63000205420a5c5b3012e179c0bb814b04f505be15e8175056a028c00c89ad08220be42a3840906a62bb45758af119ca08846708cf31a1e3bd4431815507ba071411482550a760e2427e82ed0726066c37782070fd627bc5e88b4d009a05ba1c9c76510d20a2423f87a6838b10442d984fd015210cc17681c486c316cc609435b8aea24f44c28d31126e24e43d688f308b50be620883770e9613f45d6417582ea104416b85b30e9613f4054811f15710ba6208876e82eb10442d98d0b03923bd46f385e702ea09ea15ec4110e960af408f86510b66104417487030e960f1a17ac76d0f350af627e85b308220d8215bc2b7057a002a143ceef11090a0e2d980be84ff0d2c1a685ec805f00bc800424b9bd612b4800423b886e190a0a8cb7d1109052e2d98e0c822b05dc0008174814710440518150821302a464740f583b63ca2051c0a308221cf2051c5b30146104407a82f705e903d6051802301ea1d9408a81550ab2006443084091336052c15a827f04961224575822119c233cc28b81fd0572054c26e83df04523f346c280c303c20cdc31b8109175e2cf4532800715ce24a411d88370a9d092e13f814b01ea))))) (q (q (q (ReplayFast.packedGroup 6 0x11e009841102ee0bdc02340138046006400e8863006616cc20880a3135a10240bb80130112200425f80970e9226dc0578147031205542a38f2b15d62bbc5788ce1153a343c0e884dd00c214ec12a8389038201e476b40618822004c0308097882202b439e8096815b028c00c8089100205dc00e8409135a008c43180330dde111c451819b173e0abc7aa40978066028c00c80891002004c0bb801d081226b401188630242025c15781550a8e3cac28c8aeb15de2bc41108ce11306343c1ef88a306de0cdc41b87a713de2ab407a80ad0ec217e41ba40ad804600740aa8033015a3dd41ca4097802605dc2d984110eea275c3cd832701723602044c01302ee007400c8409014626b40118863006616cc20880970e9226dc06280af028e06240aa854706a62bb45758aef15e230dc6708cf71a1e0f7c26e80d9057208a41c481070db23a1401e80890ec20824109827904a603ec1d78be91145022600e80190812008c2d981770822025c3a48013136e051c0aa88630a8e062405189ad006602bc1a98aeb19c20f7c06c82b909ba0e240628aef19ee041c36c8e85007a24bc4dc878d15e2343c12a82290df60884044828903c208b439086150b8e198a083c411012e1d2400989b71e0903660098411012e01864db874902ee04841b0892f00c1025e208873d012e0064019801d065e2bac5788d0f0df633845768ce50046218c2048155055e028c4d685470a3216cc0bb80a901b21bbc1038229071209547b587eb13de041c30885cf0c4a278c3b08662820f16cc0bb801d003210240198097055e151c011886301b2081c07a832f15e2343c05189ad04aa1fac5758ce102aa08a43d389f713de2bb467286ef1ed614641c482b9018a0f7c5778cf70db23a1401e89e3068a078419f40f5802605dc2d984110e060bcc17a40d9803a00642048023012e0554431854700660cbc5758ce107be0cc405185b302ee02a42088433008e0bcc1c0846d0739025e208873d02ee10444eb80470dde066c0098775006616cc054801d0032102405189ad0046218c062879b0db21c0c160859315da2bbc5788c371bfa339467b8d0f11461fac04b80e11dd2065401c80f5036614fa04bc41113ae16cc55c4013803a006420480a3135a008c43180330a92004c04b80d90eca0abc0aa8f2b15d608846708cf31eea02b40a984dd004a36146968819034a0b6c49440d98822025c3a4801302ee00742d9801913ae066c22381211b020ba4193879b017309340a5409788221cf400c801d0812028c0098801135a008c4318549097e162c5788d0f114620dc1b78aef13062bac67989d902ee16cc20881890ac6367c3788688802700742a480190812028c4d6802310c610440098749018a025c2c58aeb15e233846798d0f04aa02e43b28155057236146968229039e24a205cc01d0032102405189ad0a9210440098749018a00cc04b858b15e2343c5778cf715d633cc6708aed1bfa30dc0bb802310c6275c0cd8115058203640708ee9032a00e4174879b0db203d40db80b90ebe321432e838909b903d610980f504a503660bb80130822275c3a485b301522ae204bc41100261d2406285b302ee02a400e85490032102405189ad0046218c01981210866080c023819b0ca204d415482f30eca185406b8591123a06045768aeb0072088467086fb19e607f40568f7509ba0f7c3318fcd1b0a34b40ef8c79190a206432489e71ac622f404b40c58b6605dc05484110146128c260870305e632443cd81db0ea2011c5308089814600644d6801d004600cc15781fd05fe3c4a023c5b3015204840df401382ee00742a480190812028c4d6802310c600cc20889d90112162c5768aeb19ca08846708cf300261c8c31081470eca0abc0aa830b03fa34b41ef88dd008e0d141318a91106e2b9a009c01d0032102405189ad0a9200cc2d9817713b202242c58aef19ee2bac6798ce104422bb461b802310c610440a381890ac60abc0aa81c5061607f401284d91eea361469683df086623740ee8db9190a248c324801318f2263c04bc313143d02260bb85b30822028c260873d0311018620887490276028a00ec411003a05dc03082f705e101860bb801d006616cc20880a3003226b40308749136e062405784c1011210542c98aef1306025c3b686470f3222c436c8c32812f00742088061136e26e40bb8097033a068408d8ee901120d2c1be8c2d0c8d025e051841100c21d242d98177003a26dc0c484c1003226b401980af011210542c98aef13060d8449e8097100210444db874901461db44978799018a30fa04bc4110e9205dc2d980a9084e06a45d28896811310443a48177050501860518019135a05dc011803301120abc03088010832360c5768aeb15e230dc6fe8ce50442343c04b86ef1ed6228c32f865b10aa03640708ee909ce0ef41dd8039099a0c140a88027148e375c12940d982ee16cc208873d01b2006403084190066022415780a31b062bc468789ad1002025c37788a310a2008c32d865f15de2a74575822115da37f425f8177003a043c248810702a20edc1b6838506620fd20a8c0230066006418183070492133429e410f8b66104405382f3034d025e0198089055e006403084190146360c5778a9d097e05dc00e85b30822048439e83271826225c49e8096820f14e42ba845d0491) (q (ReplayFast.packedGroup 6 0x4cc4e78ec1087e020404a83e301270afc37780f500020eb45768c371bfa33941748259129e11dc6258df91c5d020609989cf07ee15947a84061939e10a462b400380c2000c4d189a10306262c4cf800b05660ab407784c300fe100c0a1839d01f2103c51b8a391bfa33dc54e86cb047e02046cb833f012504fe0b88514808301041b4413785ae38f2001c151000504be6858241001d000e1ca80030016031427e80210e9e04cc4ac82e31a1613bc073c70f0e26003a06ac9230c39031600082b2801f19e414f827b07c20ee2001c4fd0006003c051c4291b9901a65fc8c0c801f13f40018021001e04cc1ca80010e9e01a425184c10e060b7405582e1045603540ec812f08ae039a034c54900020184377841301f2162c5768c371bfa33941de806901ea0b14009837b04b609647d480a280d3000468582d704820a7c15184970189000e09f84bf09fa018400786ef082603e409983950042063c5768aef186e37f46728cf7153a0ef415d83bb060e040c156800301ea096407489631d62119401387f100d20cf41b84003872a0184099800f01f21bbc27e84bf027e00840c78aed186e33945778cf7082637f41dd81030a960ef418382bb04362bc46718aeb19e604dc3818002826f0ab407c807f081e112c09b8a47073e0a040ef8ccf124a0e3418a40038266000a081c10301ea0b1412c8eb109ee17520c7c4bf08263c3c2c582ad058a0b2c29c8d0b05a504fe25f84fd00c2003c2098133072a00042a483930b162bbc67b810385ae342c010874f01aa1b643818c010596194a007c39509fa0ecc27e829109fa0ebc010874f0266342c08184c118e610d40308329058a03d407b8395080e15241d68aed15d62bbc5788c3719ca33cc67b8ce304b20704116800f0db21e5c14f82a30d3e125c2be806503f6115c02e8eba801f03dc03080f504b606dc0c78021095a003c05983b500ca064409f8911188e07fc7268cb719090ed62568435083d040e21a870301560fa42568102875f13f41d7432989fa0e541d984fd06510ece0008290865304cc68580210e9e0b5c120832908c10ebe0698290874707741cfc20f0e2a085202bc057158d0e764e08b4e81331bbc07a8c371bfa33940748963077608dc04c804c872b04cc4df84fd09910e4e37782c501ea03dc7878aed15e230dc6fe801319c6096415d840f122229a423b4377937e166a1b7c9bf18e5020627e808081b3002406c406189fa0544030832a865b111401488ac80c30cb40308151000204cc1b74375877a0ed408f83871aae155a169c2d30e9e0a941cf8f1686df1d344e5814086d3024410a430b97561abc46d890b0616242211fc7fb047d0d86130821683730e241dd4139857227dc10b821503ba077c1a288af07b606f40dc83891b490186099806102a204e219fc1b705df1bc410b41278de2049a030c13300c20cb417784fd02a2034c2228f7c85df0cb400084fd05dd0cb6099832c867313f4190432d89fa0544190c883124d0c562a68c5084171cfc17c406182660c840a88061132e04e2030c15100c204e627e89cb099101860a889cb062a0c8420382c501ee00042a4806106a613045768aeb15de13f46fe8cf3130631cc685892710a218bc3d781390e46041c0cd879907761b641c58d57121221f44b64139858a101c2a4835315da37f461b800101ee096c12c818f036a082c09c813f1222311c5348a8d062e0ed4193c3870479082e203854906a62bc46718aef13062bac67084c10a3234340c883df071605bc1058e6d12150c860a889cd01150c560a881330627272c760430b8f66232217fc7eb0fea314217cc7030ee503ce38180f281bb0fc406e882717f2003c7ff87ac85eb19e4178c5e50a5d0bbe4e1873f09dd004e2ca801285d3154c00942db8a4a004a121c24300250b3618a8012820b041400942bd9c86004a15dc48b002504be0978012851f36a40094237846e004a144ccc700250a1e64980128507199c00942798846004a131c691002508ee5ba8012846338b4009421b9a4e004a104c7e30025080e2f78012826304c400941c98cde004a0e2cc030025060e0c18012838335a400941bf8c7e004a07cc0f90025069631d8012834318cc009419b8e66004a0cbc731002506563928012830318c400940ed81da004a075c0eb002505e62d6801281ff03fc00940fd81fa004a080c101002505de449801282a31a74009414b8e56004a0a3c72d002504ee4238012825720e400941219062004a08fc8350025046e4168012822b2104009410f8c7a004a083c639002503ee320801281eb1cdc00940d98b9a004a06bc83d0025035668588ce818b13fc2be40b9983e132a057c1790b4902b618b8a8914cd028e0da83170b462a1204fc6830025025e4e586d117f9018616e8576808f273c38280f28067162c19c86888047342c16e812b013e086a00ecd0b02f20a8a00cc9cf1d85004e00984110032270c051817705ee17fa00cc0130016008c00c801d10c600cc20880a3133e011c40084c3080a05dc17b82f100c21bbc451849101132e545cf8b971bfa339455189831eda3dac1ea811e80c3004c20885b302ee0bdc00e8047004608ec090843706d206bc7a987e901ae03542d9864f08e60f2c2e1832c808f011c00985b3082205dc17b80a9087a06bc0d68ee90236016c02c8b7d1d25) (ReplayFast.packedGroup 6 0x27c135410d80560512065c001130e043404d80ca828b000407a816d007e00d415a854b01ae108404f80c1033e0d1c6ce82db00ca02a404e87e915da2bac5778af1124a12f4059839b19ca33cc67b8a9d1a1e253c74286b50242226c33e85028243035c45187ed0fee364c3b185ae818300040ac8701130e06740a240518002029c453403f800205b401f89db00a210ec2e54051848a00fe000803f13ae014411d86c117e20e840b44051800200fc0b68051058208ec21d817e80a300040b680510a92030407a803f13ae00ac21d8e5d1ca605fc03284bf100a100437c858d1ae203145768aef19ca2a740e086cb04c204841314051800205b401f842100a20b040bf40518002062c01f8167084203d40b689d71cba394c0d584bf01c2261c3b7858d00a2105c14f423b805603020c5c16d007e00040b3842113ae39740d589870ede014464b40c1800200fc4eb816d0d8205c40ac80d71ca60fdc2a48861097e20040c5858a80df000440a403f800205b401f89db048a205202dc4c10122342201fc001007e10ec02d82ed00de03041d08e5481830004037805b05da00fc08e8247087605b406085810742000437c82b5098201941768e59013613b42008f2b100a2bbc2308cf7153a260c10a8371121608e60ed8d6e818301bc02d83a104d501be000805b05da00fc08e824700ca2fc409a843b02da152c65e80a702b202a43f4876509820ad443784011e5602cc48e8aeb15de08846708cf319ee145c0e883dd1b0a2efc67882ee80b7000401f843b00de0bcc72a83a100020bcc21d80a70e06091c0d6898700b61842037c00102da0abc01f843b0a9613042c68aed15d62bbc61b8ce519e633dc4c18291009e1fbc402806f018222a4428887b0c5e21d4012831f04ca0f2c1d385010a62003422a83571bb508963f786f901ea07044a78263046a23ec0ef87630bed01be00086f91ede03d40e08cf304420b143b28f75047608944fa892500dd013e37c8ce501ea2f2411c8dbd0242013a060c001007e220c0604291800205b401f843b037e20541e882910f2e034c15fc00101520ed20dfc0f50a960abc260858d15da33940e08aef13062bac679876510d206fc5e48235024231443dd8688837f00042a582af098216345758cf30eca21a41108f7501ea2bb467281c115de33dc61b8c81044a248c5728b7f10120afc4548851131e367c0df86f1036e121215fc0f50382253c13182351ba2240c0ef8bd70dae01e4353403f807e05b44ec825c84d70004176811d0842063a12ec00105da027c71e41598002108412e403f805600040b689d9007e0bcc0c4870315bd00fe0b682af01ea035c2a584c10b1a2bb45758aef190233941108cf319ee07040ac87eb007e08d4430802482b3000406b816d01ea152c15784c10b1a2bb45778983186e2f2404f856104ca067a01fc00101ea188406b81c11ed6355c4a787eb05fe240c11a8a310ec600940f086d71b2e217c01f815882db000415f82df04d605b434986c0858b08d413181e70aa90afe1e7826a85671f3c7e642ad8e16305a135c00102da10dc2f9426580020aac07a80e1130e00e47b1425d8002060c086826b130d08e62578dde838f03ac623405980b601640c8c00101520df418f828e831f00040b581aa8307000476941718002384a0b6c001013e00ac24f415188ae382a0a1c6ef077904f64c88270826f1fcc4f7413381ea3d8a081cc510f4e2ccc45786e317ad03e63778a9b1c8e162c1818aed15de37f454e8ab71c6a1cba07bc7410efd03164cb84b911ba08e457740b9937e05b2040caed0b2501fe1c78ec0804702e4011400591ba1232000c0050001015e15180570541000e0108c6b0e9e19e2000c001000605440e340018266054403f8989010226440628e4100020ce2062c07f0102264400187011312031407c80f712a614142e4891e81f3020403f89910e7d03de040807f13220544001870113121e6443b807f02a226243b78d1500023442062c15100fe262407b408182a2000c38080c50ede305a03fc07f01f2000c040815113a603de27e8094810301fc07b800302a2020400081028103054403f80f9000604cc00c407f800601fc0408151026602ae4d98701124e33bc2f8897b0e7e21da049c7010421020603f800302a22714040813309fa024c7a58095088a0c8204bc9c5096e1842049c003018a0b8c763408180fe0544001813309fa1c040408f4b06f2025a040c003138a1c0430884fd096d01fe09981510126000c4e9807f0e0213f4040409389fa02ac00080930006054403f814301a60cb42ae40ab815601fc0a88003020704cc2ae40ab89fa024c001815104ba02ea049c4fd00fe054409980030e02273c7608137000202063b8826480ff000c0a884fd07c613f40a880030266273c04a8143010201fc0498001008d01fe27e8151000604cc4e780950dde02ac0a182c50e02020407a807f0096011c0598d9d15da30dc6fe8ce505d2258c1dd894f1d620e5c35f8289167e2a9a03fc4fd02a2000c09989cf012a1bbc0558143058a020407a807f097a121c1388aed15de2bc461b8dfd19ca33dc6718259077606440818eb1027a009a0a1c00307c603140998d0b0e02305a055c00302a204cc27e8701139e008425680951d82050c27180ab1bda33b4616849d06fd050e0a8800309fa))) (q (ReplayFast.packedGroup 6 0x4a6206806d06ce090c0a140898a96006420686ef020236741578aed15e20b6c61b8dfd1a1e248c49280e909ce0eec23287ed0251013e027802b00ff08ec2f9404f801600fc00c86ef03ca0a6c080804f00fe342c2028861055a200426188a31d160222156c2d713aa2ffa146c707009509ee685816905da39041e688a5004219ec0b2826b8c0e233a115c2ed1c8227641b241d9900a260c23782e7153a0064377894d129e36f44918d931ba20ccc30f8c0b10d617d459c4165873e057e17681a70dfe0bda02ac2ed139e38f2029c2ed04ca05ac4418165031e042c17b805300aa0fbc28388270ced03be17687050bd102c61328883031e067c33c80d1046101fe685833902d2002c11d8c170356067c11880d10162181c13d40698e1e1672027c33902d2159c0d687890356067c0668230807f0064027803f00fe052c34982450152008416e839f079a0674165810b05ee02442f3828f0c1a1f1c03482c5015b0adc3ae8f150f0d01fe176815f05da00fc01580a91c7a276413e80b7095a0bda027c0190dde040407a804f02d201fc3498245015200840eb82dd033a04c4164819f02f602cc067828d012202b41fd811105a22bb45798c371bfa339468282590286253c3c3823d0f7e1d541e0822707f902b6441856c80ff013c0b480190672342c1ed804f00fe0ce40b4802b0152099c0d380ad01e61c0c4ec841d09c60424018822b062a17940ec847b03ea12ea056c0190dde040407a841502220b046f18aed186e37f4672825b04b20dec7b68143129e346411e87bf015901fe685800b03ae00ac15683ac809f03d400c81010dde013c3498245056e1d7407780a900420b741cf819f033a0bec09880cf00fe0b441fd8aed15e630dc6fe8ce51a0a096c0a187871a32007c18088a1068501fe010839f05ba3b0444189db07de138c38383430f8230b448d404f81ea006408086ef009e156403082af07f63c4c5768aeb186e37f46728cf304b62adc0a1894f1a321afc00f87bf062e2a145468a8b15ca32b44f98ba710d600947178dd680c3075c190802b0be5013e00c82df02d601fc211826b00c2013c17982e3033d108e03f82af0a9603d400c81010dde105401582db1b3a02a4491892515da099c61b8dfd19ca0bcc12d80e906f6050c1dd894f1a321efc1cb831715122a9a03fc1d7005601fa191c2dd0845023e171808f0646026a211c16902ca023c0b943db85ba0ba40cf8231011e02a406884f31c49057e16e8165011e026c17b815f035505960c5819f02ca0bda112c2ed05be063c133808f05ed013e157854b00321bbc260858d15da2bbc6408ce519ee260c112804e84d7220c0b582df0152315c01082e504ce04c43c78e00807f09ac19083db02160bdc04d8165033d006600c851b007e108c00c869308d100fe00c851b084600fc00c806f0d2602a415f89150141108e1228019803200fc4e7806e8033027c00c437f8152062a00cc019007e00ac17683658e0217a212bc6b5024105b64a689710e460d9205bc2ed0c22069c2968668808b0cb41bf809b0315006600c886102da102406b8549007e00d407a82c119460b6c5768aeb15e2248c492802b013e09f461b8ce519c233cc687894f11461ecc08687ed068227bc69b8b09174e0114717825704b603f405b84218b0a08bc623410d865a02a408484ad00130024203839f0339006601f8019021a0ce420fc02b02b1000600085dc82130004084401b8002006a1ebc00107ad0a6e000829a883b000426341d78002075a20dc0010a69105e0008522878700041e1433b80020cea0f2c00103c9104e000855e84e7000413943d180020f42208c0010a390af600082bc84cf0004133440f80021a92205c0010ce1101e0008986806b000401a440380021a8a1fac0010bf50fa6000858287cf000436243e380021b021f0c00116f1028600080a083a700040e9434780020d1a1edc00108bd093e000824e82e700040b943cf800232fa1e6c00119790f2e00087e8878f00042414185800206120bdc00102f50a4e0008292877300043304189800206221dbc0010d090ed6000861885fb000417e43b38002175a1d7c00118dd0eb60008b5c874f000425a439f80023b7a0aec00102b90e760008ece872b00044ba439380023e0a1c7c0011eed0dfe0008e5886f3000472a436980022d7a0bfc00102fd0596000816482c700040b143578002229a179c00105e5064e000819282d300040b4416180020582126c00104990cf60008c88867300044eb42ed80020bb2046c0010119045e000811684ef000413b411d80020472196c00108650ca600084208643000421e431580023242047c001011d029e00080a68153000405441a38002068a17bc0011b210bbe0008dd885d7000464a42d980020b62174c00111f10b960008b1e85c7000462a409b8002026a16fc001084d0b760008440834f00040d341ab800206aa16bc00105ed0b5600082de85a7000444b428d80020a320afc00102bd0b2e00082e4858b000416a42918002308a135c00105d50996000842e84c3000429b4247800210ea11dc001088506be0008a78835b0004215416b800205aa0b3c00102cd06a60008b0e82af00040ab415b8002056a085c00102150276000809c833f00040d64119800204620cec0010351062e00081ae828b0004610410d821a) (q (ReplayFast.packedGroup 6 0x9a2044c8c116a2157203fc3ab034e01941b5402d801a0e84016403385da0b7c0ae810b05ee026c0b1819e805b003428d807f00660994009808905e6029c381838f033e059c1698163005a3f82044c0f500320404027840d001a1bbc160813d090e01245768c81186e37f4672825904b6050c1dd894f09ee030c35f83071d620e5c5538b3f0bb2114c56d82b105121d7c0f386e50dad01fe027800d05be00cc034801300fe06fc513407f81520b7c1798703071e00fc309803105a5004e176801280d30b7c19c8167007d014e16f82f30e060e3c078803e809f003428d803300fd012e07681b8808f0f3c0ad824d0796045c0c5403f8152067a019c09f0019004e0c183cf022e0b4a006c0190dde00fc019814b0d260914023840d001a05a400982c5082215240258aed1bfa339415d894d129e248c492804f04060a0c1e3821b0776312c01c85e703e60e2414389f500c611f43d387cb06a1013e00c86ef0066052c023803f0d260914206800d002605a416284110a92012c5768ce5129e25346fe82bb15e634145778cf715d633841678091097a1e1c3aa896500823b5c69188c1117e1702020c2bb016a013c0368040809f2b145168156809712c42c58051097e042c1464013801a0064023803f081a00cc0a581010592012c6f18aed15e630dc0098d050c020244063878714ce1d5456d404b801a0064023803f081a00cc1228693029609940c2809109622bcc682878700520f9a006c019008e00fc2068033048a1a4c0a586ef056e1d742a582850b1e0e7c5768aeb15e630dc6fe8ce50442341415d894d129e1e1c49189250db2024435a820305060eec10d8c4b004e0f1c006804a804f03a412d82590396282c013814f1a69011e01982450d26052c01f80190dde002c14e81e5053608ec1d684c302020b0c0b482d50356067c03282310166033406880cf0e1a003c1fc81110ea21e1c5ac8b63186e37f46728dab1546096410d8fa9042a1b2c68d81e7046900ce01f8019009e1034034802b01120ce468580470e46060407a879b00a6015436c85290a922014019858b103a2bb2023c06900560064027803f081a011c02980550a920322023c0891a160ce40b4806900560064027803f081a02c42a480d50192011a06ac5490032040420686ef097a031c042858b1a6e03e47238aed0fe637f4301408980d200ac00c804f007e10342a58089034a060407a805300aa12fc402858b01f22bb42fe881d00650226027854b00d200ac00c803f081a02240298055019312fc2c58aed15de339408281d88113013c2a580690056006401f840d0dde04046ce82af15da2bbc5788049186e37f46728cf701d2096c12c896305760eec1de894f0d7e3ac41838027011221fc0f58a0a8113103425e808502061fcc07c4027870a09940b58883004e11941f883ef00721f2c1aa4069809e00fc00c806907ea348404481690672342c13d80b1018e1c0c079818500a22294010867501a20b82063c54901ea0064080840d0dde12f4160858b15da30dc6fe847704b10226034840f08060064027803f081a152c04481a50342065c07a89e300a6015437687631cf2122451081fe8113013c2a5806907d22bec1fa8b11003200fc20686ef0112014c02a86ed098612245768aeb19ca25347d4894f1246249445b88b51cd60ac412b8d428113006401f840d0dde04046ce82af15da30dc6fe8c5919ca03a412d82bb077a08dc4a780d50d7e0c1c2df80fa80d3013c04483391a1601a439180f502821e6c4ec827c80d3022419c8169007e0064027840d019201a44308549088e081c0c282c1079d01a606480891a1600fc00c804f081a1bbc11580df05f203cc4ec80c7172a01a445140c78032040401f840d0dde37f462c8ce505760eec2738237129e249406380fb0d7a16fc7b3828881bf0064080840d0dde0b04138804915da2bc461b8dfd19ca144468782590776139c31084511146030c42c846481930224685833902d20064027803f0192111c0c283cf0356067c11880cd01a2003a064c089067200fc400804f003208ac064818500a20bf40188131019a034400e83e50351032600c81010fee1fb420686ef058209c40248aed186e37f4672851104b20eec310845101861192044c03f0032013c206854b0112218422380ef040e037c06440ef85520abc1e640c9807e013c00c8089088e218440080c905fa0bcc053839d033e00c41cf4089809e05ac04481a5032e03d41768e3d13b2037c077854b003200fc20686ef097a0ad42448e8b040e2bb45758aef10b237f46728cf70436139c1008a47174e278c0e6828903c22524107895f0559037e02780f505da38f44ec827d032e0694376803f0fee1fb444d804f0a96006420686ef056a12245768aeb15de2bc46fe8ce519e633dc687821b077a05b40908ecb06ce2f5a044c04f007e02241768e3d13b204a4077816b0a96006401f840d0dde12f415a8489040e2bb45758aef10b237f46728a9d129a253c492895f055a049406f83730d7e0c1c30588c6855b12f42a5840d0dde01940d380e104360ef42738ecb06ba095e0ef8aca8253013c01f889b0dda03263fb87ed0a96006420686ef09122bb45758af11bfa33946798d0f129a253c31083410252095c00c86ef0a9610342448aed19ca25345778cf7056a2f5c0648d191d95) (ReplayFast.packedGroup 6 0x22a46b28bd3151a21443d7831706e9029600282dd00c205fc006800505ba018406180c70592051c00c8549014a1d6402d40a5801a001416e8061018636b409c867f01520292063c00d0252001604f8004808f0b14023400580c200340028245016900161228061000a003439f802b05f1023e12083b6800b0914063812b000a006403083391a16023c1f5833902d204440d34005803215241ff811510c2018400681010582038c5768aeb15e230dc6fe8cf31a1e38d47b683bb04aa228c1c587eb05fe27bc69b8bd1000a333c0da823d04a504ae01581d6818f0cb4030802b07a2091419c4061801a031c030810d938a04e2030c12b027a0b8c0308019021a031c16e800d0282055c16582790251055e006869705e60af20a0c0c705c6043416e80610032003445680211152272c1cf887510f6067c12582cb0db2051c056413d80c2006408683fb0ab20ad403a8af31a0a2bac6798aed1bfa031c16e800d02521d740488787032a069428d88a91aca21443d78c9e82730b74456410d821a04ae349800d018e04a616e8f7c821b003406382dd115a272c086851b024b02a405083af043e0afa086c00d018e0b7445689cb0152106c0308dad0a36029605080a501bd031e122802b018e0434090c09f0dd90436122802b0152043408a8061056a031c00c88610812156400682ed0522130403a8aeb15de2bc404f8ce119ee343c45180cd0fd604440d380b7026a0e7c36c822907be0f7400882ff0f4e0e24623803d0271044617b81170bce059414787ab0b410436063801c8217047419682ed06fd031e00680c7048a0bcc04f802b0e061cfc3ed40d985e60de2063c01910c20184204800d018e036408a81011e2609145768aeb15e2271c015827d1bfa33cc68783bd0776228c3da838b0466202c3a882b2820700ac079c7010219036600c8245018e003401580d881db05247b940d981520cb44e38c8f1c6e1c0423a80d8818f018400c802b018e10244308559055e01d45788d0f019a2bac679802515da37f461b800d022a040445183bb0fd60e2c62889ef17a200140f8819b1665031e06387650032018420488610ab20abc03a8aeb19e600945778cf719c2130407640f18bb62ccc2278b8c81df37246ab40ed81520cb406f833107be04d40a4814f050206746428213080e1b6425640df81520cb41be831d073e064406ac19d0193179c20340c7865a0064030840910c21564157807515e2343c0668aeb19e60094670822115da30dc69680a31f9a25c446e80c7005604d40a480a9033a321406480e111fe228c083825a819b04ac3fa88a28193006403084090ab20abc03a8aeb19e621847e688dd12e208840518d2d065a00945778cf719c22bb461b84c1018e04d40a4819d190a0384109827504a5031e1ef83dd068a20641534061801a0c84536824500c1028e0a7893e80c3027c03040198032146c05140c385aa2fd2051c0a3048a006203fc1dd042501ee00688af061500b608084aa803b00342954019801a0c4c006809f0056006413e89c7021212b42f28c5c803301fc0068019082a00cc0808115013e00b400e858f15da37f41dd8385077a2bbc4c18c3715d60b7c0bb802b007e0bcc03484c101862144429889b08260fbc5e4833118ca15fc27880c7020207c40cd807b15a1030e16f8177005600fc179800d0032130403f8115082a00cc080809f005a00742c78aed1bfa0ef418083bb15e2343c5758cf3186e01a405488a304aa00943f5824f07060cc463284e908ba030c063c1df0cd9030e08081f10332066c4f78b33071a2b3a05ac3391d8d00b60b582a9005901fe006831305be027c01580a900fe0d1a058c3591215029624784e8811302a416f819d080e0f0c70384f480ff101c08c834b0bce064200cc2df05ae270c00c8cb90849007616f800d0a7200642a5806907420072027c3390aed00b616f8033014a067a00ec33905be063c00e8267019a026a00cc2d7138616a42628e20801b003428d8019009e00b41fd8549001a21bc377807f0e4603d417680890742027c0d280b515da2bac5778dfd19c233cc4c1804b043638d40a9828701621c0450840b5811201fc07a82ed0032013c01683fb0a92162c06384a3097a14a422380a7079e03c40c54089801a0e8404440b181ea1c8c027802d0a92003443784a911ba25b44b98941152e1b64484408980fe03d41768197009e00b42a4800d10de027c0c082dd016a102c1bf803f008e2bac17b81350eca1bec679803912e6358c331407f801a0e8400c804f005a0fec2a4800d10de1bbc04f80b1018e2bb45758aef1bfa33946708cf3153a0aec025894d129e054c491892501920404176807f01860224143407f81c20fec2a484a50666348c1ec813500fd0326006802d10de013c2a4801907f6054c377804b0576311c10d8c4b050e3b5c628865d1dc9031e00c804f005a0fec2a4800d0b16128c25f84bd0a52273c0538293062a082402f85ec8163003404f804f005a152443780190dde02a416e88ad139e02d45768aeb19ca33cc4a78fa9116a030c6cf80b10eca038419c82e8818736f4131875f10d102d600c802d05ba22b4054804f07f615246f1858b0552128c68e803f03161c0c07840b1801a027c16e8019009e00b41fd854910de1bbc2a088dd15da2bac6fe8ce119e60ef44b983010cba)))) (q (q (ReplayFast.packedGroup 6 0xef415d83bb009636bc1838303070e0e2c2d88076815f009428d805b004a0b240a38005010610042a481f70d262bac6798aed1bfa30dc5778075003a02bc10182d900a20f8c070825b036202c436c87830dba1ba4111809503b601dc6d7811f0276310a058c05b004a001404184010a920b240fb8aed186e007403a814715e6341434980af05b20f8c02880e104b208b40b48aef0f0e1d443aa833d053e076c0fa80770afa13c40e180b3024604c2057c01d00b600941648147000a020c200854903ee2bcc682869315de260c5768dfd186e01d425f800d01221e1c3aa80d3020200b412c86010616278c1e08477023e04ec4f780ef12a1020e041808f8d260092041c02500ea0274002851b005100760128693000a016c012808302262bcc6828aef1306023c3ae82b7097e003428d80b1015e1e1c0ca801d089a237403b890b121207b43fd85da803b009415b800500b6020c0898af31a0a1d7403a854b040a023c28d80b1015e1e1c083839f003a029c1418aeb19e6025405f8aec8163007402d854b004a1d74041800502262bac679809515e634145778aed1bfa0adc06180910f0e06940838dae815f1b64165833b07690076047801c812b21ac696408f804a001403a81e90eba0adc02d854b001a051c041840102262bb45758af30a361a4c61b8dfd19e6341404a87870202024436e86e912c6096c59986af17a6292c6eb83bd023e04ec4948d5712dd020e012800500ea07a404e4075848a0096006802505da01d42bb809f00ea020c00680250e9a342c04782ed07d5020e03a800d004a016c002804709aa0094006874d00ea027c0b3804705da0be4057812f07ca057c31583ca80eb0034012874d05da001402d84bf0a960314200858100ea201407189cb0f421dfc1778751022221bc0aa80b10e161c6446b8c7d0106162c1378aeb043a08646708def0941044600680250e9a0bb407189cb1c75038e015807580b603142c080050802152c00680250e9a0bb407189cb029a38f427682b500ea21bc3b2815515d608846708cf303fa0f7c7e6823918f9038e071805b000a031401282ed088e03c604f83cc818b0034012874d05da031407889cb04ca1e84385808306d103c601580c481c70034012852a818b00940098265013e0094009826507ee0bb40ac805b02d6031415a86ec818b00144008115004a016c25f872715de2bc467b8a9d1a1e228c428885310b2057c03283cb0db62b5411f80b304021e9c52389f50746029a027c9cb0e7e0e9a024c13b060e312c0bc8b2e804b0034024804f001a01244e5809d00b6001469d854b055e1c9c5768aeb1bfa3384679806f02020094437876502aa34b42d3897107ba1a6c40c89290276073a012c05b009200344e580051a760abc3938aeb19c233cc037810115de260c54e8aed1bfa30dc04e84bf0b7a0bcc061802517920f540f8819b0d5e2ccc4f180c50f4604ec6d740c597a6063402d854b000a00341ba8363060a1a82012c00500b634ec157872715de030c0808aeb19e62bb46fe8c370a961fc43fd866b004a36bc0f8811f0336310a061c1df00ed027613288ac809300ac0068049013a027c105409d80920bcc002880100b6106425f800d0a960abc2c88aed15de2bc461b8dfd1306343c04e81590202045470784e70776228c100885310b22e9c061819b184a0f12061c10112c603a4232409d800a016c25f8419055e152c2c88af11a1e2bbc4c18aeb19e62bb461b8049100221844518025019a041c08d810f013a030c46c8c5104b62d1c35b86fc8187016c2a58025000a12fc48386b50da9027602d82af000a12fc20c88010a9616445788d0f10c2228c087811b020e0334577898315da30dc0068c3312162364572825b1742119c35f88c880930014400805b083212fc00682c1013a0ce40628101022a164c0248aed15de2bc461b8dfd1306343c273809f114608046858853174e1cfc3cd86d91866309406140c5813a0ce402d82c1000a200420c84bf001a056443085490b22027c5768aef15e2342c2de8c371306343c45180cd020e046c08780c30db225543cd40c380b60b040028801097e03bc485409d80b60b040028801083212fc3938aed15de2bc46fe89831a1e2f2404f809d0202045427388a3040217e4002805b08320b043938af11a1e200408a88a302022bb46fe84e704022e9c70784bf15de260c5e48c37001a03146198c2503e10276002805b08320b043938aef153a200425f80e30de2030c42888610652031c03283cb013a0dc41cd850c81870014400805b097e1064160872715de260c5e48af11a1e2bac679854b001a228c06680c30236241c078896c81c7001402d841905821c9c5778983153a33dc40084bf018a30cc48588d90186214442988611002106425f80c700ca1aac10a83710f7e077418440c782d60d1c37f84068187001402d841905821c9c5788d0f15da30dc40088a3019a041c08d810f01dd016e02d823b001a29b202dc24500b608ec00689c3115901866838dcf0059016e16b800d1386006604f85bc800b0034002810d000a018406380190a36016a052c11f027605ba02dc2c506450066063800505ba018434980a90032146c0bd4019800a031c0a3800d05ba018406182c90032152405283fb01c62bac6798aed1bfa30dc080860100b600b41bd851b0cae) (q (ReplayFast.packedGroup 6 0x5fc08080ad0a7203e403283a102f502b6002820d0541029619c8e41076205c2034c00f1346106403d8b9f190200ac0028775067239043cf8d8305821c0a021c0050eea0ce43ce402f800a00cc3ba8339014a30ec3cf877f00d2010c00282e918761c4c38583b305c600bc0cf4043800a1dd419c857902ce010a034c33905d200fc054806902c200be017824c814b00cc01580a3867200fc04f8168813300143474097855e360a019c033115902564a7894d116a1b22048c0050dde0fec4d180f5055e3c4c0808aed0b7230dc6fe8ce504b62adc0a182371f52346400f831712562f1c5424083856a0d4a019c02b0065019e00282af010500ce00780331a76022c03388ac811f001425f85471346162c5768dfd00960aec5758ce119ca03d41578101046e3ea42dc8ab71dae24ac0a78d6c80cf003c2a38d3b134601ec5cf8c81065e1224033408b800a003c4d18013055e360c5768af11a1e01ec1bb80838202026203dc0d7030d00ce0198063115a003c12e806d800a1bbc1fd8547134603d41578f1302020b6c1038aed0b721fd43f58dfd156e0a52031c005001e151c4d1836f0216102406b832f01ea0abc5768aeb15e20b6c6728ce11a1e070404f88a30fd6037c19883df07b2052440c84f9086100ce002800f134600cc157803b009e0bcc2608057020210542c9809915d9015e04f8055800a02a417580c905c9013e0bb803e80770014633400f800a003c47b802b07c1003e002800f05ae23dc380826c804b00142b5877511ee0b5c00585e3003b0014389871100ae336a007c00511ee0f8404f800511ee0b5c3b8877f0e7e001416b88f70ee21e7c005870b000a0b5c47b87710efe002c14d816901cd00160028989001e0074428895b12ba01ec4cb899b132202d46fb809d048e0b74437805500da001c027401d803a0e840124007856a12f420081010b122bb45758aef1bfa088454e807700ea001a012c00500f6266c4c8803b004a0bcc03140258106001403d89910076266c05a801d131202740aa802508020a443b282af0b4e04042a584bd0b122bb45758c371bfa088467080ed01460a2c6918fbd03c20ef408381f08107001403d899b131201ba03dc00513120f8404f801c804b00144c48025133604e2012c03b000a262419084df04e6022c4c683a90a4100760028989001e009401d801d1336264402a804f082e106c05a82c1020212f420085490b122bb45758aef1bfa088467b8a9d00ea01b4042847900ee001c3b18b3313c6188c3fe8136800f021407680a3000e1a3203bc1b3059901b67a587010b7a068c04b403b800a26244c9899707c100960028025003a266c4c8810c803b003c00283ad131a0072012c0051312264c09c400f800a2674002899513320eb2002c00f0a360012006c38707160e24735813b050d001e3fe87f3165500160028007001a02d2002c025000e003400282f30076018e39f855080b70abc2c74005801a001c4e3800f0eca016c2a58005056a00ec04e815508021224575822119c233cc28b886f03fa0f741ef897312e213ec0f088190c6e24a459e8bae8077027c00740258a36003e01d8693000e0034031800f0e0e029c04b400f80c6001c00689c500ee19ac03d808f058a018c0038021073e00344e280250ea22ff41208747001e1c6c43b4025800a0094036840d00760b3c03b8549097a16445798d0515d633cc04887870e46020a047c005004a01b4206803b059e01dc2a484bd0b222bcc6828aeb19e602440318007001a27143ae87870e4619ac041c063000e00344e2802500ee152401d8971124221dc0e2407b800a0094036840d00760b3c03b8549097a16445798d0515d633845768dfd186e0244003800d00c627140a3810104b21e1c056860100ea1d5432b86af13c60f0423b813b0cd631441b18337017a0c9c1ec40778076001c0068245082d01b6003800d0836018e122803b804a001c002800d016a152c01d8063081a01b425e82b5091202145768aef1bfa33dc54e802b00aa105c23c810108c601d403b8b330c4501de0808075000a1ff43f98c4280eb0e2c08f83ba80db271c1798a9480c700ec0068007138e00ac0374041855e258a01dc00d000e1c044e3876b046500764e4801c804b003400389c9075a091400ec2d70b79001e012851b011e01d400e8169015e0b140418005001a001c05380511f220f1c2f38063007612541a88d87091e05f201dc87b0dfd001e00e8075015e0b141f1816900b6020c2a480050802009425f8091059e07dc5768aeb15de37f46708cf7130602543a8875500ee00ec020890d1216119c45d88d9000d01063aa80910fe21fec05881bd000d00ee002805b003a020c05782c502d200942008549059e07dc57780950ea201dc3aa898319ee2bb46fe8091097e00ec486890b11b2010435f88b9000d010602d80050106100425f800d00f6176c1c3813b0c2d00ee002805b003a020c05782c502d200942008549059e07dc57780950ea201dc3aa898319ee2bac6708aed1bfa024425f87f10ff602c400386bf037624244b48ed70082043c1af80a4800f00ec10b8a4d00f201b45738007023e012a058c7550cae278c628811f10ca01041b1407788fa01dc0ed8508812b016c0128005010610042a482cf03ee2bcc6828aeb19e62bb46fe8aef012202543c381a5020e) (ReplayFast.packedGroup 6 0x27c023800513760bb471e4047800a027c006800f000226ec023842d000a07e2023c005056a10644d380d701ea09c413e8aed19ca253c4588917123e23c4272403f8a8e2d42006c00108160014006803d8eea0ce400089bb00562ffa006c0050002003416e87b0806f0bb4043400d800a00044dd825d000a003c0068547081200041578037022a04040158701083a16ac04f809319460b6c07a8aed0b7230dc6fe8c5901d201d403580fa806f00dc0064039800a07e410840378002027c081400d80560014000800d013e024a019c01305be051404d8382801b0034017c09f04490036002800f001a10544d382df009e2bb4008805b013e128c29c877102d60bac4488679039200ac2f280dc801b0004015800c8027001418e831f06360b4c49e8348801b001416f89bb0e020424054800d02a215d2006c00500aa1db400280a905be1e64388827f1a620df44438dea80030014000800d06721dd401b8c08801b00140068033100a003c25f8001136e004c1fb8037048e099400c86f900d20ad40428547009100461578592800300140088001006e26fc7204001800a00443ba8339001e268c006801307ee03d401784bf100a00dc4df824704ca1dfc54186ef0202316c45b87130e2202b429c858b01f22bb45758aef00ca01c403e8dfd19ca33844c180011eda14fc48588df050d0046002800f1346003400983f7002200cc25f8037048e099437785470b162bb45758aef1bfa04146708cf7153a260c15d804b1dae055405c86f9010a0ad436589e0806f00ac006403380260034017c02b05b9004601e82df01220cb2006c005002226dc0398339000a004c00889b700e60bb4007803709820fdc15a802f0066027412385470b122bb45758c371bfa338401c815502a6074415c83dd07be0e240068fbd08ba06d40168a1f0e4622c44a54039800a0caa019c005005e003c00889b7006e0ad400989ad100200fc0198328805f00140078011136e00dc15a84c100260fdc16e82df065a26b42a3811502023c445768aef15e2027c6fe8cf71a1e1dc40258075077a38d406688a30fd60bfc3d38a8f00361b64119401b856a3a1400b8c47062e07742594011800a004c0078011005e0bcc38180390eea1e7c3cd89bf13460fdc03d8b9f190212fc2c58539003500e6002800f002600440178039007b268c1fb809715e2343c03d824704ca1bbc047402f800a00bc01e8e41137e0bb4009800f0022011c223811d13460fdc03d8b9f190212fc2c58539013e00140b482990796069a023c0050af2059c2d2403d800a00bc1768011001e268c00983f7056a00f45768aeb15e237f46728ce11a1e01ec4df824704ca38f402c86ef0576151c0aa872303823b5a01ec9a31e563c3c194402f801e00444d1801307ee0b046c18af11a1e01ec1d88246802300bc008800500731c0c176876d0cd10046002802f05da004c16e80a90022390404f8169034e169408b897702c90046002800f098200bc1768013065a0b7406b80a905be268c1fb8547056a020c1038aed15d62bbc04f87eb1bfa338467b8983009600e40d380b7026a0e7c36c822907be00444f082ff007a311a01cc0d70096130407082f700ea050c01c84ad05fe1b64623801f802e007c10b402f800a004c16e832d01520b7c00783f701220ce43ba802f0e061e7c3cd80470ae225dc26b81d309a2069c068809f0351011e16e801b813e1c4c00d402f820203d406b89a309820b042c98aed15e230dc6fe8ce51a1e00b41bd8075028607040ba88a28027001400989bf005600140178339002626dc4df8989001e011c0b88415014601ec5cf8c811b060b0404f8184805f001400989bf0056001400989bf005e0bb4078402f800a004c4df89b71312003c017840900da0cbc5788d0f00f600ac031402f800a004c4df802b005d015e20c8d82809f1054033402f800a003c1578013136e26fc4c4802f009e015c179841500ce1304040402f800a004c4df89b7001e10640454013805e004c19c80738e7e0162034c2ed0e9a30a2024c101000e16245768aeb15de32046fe8ce119ee01dc024821505023b5a00cc0050e7e0ee2009c8ad002600bc00c803f05da1d3402cc005185100fe0078547100210644d684bf055e3cac5768aeb15de2bc40158c3719c22a74687803707aa033445180330236043c0838041095639ac1ef83d906e2052403c8072806f1cfc0c4401980560062019c419022a166200cc005013e05dc3b882eb11220bd2009c005005e06bc015800f135a02a40098547081200cc08a801905520bb417980e5020213045768aeb15de2bc46fe8ce119ee343c7b68e35077a01d406688a306020bfc3f5838306fa27bc198848f07be13a40a7845d188e333c00b81b303be083a00cc02f003100ce002800f002610242a389ad02160abc01982f306a62bac670876d001e1024054802f006e067409a83df0662001417980a9125e00141c0846d193a13a201bc0a9080e16ec1e4834f06f900ce1bf803f080e046402c4013800a02a400789ad005e004c157801905e613040198057020204542c98aed1bfa0ef4180809f02ee0df43b88891069a14bc33c4033800a0bcc0548c05082a02240c982d30eda00140ea803706b500be002800f00660ce43ba802f00d21e7c3bf803b014a39044028401097e268c38987110e16))) (q (q (ReplayFast.packedGroup 6 0x3c006802b079a179c22382f70152069a006c005001e000442880070012218c0b48e570eea0ce408e81a704d60004003800910c60ce400783eb0019003e002800700020024431800d098226b442883950c2a05a472b84090eea0ce4160800f0056164c5768c3718b2339400e80f506f6005200ec005136e01ca00ac101022a03d47b580fb1f5216fc57f8ef2801f05a401585e7080e069c1e580db06490036002800110a20e5419c870f1d89002600280070eea0ce42bc8167054609040028007001213044d6877502ce0ce42bc82a3045a0b040068101082a164c0218aed136e30dc07a8258801b00140038775067215e40b382a50002214419483f3093601740fd4009800a1dd419c857902ce0a8c000885113761c7c6734007800a0004428800905da001c47b800d10c61dc407b400d800a15a40d685a90a3e1cec287848f09260e92003c00905da003404f800f000e111c01583cc800f00140068007001e000404f800905da38f44db80150db217a200ac005056a26b47958aef13062a7467b854710ae217420c8801098233a479f890d121616dc57388b5151e292c5d7836100f2073418c82130c6a0784476400f813e0024015800505d605ac3b882ed000221440af86070cd10036002800905da00040068863001e045400389ad0812151c0418aed19ca37f442b8e3d136e00545e98ef31f5229040d28e34802b001400a8001001a218c00482ed0812001c4d682b5001e045471e89b70a8e020c577898319ee2bb46fe84c1024e243445985b7151e243445b88b5003a0ef400f8316803b27cc07f8243039a01fa00ac89b0001003e08e8044801b00bc004c005000e000442882ab0012003416b88f704be15a40d685a908d613ac2498098801b001c0048801098626b4000809f001e00ac1558f2b15de260c0168419153a0f545768c3715d621740068015003a00da016c0050ee20004428872301ea26dc62686d9005900de2a384c3055612ac12d825900822b3c11781df066632144708ad2803b00143b884c30002214458485df003a03d40cd89b716661b94016c90b125e310200ec2ab04b609640d98420802b00143d780090832001c40084c3001e0aac4d68f2b15de2a741ea8aeb04422bb46728001013e1dc40158851034a03f407581c11a72005409a8e570bca0a5c3d6400d800a002420c80071002130c00782ab135a3cac5778a9d07aa33dc57582210002027c015854710ba3bcc5848b530bbe003403c8c4708420524186400d89860aac006400f800a00040038009013e1dc420c89ad09862144175800f0a7200b400e8010805b05ac194813f16e20fcc20387e7068e17ac1e5400f800e002404f8419135a12245778a9d001e00760028aed0ee20004428816b0cf20bac4d6804f005626dc178400f800221440b5841909862004194800f06e20cc41f7839b00560f2c063400f80ca0214007401b81fa071a006c33f0fa10026002800110a2027c00488f707ad0026002809f000e00044d684c1001a10242a3808315da2bac5778dfd0442260c004811502020eec1de83d31136006c625830f0622243412486e50de2094200dc007001a00244d685470812020c5768dfd022a04041de8e3500962bbc67b84c1000216dc7798a8f024e006a004c09f001a00ac003801d000a24bc004401d813e003401580070a8e102415582db12420022007c0050002214406a8e568013001419683d101521dc4000885101be003c3cb84ad00121842007c005187e25f43f288f4801b001400384c1135a027c3b8800110a205ac1758679001a1054008802b15da179402789b70a5d00360158054800f00dc003809f0071001e00282ab1376000442880d701ea027c3b883d7134e001c20c827115da00ac6728701129e253445889211a6225f4006857b0b0e247a006c005000221444dd877107ae269c015816b05d6013c06085e706520d1c22c839b0795001e00289bb0002214404f83d7134e1dc407a80d70556001c42e88570812151c19782db15da24846fe8ce50de625f44a7857b09e200ac079810118960a52003c0051376000442883d7134e1dc40b58679000e10540338aed00b614e438d8c8c800f00143b8800110a205ac33c80cb068e18ac04d4001800a003c00089bb001a001c19c8775005a02d42ae81ef00923b1437780f50db21c14380852900b2103408082c1090e007404280610a7216245768aef186e37f467b82591eda38d410a84791a36079c0f186ae805b001401e8007800a00044dd802d0ee2001c17984e0800f00140078001008e00b403185470ee2012401b82af001a10344dd84bd0b122bbc67b80690126021400384790466001436c821503c20942034c40d02020abc25e85470b122bb46fe807515d6338461b8aef0dde03d40a1821b1c6a0aec7b6825b060e2b0c0db8ed71b4a053c0998c47050e31444748ad280c700144dd80ba805b001400089bb005a0bcc01fc70504d900b60028001008e0124007803702020abc006840d137612f401680ab013a02142a381550b122bb45758aef1bfa338454e807700ea00fc15c87fd025900de0028036805b012437784bd056a103407a8101090e01642a381550b122bb45758c3719c200b412c815303a2369a02cc00504ca1ec2024c005048e1ec2023c005000226ec02382f30e0a027c1c840478002) (ReplayFast.packedGroup 5 0x124008801d009d004602a807100be01a2006c00d0021002e048800a8007000c0068124804f000c005800d004d0016002800d06550146001800d00a101ee0068122809b001402640798006003419d40018016144c0004077801a0282039c1e9000101c600183c680430034010406d800600341d7406b8002044c0054069801a000c16340679e26002a032cf2b0015018e001836880c30014006877680bb00340028c6a80b70014006889080b300143bd40579a52000202ac00d02d1014e001808c809f000c13b404b8006029a024c00d000a3852023c00512f9011600182d8808715ec0054041800a25e201fc00305c500f600182ca807300140d74037801a05aa01ac757000100ce15b800080630fec005402f8812002a016c14b000100ae2c7800a8053163400540258f0e0002011c5470015007e00089b100150076006862a8037003433c40198006003416583cc802b002c0008005135e0252009c003000a002c4408247002600cc26584d70ade0e6451783ed080d002e001800a802300144da826080070014000800d0006001c635869300523452001c011001a000400281690efa1a4c12284d30152008416e819d1afe000a008c001000e00440f4800d0029005e00086ef044e0aec02589f4802b00142644011800a00040038bb705ba00346358009015200841cf819f033a1bfc17d82f6801f001400389d30992003628d800080131a4c0004007848a00060028007000226fc3c040078002001c0058009001a218c0b4800f00220054223839302e50056002801100120004006886302d21dd400382f305c6008c0f983c68023003c0008009001a218c003800b00560044223818480230014003800d001200044318851072a003c01582e306ae0344098803108e1003e0028007000200344318851001205a472b802b01920142006c005000e00243ba82f30af2059c151800110a2027c38e83948013001c179800b0002002443188570812151c1df801101ae003c00b800d097e111c2c58aed1bfa316467282bb009600ac1e68101002a139c2e9400d800e00040048863002e0044007800b0122003200bc0050ee20bcc4dd84e0802300144db8018801f00040048863000e0364196803505e6002c1df800f00561bb2007c0d7100212fc2048857055e360c07a8aed15de30dc6728a9d129e070445b85b71de62a3c00783351cd6006c4b1400f86e20db400b83188013001c004800d80560482004c0070016002420a82f3055e00344d6802b003a013c576801100ae128c029400d800a001c17989bb007d002600382f3083d001e0038025000a001c19c800110a2002443181691cae)) (q (ReplayFast.packedGroup 3 0xfc2001c00100da003401e801300e601ba000c0330046000c5b18c81000200bc0154001801e00cc0018b6319020194000803f004600a42518076800700240058007048e000c03988ac8017003c0038017002a002c01c4015802e0404018806715da37f403a8c3715d608846728007000a04040198963001e1bbc0e08f6b04360aec1dd8015006a009a00bc00f000e017401880330012008c00c82dd00e601ac5768aeb1bfa339467080050dde25344a78921116a012436c802500c200d402b8adb002e011c0218bcf029e13c40268c3c8093002401e804b00f2184200ec05305ed000601880008023015402c805d0036) (ReplayFast.packedGroup 2 0x7000a00b4000801f00ba210a000c00700020044000804500da016402a805d0036002402880d1004204c2000c0070002000c004803704ca012c0ce800d00b6002a006c265006e00f40cf801d00c5002e03d803b02620344067801b0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700286 : (runProg 6 (evenMask 217) (s700286,get4 s700286 0) p700286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  intro h40 h94 h109 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u104 := (R u40 Z2030 40)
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
  have good : Claims4 f s700286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2646,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z567,Z3335,Z567,Z567⟩,⟨Z1206,Z3907,Z1206,Z1206⟩,Z1842⟩,⟨⟨Z159,Z2822,Z159,Z159⟩,⟨Z742,Z3465,Z742,Z742⟩,(R u25 Z1343 25),(R u40 Z2032 40)⟩,⟨⟨Z267,Z3061,Z267,Z267⟩,⟨Z883,Z3641,Z883,Z883⟩,(R u94 (R u89 Z1478 89) 94),Z2266⟩,⟨⟨Z352,Z3260,Z352,Z352⟩,⟨(R Z1040 u116 116),Z3794,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1603,(R u40 Z2437 40)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2719 113),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z612,Z3372,Z612,Z612⟩,Z1230,Z1900⟩,⟨⟨Z182,(R u40 Z2856 40),Z182,Z182⟩,⟨Z773,Z3514,Z773,Z773⟩,Z1392,(R u40 Z2048 40)⟩,⟨⟨Z289,Z3105,Z289,Z289⟩,⟨Z924,Z3689,Z924,Z924⟩,(R u94 Z1541 94),(R u109 Z2326 109)⟩,⟨⟨Z393,Z3276,Z393,Z393⟩,⟨Z1078,Z3842,Z1078,Z1078⟩,(R u94 Z1646 94),(R Z2487 u104 104)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2750,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u109 Z648 109),Z3412,(R u109 Z648 109),(R u109 Z648 109)⟩,Z1246,Z1949⟩,⟨⟨(R u1 Z207 1),Z2964,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z789,Z3542,Z789,Z789⟩,Z1413,Z2143⟩,⟨⟨Z307,Z3164,Z307,Z307⟩,⟨Z954,Z3724,Z954,Z954⟩,Z1558,(R u109 Z2359 109)⟩,⟨⟨Z477,Z3299,Z477,Z477⟩,⟨(R u94 Z1126 94),Z3862,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R Z1737 u33 33),Z2548⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2796,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z705 94),Z3439,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u25 Z1291 25),Z1995⟩,⟨⟨Z247,Z3009,Z247,Z247⟩,⟨Z812,Z3579,Z812,Z812⟩,Z1439,Z2231⟩,⟨⟨Z331,Z3223,Z331,Z331⟩,⟨Z997,Z3763,Z997,Z997⟩,Z1584,Z2400⟩,⟨⟨Z519,Z3317,Z519,Z519⟩,⟨Z1177,Z3879,Z1177,Z1177⟩,(R Z1789 u33 33),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z574,Z3340,Z574,Z574⟩,⟨Z1210,Z3911,Z1210,Z1210⟩,Z1859⟩,⟨⟨Z164,Z2829,Z164,Z164⟩,⟨Z748,Z3491,Z748,Z748⟩,(R u25 Z1357 25),(R u40 Z2036 40)⟩,⟨⟨Z272,Z3075,Z272,Z272⟩,⟨Z897,Z3649,Z897,Z897⟩,(R u89 Z1485 89),(R (R Z2272 u106 106) u107 107)⟩,⟨⟨(R u40 Z357 40),Z3264,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1045,Z3813,Z1045,Z1045⟩,(R Z1627 u30 30),Z2462⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2731 u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z616,Z3378,Z616,Z616⟩,Z1234,(R u109 Z1911 109)⟩,⟨⟨Z186,(R (R (R Z2889 u104 104) u116 116) u118 118),Z186,Z186⟩,⟨Z777,Z3522,Z777,Z777⟩,Z1401,(R u40 Z2055 40)⟩,⟨⟨Z293,(R (R Z3130 u45 45) u57 57),Z293,Z293⟩,⟨Z929,Z3694,Z929,Z929⟩,(R u94 Z1545 94),Z2342⟩,⟨⟨(R Z402 u104 104),Z3280,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1095,Z3848,Z1095,Z1095⟩,Z1657,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2754,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u109 Z660 109),Z3418,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1251,Z1968⟩,⟨⟨Z218,(R Z2971 u57 57),Z218,Z218⟩,⟨Z793,Z3555,Z793,Z793⟩,Z1427,(R u41 Z2174 41)⟩,⟨⟨Z314,(R Z3180 u30 30),Z314,Z314⟩,⟨Z967,Z3742,Z967,Z967⟩,Z1562,Z2369⟩,⟨⟨(R Z481 u9 9),Z3303,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u94 Z1138 94),Z3866,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z1757,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨Z147,Z2804,Z147,Z147⟩,⟨(R u94 Z713 94),Z3446,(R u94 Z713 94),(R u94 Z713 94)⟩,(R Z1314 u30 30),Z2017⟩,⟨⟨Z255,Z3019,Z255,Z255⟩,⟨Z816,Z3613,Z816,Z816⟩,Z1443,Z2235⟩,⟨⟨Z335,Z3228,Z335,Z335⟩,⟨Z1009,Z3769,Z1009,Z1009⟩,Z1588,(R Z2408 u45 45)⟩,⟨⟨Z529,Z3321,Z529,Z529⟩,⟨Z1187,Z3883,Z1187,Z1187⟩,Z1801,(R Z2626 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2687 49),Z35,Z35⟩,⟨Z587,Z3347,Z587,Z587⟩,Z1214,(R (R Z1869 u104 104) u116 116)⟩,⟨⟨Z174,Z2833,Z174,Z174⟩,⟨Z758,Z3500,Z758,Z758⟩,(R u89 Z1370 89),(R u40 Z2040 40)⟩,⟨⟨Z281,Z3090,Z281,Z281⟩,⟨Z902,Z3661,Z902,Z902⟩,(R u94 Z1530 94),(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z374,Z3268,Z374,Z374⟩,⟨Z1057,Z3824,Z1057,Z1057⟩,Z1631,Z2473⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z621,Z3388,Z621,Z621⟩,Z1238,(R u40 Z1926 40)⟩,⟨⟨Z191,Z2946,Z191,Z191⟩,⟨Z781,Z3530,Z781,Z781⟩,Z1405,(R u41 Z2118 41)⟩,⟨⟨Z298,Z3135,Z298,Z298⟩,⟨Z936,Z3703,Z936,Z936⟩,(R u94 Z1549 94),Z2346⟩,⟨⟨Z459,Z3284,Z459,Z459⟩,⟨Z1111,Z3853,Z1111,Z1111⟩,Z1726,(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2787,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z689,Z3427,Z689,Z689⟩,(R u25 Z1261 25),(R (R Z1974 u104 104) u118 118)⟩,⟨⟨(R u65 Z227 65),(R (R Z2995 u106 106) u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z797,Z3561,Z797,Z797⟩,Z1431,(R u41 Z2184 41)⟩,⟨⟨Z318,(R u94 Z3188 94),Z318,Z318⟩,⟨(R Z984 u81 81),Z3753,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1569,Z2382⟩,⟨⟨Z497,Z3307,Z497,Z497⟩,⟨Z1161,Z3870,Z1161,Z1161⟩,Z1770,(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z151,Z2808,Z151,Z151⟩,⟨Z724,Z3452,Z724,Z724⟩,(R u89 Z1318 89),Z2022⟩,⟨⟨Z259,Z3032,Z259,Z259⟩,⟨Z820,Z3617,Z820,Z820⟩,Z1447,Z2239⟩,⟨⟨Z342,Z3235,Z342,Z342⟩,⟨Z1014,Z3776,Z1014,Z1014⟩,Z1595,Z2416⟩,⟨⟨(R Z538 u9 9),Z3325,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1198,Z3893,Z1198,Z1198⟩,(R u40 Z1823 40),Z2637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2699 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z595,Z3355,Z595,Z595⟩,Z1219,(R (R Z1893 u33 33) u45 45)⟩,⟨⟨Z178,(R u40 Z2843 40),Z178,Z178⟩,⟨Z768,Z3508,Z768,Z768⟩,(R u89 Z1380 89),(R u40 Z2044 40)⟩,⟨⟨Z285,(R Z3100 u116 116),Z285,Z285⟩,⟨(R Z908 u17 17),Z3668,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u94 Z1537 94),(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z385,Z3272,Z385,Z385⟩,⟨Z1070,Z3829,Z1070,Z1070⟩,Z1641,(R Z2482 u104 104)⟩⟩,⟨⟨⟨Z88,Z2746,Z88,Z88⟩,⟨(R (R Z640 u9 9) u45 45),Z3394,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,Z1242,(R u40 Z1938 40)⟩,⟨⟨(R u1 Z200 1),Z2960,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z785,Z3536,Z785,Z785⟩,Z1409,(R u41 Z2123 41)⟩,⟨⟨Z303,(R u109 Z3147 109),Z303,Z303⟩,⟨Z944,Z3710,Z944,Z944⟩,Z1553,(R Z2351 u45 45)⟩,⟨⟨Z473,Z3295,Z473,Z473⟩,⟨Z1118,Z3858,Z1118,Z1118⟩,(R Z1733 u33 33),(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2792,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z695 u30 30),Z3433,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u89 Z1277 89),(R u40 Z1984 40)⟩,⟨⟨(R u65 Z237 65),Z3004,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z808,Z3568,Z808,Z808⟩,Z1435,Z2223⟩,⟨⟨Z323,Z3211,Z323,Z323⟩,⟨Z989,Z3759,Z989,Z989⟩,Z1573,Z2390⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3312,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,⟨Z1170,Z3874,Z1170,Z1170⟩,Z1784,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z155,Z2818,Z155,Z155⟩,⟨Z737,Z3460,Z737,Z737⟩,(R u89 Z1323 89),(R Z2027 u104 104)⟩,⟨⟨Z263,Z3052,Z263,Z263⟩,⟨Z824,Z3632,Z824,Z824⟩,(R u25 Z1465 25),Z2243⟩,⟨⟨Z346,Z3247,Z346,Z346⟩,⟨Z1032,Z3784,Z1032,Z1032⟩,Z1599,(R u109 Z2423 109)⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3330,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,⟨Z1202,Z3901,Z1202,Z1202⟩,Z1834,Z2642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z568,Z3336,Z568,Z568⟩,⟨Z1207,Z3908,Z1207,Z1207⟩,Z1846⟩,⟨⟨Z160,Z2823,Z160,Z160⟩,⟨Z745,Z3467,Z745,Z745⟩,(R u25 Z1345 25),(R u40 Z2033 40)⟩,⟨⟨Z268,Z3066,Z268,Z268⟩,⟨Z894,Z3644,Z894,Z894⟩,(R u94 (R u89 Z1479 89) 94),Z2267⟩,⟨⟨Z353,Z3261,Z353,Z353⟩,⟨(R Z1041 u116 116),Z3799,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1604,(R u40 Z2440 40)⟩⟩,⟨⟨⟨Z61,(R u113 Z2720 113),Z61,Z61⟩,⟨Z613,Z3373,Z613,Z613⟩,Z1231,Z1901⟩,⟨⟨Z183,Z2862,Z183,Z183⟩,⟨Z774,Z3515,Z774,Z774⟩,Z1394,(R u40 Z2049 40)⟩,⟨⟨Z290,Z3107,Z290,Z290⟩,⟨Z925,Z3690,Z925,Z925⟩,(R u94 Z1542 94),Z2329⟩,⟨⟨Z396,Z3277,Z396,Z396⟩,⟨(R Z1090 u81 81),Z3843,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R u94 Z1647 94),(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2751,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u109 Z653 109),Z3413,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1247,Z1955⟩,⟨⟨(R u1 Z211 1),Z2965,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z790,Z3543,Z790,Z790⟩,Z1414,(R u41 Z2171 41)⟩,⟨⟨Z308,Z3166,Z308,Z308⟩,⟨Z955,Z3725,Z955,Z955⟩,Z1559,(R u109 Z2363 109)⟩,⟨⟨Z478,Z3300,Z478,Z478⟩,⟨Z1127,Z3863,Z1127,Z1127⟩,Z1750,(R u113 Z2556 113)⟩⟩,⟨⟨⟨Z139,Z2797,Z139,Z139⟩,⟨(R u94 Z707 94),Z3441,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u25 Z1296 25),Z2003⟩,⟨⟨Z249,Z3016,Z249,Z249⟩,⟨Z813,Z3589,Z813,Z813⟩,Z1440,Z2232⟩,⟨⟨Z332,Z3224,Z332,Z332⟩,⟨Z998,Z3764,Z998,Z998⟩,Z1585,Z2401⟩,⟨⟨Z520,Z3318,Z520,Z520⟩,⟨Z1182,Z3880,Z1182,Z1182⟩,(R Z1791 u33 33),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2652,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z580,Z3341,Z580,Z580⟩,⟨Z1211,Z3914,Z1211,Z1211⟩,(R (R Z1865 u104 104) u116 116)⟩,⟨⟨Z165,Z2830,Z165,Z165⟩,⟨Z749,Z3493,Z749,Z749⟩,Z1366,(R u40 Z2037 40)⟩,⟨⟨Z275,Z3077,Z275,Z275⟩,⟨Z898,Z3651,Z898,Z898⟩,(R u89 Z1490 89),(R (R Z2273 u106 106) u107 107)⟩,⟨⟨(R u40 Z360 40),Z3265,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1046,Z3816,Z1046,Z1046⟩,(R Z1628 u30 30),Z2467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2736,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z617,Z3380,Z617,Z617⟩,Z1235,(R u109 Z1912 109)⟩,⟨⟨Z187,(R (R Z2890 u104 104) u118 118),Z187,Z187⟩,⟨Z778,Z3524,Z778,Z778⟩,Z1402,(R u40 Z2056 40)⟩,⟨⟨Z294,(R (R Z3131 u45 45) u57 57),Z294,Z294⟩,⟨(R Z930 u81 81),Z3697,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u94 Z1546 94),Z2343⟩,⟨⟨(R Z403 u104 104),Z3281,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1101,Z3849,Z1101,Z1101⟩,Z1712,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2755,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z671,Z3420,Z671,Z671⟩,Z1253,(R (R Z1971 u104 104) u118 118)⟩,⟨⟨(R u65 Z221 65),Z2983,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z794,Z3557,Z794,Z794⟩,Z1428,(R u41 Z2181 41)⟩,⟨⟨Z315,(R Z3181 u30 30),Z315,Z315⟩,⟨Z968,Z3745,Z968,Z968⟩,Z1563,Z2370⟩,⟨⟨(R Z483 u9 9),Z3304,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1144 u118 118),Z3867,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R (R Z1762 u97 97) u106 106),Z2575⟩⟩,⟨⟨⟨Z148,Z2805,Z148,Z148⟩,⟨(R u94 Z714 94),Z3447,(R u94 Z714 94),(R u94 Z714 94)⟩,(R u94 (R u89 Z1315 89) 94),Z2019⟩,⟨⟨Z256,(R Z3023 u57 57),Z256,Z256⟩,⟨Z817,Z3614,Z817,Z817⟩,Z1444,Z2236⟩,⟨⟨Z336,Z3232,Z336,Z336⟩,⟨Z1010,Z3771,Z1010,Z1010⟩,Z1589,(R u109 Z2410 109)⟩,⟨⟨Z530,Z3322,Z530,Z530⟩,⟨Z1195,Z3884,Z1195,Z1195⟩,(R (R Z1815 u97 97) u107 107),Z2633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2688 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z588,Z3351,Z588,Z588⟩,Z1215,(R (R Z1870 u104 104) u116 116)⟩,⟨⟨Z175,Z2835,Z175,Z175⟩,⟨Z760,Z3503,Z760,Z760⟩,(R u89 Z1371 89),(R u40 Z2041 40)⟩,⟨⟨Z282,Z3094,Z282,Z282⟩,⟨Z903,Z3663,Z903,Z903⟩,(R u94 Z1534 94),(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z381,Z3269,Z381,Z381⟩,⟨Z1058,Z3826,Z1058,Z1058⟩,(R Z1632 u30 30),Z2474⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2743,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z626,Z3390,Z626,Z626⟩,Z1239,(R u40 Z1935 40)⟩,⟨⟨Z194,Z2957,Z194,Z194⟩,⟨Z782,Z3531,Z782,Z782⟩,Z1406,(R u41 Z2119 41)⟩,⟨⟨Z299,(R u109 Z3139 109),Z299,Z299⟩,⟨Z941,Z3704,Z941,Z941⟩,(R u94 Z1550 94),Z2347⟩,⟨⟨Z470,Z3291,Z470,Z470⟩,⟨Z1114,Z3854,Z1114,Z1114⟩,Z1727,(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2789,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z692 u30 30),Z3428,(R Z692 u30 30),(R Z692 u30 30)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R Z1976 u104 104) u118 118)⟩,⟨⟨(R u65 Z231 65),(R (R Z2996 u106 106) u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z804,Z3563,Z804,Z804⟩,Z1432,(R u41 Z2185 41)⟩,⟨⟨Z319,(R u94 Z3191 94),Z319,Z319⟩,⟨(R Z985 u81 81),Z3755,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1570,Z2387⟩,⟨⟨Z499,Z3308,Z499,Z499⟩,⟨Z1164,Z3871,Z1164,Z1164⟩,Z1771,(R u49 Z2579 49)⟩⟩,⟨⟨⟨Z152,Z2815,Z152,Z152⟩,⟨Z728,Z3454,Z728,Z728⟩,(R u94 (R u89 Z1319 89) 94),(R Z2024 u104 104)⟩,⟨⟨Z260,Z3043,Z260,Z260⟩,⟨Z821,Z3618,Z821,Z821⟩,(R u25 Z1459 25),Z2240⟩,⟨⟨Z343,Z3236,Z343,Z343⟩,⟨Z1015,Z3778,Z1015,Z1015⟩,Z1596,Z2417⟩,⟨⟨Z543,Z3326,Z543,Z543⟩,⟨Z1199,Z3896,Z1199,Z1199⟩,(R u40 Z1825 40),Z2638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2700 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z600,Z3359,Z600,Z600⟩,Z1221,(R (R Z1896 u33 33) u45 45)⟩,⟨⟨Z179,(R u40 Z2846 40),Z179,Z179⟩,⟨Z769,Z3509,Z769,Z769⟩,(R u89 Z1381 89),(R u40 Z2045 40)⟩,⟨⟨Z286,(R Z3102 u116 116),Z286,Z286⟩,⟨Z920,Z3670,Z920,Z920⟩,(R u94 Z1538 94),(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z387,Z3273,Z387,Z387⟩,⟨Z1071,Z3830,Z1071,Z1071⟩,Z1642,(R Z2483 u104 104)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2747,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z643 u9 9) u45 45),Z3395,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,Z1243,(R u40 Z1939 40)⟩,⟨⟨(R u1 Z201 1),Z2961,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z786,Z3538,Z786,Z786⟩,Z1410,(R u41 Z2124 41)⟩,⟨⟨Z304,(R Z3153 u121 121),Z304,Z304⟩,⟨Z945,Z3713,Z945,Z945⟩,Z1555,(R Z2354 u45 45)⟩,⟨⟨Z474,Z3296,Z474,Z474⟩,⟨(R Z1119 u30 30),Z3859,(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R Z1734 u33 33),(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z697 u30 30),Z3434,(R Z697 u30 30),(R Z697 u30 30)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u40 Z1985 40)⟩,⟨⟨(R u65 Z238 65),Z3005,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z809,Z3570,Z809,Z809⟩,Z1436,Z2228⟩,⟨⟨Z328,Z3219,Z328,Z328⟩,⟨Z991,Z3760,Z991,Z991⟩,Z1581,Z2391⟩,⟨⟨Z512,Z3313,Z512,Z512⟩,⟨Z1171,Z3875,Z1171,Z1171⟩,(R Z1786 u33 33),Z2600⟩⟩,⟨⟨⟨Z156,Z2819,Z156,Z156⟩,⟨Z738,Z3462,Z738,Z738⟩,(R u89 Z1324 89),(R Z2028 u104 104)⟩,⟨⟨Z264,Z3054,Z264,Z264⟩,⟨Z826,Z3635,Z826,Z826⟩,(R u25 Z1466 25),Z2244⟩,⟨⟨Z347,Z3248,Z347,Z347⟩,⟨(R Z1037 u116 116),Z3787,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1600,(R u109 Z2424 109)⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3331,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,⟨Z1203,Z3902,Z1203,Z1203⟩,(R u40 Z1835 40),Z2643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2648,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z569,Z3337,Z569,Z569⟩,⟨Z1208,Z3909,Z1208,Z1208⟩,Z1848⟩,⟨⟨Z161,Z2827,Z161,Z161⟩,⟨Z746,Z3488,Z746,Z746⟩,(R u25 Z1355 25),(R u40 Z2034 40)⟩,⟨⟨Z269,Z3073,Z269,Z269⟩,⟨Z895,Z3645,Z895,Z895⟩,(R u94 (R u89 Z1480 89) 94),Z2268⟩,⟨⟨Z354,Z3262,Z354,Z354⟩,⟨Z1042,Z3803,Z1042,Z1042⟩,Z1605,(R u40 Z2446 40)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2725 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z614,Z3375,Z614,Z614⟩,Z1232,(R u109 Z1905 109)⟩,⟨⟨Z184,Z2875,Z184,Z184⟩,⟨Z775,Z3519,Z775,Z775⟩,Z1399,(R u40 Z2050 40)⟩,⟨⟨Z291,Z3109,Z291,Z291⟩,⟨Z927,Z3691,Z927,Z927⟩,(R u94 Z1543 94),Z2340⟩,⟨⟨Z400,Z3278,Z400,Z400⟩,⟨(R Z1093 u81 81),Z3845,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u94 Z1648 94),(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2752,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z658,Z3415,Z658,Z658⟩,Z1248,Z1957⟩,⟨⟨(R u1 Z212 1),Z2966,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z791,Z3546,Z791,Z791⟩,Z1425,(R u41 Z2172 41)⟩,⟨⟨Z309,Z3175,Z309,Z309⟩,⟨(R Z960 u17 17),Z3726,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1560,(R u109 Z2364 109)⟩,⟨⟨Z479,Z3301,Z479,Z479⟩,⟨(R u94 Z1129 94),Z3864,(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z1751,(R u113 Z2557 113)⟩⟩,⟨⟨⟨Z141,Z2802,Z141,Z141⟩,⟨(R u94 Z709 94),Z3443,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u25 Z1297 25),Z2015⟩,⟨⟨Z250,Z3017,Z250,Z250⟩,⟨Z814,Z3591,Z814,Z814⟩,Z1441,Z2233⟩,⟨⟨Z333,Z3225,Z333,Z333⟩,⟨Z999,Z3765,Z999,Z999⟩,Z1586,Z2402⟩,⟨⟨Z521,Z3319,Z521,Z521⟩,⟨Z1183,Z3881,Z1183,Z1183⟩,Z1797,(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2681,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z581,Z3343,Z581,Z581⟩,⟨Z1212,Z3915,Z1212,Z1212⟩,(R (R Z1867 u104 104) u116 116)⟩,⟨⟨Z172,Z2831,Z172,Z172⟩,⟨Z756,Z3495,Z756,Z756⟩,(R u89 Z1368 89),(R u40 Z2038 40)⟩,⟨⟨Z276,Z3078,Z276,Z276⟩,⟨Z899,Z3654,Z899,Z899⟩,(R u94 Z1528 94),(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨(R u40 Z366 40),Z3266,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1051,Z3822,Z1051,Z1051⟩,(R Z1629 u30 30),Z2468⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z618,Z3385,Z618,Z618⟩,Z1236,Z1913⟩,⟨⟨Z188,(R (R Z2891 u104 104) u116 116),Z188,Z188⟩,⟨Z779,Z3525,Z779,Z779⟩,Z1403,(R u41 Z2085 41)⟩,⟨⟨Z296,Z3133,Z296,Z296⟩,⟨(R Z933 u81 81),Z3699,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u94 Z1547 94),Z2344⟩,⟨⟨(R Z404 u104 104),Z3282,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1102,Z3850,Z1102,Z1102⟩,Z1724,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z113,Z2757,Z113,Z113⟩,⟨Z676,Z3424,Z676,Z676⟩,(R u25 Z1256 25),(R Z1972 u104 104)⟩,⟨⟨(R u65 Z225 65),Z2985,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z795,Z3559,Z795,Z795⟩,Z1429,(R u41 Z2182 41)⟩,⟨⟨Z316,(R Z3182 u30 30),Z316,Z316⟩,⟨Z969,Z3746,Z969,Z969⟩,Z1567,Z2371⟩,⟨⟨(R Z484 u9 9),Z3305,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1148,Z3868,Z1148,Z1148⟩,(R (R Z1763 u97 97) u106 106),(R u49 Z2576 49)⟩⟩,⟨⟨⟨Z149,Z2806,Z149,Z149⟩,⟨(R u94 Z716 94),Z3449,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u89 Z1316 89),Z2020⟩,⟨⟨Z257,(R Z3025 u57 57),Z257,Z257⟩,⟨Z818,Z3615,Z818,Z818⟩,Z1445,Z2237⟩,⟨⟨Z340,Z3233,Z340,Z340⟩,⟨Z1011,Z3773,Z1011,Z1011⟩,Z1593,(R u109 Z2411 109)⟩,⟨⟨Z531,Z3323,Z531,Z531⟩,⟨Z1196,Z3885,Z1196,Z1196⟩,(R (R Z1817 u97 97) u107 107),Z2635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2692 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z590,Z3352,Z590,Z590⟩,Z1216,Z1871⟩,⟨⟨Z176,Z2839,Z176,Z176⟩,⟨Z761,Z3505,Z761,Z761⟩,(R u89 Z1378 89),(R u40 Z2042 40)⟩,⟨⟨Z283,Z3097,Z283,Z283⟩,⟨(R Z906 u17 17),Z3665,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u94 Z1535 94),(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z382,Z3270,Z382,Z382⟩,⟨(R Z1067 u17 17),Z3827,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R u94 Z1636 94),Z2477⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2744,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z632,Z3392,Z632,Z632⟩,Z1240,(R u40 Z1936 40)⟩,⟨⟨(R u1 Z195 1),Z2958,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z783,Z3533,Z783,Z783⟩,Z1407,(R u41 Z2120 41)⟩,⟨⟨Z300,(R u109 Z3141 109),Z300,Z300⟩,⟨Z942,Z3706,Z942,Z942⟩,(R u94 Z1551 94),Z2348⟩,⟨⟨Z471,Z3292,Z471,Z471⟩,⟨(R Z1116 u30 30),Z3855,(R Z1116 u30 30),(R Z1116 u30 30)⟩,Z1731,(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2790,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z693,Z3430,Z693,Z693⟩,(R u89 Z1272 89),Z1977⟩,⟨⟨(R u65 Z232 65),(R (R Z2997 u106 106) u121 121),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z805,Z3564,Z805,Z805⟩,Z1433,(R u41 Z2186 41)⟩,⟨⟨Z320,(R u94 Z3200 94),Z320,Z320⟩,⟨(R Z986 u81 81),Z3756,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1571,Z2388⟩,⟨⟨(R (R Z508 u73 73) u106 106),Z3309,(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,⟨Z1166,Z3872,Z1166,Z1166⟩,Z1773,(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z153,Z2816,Z153,Z153⟩,⟨Z735,Z3455,Z735,Z735⟩,(R u94 (R u89 Z1320 89) 94),(R Z2025 u104 104)⟩,⟨⟨Z261,(R (R Z3049 u107 107) u121 121),Z261,Z261⟩,⟨Z822,Z3619,Z822,Z822⟩,(R u25 Z1460 25),Z2241⟩,⟨⟨Z344,Z3245,Z344,Z344⟩,⟨Z1017,Z3780,Z1017,Z1017⟩,Z1597,Z2418⟩,⟨⟨Z544,Z3327,Z544,Z544⟩,⟨Z1200,Z3897,Z1200,Z1200⟩,Z1827,Z2639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2705,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z607,Z3363,Z607,Z607⟩,Z1224,(R (R Z1897 u33 33) u45 45)⟩,⟨⟨Z180,(R u40 Z2850 40),Z180,Z180⟩,⟨Z771,Z3510,Z771,Z771⟩,(R u89 Z1382 89),(R u40 Z2046 40)⟩,⟨⟨Z287,(R Z3103 u116 116),Z287,Z287⟩,⟨Z921,Z3672,Z921,Z921⟩,(R u94 Z1539 94),(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z390,Z3274,Z390,Z390⟩,⟨Z1072,Z3831,Z1072,Z1072⟩,(R u94 Z1644 94),(R Z2485 u104 104)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2748,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z644 u9 9) u45 45),Z3397,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,Z1244,(R u40 Z1940 40)⟩,⟨⟨(R u1 Z205 1),Z2962,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z787,Z3539,Z787,Z787⟩,Z1411,(R u41 Z2125 41)⟩,⟨⟨Z305,Z3158,Z305,Z305⟩,⟨Z946,Z3716,Z946,Z946⟩,Z1556,(R u109 Z2357 109)⟩,⟨⟨Z475,Z3297,Z475,Z475⟩,⟨(R Z1121 u30 30),Z3860,(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R Z1735 u33 33),(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z702,Z3436,Z702,Z702⟩,Z1288,(R u40 Z1986 40)⟩,⟨⟨(R u65 Z239 65),Z3006,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z810,Z3572,Z810,Z810⟩,Z1437,Z2229⟩,⟨⟨Z329,Z3220,Z329,Z329⟩,⟨Z992,Z3761,Z992,Z992⟩,Z1582,Z2392⟩,⟨⟨Z517,Z3314,Z517,Z517⟩,⟨Z1172,Z3876,Z1172,Z1172⟩,(R Z1787 u33 33),(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z157,Z2820,Z157,Z157⟩,⟨Z739,Z3463,Z739,Z739⟩,Z1341,Z2029⟩,⟨⟨Z265,Z3055,Z265,Z265⟩,⟨Z827,Z3637,Z827,Z827⟩,(R Z1471 u30 30),Z2245⟩,⟨⟨Z350,Z3258,Z350,Z350⟩,⟨(R Z1038 u116 116),Z3792,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1601,Z2428⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3332,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,⟨Z1204,Z3903,Z1204,Z1204⟩,(R u40 Z1836 40),Z2644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2649,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z573,Z3339,Z573,Z573⟩,⟨Z1209,Z3910,Z1209,Z1209⟩,Z1853⟩,⟨⟨Z163,Z2828,Z163,Z163⟩,⟨Z747,Z3489,Z747,Z747⟩,(R u25 Z1356 25),(R u40 Z2035 40)⟩,⟨⟨Z270,Z3074,Z270,Z270⟩,⟨Z896,Z3647,Z896,Z896⟩,(R u89 Z1484 89),Z2269⟩,⟨⟨Z356,Z3263,Z356,Z356⟩,⟨Z1044,Z3806,Z1044,Z1044⟩,Z1606,Z2458⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2726 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z615,Z3376,Z615,Z615⟩,Z1233,(R u109 Z1906 109)⟩,⟨⟨Z185,(R (R (R Z2887 u104 104) u116 116) u118 118),Z185,Z185⟩,⟨Z776,Z3521,Z776,Z776⟩,Z1400,(R u40 Z2051 40)⟩,⟨⟨Z292,Z3114,Z292,Z292⟩,⟨Z928,Z3692,Z928,Z928⟩,(R u94 Z1544 94),Z2341⟩,⟨⟨(R Z401 u104 104),Z3279,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1094 u81 81),Z3847,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1649,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2753,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u109 Z659 109),Z3417,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1249,Z1959⟩,⟨⟨(R u1 Z213 1),(R Z2970 u57 57),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z792,Z3553,Z792,Z792⟩,Z1426,(R u41 Z2173 41)⟩,⟨⟨Z310,Z3179,Z310,Z310⟩,⟨(R Z962 u17 17),Z3730,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1561,(R u109 Z2365 109)⟩,⟨⟨(R Z480 u9 9),Z3302,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u94 Z1135 94),Z3865,(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z1754,(R u113 Z2558 113)⟩⟩,⟨⟨⟨Z146,Z2803,Z146,Z146⟩,⟨(R u94 Z711 94),Z3445,(R u94 Z711 94),(R u94 Z711 94)⟩,(R u25 Z1298 25),Z2016⟩,⟨⟨Z251,Z3018,Z251,Z251⟩,⟨Z815,Z3595,Z815,Z815⟩,Z1442,Z2234⟩,⟨⟨Z334,Z3227,Z334,Z334⟩,⟨Z1005,Z3767,Z1005,Z1005⟩,Z1587,(R Z2403 u45 45)⟩,⟨⟨Z522,Z3320,Z522,Z522⟩,⟨Z1186,Z3882,Z1186,Z1186⟩,Z1798,(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2686 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z586,Z3345,Z586,Z586⟩,⟨Z1213,Z3916,Z1213,Z1213⟩,(R Z1868 u116 116)⟩,⟨⟨Z173,Z2832,Z173,Z173⟩,⟨Z757,Z3496,Z757,Z757⟩,(R u89 Z1369 89),(R u40 Z2039 40)⟩,⟨⟨Z277,Z3081,Z277,Z277⟩,⟨Z901,Z3656,Z901,Z901⟩,(R u94 Z1529 94),(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨(R u40 Z369 40),Z3267,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1056,Z3823,Z1056,Z1056⟩,(R Z1630 u30 30),Z2471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z620,Z3386,Z620,Z620⟩,Z1237,Z1924⟩,⟨⟨Z189,(R (R (R Z2892 u104 104) u116 116) u118 118),Z189,Z189⟩,⟨Z780,Z3528,Z780,Z780⟩,Z1404,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z297,(R u109 Z3134 109),Z297,Z297⟩,⟨(R Z934 u81 81),Z3701,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u94 Z1548 94),Z2345⟩,⟨⟨(R Z405 u104 104),Z3283,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1105,Z3852,Z1105,Z1105⟩,Z1725,Z2522⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z678,Z3425,Z678,Z678⟩,(R u25 Z1257 25),(R (R Z1973 u104 104) u118 118)⟩,⟨⟨(R u65 Z226 65),Z2990,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z796,Z3560,Z796,Z796⟩,Z1430,(R u41 Z2183 41)⟩,⟨⟨Z317,(R Z3184 u30 30),Z317,Z317⟩,⟨Z970,Z3752,Z970,Z970⟩,Z1568,Z2375⟩,⟨⟨Z496,Z3306,Z496,Z496⟩,⟨Z1160,Z3869,Z1160,Z1160⟩,Z1765,(R u49 Z2577 49)⟩⟩,⟨⟨⟨Z150,Z2807,Z150,Z150⟩,⟨Z719,Z3451,Z719,Z719⟩,(R u89 Z1317 89),Z2021⟩,⟨⟨Z258,Z3030,Z258,Z258⟩,⟨Z819,Z3616,Z819,Z819⟩,Z1446,Z2238⟩,⟨⟨Z341,Z3234,Z341,Z341⟩,⟨Z1012,Z3774,Z1012,Z1012⟩,Z1594,(R u109 Z2412 109)⟩,⟨⟨(R Z536 u9 9),Z3324,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1197,Z3886,Z1197,Z1197⟩,Z1818,Z2636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2694 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z591,Z3353,Z591,Z591⟩,Z1218,(R (R Z1892 u33 33) u45 45)⟩,⟨⟨Z177,Z2840,Z177,Z177⟩,⟨Z767,Z3506,Z767,Z767⟩,(R u89 Z1379 89),(R u40 Z2043 40)⟩,⟨⟨Z284,(R Z3099 u116 116),Z284,Z284⟩,⟨(R Z907 u17 17),Z3666,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u94 Z1536 94),(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z384,Z3271,Z384,Z384⟩,⟨(R Z1068 u17 17),Z3828,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1640,Z2480⟩⟩,⟨⟨⟨Z87,Z2745,Z87,Z87⟩,⟨(R Z639 u9 9),Z3393,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1241,(R u40 Z1937 40)⟩,⟨⟨(R u1 Z199 1),Z2959,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z784,Z3534,Z784,Z784⟩,Z1408,(R u41 Z2121 41)⟩,⟨⟨Z302,(R u109 Z3145 109),Z302,Z302⟩,⟨Z943,Z3708,Z943,Z943⟩,(R u94 Z1552 94),Z2349⟩,⟨⟨Z472,Z3293,Z472,Z472⟩,⟨(R Z1117 u30 30),Z3856,(R Z1117 u30 30),(R Z1117 u30 30)⟩,Z1732,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2791,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z694 u30 30),Z3432,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u89 Z1273 89),(R u40 Z1982 40)⟩,⟨⟨(R u65 Z233 65),Z2999,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z807,Z3566,Z807,Z807⟩,Z1434,Z2195⟩,⟨⟨Z322,(R Z3205 u118 118),Z322,Z322⟩,⟨(R Z988 u81 81),Z3758,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1572,Z2389⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3310,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,⟨Z1169,Z3873,Z1169,Z1169⟩,Z1774,(R u49 Z2590 49)⟩⟩,⟨⟨⟨Z154,Z2817,Z154,Z154⟩,⟨Z736,Z3456,Z736,Z736⟩,(R u94 (R u89 Z1321 89) 94),(R Z2026 u104 104)⟩,⟨⟨Z262,(R (R Z3051 u107 107) u121 121),Z262,Z262⟩,⟨Z823,Z3620,Z823,Z823⟩,(R u25 Z1464 25),Z2242⟩,⟨⟨Z345,Z3246,Z345,Z345⟩,⟨Z1018,Z3783,Z1018,Z1018⟩,Z1598,(R u109 Z2422 109)⟩,⟨⟨Z546,Z3328,Z546,Z546⟩,⟨Z1201,Z3898,Z1201,Z1201⟩,Z1828,Z2641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u113 Z2718 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z610,Z3368,Z610,Z610⟩,Z1228,(R u109 Z1899 109)⟩,⟨⟨Z181,(R u40 Z2852 40),Z181,Z181⟩,⟨Z772,Z3512,Z772,Z772⟩,(R u89 Z1383 89),(R u40 Z2047 40)⟩,⟨⟨Z288,(R Z3104 u116 116),Z288,Z288⟩,⟨Z922,Z3680,Z922,Z922⟩,(R u94 Z1540 94),(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z391,Z3275,Z391,Z391⟩,⟨Z1076,Z3832,Z1076,Z1076⟩,(R u94 Z1645 94),(R Z2486 u104 104)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2749,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z646,Z3399,Z646,Z646⟩,Z1245,Z1943⟩,⟨⟨(R u1 Z206 1),Z2963,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z788,Z3540,Z788,Z788⟩,Z1412,(R u41 Z2127 41)⟩,⟨⟨Z306,Z3163,Z306,Z306⟩,⟨Z953,Z3719,Z953,Z953⟩,Z1557,(R u109 Z2358 109)⟩,⟨⟨Z476,Z3298,Z476,Z476⟩,⟨(R u94 Z1123 94),Z3861,(R u94 Z1123 94),(R u94 Z1123 94)⟩,(R Z1736 u33 33),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2795,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z703 94),Z3437,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u25 Z1290 25),(R u40 Z1987 40)⟩,⟨⟨Z244,Z3008,Z244,Z244⟩,⟨Z811,Z3575,Z811,Z811⟩,Z1438,Z2230⟩,⟨⟨Z330,Z3222,Z330,Z330⟩,⟨Z993,Z3762,Z993,Z993⟩,Z1583,Z2399⟩,⟨⟨Z518,Z3315,Z518,Z518⟩,⟨Z1173,Z3877,Z1173,Z1173⟩,(R Z1788 u33 33),(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z158,Z2821,Z158,Z158⟩,⟨Z740,Z3464,Z740,Z740⟩,(R u25 Z1342 25),(R u40 Z2031 40)⟩,⟨⟨Z266,Z3060,Z266,Z266⟩,⟨Z828,Z3639,Z828,Z828⟩,(R u94 (R u89 Z1474 89) 94),Z2247⟩,⟨⟨Z351,Z3259,Z351,Z351⟩,⟨(R Z1039 u116 116),Z3793,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1602,Z2435⟩,⟨⟨Z565,Z3333,Z565,Z565⟩,⟨Z1205,Z3904,Z1205,Z1205⟩,(R u40 Z1837 40),Z2645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700286 ok700286)
