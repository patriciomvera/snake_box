import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192058063) (lf 286739) (lf 286739)) (node (lf 57728185999397) (lf 3457383) (lf 57728185999397) (lf 57728185999397)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 954848893111279762) (lf 16712122552) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906218149) (lf 126455112319016) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 123710025195679)) (node (node (lf 6241361947) (lf 3326223) (lf 6241361947) (lf 6241361947)) (node (lf 12550824083) (lf 131955757547606) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 13134568226422340206660)) (node (node (lf 1008911880453079192) (lf 3350935) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 103916399648923) (lf 51133264076821) (lf 16175145189))) (node (node (node (lf 1679533) (lf 13577312605488510992464) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 3359091) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238511067168) (lf 68725987057741)) (node (node (lf 117657945956498) (lf 139104060407996) (lf 117657945956498) (lf 117657945956498)) (node (lf 11879702695) (lf 138550545711156) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 9371954918371161129118)) (node (node (lf 14832345237) (lf 3162395) (lf 14832345237) (lf 14832345237)) (node (lf 103916265447573) (lf 139653010145376) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 1044961022799544484)) (node (node (lf 15235113123) (lf 3195211) (lf 15235113123) (lf 15235113123)) (lf 33539064504349) (lf 1761367) (lf 1630363545496207402))) (node (node (node (lf 82814444134824463330082835) (lf 8892402629997261095088) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 32438747488291) (lf 3539325) (lf 32438747488291) (lf 32438747488291)) (lf 4765294659) (lf 139103322218709)) (node (node (lf 88520954912905) (lf 140203706269886) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695672361) (lf 117660227125306) (lf 62125695672361) (lf 62125695672361)) (lf 127557309071496) (lf 12986944727638820388896)) (node (node (lf 10805829783) (lf 3227943) (lf 10805829783) (lf 10805829783)) (lf 66524816023593) (lf 132506252353743) (lf 135805726941383)) (node (node (lf 125905692565667) (lf 3359063) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 9076798001593970114710) (lf 68727060930637))) (node (node (node (lf 46731190542357) (lf 16712130791) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009387) (lf 123155503644696) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 53332690034719)) (node (node (lf 10404368998033204142098) (lf 3383707) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 864788446912544936) (lf 136352327729216) (lf 864788446912544936) (lf 864788446912544936)) (lf 7315497035) (lf 843875)) (node (node (lf 53330676293661) (lf 3309875) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120764056) (lf 14430150867) (lf 66528037642341)) (node (node (lf 96218610196643) (lf 3342687) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 51133398278171) (lf 1957999)))) (node (node (node (node (lf 1597587) (lf 140203773452495) (lf 1597587) (lf 1597587)) (node (lf 89464347790445215167578120) (lf 3391851) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1144019871287689374) (lf 53332555817045)) (node (node (lf 1237015) (lf 2072701) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 139649252048936) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 140202833862863)) (node (node (lf 4093878293) (lf 3227925) (lf 4093878293) (lf 4093878293)) (node (lf 31339638579221) (lf 123159932829786) (lf 31339638579221) (lf 31339638579221)) (lf 6376005711) (lf 13134568226422339960868)) (node (node (lf 2885984291) (lf 3473729) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 12544200349672429731860) (lf 15638241449))) (node (node (node (lf 1433759) (lf 13577312605488242360368) (lf 1433759) (lf 1433759)) (node (lf 128104447385737) (lf 3506547) (lf 128104447385737) (lf 128104447385737)) (lf 106115691389105) (lf 105180088500219139439820828)) (node (node (lf 18143619768341) (lf 210015244632126) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226795) (lf 1736788) (lf 12819226795) (lf 12819226795)) (lf 13356277897) (lf 53332690051161)) (node (node (lf 2214846491) (lf 3490077) (lf 2214846491) (lf 2214846491)) (node (lf 846777897163571348) (lf 138553766936676) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972615) (lf 61029942616163)) (node (node (lf 55528088969251) (lf 3457357) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977645) (lf 12617996333166656897046) (lf 1941613))) (node (node (node (lf 14161191059) (lf 811091) (lf 14161191059) (lf 14161191059)) (node (lf 96218878664867) (lf 3441023) (lf 96218878664867) (lf 96218878664867)) (lf 5570617411) (lf 139103053717709)) (node (node (lf 6789122479188201341064) (lf 3195139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11216124826914795126824) (lf 126456320278586) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 6107553867) (lf 123709890896033)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 16175079633) (lf 9076870068535266394278)) (node (node (lf 125906229469349) (lf 3490135) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021021) (lf 66526963769431) (lf 139104396091621))) (node (node (node (lf 10182981046451145187346) (lf 16577781975) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4094009381) (lf 136349643374616) (lf 4094009381) (lf 4094009381)) (lf 1459212463857246274) (lf 69825498701903)) (node (node (lf 120409073885339) (lf 3326217) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564863656) (lf 119860995244116) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 7315497029) (lf 811043)) (node (node (lf 10625756967207516225564) (lf 3473717) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 34638710399019) (lf 14698602707) (lf 13282196226605860044900)) (node (node (lf 95668787273890) (lf 3490145) (lf 95668787273890) (lf 95668787273890)) (lf 35738356244511) (lf 12765561280206010400794) (lf 69826572574823)))) (node (node (node (node (lf 17717067785) (lf 1080995317645164718) (lf 17717067785) (lf 17717067785)) (node (lf 101716168335525) (lf 3285391) (lf 101716168335525) (lf 101716168335525)) (lf 1581121) (lf 51133398294605)) (node (node (lf 1252017190694215698) (lf 1711436585126035516) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 3154468903) (lf 116560312827956) (lf 3154468903) (lf 3154468903)) (lf 13893165251) (lf 122610245099679)) (node (node (lf 10805813403) (lf 3227927) (lf 10805813403) (lf 10805813403)) (node (lf 11363464596172608782372) (lf 136354072559706) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731147) (lf 130307497681061)) (node (node (lf 3422904355) (lf 3195205) (lf 3422904355) (lf 3422904355)) (lf 846779546229620890) (lf 117112149942421) (lf 16712016041))) (node (node (node (lf 1204243) (lf 132507192107185) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 3187075) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171361) (lf 139103322218715)) (node (node (lf 48930482233365) (lf 1720444884026638398) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040583343) (lf 1867876) (lf 16040583343) (lf 16040583343)) (lf 14027366537) (lf 53332689952801)) (node (node (lf 2080595991) (lf 3211553) (lf 2080595991) (lf 2080595991)) (node (lf 1515577) (lf 138553901154406) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 13208364209916567371814)) (node (node (lf 55528894308389) (lf 3244369) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311901) (lf 122609976533143) (lf 8389501029))) (node (node (node (lf 12013756563) (lf 2023651) (lf 12013756563) (lf 12013756563)) (node (lf 837765199746654370) (lf 92369177608216) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 9298167940976811344028)) (node (node (lf 828750302635278472) (lf 3293443) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030849709) (lf 139650460008506) (lf 132503030849709) (lf 132503030849709)) (lf 120410282221763) (lf 1013431976714698912)) (node (node (lf 14966841503) (lf 3326251) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 6107603027) (lf 9076870067985174806694)) (node (node (lf 1026919682362613922) (lf 3277145) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139101174472877) (lf 53332287332377) (lf 139104396091565))) (node (node (node (lf 99516339626131) (lf 8121024600) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 1376296) (lf 11879686315) (lf 11879686315)) (lf 14295802051) (lf 69825364451407)) (node (node (lf 120409073868947) (lf 3260685) (lf 120409073868947) (lf 120409073868947)) (node (lf 3557187603) (lf 131955623329876) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 15504007363)) (node (node (lf 123708011454623) (lf 3359035) (lf 123708011454623) (lf 123708011454623)) (lf 34638576050203) (lf 14698569875) (lf 128108608659625)) (node (node (lf 1384489) (lf 3391845) (lf 1384489) (lf 1384489)) (lf 69823216705583) (lf 122610379350171) (lf 69826572574767)))) (node (node (node (node (lf 630813) (lf 62129856946281) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 3457393) (lf 128104984289447) (lf 128104984289447)) (lf 35738222010401) (lf 68725718605853)) (node (node (lf 118207768879251) (lf 16980476124) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 125356405981236) (lf 7449468967) (lf 7449468967)) (lf 15503843527) (lf 140202699579551)) (node (node (lf 10805813397) (lf 3408153) (lf 10805813397) (lf 10805813397)) (node (lf 11363464596172608667668) (lf 126458870415456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100949364644900102929465414) (lf 128108474179749)) (node (node (lf 15235063971) (lf 3211591) (lf 15235063971) (lf 15235063971)) (lf 35738222026797) (lf 120960574963860) (lf 7449894987))) (node (node (node (lf 5570207763) (lf 132507057856721) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034107016) (lf 3416479) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194305118368) (lf 121510733455517)) (node (node (lf 88520954929301) (lf 140203773386943) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 2064508) (lf 35737416622121) (lf 35737416622121)) (lf 114362498449544) (lf 12986944728738600517712)) (node (node (lf 6375596055) (lf 3309861) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 139654083887216) (lf 31339638497305) (lf 31339638497305)) (lf 1513271052884099148) (lf 135805726957799)) (node (node (lf 95119098552483) (lf 3424597) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187765) (lf 999917328870719638) (lf 8389500973))) (node (node (node (lf 29138736029715) (lf 1859763) (lf 29138736029715) (lf 29138736029715)) (node (lf 102266259726498) (lf 105563317338136) (lf 102266259726498) (lf 102266259726498)) (lf 15235342531) (lf 1826911)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751766697) (lf 123158187999296) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 6913040483)) (node (node (lf 53328528793625) (lf 3211569) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184537) (lf 5839151171) (lf 57731273498665)) (node (node (lf 56627600613411) (lf 3490139) (lf 56627600613411) (lf 56627600613411)) (lf 7084401006900703232156) (lf 12691792317210438565912) (lf 1135039063399366828))) (node (node (node (lf 117108525703317) (lf 66527433523256) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 117659019165736) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 105784551419033653416149022)) (node (node (lf 981886983818403986) (lf 3211535) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550840499) (lf 119861129461846) (lf 12550840499) (lf 12550840499)) (lf 14832771277) (lf 57731139264581)) (node (node (lf 123708011454617) (lf 3522875) (lf 123708011454617) (lf 123708011454617)) (lf 11584825526706189451290) (lf 48933972369429) (lf 16712016103)) (node (node (lf 31339370061863) (lf 3539301) (lf 31339370061863) (lf 31339370061863)) (lf 106115691405471) (lf 122610245066907) (lf 8523735087))))) (node (node (node (node (node (lf 548883) (lf 132507192058031) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 3506535) (lf 57727112224777) (lf 57727112224777)) (lf 140200551866527) (lf 990912328639266970)) (node (node (lf 954862087250813074) (lf 136905708339384) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15906349229) (lf 131952670539816) (lf 15906349229) (lf 15906349229)) (lf 1026937276964839618) (lf 123710025162959)) (node (node (lf 2214830101) (lf 3490067) (lf 2214830101) (lf 2214830101)) (node (lf 837768498751226002) (lf 136353804124246) (lf 837768498751226002) (lf 837768498751226002)) (lf 8707854109071898132676) (lf 13134568226422340206628)) (node (node (lf 1008911880453062808) (lf 3375425) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 103916399583387) (lf 48933972254741) (lf 132506789388457))) (node (node (node (lf 13691617436) (lf 13577312605488510992432) (lf 13691617436) (lf 13691617436)) (node (lf 128104984289445) (lf 3391859) (lf 128104984289445) (lf 128104984289445)) (lf 11806208974138999439392) (lf 68725987057693)) (node (node (lf 117658348617879) (lf 2089087) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819243183) (lf 139650057355316) (lf 12819243183) (lf 12819243183)) (lf 1035945575865442498) (lf 9371954918370892693662)) (node (node (lf 14832607389) (lf 3195163) (lf 14832607389) (lf 14832607389)) (node (lf 101716973625493) (lf 126459138850916) (lf 101716973625493) (lf 101716973625493)) (lf 13893198023) (lf 1062975421309026468)) (node (node (lf 8338730055520019054755) (lf 3244363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860085) (lf 52232775721031) (lf 13355938164704931299370))) (node (node (node (lf 10134659219) (lf 1085498367919390896) (lf 10134659219) (lf 10134659219)) (node (lf 3959808043) (lf 3359103) (lf 3959808043) (lf 3959808043)) (lf 5033730115) (lf 123709890928797)) (node (node (lf 101715631349909) (lf 1148553160883421374) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446957) (lf 119859250413626) (lf 62126769446957) (lf 62126769446957)) (lf 1663051) (lf 123710025212113)) (node (node (lf 12819112095) (lf 3309863) (lf 12819112095) (lf 12819112095)) (lf 66524816023577) (lf 15101206733) (lf 131407143297191)) (node (node (lf 125906229436579) (lf 3408215) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 53332287348821) (lf 68727060930605))) (node (node (node (lf 46732801155093) (lf 16712130775) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 125354526933016) (lf 7315234859) (lf 7315234859)) (lf 46734412128323) (lf 53332690001999)) (node (node (lf 120407194837147) (lf 3178761) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080961229026328744) (lf 138551351017536) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 5436448837) (lf 6913024067)) (node (node (lf 53330676293657) (lf 3375413) (lf 53330676293657) (lf 53330676293657)) (lf 1116994424494424216) (lf 14698586323) (lf 62129454227497)) (node (node (lf 127004935774371) (lf 3375457) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808193998979228) (lf 52232909905995) (lf 7584211047)))) (node (node (node (node (lf 1597603) (lf 140203773452463) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 3441003) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371810785588751483038) (lf 53332555817037)) (node (node (lf 47830433718291) (lf 208915598770268) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 1474612) (lf 3288719399) (lf 3288719399)) (lf 1468220762757849154) (lf 140202833862815)) (node (node (lf 6241361941) (lf 3277077) (lf 6241361941) (lf 6241361941)) (node (lf 33538661834789) (lf 125358956118106) (lf 33538661834789) (lf 33538661834789)) (lf 7449747535) (lf 130307766132963)) (node (node (lf 6644080675) (lf 3522881) (lf 6644080675) (lf 6644080675)) (lf 855787295844221098) (lf 12544182333624451366932) (lf 16712081641))) (node (node (node (lf 1695903) (lf 13577312604388730732592) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 3539315) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389089) (lf 105181121531399715726917660)) (node (node (lf 31338296188951) (lf 210015244501054) (lf 31338296188951) (lf 31338296188951)) (node (lf 16040452267) (lf 1753174) (lf 16040452267) (lf 16040452267)) (lf 15638077639) (lf 53332690051153)) (node (node (lf 2214846487) (lf 3359007) (lf 2214846487) (lf 2214846487)) (node (lf 828761849185206420) (lf 139653278580836) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714439) (lf 61029942616135)) (node (node (lf 55528894275619) (lf 3490127) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977629) (lf 12617969311018801217558) (lf 7584194661))) (node (node (node (lf 10403111059) (lf 811059) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 3473791) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 139103053717661)) (node (node (lf 720660063086346376) (lf 3219847) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11216124835161333678124) (lf 131953878499386) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6107521091) (lf 123709958095056)) (node (node (lf 14966579355) (lf 3195179) (lf 14966579355) (lf 14966579355)) (lf 106115288703129) (lf 1080987069898670284) (lf 8781695141208057757862)) (node (node (lf 125906229502117) (lf 3539287) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138605) (lf 53332287348761) (lf 132507057823949))) (node (node (node (lf 86321931657363) (lf 1144050661371723990) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 138548666662936) (lf 7315234853) (lf 7315234853)) (lf 1459221259950268482) (lf 69825498701855)) (node (node (lf 102815008776339) (lf 3178765) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (lf 7315628109) (lf 15504023779)) (node (node (lf 123705863954589) (lf 3506485) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399003) (lf 14430134467) (lf 132506789404901)) (node (node (lf 126455112851618) (lf 3514795) (lf 126455112851618) (lf 126455112851618)) (lf 69823350956091) (lf 12765570287405265141786) (lf 62129856897103)))) (node (node (node (node (lf 11342651529) (lf 1144046262788145326) (lf 11342651529) (lf 11342651529)) (node (lf 92919941079177) (lf 3375473) (lf 92919941079177) (lf 92919941079177)) (lf 35738356260921) (lf 68725718605909)) (node (node (lf 10256777031044749778962) (lf 1711436585126035516) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4228243499) (lf 117659824472116) (lf 4228243499) (lf 4228243499)) (lf 14430036163) (lf 140202699612367)) (node (node (lf 10537361557) (lf 3277079) (lf 10537361557) (lf 10537361557)) (node (lf 11363464596172608782356) (lf 138553095848026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 125909316706469)) (node (node (lf 6644129827) (lf 3227973) (lf 6644129827) (lf 6644129827)) (lf 855786745484361882) (lf 121510330671253) (lf 9150666052579048063144))) (node (node (node (lf 1543675923) (lf 132507192074449) (lf 1543675923) (lf 1543675923)) (node (lf 8560081976655523119240) (lf 3219847) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557105825) (lf 123709890977949)) (node (node (lf 84628054252200188107210772) (lf 140204310388959) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8781505959783715651750) (lf 1884262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15637979273) (lf 53332555800657)) (node (node (lf 4228112411) (lf 3277089) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542185) (lf 139653412798566) (lf 35737953542185) (lf 35737953542185)) (lf 62128917192783) (lf 13208337187768711561254)) (node (node (lf 55528894341157) (lf 3342673) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810925) (lf 135804653068439) (lf 7315693645))) (node (node (node (lf 14161240211) (lf 2023635) (lf 14161240211) (lf 14161240211)) (node (lf 95669055742114) (lf 98966247473176) (lf 95669055742114) (lf 95669055742114)) (lf 15235326147) (lf 9298167940976811278492)) (node (node (lf 828750302635262088) (lf 3326211) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751783081) (lf 116561118134336) (lf 106114751783081) (lf 106114751783081)) (lf 120410416439491) (lf 123709957996704)) (node (node (lf 8191210140627843104918) (lf 3522861) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 5704933443) (lf 1908841)) (node (node (lf 1026919682631049378) (lf 3359067) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139101174472861) (lf 66526426865689) (lf 139104127590605))) (node (node (node (lf 117108525670547) (lf 8121024568) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 102265856147496) (lf 11611234469) (lf 11611234469)) (lf 15369543875) (lf 69825364451359)) (node (node (lf 837756402579759250) (lf 3293453) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840803) (lf 136353669906516) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 15504007331)) (node (node (lf 106113677893785) (lf 3391803) (lf 106113677893785) (lf 106113677893785)) (lf 11584834534455804051498) (lf 8043744303020015894674) (lf 136905372803303)) (node (node (lf 26940786663461) (lf 3424613) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705567) (lf 121510733439179) (lf 8523735143)))) (node (node (node (node (lf 147339658756124) (lf 62129856716849) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716168335497) (lf 3482023) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238779568176) (lf 53332555767885)) (node (node (lf 118208171548823) (lf 16980476092) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449600047) (lf 126455917625396) (lf 7449600047) (lf 7449600047)) (lf 15503909063) (lf 9371954918371161194702)) (node (node (lf 12684894365) (lf 3424537) (lf 12684894365) (lf 12684894365)) (node (lf 101716973740181) (lf 131956428636256) (lf 101716973740181) (lf 101716973740181)) (lf 14027448523) (lf 130307497435301)) (node (node (lf 11476983971) (lf 3227975) (lf 11476983971) (lf 11476983971)) (lf 35738222026781) (lf 117112082825364) (lf 7449894955))) (node (node (node (lf 1812127763) (lf 132507057660081) (lf 1812127763) (lf 1812127763)) (node (lf 1400875) (lf 3441021) (lf 1400875) (lf 1400875)) (lf 869299194305052832) (lf 139103053766861)) (node (node (lf 101715094462613) (lf 140204243271902) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688745) (lf 2080894) (lf 62125695688745) (lf 62125695688745)) (lf 1044949476048404616) (lf 12986944728738600517664)) (node (node (lf 6375858207) (lf 3326245) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 138555109113976) (lf 66524279119913) (lf 66524279119913)) (lf 14027448525) (lf 131407277777095)) (node (node (lf 99517145063587) (lf 3473749) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 1108007568553951382) (lf 68727060930661))) (node (node (node (lf 46731190509587) (lf 1728691) (lf 46731190509587) (lf 46731190509587)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (lf 14161633475) (lf 53332690034775)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 125357211287616) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 827491)) (node (node (lf 53330676293663) (lf 3309873) (lf 53330676293663) (lf 53330676293663)) (lf 136901614182553) (lf 5839151123) (lf 66528037642343)) (node (node (lf 56628003282983) (lf 3277149) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401697964) (lf 12691900407449987498008) (lf 1080994217999302828))) (node (node (node (lf 117110136316053) (lf 136905775456441) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 119858042454056) (lf 12685025453) (lf 12685025453)) (lf 14295867589) (lf 123710025195735)) (node (node (lf 1286173) (lf 3244303) (lf 1286173) (lf 1286173)) (node (lf 12148170915) (lf 123159664394326) (lf 12148170915) (lf 12148170915)) (lf 15906513101) (lf 59930162520133)) (node (node (lf 864779649745649816) (lf 3277117) (lf 864779649745649816) (lf 864779649745649816)) (lf 105016045559987) (lf 51132995624981) (lf 136904835915945)) (node (node (lf 31339370061861) (lf 3359079) (lf 31339370061861) (lf 31339370061861)) (lf 140200686117051) (lf 122610245001371) (lf 69826438291535))))) (node (node (node (node (node (lf 141841429446674) (lf 140203907735759) (lf 141841429446674) (lf 141841429446674)) (node (lf 57728186064937) (lf 3309929) (lf 57728186064937) (lf 57728186064937)) (lf 864796144299262110) (lf 999919527894007962)) (node (node (lf 954862087519248530) (lf 136905708339384) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8707709976289488486564) (lf 136350717116456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 140202833862871)) (node (node (lf 4093911069) (lf 3178773) (lf 4093911069) (lf 4093911069)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 13134550210374361710628)) (node (node (lf 1335331) (lf 3408193) (lf 1335331) (lf 1335331)) (lf 105015911276715) (lf 51132995510293) (lf 16712016101))) (node (node (node (lf 647215) (lf 111225344864161882050265136) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 3424627) (lf 101716168319113) (lf 101716168319113)) (lf 106115691421881) (lf 68725718556749)) (node (node (lf 117658348609682) (lf 69826438225983) (lf 117658348609682) (lf 117658348609682)) (node (lf 16040468655) (lf 1523770) (lf 16040468655) (lf 16040468655)) (lf 14027382981) (lf 9371950412022486253726)) (node (node (lf 8117414157133615939732) (lf 3244315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103915996881045) (lf 131956697071716) (lf 103915996881045) (lf 103915996881045)) (lf 14966972619) (lf 1062977070777794724)) (node (node (lf 1351717) (lf 3293515) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 52232641470535) (lf 1630362445313294378))) (node (node (node (lf 10403094675) (lf 1085498367650955440) (lf 10403094675) (lf 10403094675)) (node (lf 3959775267) (lf 3383707) (lf 3959775267) (lf 3959775267)) (lf 6644342851) (lf 139103322218701)) (node (node (lf 101715094446217) (lf 3162371) (lf 101715094446217) (lf 101715094446217)) (node (lf 62126769446953) (lf 123157785346106) (lf 62126769446953) (lf 62126769446953)) (lf 5167996995) (lf 123710025212065)) (node (node (lf 14966595743) (lf 3424553) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 16174948557) (lf 135805189808295)) (node (node (lf 99517413531813) (lf 3424599) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 66526426882133) (lf 68726792429645))) (node (node (node (lf 46732801187861) (lf 17114783975) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 126454038577176) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 69825498701911)) (node (node (lf 102814874558611) (lf 3211529) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080969475564880044) (lf 139650862661696) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6241787981) (lf 6913024035)) (node (node (lf 10625612834976808796184) (lf 3391797) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1116998273120665752) (lf 14295916739) (lf 66527500738601)) (node (node (lf 127005338443943) (lf 3408225) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 12765570287955625001034) (lf 8523751535)))) (node (node (node (node (lf 13020446866) (lf 1144046262788341966) (lf 13020446866) (lf 13020446866)) (node (lf 89464347826477860678565896) (lf 3457387) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1144019871287591070) (lf 68725987057755)) (node (node (lf 47830836387863) (lf 208915598770236) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 102266661453876) (lf 4228259887) (lf 4228259887)) (lf 1468229558850871362) (lf 122610245099727)) (node (node (lf 6241624093) (lf 3326229) (lf 6241624093) (lf 6241624093)) (node (lf 33538661834773) (lf 126458467762266) (lf 33538661834773) (lf 33538661834773)) (lf 5302214727) (lf 128108474425541)) (node (node (lf 2886000675) (lf 3547567) (lf 2886000675) (lf 2886000675)) (lf 855787295844221082) (lf 12544200348022960848916) (lf 136905372803241))) (node (node (node (lf 1695919) (lf 132507192107241) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 3252619) (lf 128105521225897) (lf 128105521225897)) (lf 106115691323553) (lf 123709890978005)) (node (node (lf 18143619751945) (lf 1720444884026638398) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226791) (lf 1785946) (lf 12819226791) (lf 12819226791)) (lf 14027382921) (lf 53332690018385)) (node (node (lf 4228128799) (lf 3522847) (lf 4228128799) (lf 4228128799)) (node (lf 846776247694688404) (lf 131956831289446) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040845519) (lf 61029808365639)) (node (node (lf 29140078370853) (lf 3178833) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311925) (lf 12617996332616565440534) (lf 8389533805))) (node (node (node (lf 12013723795) (lf 679987) (lf 12013723795) (lf 12013723795)) (node (lf 102815948431523) (lf 3506559) (lf 102815948431523) (lf 102815948431523)) (lf 6644392003) (lf 9298167940976811344076)) (node (node (lf 828750302635278484) (lf 3227907) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97318524526761) (lf 136351925076026) (lf 97318524526761) (lf 97318524526761)) (lf 12175256455500821782594) (lf 1013431976714698912)) (node (node (lf 12819095703) (lf 3244331) (lf 12819095703) (lf 12819095703)) (lf 136902151184565) (lf 1728595) (lf 9076843046387410583718)) (node (node (lf 810742502202319010) (lf 3178841) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557138589) (lf 66526426882073) (lf 132507057823917))) (node (node (node (lf 99516071190675) (lf 2039929) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 139648178307096) (lf 7315365933) (lf 7315365933)) (lf 1459221260487139394) (lf 69825364451415)) (node (node (lf 120407194820755) (lf 3195149) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (lf 100344827939109294114947140) (lf 15369789635)) (node (node (lf 106113677910169) (lf 3522869) (lf 106113677910169) (lf 106113677910169)) (lf 33539064487979) (lf 14430134419) (lf 136904835916005)) (node (node (lf 126455515512999) (lf 3539297) (lf 126455515512999) (lf 126455515512999)) (lf 69823350956079) (lf 122610379350227) (lf 62129856897071)))) (node (node (node (node (lf 11275534473) (lf 1144045712428351662) (lf 11275534473) (lf 11275534473)) (node (lf 128104447402149) (lf 3408241) (lf 128104447402149) (lf 128104447402149)) (lf 35738356228129) (lf 51133398294557)) (node (node (lf 1252047977422446610) (lf 1711436585126035516) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 7449468971) (lf 119858847760436) (lf 7449468971) (lf 7449468971)) (lf 15503777987) (lf 140202699612319)) (node (node (lf 12684861595) (lf 3326231) (lf 12684861595) (lf 12684861595)) (node (lf 11363446580124630417428) (lf 139652607492186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 130307766132933)) (node (node (lf 11208532131) (lf 3342661) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 120960574963908) (lf 7315677259))) (node (node (node (lf 1812111379) (lf 132507192074417) (lf 1812111379) (lf 1812111379)) (node (lf 8560118005452542083208) (lf 3375485) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 121510733455565)) (node (node (lf 84628054252200188107210760) (lf 140204310388927) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1450033) (lf 1966192) (lf 1450033) (lf 1450033)) (lf 15638077577) (lf 53332555800609)) (node (node (lf 6375596059) (lf 3178789) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542169) (lf 136355548954736) (lf 35737953542169) (lf 35737953542169)) (lf 62128917192781) (lf 13208364209916567142438)) (node (node (lf 10773132750418941878306) (lf 3375445) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570810909) (lf 135804116066455) (lf 7315693613))) (node (node (node (lf 7748434236364146507923) (lf 2023603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102266259734699) (lf 1245208) (lf 102266259734699) (lf 102266259734699)) (lf 13624729795) (lf 9298154428528259072156)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 117660629778496) (lf 132503030849705) (lf 132503030849705)) (lf 113263389532354) (lf 123709823778976)) (node (node (lf 1318945) (lf 3457327) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 5704933395) (lf 62129454243941)) (node (node (lf 1026919682631073957) (lf 3391835) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100905971885) (lf 66526963769369) (lf 139104127590573))) (node (node (node (lf 117110136283283) (lf 8120893496) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 105564391079976) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 69825364418639)) (node (node (lf 981871590655615122) (lf 3326221) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840787) (lf 138552693194836) (lf 3959840787) (lf 3959840787)) (lf 15906480331) (lf 1035953273856082082)) (node (node (lf 123705863938201) (lf 3440955) (lf 123705863938201) (lf 123705863938201)) (lf 11584834534455804051482) (lf 1744981) (lf 16175145191)) (node (node (lf 31338833174565) (lf 3457381) (lf 31338833174565) (lf 31338833174565)) (lf 11732417495893935505438) (lf 121510733439131) (lf 7449927759)))) (node (node (node (node (lf 1417373) (lf 62129722499121) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 3506545) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568160) (lf 68725987057749)) (node (node (lf 118208171532435) (lf 16980345020) (lf 118208171532435) (lf 118208171532435)) (node (lf 91277957943850287122169894) (lf 131953475846196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007486173379) (lf 8265145767599913156766)) (node (node (lf 14832378013) (lf 3490073) (lf 14832378013) (lf 14832378013)) (node (lf 103915996995749) (lf 136354475212896) (lf 103915996995749) (lf 103915996995749)) (lf 14027448519) (lf 1062977070778040516)) (node (node (lf 12013854883) (lf 3342663) (lf 12013854883) (lf 12013854883)) (lf 68723839311931) (lf 990909030104334484) (lf 6644391979))) (node (node (node (lf 3422740499) (lf 1085498367919587536) (lf 3422740499) (lf 3422740499)) (node (lf 3154485291) (lf 3473789) (lf 3154485291) (lf 3154485291)) (lf 869299194036617376) (lf 139103053766813)) (node (node (lf 101715631349911) (lf 140204243271870) (lf 101715631349911) (lf 101715631349911)) (node (lf 62126769446959) (lf 105565599039546) (lf 62126769446959) (lf 62126769446959)) (lf 127556637982856) (lf 12986944728738600452128)) (node (node (lf 86441664369572614550798358) (lf 3162407) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279119897) (lf 139654620758136) (lf 66524279119897) (lf 66524279119897)) (lf 15101206735) (lf 131407277777063)) (node (node (lf 125905424130211) (lf 3490133) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187741) (lf 1108003719927611542) (lf 62129722662989))) (node (node (node (lf 46732801122323) (lf 135255098540210) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 117657945423896) (lf 3288703019) (lf 3288703019)) (lf 15235375299) (lf 53332690034767)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607917) (lf 126456722931776) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 6778806339)) (node (node (lf 35736342732825) (lf 3326257) (lf 35736342732825) (lf 35736342732825)) (lf 864792845361676440) (lf 6107586627) (lf 62129454243881)) (node (node (lf 1324083581899038754) (lf 3342685) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9298023808194401697948) (lf 1794139) (lf 1135039063399170220))) (node (node (node (lf 117110136348821) (lf 16712122600) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 123156577386536) (lf 15906250925) (lf 15906250925)) (lf 15369609413) (lf 123710025195727)) (node (node (lf 2214830107) (lf 3260687) (lf 2214830107) (lf 2214830107)) (node (lf 12148170899) (lf 125358687682646) (lf 12148170899) (lf 12148170899)) (lf 14832738501) (lf 59930162520101)) (node (node (lf 1008894837821505688) (lf 3277119) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 105016045559979) (lf 46734814781461) (lf 15638257833)) (node (node (lf 26940786647049) (lf 3408231) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117039) (lf 999920078253867210) (lf 69826438291503))))) (node (node (node (node (node (lf 1335443) (lf 140203907735727) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 3359083) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1144019871287689390) (lf 1810525)) (node (node (lf 954862087519273109) (lf 16712007864) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1433647) (lf 138549740404776) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 123710025162911)) (node (node (lf 6241394717) (lf 3195157) (lf 6241394717) (lf 6241394717)) (node (lf 31339638579237) (lf 139652339056726) (lf 31339638579237) (lf 31339638579237)) (lf 5436465223) (lf 13134568224772871192612)) (node (node (lf 2617548835) (lf 3440961) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 12544200349672429731908) (lf 136904835899561))) (node (node (node (lf 148439304618014) (lf 13577312605488510795824) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160357) (lf 3473779) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 68725718556701)) (node (node (lf 1253401) (lf 210015244632158) (lf 1253401) (lf 1253401)) (node (lf 11745452199) (lf 1572928) (lf 11745452199) (lf 11745452199)) (lf 15637995717) (lf 1843297)) (node (node (lf 1302559) (lf 3277083) (lf 1302559) (lf 1302559)) (node (lf 846777897163571364) (lf 136354743648356) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714443) (lf 1892455)) (node (node (lf 29139809902627) (lf 3342667) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 12617996333166656897094) (lf 1630363544824922154))) (node (node (node (lf 12013707411) (lf 1085497268139327664) (lf 12013707411) (lf 12013707411)) (node (lf 10994520702001000833058) (lf 3408255) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 139103322218653)) (node (node (lf 101715631349897) (lf 3187075) (lf 101715631349897) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 125356808634426) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6107537483) (lf 123710025113761)) (node (node (lf 10671579287) (lf 3522857) (lf 10671579287) (lf 10671579287)) (lf 11511308769138242289688) (lf 132506252353741) (lf 9076870068535266394310)) (node (node (lf 125905692598437) (lf 3473751) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021037) (lf 48934106603545) (lf 68726792429613))) (node (node (node (lf 10182836931263069331474) (lf 17114783959) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315267629) (lf 131951596797976) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 120407060603027) (lf 3227913) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080969475564880040) (lf 117661971955796) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 6241755205) (lf 811075)) (node (node (lf 10625756950164884652056) (lf 3424565) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1531963) (lf 14295916691) (lf 66528037642281)) (node (node (lf 127005338427555) (lf 3440993) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244527) (lf 12765570287955625000986) (lf 7584210991)))) (node (node (node (node (lf 17716936713) (lf 1144046262788341934) (lf 17716936713) (lf 17716936713)) (node (lf 97318121824421) (lf 3539307) (lf 97318121824421) (lf 97318121824421)) (lf 1144019321196232862) (lf 53332555816989)) (node (node (lf 47830836371475) (lf 208915598639164) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449485359) (lf 105565196386356) (lf 7449485359) (lf 7449485359)) (lf 1468229559387742274) (lf 140202699612375)) (node (node (lf 85837127663781805736280084) (lf 3162391) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 29140480991253) (lf 131956025983066) (lf 29140480991253) (lf 29140480991253)) (lf 6375989323) (lf 128108474425509)) (node (node (lf 3422871587) (lf 3178821) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 121510330785941) (lf 16175145129))) (node (node (node (lf 13825851550) (lf 132507192107217) (lf 13825851550) (lf 13825851550)) (node (lf 6789194545579406164104) (lf 3449251) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171377) (lf 123709890977997)) (node (node (lf 31338296188949) (lf 1720444884026638398) (lf 31338296188949) (lf 31338296188949)) (node (lf 16040452263) (lf 1835104) (lf 16040452263) (lf 16040452263)) (lf 15638077637) (lf 53332690018337)) (node (node (lf 6375612447) (lf 3178785) (lf 6375612447) (lf 6375612447)) (node (lf 846777897163456660) (lf 136354877866086) (lf 846777897163456660) (lf 846777897163456660)) (lf 8781650092566125297862) (lf 13208364209916567371846)) (node (node (lf 55528357437477) (lf 3211601) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311917) (lf 135804653068487) (lf 7584194605))) (node (node (node (lf 14161207443) (lf 203416228479026) (lf 14161207443) (lf 14161207443)) (node (lf 102816082649251) (lf 3539327) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 8265136760400524181660)) (node (node (lf 828746454143238280) (lf 3260675) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106114751783085) (lf 138550948364346) (lf 106114751783085) (lf 106114751783085)) (lf 120410416455883) (lf 123709958095008)) (node (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 5839167571) (lf 9076870068535266164902)) (node (node (lf 1026915284316102818) (lf 3227993) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139101174472885) (lf 66526963769429) (lf 139104396091597))) (node (node (node (lf 117108257235091) (lf 66527500640313) (lf 117108257235091) (lf 117108257235091)) (node (lf 90673421238059478307651620) (lf 98967321215016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13758931139) (lf 52232909938719)) (node (node (lf 120409073901723) (lf 3244301) (lf 120409073901723) (lf 120409073901723)) (node (lf 3557187619) (lf 126458065109076) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 15369789603)) (node (node (lf 123705863954585) (lf 3277113) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115755) (lf 14698569923) (lf 15638257893)) (node (node (lf 126455515504802) (lf 3375461) (lf 126455515504802) (lf 126455515504802)) (lf 69823350956063) (lf 122610379350219) (lf 69826572574799)))) (node (node (node (node (lf 368669) (lf 1974385) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 3441009) (lf 101716705222823) (lf 101716705222823)) (lf 35738222010417) (lf 68725718605901)) (node (node (lf 87421443301523) (lf 139104127525053) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 123157382692916) (lf 4228243495) (lf 4228243495)) (lf 14430101703) (lf 140202699579599)) (node (node (lf 14832345243) (lf 3375385) (lf 14832345243) (lf 14832345243)) (node (lf 11363464594523139899412) (lf 125359358771296) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 130307766132901)) (node (node (lf 11476967587) (lf 3162439) (lf 11476967587) (lf 11476967587)) (lf 35738222026805) (lf 990909030104334484) (lf 7315677227))) (node (node (node (lf 3422724115) (lf 132507191877809) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123400) (lf 3391869) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869299194305118384) (lf 139103053766869)) (node (node (lf 84628054252200188107194376) (lf 140204310257855) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 26941189365801) (lf 2031736) (lf 26941189365801) (lf 26941189365801)) (lf 127557309087940) (lf 53332555735073)) (node (node (lf 4228112407) (lf 3227941) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023605) (lf 138554572243056) (lf 66524816023605) (lf 66524816023605)) (lf 1513262256791076940) (lf 13208364209366475784230)) (node (node (lf 10773348923201055662114) (lf 3391829) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 95507501207548606221221916) (lf 1108007568553951430) (lf 8389501005))) (node (node (node (lf 1220629) (lf 1859795) (lf 1220629) (lf 1220629)) (node (lf 102266125508770) (lf 102264782405656) (lf 102266125508770) (lf 102266125508770)) (lf 14161600707) (lf 9298167940976408625308)) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607919) (lf 119859653066816) (lf 132504104607919) (lf 132504104607919)) (lf 119860593524939) (lf 1859683)) (node (node (lf 35736342749209) (lf 3178801) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184553) (lf 6107619411) (lf 66527500755045)) (node (node (lf 1368103) (lf 3440987) (lf 1368103) (lf 1368103)) (lf 139100905971869) (lf 12691900407449987498068) (lf 1135039063399366860))) (node (node (node (lf 99516339658901) (lf 66527433523256) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 116559507521576) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 69825364418591)) (node (node (lf 981886983952629915) (lf 3162383) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11289668610479358230546) (lf 139652204838996) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14027432133) (lf 1876069)) (node (node (lf 123708011454621) (lf 3506491) (lf 123708011454621) (lf 123708011454621)) (lf 11584834534455803985946) (lf 51133264076883) (lf 132506789404841)) (node (node (lf 57727112241189) (lf 3506533) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405487) (lf 121510733373595) (lf 8523735119)))) (node (node (node (node (lf 1679517) (lf 62129454063665) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 3539313) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238779502624) (lf 53332555767837)) (node (node (lf 86871620378770) (lf 139104060407996) (lf 86871620378770) (lf 86871620378770)) (node (lf 11879702699) (lf 136351522422836) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 9371954918371161194654)) (node (node (lf 12684861589) (lf 3522841) (lf 12684861589) (lf 12684861589)) (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (lf 14966989007) (lf 1062977070778040484)) (node (node (lf 15235080355) (lf 3162443) (lf 15235080355) (lf 15235080355)) (lf 33539064504365) (lf 120960574849172) (lf 1630363545496207434))) (node (node (node (lf 3422773267) (lf 1085498367919587504) (lf 3422773267) (lf 3422773267)) (node (lf 3959791659) (lf 3506557) (lf 3959791659) (lf 3959791659)) (lf 869298094524989600) (lf 123709890928845)) (node (node (lf 101715094462601) (lf 140204243140798) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737416605737) (lf 116560715481146) (lf 35737416605737) (lf 35737416605737)) (lf 127557309087880) (lf 12986944728738332016672)) (node (node (lf 10805829787) (lf 3211559) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 139654889193596) (lf 35737953443865) (lf 35737953443865)) (lf 16174948559) (lf 135805324288167)) (node (node (lf 99517413499043) (lf 3539285) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472891) (lf 1108007568553853078) (lf 62129722662957))) (node (node (node (lf 29139004497941) (lf 17114800375) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 119856968712216) (lf 3020251173) (lf 3020251173)) (lf 8338874188302428700867) (lf 69825498701915)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 131954281152576) (lf 132504104607913) (lf 132504104607913)) (lf 6241755211) (lf 6778806307)) (node (node (lf 53328528777241) (lf 3227955) (lf 53328528777241) (lf 53328528777241)) (lf 1116998273120764072) (lf 6107586579) (lf 66527500754985)) (node (node (lf 1324114368627269666) (lf 3318163) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 9298023808194401632412) (lf 52233044189259) (lf 1135037413527748780))) (node (node (node (lf 810733705035423890) (lf 136905708339384) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12684992677) (lf 125355600674856) (lf 12684992677) (lf 12684992677)) (lf 15369674949) (lf 140202833862875)) (node (node (lf 1946378261) (lf 3293455) (lf 1946378261) (lf 1946378261)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 59930430971973)) (node (node (lf 1008911880453079196) (lf 3309887) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105016045559963) (lf 51133264076869) (lf 136905372803301)) (node (node (lf 57727649128485) (lf 3424615) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117023) (lf 999920078253867162) (lf 140203907735783))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153c69ac0630b1134ce19e887498270f941c548c798261c02462c8c7118934c63d8888a9a5f0eb44474d2d80c60c4a695c23f048a179c2f280d901ba132c2638b84915b0fac456499f9462267a1eec45109e2120a1edc3dd003a0f6a694c5630bfd30ce6938c150f9e30ca693c89d113634963258c869a470c5418b8331072a10fa644c54719113486026809e982b0f4c60a4d1f89f613dc38e4d1d83ce1d3268dc5690ac2195268cc8031a2f079c3a44d139a2619143e988989a2730ec6894d1582ee191c3674d139132226c3238c149a2322ec45f83ff179133762508cdc9a1f140401186470fbd3436434800b093e1d1c3a6880303d1342e27e84829a13200c4224d0795fa1d5457f4d0199fa1f4c3ea8d009a0b1bac3904d0399fa1f443e78d01972a008c67fc3d3113933f644c889b07a22e5267dc141029a10ea5cac63d172933e6293851b1089281e4708a0714421e7c2f1884e99ef201429f884499eb0d540bc80d099e70f3c1944cf189321d1a677c6830d952f0e4018bc299db1dd43a44c67823a14046334ceb85be10da674c33710e9339e42382a510793396140802299c7235c4f286ba99c306ec66fc1e104693376400874699b71ea438e4cd98026034266bc27f0045335600980ce99a70d4c4404cd193de1fa44708a431161333e4458ccd97fa28d2665c7e9183533263d48826998f1e144414cc598f22fbe5f785a6938b28bc4e24b9d973a169a661ca45138133065ed89ee92fb009c1fa88fd142225f265fc1c90f061c7a659c3d707aa32ca65ec7ad111932ee07880549973243c518892e8a1714242854cb78692312a65ac49b097d30761a48c1c99671f3c0114cb189361702657c2f907720c9a656c34905be10d2655c9e11203009c46a890099530e8c1ba4ca7992a229a652c8e11486328e3f288a6994303c43024c9f936e28e44f24c9d81e20e4a64dc7cb004532661e7889c928f237c4a34c978ff6229a4a2ca2f128932565fe89ee99270c64648cc85111d323e3e48c8d88fe1c72645c7cf108d32263e58846990f1f3c6334c8591b2259a641c8d9137132063f48c7f8db21cba399c6d90e6531f6370873098f71b643f487550e6131e633288aa98ef1a5c63ac809117531ce24d874698e32ff44f14c6f855a00ba5cbcb9714851dce3b9887c98db25944c24c6b8d7e142e28588a698d30d344404965947225924f8ca3913e1319e3e88022923b27ac48e4bd190c62f42632c78b10f91cde3f9873698c718fc630c47b0b29317e4ab89219462248262ec1510819316e24d85bc98b31fdc4544c57804e038447c89239466248a62ac7bb0eaa2f5a626cc4d12c5314e3328c518fe6229a627c5a70a2a229a626c8e1148622aa625c2df087931261e2838c988f0c943914c458a9e162a621c39d111d31064278963148a288261fc78510f930f623a859498771f540114c2190ce308261cc4930b7930de1ab887e986b1ffc45e4c338c922262618ca39146d30be30688d7146e223a616c791181130ae1fd8b7a98531e446034c278f2221f2612c65f1155308e2a486d29843158434285ba983f1a442e04c1d85be10fa60bc563182d306e4708a43115130661cb8372982f18b42ff496d91be25b260ac3d10045237646e89bc9827162c4fac9f5143626ea608c315181f26f4606c9eb12d5302e51c89b69813218c4414c0786a2220a602c7051807236c4b44c0191c2290c5f24bff869207241184bfd948a290a5fdc68f0b812fe6306888e97ef1b643824941945a25025fac37312e323844b84bf389362f8a5f8c78108fe13025f7c9c517db28bc5244beb869a21fa5f4c49b0e992f9e47d899b945a266a5f2c7f311512f8e2b085bc97c31a143694bdf879e226a5eec2ed07460c425edca4513f52f6627e802297af1b643814bd590be22025e9c3cb00452eb62798bac97a315842dd4bcf8512091a5e6c44309ba1334235899f1462263a5e5c7210e3e13fc3e68022979314ac5dc4bc7901614ac0174bc58db61eac3d04bc3900200ba5e0c86110b92efe36d87b10f3d2ef651a8bbb948a281a5dcc2b1005d2ede42f88ba976b1b6c3d34bb389ea09dc0114bb1849e0e4a5d7c7e316312eb627a88989757216c1c085fe9753092c1c74ba7900a22ea500ca1b14012dc65b88004974b015c2c44ba390ce100c34c88c297430e340a885fe973f03c42ff48db91b627d25cecb9713812e6e1c6885511792e664648004972f23844da4b83800a06cc5c14b958c76008a5c9c2ff17230c040064b8f90be22fa5c6c8f91717006c46588ec97131f8c3984b87918e0174462c8c500092e160028b838036231451888ea97031d843814b7f804e14dc5bec8f7146226b25bdc2f907720e325bcc7bb16ef0eb44464b75893616da5b9c49109a6117a5b8c027119228cc47c4b6f91f2009a5b6c88b11b3236451d4b6b83c61d325b4c75b10e52d9e3b0887296cb11fc3904b6380f6166a5b0cb4110e92d7e5598b5d8eb621c25adc1c90e412d6654d875b15392d565aa8b4696af0cdc5534b55969207245a9caa716a30d045384b4f95de1d6c5784b4d96822d2e23f859496930cc41938b47954e0cdc5454b45968a2c9c597875516692d165a28b230eb62c925a2c7570ec22cb25a1cafd0b922c5a5a0cb4116862b9c2e48aea9687173c2e28afa96832bcc58185c31639) (q (ReplayFast.packedGroup 6 0x17246744efd8f0a3022758c2731d613bee1a68cae9d330d2474c4bf390d22fca5e7c25d179d39062788e409df306ec0e282529def09c41724ef582c60cd420e4ef380420f8a778ca491c053bbe1df8d6e9ddb373c4544eeb82e610fa774c52d0a3e2112773c83f0a42211a772c013097d283650d8a0c9dc7126c25b4ee18026034a66ec86919b931ce4348c7292cf28bc4b34edf90d22172504ca3914113b7608884389d9f219445e48f990be22f2476ced10fee009c47c8a3311da3b3c3dc87b700353b6e23e87249db3052c1c64ed78aae2b9a633c89b18ce227247bc8f7004d3b5613b82529da7219c34288be9da3188c1da888e9d9f223444583b50766188400d405f80be0ed41894ecd82160c4a479c01b13be23ca765c66d0aae169a764c8490e0103ae075800c9d8f18345744ec5907e13ec4224ec3828a10f2760cc31138539f673e88209d7f05dc21d4ebd91ca232646480049d771fcc57b44498892122a4c9ca2d13253ae64d789919466264275bc3bf11353ad63c888869d67011408980849d63065c0e94eaf80260322756c27304a53aae0ce819b07153aa6306888a9d4f1eb46518ea5999a223251bc395147228dc4464ea384e60e2a750c5430d992df629c8b7d004d3a7e3d588228b73214c2dc4e9d89f612e274dc4730e393a660e48cae9d2f0e5421b4e95892616da749c68f11853a4615a81d7045d3a3e2b4885c9d1b12147434e8b827e04440be4e8982e203bc0a94e878a6212e2742c78710fd37363dd8e7e93f737344fd4e838aae2ba2740c549108939fe4118e7d911a39ee6188a149cf311f438e4c9b9492229a3ecc7cd19351f5e3eb80210fb136b60298dac932f28c44cb4e778ec635fa73ac8a91ce70fac5534e71803e00743ed4e6f8ac618dc44e8d291cdb17f41418115175a008a735c6eb081312643a64407881200a420341059476279c311888f020a1aea734c6771155399e32586490045399632286470045398e11382250981398633186bf0a0e169a72fc01f00420f6272ec85f10f9396e2e18d7a9cb31d5c4394e5786560c9c08f80809cab1e346034a239446213a729c1bd0e3d394640384011179393e16a8807108939363bf87249c9709ec1ec4e4985da2a92723c5610b31390e0d88e431b5539160a685c088b717fc300845b09a923de51888f69c87300c1884e4188a2135271fc72f19821c0271ec11f190d338e4278ce30b4d38ee013809111fa28444894e39858620aa71bc2ed062138d62c389f50e0938ce0548d729c630b144154b6d8e0227ce5b689f29c5f28ec4454e2d8eaa1c02715c88b1906161a4dcca2f137138a651789f2923728bc48d4e2783321bd2712c7bb1902374c4454e2380ea0ca2710c3e50875387e0e4822e9c3b01440794e1b8012012c6b64e198ffe385e43288ba938f169c3978a01138d3856181885c9c2728644c4477390c21dca708c86311012fb642788a717da2892707c755190236644554e0d9b32229a705c779110538260f187489c0f1584702c86916e9290e5228a431c071f944544e01949637fe4148a19943628626fec76f0e3937ee43385b69bf3219c6fbc5610b6d303637581c90ee21c824dec9bd181a0c4a6fac3eb115137ce43388ba9be31eac6f64573800e002c2b94def8f02211a6f6c6db0e0523ee47d80269bd71dac38e4de98f92226a638cc710d75379e36089e993d627a246bc8d7146e36f26f2c4710b35378e5de87a09bc3125422f4ddf8f761c026eec00901e235b26edc8670b7537663d688229baf0e8c4474dd59986278a6e9cbdb146937464108dcf948637365228a129b97222c6528a349b930be41c64dc785fe094a6e2cccd111d370e4458dc1999a229a6dfc76710e5238652188e1146a36f63d6888a91231eb46518ccd112136ee35d888f1b7330c44f24db78fc61b843974d77890a35da6d7c0571b5d36d61f288230fc222f26d9c0750659361e2ea8d869b630d7c03d83649b5f11842cd4dad9b1621726d5c1b117ad36a62e788709b4f1e2c6d2c86310f9368e3d4870097cf2f9c0134da189361de425f4d9f8b9e2d726cec5d11b05366e03183149b3329244ffca2f13fd365e3bc887c9b2b0c542c187049b27174c43a4d918ba621da6c7c5d31b0d36361cb837494432384510884e9b17001c00486f499c7270c51c8a22936f338c4db4d8988c212e26c3c34310e936161ca888e973b2e746b94bf783622fda4e0c9c111c2278c35d4d8382c61aea6c0c485097135fe16288229afb19fc3684d7b8a9e161a6bcc19910b935de3f0872e9aeb15c40794ca78db61eac3f28ca70e0535ce2a785889ae3056435f4d6f8c6222726b6c4d50c0935ae1f58c2497f7219c5fd4d698dea21724c5ca4f083a237e46f898a9acf20544224d658fe61cba6b1c7e51ac319944534d5f8a9e18742c48c831125357646c8d469ab707cc41148d991b227ca6acc75710e1355e3a988709aab1fcc3984d538eca21c26a8c5591189353e30e888a9a9b1ea444f4d4b879e0d926a4c6db0f66119c3804d478f6222326a2c4850975350e36d87ab0ec21c025ccc005127e232651988c8971b058c21148cb919611945cc4951971a009a46ac951099a23544d34d418f4e1e8427084cc9a7f1e3c4234d3d80be0c4a622c063188934ee0eb87309a730cdc1768397062123ae475801a9a6f) (ReplayFast.packedGroup 6 0x3d767ae8f449e0f29f458e8f5d1e0d382e7a78ac5157e2b445638a8d15862b0430485c311563e4c2a88a49181625844e28e5b1ae6179c2f2846500ca01747cd4b159e9e2c5457b8aed15d22b9c54888ab0aae3dea58acf4f162a2bf45838a7915f22a4c57d88ab036231342a882ed1492291c56a89031c161b642e88aff14ba21847bec35911012c562a78f7d162a2c2c54a8f7b11553e1652486db12053df62a78f7d162e2a6459586090b860bb44558a49148e26e44e2890312c2161c6b985a70896179426e805d1f193df67c2854f1efa2a8c5378a97115618245248a47149a26e44e2896113d2161c6b985a70b52179435d846708ca040c0198f909efb3df44558b211eca2a227bec54f1ef73dec5234f699ed22e3c7be4f9d92aa2eec69587a09efb3d3c7be8ac5157e2b445638a8d15862b0430485510b863e4c60589610b0e35cc2f385e508ca019402e8f9b1256330c52689e31156229c35d812d0a220a6c7af80de9f37169c2d48f8f026225cc06f8f9985de3e5e46689249f272afc56285c31586154430489c313ca291c2d385a90d721aec45588a70a0e04ac14d890111e226744d989271f2a179c4eb89b90b0e3e4c23387e90a713e56095803b01fa037a7c9cabf1586154456286090b0e11942464f7d9efa2a2a7c8c9f11f1e25cc17988cd1ef223bc3ac87b5139d3e3e36c86df1ef13df65548f7d15613e362868f8b88d6263c4cb88c50dca12327c4c3f11c753df65568a711efa3e1e5558f858b862aba7c1c973148d3df67a78aab155e3d962a882ed0c123df44e189e50b4e16a435c86bb0a0e04ac7b28333067232e42f389d713723ddc4814cb98256036406e8165197202427b2c507036215447c186dd0dbe3ddc4da89bf12aa25b42f385e51c6e036406e84db1ec93dde36f86dd0db235cc02e8f769f0706c42a882ed120624a442789d711ba25b42f385e51ae6277c71b80d909b6018c1cf8f8182ca3dfe46989329efb15447bdc2ed0db625ca7bcc50d1eef12347bac0051339382e17689731ee61b641988aff10c2382a7b9c2ed181625944b983151c6e1b7436f806500ba0e7c46288eb1ee3186c7b7c4670b0d3db63708972934723344d14f6b952a196c5494f69956e2d047a94f37967a2c8479b8f679b522bda7b2c39f17093d8e4b18f618db62882626c3eb189a277a7afc92316dd3d7619d8a91152e2a647adc7651b513d662ab85a89eaf3d5c1a0833714dd3d5e53a833b151d3d56538833b15153d4e5388a8b1ea30cec43a49df872e277a7a7cf4f1ea22c243368afa9ea3197c3328af89e9f2c84583865b16293d3658e860d16213d2e34b8699005d3d2628f8529097d3d1e00684590b793d1643a887316861d947a1ca7d0b9229e27a0c5350a66254279fc07d079a0ca279eca71068a295279dc8530b2611443014f398f622ac279bcb2b0eca2a2279ac14502f93cce24087229e630aac15781a29e5f079c3a84f2d8eea1d1a795c14f01453ca60b186bc9e4f14a42514d558dc23552792caa51e4739cc4554f199e323c863d88b2a9e3f328c55a4f1d8fc61e7a78dc14b01e53c6678a8b2a9e2f1b6c3d887009e2b1b6c3804f138f5a1ec45924f1180521a8a34fc2fb10b91a6e34f802b0d353c3e23d84b89e1b11c425c4a2b945e28aa785c14f01493bde37887469c871d8c3b38b269abf0bec42e8199064d3436194832f05f6073a640ca71067e2952522cb170baa298a51ccab114462a2a517ca2f15f617345304a338b3604842ca4a3185fa159c42e4a2f8b92175452e4a2d80f60332508c00705fa2842515cb1d1606172c5344a29952e2a4c2e48a9e944f0e8c3dd8a23144b321444649d3832e274a511c1b117b9286e3aa8a80942301d44f5c32b065209fc0e749df85da0ccc4ecc1b1062127560b1833f0845274e13981cc939f06bc5eb49c98eb2390a4d5c6f11a1926a62e18d5e934b1d546404981853e3bda00dc981003500164c0800492bb26044ae493b930224ea48ac981122923a64c088e8921b2604486402793be009a468c9df11a126864ef89a491e3284447848d39422234a467ca11119d0bde51682f6919b28b4466498d945a273a49bca2d126d24465168910921328b448448e7945a239a4bcca331341252e519894a920f28cc48349499462252249eca311279243e518890e920728bc48149739472288a4b0ca3913a9257e51c897291eb291447a4955948a274a137c98d04dd04f64c6813c92a726344bc491f931a247a28cc9eb0a31043e4f5810e808327ac020492d93d62762495c9eb139113b650d84ec853b286c14e484f9456213a494ca29109d240e512884e91ff289c427451993561462276c9a909d90bde4af82f691fb258417b429d92aa0a72137c95304dd04f6496813c91eb24ac09e410f9252043a020c9030081009e47f802691e323f4013401b91ea006a477c8ef0035234e478801a800b234c00248d191a20012467c8cf0009233646680049e131d6c3a9875f1506072423f872110ae1bb4377800d00ea167442c832d02461c941418501004538963aa8e249c7f1b6471f4f0796c22c726d6c0511b59386e2b88e1a9e0b0cf46c84ddd8ae237725a6c86d16991cde37087369e070d6c75a4e6b8ede39aa61bc787186d3c061ad8cd898930be46244dab8eb236aa68cc6f31a3134763798d1c9dff))) (q (q (ReplayFast.packedGroup 6 0x2924176857d15e62c442a886090cbe240c2f385e501b2037406d82b69f5b065c39142b7889a291c4b08a4f1a561ba426384c90f2a232446288eb16de0e7c0d682b704dd15f67d6865f0af93eb67d6857d95d215f47b28b0a9f9b154c2aa88c48afb0bb436d81b110c62924523897312ce38a443e88810ea60cc4382857d06293eb67d68fcc9fa722045538fd186b229527e6c863149226e47e682ed10fa220455485510c122fb469a8fcf06b2298c3b68a649f9f2b6c3b68adc9f9b218c52788df149227fc4b383eb072e0ccc20d8e3703fe0b140f98d5510fa2ac43b6877f16593eb652382ed0db625cc2a88aa89a6b174469a4c4d955e31345454fa38abe23326d7c34110e531365388abb1f46145455c82ed0ac23eb462686590cbe2c2c58886db0362218c6d285b711021d4c24283311b5e27f46b28e07161931367d68fcd0ea636945938e43189a3f3a7e6cfad156206c46268ca71f9a291c45387f31f9e3e1c6d38b2c9f9f2b846198b349f9b3eb45588fcd0662384455b4fcd83621b6c17685611b5d3f2e3b288729f5b3eb43a987650ebe2c8c7038bf31f72053c37886f30d4200347a4809900293f263c58b389b5f27c44b287051b5e0c527e3c65f15593f06373855d12e53ede0ed81d916e13e8e7d185151f822a845438b3b06763edc5988fc58ebe21ca7dbc6eb0ede21cc3b38b371c0e2fcc66e8fb69f833efc7e04fc38c92399c60a87d511353f062b0847f0b2a399c3ea872504fe226a7dfcab71f7b1d4c7ddcf5510e53ee67038bf318e614b47dbc14f0d413ed6390871d050207327d9ca851f362cd27d8c2c508353eb619d88729ea33d442cc4fab873e3ea60d683109f473d9428a49d5858a27527b2c863187d3d462ca80570e2a0c4c1ca88a09c17229c651890f8fe62cb228ac515121e382c55c4f378b86153c5248a4d137227147b289029c173e8c5a08e0b167a2a247a88aa29c173e8c5a08e0b15163d3c7d18b411f522ab455782ed0dee155c79b8bed1f593cde2ab8a49149a26e44e2890313d2169c7d5887506763cdc53b4fad8aae229c3f08fad0dd62aa43048f1f0f9220f438e853108c21ae464f85869f5b2cbc7a88a809f533ea46ab8a9e9f533ea47d64faf99462c6a7d6c75310e22c427d4c2ed0aae2fb47d44fab95e63cde3048f369f531d4c3b78fa790e22cba7d1cfa315753e964ba89d71a560dca7d1caab15162ab41768f4f0aae2fb47cfcf871565243e28a890f1f3e2ae27d0c8df149d3e7e23f878510fa214442987210e3a28cc3e98ce49f370b14199841a9f2b0d644434bed8dc21fcc5f64f93948e229a7c8c76d1f17218443e4c8f8fc220f2487c515121e2c7c5508b3b160a3e44543490f921e29bc54f8a29191e3d167ab8874991f30cc54e876710e1243e55d890f160629e419d88730ea61d9c3af847f16023d1457f490f9f163d3c48786d71f262c7419d88731b7e1d4c6478b1a9f272adc7c8c33b0b9221d2487c90f1f1729f454285c91ea5243e176890f12e63e162ab8aac921f291c487833b10ea21cc6df85c90ea61d7c58d847f16323d163e486eb0e39243e4538ca30fe62cd459787c90ed61a6e3758c8c8a2b2ac434d8367121e14547a28a6f153e28a46a94f7b87e60fc44a84f4594e22adc65cc33b1e8914567a78aab155a145454585571972172c55d82ed1f0a3dea7c3c8611b2d3dee1b388a71e4a29543f98f7d1ed321845594cb985da2c8436d8973148e229c65187f316361dcc58c4515955e14545454be781ba2e1228ac51514e124ae19883128a2b145417685570db625cc523860b91562aea28ac1b105da155c2ba86db144224a44b98ce313c6258c495892d148e277c2d48abb026e0fc4453851511e223dc48589330c16179c35d80d917cd182e176860f0c1623ac1cf83171c6e00cc19c806897cf0dac0b283391c6d2c561f888a70a2a2f9c246490f9ed20f9458a890f158e2a3436d8abf1586154465c8e4912e532e636d8ac3158a2b0432d8abf0b86154430489c313ca16a435d8e4902562afc5618551158a18245108929136a24b42c485e700c601747ca892512220242487c90f15562abc32d8aac921f243c5a08cb9164e29fc7a88a989ecb27a42d38f379e0e1ae265ccb41197229dc5488f5115e532e665c8e0b960629e47a88a929973382c65c8a6f1eb62a7a65cccb914f63d445884cb985da153c3048f65150a1b6c510892913c624ac49686bb1dfe34cc2d48cb90bcd382e53e8b1d1ea22a5a487c90f1c162bb458b85c315f9382e42f8f8714ee2bac5748ae71522172c2ab82ed14b6220436d835914422b4c4b189de921f382c5768b1715322bf4585860905da153c4878c0b12c225cc2c485870bca113402e84dd1e6d3d763708b229e6f1ba4002c46b000a2652487c54f05da18244e189e50b4e16a435c86bb02563cdc51089b50b12161c031805d0882138c235898f121e024279bc6090d723c1c4da89550bce179406e86e108961ba47bc4f078896141c2c4858700ba138c7c54e0b95522aac5568aaf15163d945384b159e9e382c58a8b411e6e22ac5248a47149a26e44e289e91e0e3dec7c98f9b0aae169c2d48f9114ee3d745794f9192c218242c485e50b0e1aec0818033088e13747c84f9b96063d7453c4f93964e3d7453f4f919f223e3c5378f8d85da25ca7bdca7b1622) (ReplayFast.packedGroup 6 0x34d47f1c5530aaa23227c4c4610e410ae61f98f88856f3f8c15b82b91575400e1cb9002a017153c5834f639ec60c52803c9bd1ae53d7e51089ef0e050ae615c8f5f200e3d5454250079ebe0ae4800c33b156d3f3e3f98b2e85331f9459a4207851e0a641034f619a022c9a231c55308c6161a7afc2b9182325d458ac5cf156d25d643a8ab68e5b142c35c42b985da0d9c53882b906660ce45538ffd18221cb432c8665202640546818cfd200225d47368f6113dd1cb61768a7118220ce480a8cfd201e25d44f78cc317fa22ac1f98f5f0b86153c2d38a210e5a112c58a4f5f9a061f945558e1114cd30461988cfd1822196480981b112ea27bc5fe88a907ca1b6c510854d1cda225c8034c1199fa229c5248e29202a30426f6c01b132a11aa608d01312eb1ea46f642b994e20ae47af89751f9e196433288a519fa0bb41b38c11113a0e5471b896312e20dd406a8601175a3052608c607201e1ea47fe8d032002018c6088315109225a446d8dab0e061d8c80b50018c76407a7e7d00f14e233f47e78d031e3d3f3e3d48a491c5237b24baca7105723d7c1768fcf0cb219944529011201625d44c39001113a0e541ba80d50bfe15a4555500186ce18ec31e9019072e321c800501186ce1f8444d8899072a397c31e8e3707b2259413d89852022160c800cef508360b1480050118f1620fa7e7ca711ebe3f3c8058a4911560fac80c863d2036404456d501b913a0e54538900b149222ac1f587a905da27247c38adca033321c2c1500b9c52259c71b8395072e402c44e4fcf86ce226c1ca8e3712c62ff47924f5f8362403c7af81b11e4619643328fcf20321f543e48b951cda15a43f28b00a0332bf42b48e6d0c7a321c8044fcf836206943f083671136226472f863d07b209ec80c8adb1f9e406c38f8adf0dd640863f48adca033226c13d88990c7a0e5445286650cb206c43f08367204225944c28ef508364064162901b2001408644d827b113218f41ca81b10fc20bb41b3831300c6406480d901f8fca400653390011601406e3bf883ea0332bf48008a62a0231f246518ade9f9f2b6c7e7877f0fd22b7a7afc1b1201e3d7c1f9901aa01f340468190098fca2c927afc5dd148e257c5249009154d160e3f28ade857329c42c186590cd619a433282b91ebe22a41f283f11cea404c1768cfd201e258c4b5891d19fa40447368f618a9a3d82808c607112e2e5413e843708763f440aa85d100c6304405988f10aaa244c04a500f85da38dc18a839500c622747e89007886e09f45ca4f5f9492292c714896714323fe47d58e37072a0e5c44e889b0c7a402c7af8a4912ce38dc1ca889b0f520e5c44e8e29201637b680c8dec857329c40d882b9202639d215cca71035a06c42c186650cd219ac32c8a491496259c50c8ff9057233f47af8ffd8c7a33fa7afcd01201e2bf43a98da4857329244b38e29034e0bb415c83f107d62b5447d85691cda402c44d83950626017480342b99492259c7fc8e290bba0ae47af8ad520163dce2b48e6c857329244b38ff9148e257c17685dd11360e54189837500ba03844918aa7149e237c20d82b916dd160e53882ed114e29245238a4f1c52259c46f8fab20220fcc7fe901f1c6e0c541ca8063113a226c30387a92016160c79b8d0114c62bf4708c3591c21160e80c87030e1221242c18f72a03f0fcc45381b12026406e52788df1ffa2a9a808c5dd14e2229c5248a4712be40244b38ff905da406c73990151c6e0c541ca8063113a226c303863d2021407641081ff104d406e2ee8a71114e2924523895f2012259c7fc82ed203a0e5471b831306ea06c402e806301c2249c80f83d107a606c452489671ff2292c50c901b201e2e5444c501f85da234c30d8f3715aa218c7e9501d8bba29c44538a49148e257c80489671ff20bb4714889d1136181c31e900b202a0c540319011a022406480dc7531a023e5453150198ec61d6468190179f0e2cb2808c0630f5229344f48a491c524044384858308ce3e0435d50158362404e6808ab0a023292c50c900f8f52321c6808b25201b208c41082bb1e81402e3d4863d172a321c3ea8adf15b61b6c0d887630e0540264b38ff905da0fac1cb8e3706260dd40d3805d01c22494803c8cd200b154c3738902a007018c77a8c6d0625400643185690b7616dc04d809901e61814291845509a93ffe2a785a89ffb0e5c0ad841c9ff7153c4814ff985da0e847fbc06506253d7e52788df148e257c524896705da0fac1cb837506e60c4c20d803501c20a247af4ff5828a10ea7f9c31301fe0dd2270c7a109c21e9a7f8c47f0b393fbe375876b0e3d3fb63de853510413fae0d887089fd33fa45244fdd87a630545d684ff0c063f742ce4fe992ce0c4c02b85989fc70adc55c8fe315513f9e14a8c569fcb242447d4e6d913a226473685fe994f1d8c6534fe386ce39ba7f0c5251c8139be31b889d11320a0c2b18e6f189a047c0118bad0c063f760228f1a989b158c31b8598856f0adc54545158fee2dba15bcaaf1576313428a8a711fba0ada7efc61f0c362e2a7d5c2ed1f553f76538833b1fb72aa47eac5cf10e90ade15b8fc71fa93f66222846a9faf12144d24fd5955a2adc45583eb10c62aa47e986090aa20bb419c80631a6a26d44df895512da179c1b5831298230ce42bec063182234d215bca4712c2)) (q (ReplayFast.packedGroup 6 0x38dc1898a23034a015c5b28ab69f03197c39686b916de2e2c46484db0aba179265cc11d01a52d9643987531f02215c2b08b6519713e062768ab09e77183432f8dd71da33334455479995520bb430e8dd7147628d44aa8bfd155a197c2a888a70bca1e644814c6b8a2211345b840ad815a2aea5fac131007603824bbc13b0cc62dba39ac6d90eb21c12056c0ad155d0ae631488d313b502b615c82b7015a1cd4538492591de24dc6a381b68e6b0bb41d18aa90e6a0cc419d8339124a22ac5248a4712ce257c1ba8373186208ec06a856305da0e8c6eb8607156e22042cc859510a2215443088631e76295402b806f1a52180c18b800d0a4a069435181a3005207b2492c665156e239e440886315551cd655485630bba0bb41d1892511ce0bb41d18dd70c0e1cd47f488aa8e6b1cd4492c2ed074625da473ca3b146a259c4b88bfd06260dd445580350cd60384492890911ce01a258ac5d51a65281629c86be92ef3b4451d8a3512ce25c47f948ed9da2321402f48e78cd219ac17683a30e6a28ec51a896712e22ff4189837506e622a402c8fe68e6b19a433582ed0746375c44686210e6a2e2c5b787f911522924523896712be407c1ba473585da2c52056c0ad14e1123e51f89e90d7502b615c82b7015a0cc42478aa91102221c430886315662aac39a8665146a2ff43c588a70fd22ad239ac7530cca158c1f883f305da0e8c6eb8ed10c0e18842cc805711da229c524896713fe0c5c0d681f517161cd42448b6e8a2b00cc2ad85a8891f0adc15c9001015911b616e8846815b11b4056848f07460bb44b3831300ae2aa42b1859b08fe28e2247ca3b1492375c354848e898b2ad4165c773156502b62ee851505960e8c17689670626016402f8e37034e288c7d5894510da0fc41f988e7147a28d451f8a0d17fa27a426288a7015a23ac4adc7f711ed02b645383eb07e20fcc310872d0d761ae401380ad1e82250c4ad8a05206113161f883f30cd2229447d8b6f119a2e2c26287b70dce1e7a473c3a305da259c189805900be015c7d583f107e6375c4468621203e23ac81588f70cd2239c1bc8953149e2fd2473c6070f2e240c2ac8aa90ed3391c55542cb92ce0e8c176831310da17744bb8a3f13d20b2c31181030d76199481142cb92ee28fc4f48a3517fa259c7d583eb07e20fcc16586690e5a142c3108f810d7d0b2e1d189671c6e069c51182ed06263eac4a288f1004e23ec5b7890b1266250c4ad8a0511ce2e2c03481650c4200e436089031e821b84165800f0ed125de1d1896705da0c4c7d583eb07e20fcc6eb8ed1111a188480f88eb1716234c498890b02ca01a401c88f7120619a43cb837912ee254c4f48a4f18d5145651d902e891f40b4453446d87460bb42478a3b12ce0c4c02b8e37034a288c4ba851510e611b43af876701f621cc3a99032a06b11fc392503395622ad455986eb179514565798b270ac613b623f859a88db0e8c51d896714460bb41898fab147e27a451a8bfd12e228f41f883f308da18843548b8b0a2a229a236c5d507d60fc41f9846d171624c45b781650cd2142c35e446d8baa0fc41f982ed074611b445387f711e2242c0348039006a240c3cd837888db17541f883f305da0e8c33486ad11e22404485899500d21edc0018039006a11b448183790f3a13b2818c7f305961da63b481df0415123e1f883f305da0e8c6eb8ed1111a181c310902f12ce3eac1898b8b11a6015c4cc890b20621aa435990330baa01a400180391206123c5b7503395e614662b18598891f21cc2e4875f091e23b43ca88a70a322932818c2ed07460c4c02b8a2310ea2bcc59385631fe140be52483a3111a375c3108ed107e20fcc5fa83f107e619a45b787b9171540b61f883f311d940ae71b8fab034e2e12814c55b007616a2813c4790b29407e1768fab0626234c01a892701c12fd647688a685730ae455d4885825a1aea15cc2b7057222145574b159f56098c5fa8962910b177417683a30c3a375c51d8a3512ce25c45fe837506e622a44558c79052a19643358669162a40a42e8901f14f223c42b48863124e16dc813849b06622a0444287e90f162a0a80fca3b074640ac1998a55203e2a9a815c96705da0c4c2bc879b120540a630e8dd7146a2ff445586690cd622a41d182ed12e20dcc14a83751476259c4dc85dd182223c45b7892701c2019418b858903123f8a627c065062d2c56334866b162a2a147aa8fd4962b177458a8c4ea04f0bb47fc831300ba0382627c61d1bae28ec4b389b905da0e8c5b789231822038403283170b12069c7f14c118aaa01742c442b9856e304415c8aae97df280447f46758cea313a231c67517de325a15cca711ce6118c19c82b90b86409680f8a548573118c19c861d1bae0e8c52a8a3517fa28fc4f4872d147627144b389b905da40940d8831700ba407c332854f057216a2812d01f0cca153c35c85a71e0e2882231c61d1bae28fc4f48a3517fa28ec4b389b907e20fcc17683a31c6e3fe47d58313034e017403184630b86408e52a8e73203f38445554c1194e22abc8008c1088c7118c396c6690e59118e47b846316dd0ade15b8a8a9fbb18dc44c889d0ac63f74736501b90c21d4280ccc871135405e44e889b0faa2e5280ac77518e5118e47584631191404e4bc8b6ea02319947ff42b7955e0adc55c500f9fbe) (ReplayFast.packedGroup 6 0x3e444c18ccb161932ae3368a4315ad329e31886cf1132227408d8c4f85060f623cec79d157130ee2b1862d0b311e763ce8ab486d327bc1b48bbb17891e76176869b0f39281e3b1826e932332ac33c479d8cb22ac43ce87630fca1b6c3d5826f140e27ba3cecaad0c6233f444e86cb09f630523cac08f0f2a2ad44c8879d194e2b6a4c8c33321491ebe32085611ea11e763c28887066242945534795815a2ad455c869b194e2ac234dcd130c8e33fa047c08f14e117ae3438683005d16b66a183a1992a328a1cfc8db11fd0b063f888a884031f4c61d41df8c82391a047cfb305da02b41b3808f0cb2077c8478b3b05822c0c1008b271c8606c41cf8b1107422bcc2a886db0f563d7a1d0c641213e1b2c3f287ab13e214c450a8820873f18c47b942c18cb219b458886311fba3d84579854f03621b3c0bc8a690672018c7b142bb8aa20bb402e80dd008109be0d88df08413190444e41df8cb22cd459b833b03be080668a8d1283bf3f2c592408f956a424417680ad1a7a423c5348179194629245238a4b1c5225144b3808f14322c0c84f8af303ee2c442a889030dae077c5f68b2f1fd2126c434876f0e9a0abc40986830a7a1b4a0fbc6310cf61b3a047c0ad211e0d9c176869b15e6153c35389f112ca25844b98ca31492292c5278945138a28640ef86f71ec22c443f2900517da1ba4104826f0f2a131c264879d03ee208c41082bb0a6e023c4d780650c2a26420fbca1903ee08141008827074214dc14ec01b136507de2a78ff921523dec04781ff03ee0a72137c5eb0bca037406c8611170908261cf81ad058208fc3d7826e83bf29a40bc82ed0d4e2c9c72181b10dba1b6436f907321520cc41d085ad171623ac472893f135e2314007805d1a460c5c15a8395041210e40ef83e5004a14dc70045ad84b60b043df8e65105614c436a43a185da0e84627408f971623ac4cc8b6f118a123404785aca1530bb47d58ff9062a2e1c475507388ce1ef47f5469b8d36291c6514d3d85da02b41b380a7067242a400a9073115629245238e291372259c4e28fab1a7a42b4581909f15e6018c18a81b1164e3d84588855112e62fb436b8b2f1fd2126c434876f0e9a12fc157853d102541ce854833905da0d9c3f288a71492291c71489b912ce27144b08fab1a7a42b4581909f15e6018c832831506d60da40d88f611622154483985e709be13247bd509f8c82427c83b8b271c861184858c6db215f1eac38050ad86721a6c57980630b8e34dc2a78fff062a162c4b9808b034e11142738b848d3719047ee8b110aae25cc5f686db165e2c9c34d90ab8fa6305444e50a9867236fa853c6110b0d42961f590a11f4222aa7d9cfb321470cec1998ae09f672ad473987e51152293c46f8dbf1f6542861cb8fb0a13f190484ec5611695426e56b909993be2c2a84bc0630b15425631690938ac62d2a7d9cae1072e3eca848cb3b166e423e19d8dbe9c031fc415d8e00a11b423484788eb0c421f04445508f8c460e9c447508d874a422e3e1888c9c6727144dc8e331ffd356e63d87bb1ab62f5a844c26b1119380670088a8867f0cfc0b18420a10f1efc41150858dca076439850838f5e208a840c7f315351a6e3b7869aa0ff123c6eb507d8a6a13a4410507b8dce233283cc6ed0dde003283bc5610b29024e0198092a0eb1b645995073941225842f588490f4d24ce4998166a0e3259c189506f87e60fc447b89ad0c4a189c7bd87c3058214dc4134ea787463a9a836ce030746291c835cc31197941a63c2871ea0cf32146eb5065867234b27eccc85062526464dc89911fc6240c7ec858ca0c73cec80288c8a0c31874554505f8746375c82ec88d0c3a1eb4578505b8ac2158c7a745598ab2169a82cc7530eba3da444150579bae36e435c505598622ad4829c3a319793e0619a8f80994f06c4653505183ae31ea827c54f0b4d41363bc8c7294870fac1cb8333058a106c5218982a093036406e9048a0970ce469e8fab17153e6e1cb8f9aa09301a44828fc11189411e1f588aaa08b14742a550439e36180a818d0310bf9410647b892f135a059400c8538a073153c5f6460f8c1e40e281fc6db164d3dfe35d86b90256059429a8f7ea07b0fac1cb8ef497ef16545a5846117ee2c9a81dc6e712e540e606c85e69fd31bac7f450378fe62cc2819c14b00a940c60a58602a05f0594499c8f1126540b67208602a057044c022807ea047166469485fd203f044c02280f320031144278802b09a93fce3f28ab49d9b0bb47664fe98ede31ca7f3cf410d813b361d08ecc9fa713ac5c54c5b90d2316a69ec2ed074234f27c0c2ed2005098e1d2888d04c60dca79dc3f307e22dba635c7c7139d13161f584c4815b02b454544c5873a058c20e40ad815a2aea15bc5c9160d02b65388aaf098a0cc405682ed056e31ac556860d1bae28ec4738881110e155c430890315661e14763c6d9156131ae80084c496cb187476344c5898a29c2476c55100ba240c2f2818b18d513162628aae8f3311fc68244c5815a0adc2628f3b15591316262896d1482375c3068aac898b1e645b283eb07e20fcc17683a31c6e3eac18981a7155a183432f8dd7146a28fc4aa8bfd13d23f4c47680591f0202c435e850b1e822dbc26288c90aba2fb27e9c0571fa628e442984ec96cb1e6417683a3155a18346eb8a3b12ce)))) (q (q (ReplayFast.packedGroup 6 0xe4c13a83e29d4f0e3413a839285230a440c682469c4b37241c882a91da938060e4871e9bff0eb419981b11a7937c63b186db0fca1c046adce77073f27c450a426f8db60e7c1374d3d9c52259c3818d2d90960c4265ac8ad1b9e39da3cac641113222741418795004613ec36586d508622e0e0a2817a8f2b046c08f87949447137423449fb873e1c024acc6df05de240a49cc1ab1705142e1d987c7111909a63dd86d90eaa1fa449c88a712b21cbc71f8e2513fa27fc27389f11862285c5eb888d10420434134801b0a161aac4d9853692b31fa449c88a913f6229c3aa86d90f76256450b8a151c5230c45eb870111162234273810d04d2288a4acc7e91272229c28988a913f604ec3aa86d90f76208447b8901135a26744ac870111b628f444584e50d5614da4acc5130882138c24586650a6d24e63f487550db21eec5248a47149638a44ff8c3114322f5c3808c7b1ab6222c446882304d2061c273828b021a2e2c479895912720b1c5bb81b494472e2c51149fb8fd21d543dd8297051a31ec4fd8822991f34442db4bf78746184c1898c0f0b112e261a58cae9473051c04f4a238a2604ec5b7405980b20bc418948e79e7e2f4a2f4c7890baf004c25e45818dc22e222bcc7170e32140a1b8c47b20ed080e2bc8ab1156e16041b882030bae0cec10280ad06ce22241ed85490f02239c51a8bfd10e621d43af85c50bd205e436a86d3024619641f088a70f9a323a2f4c01514ca32d452e45d786760dc41018205015a0d9c44483db07460bb44738a3b12ce2f7418981a500ae2aa43c0847f0b3e1c9432187d88b030d9c1b8888904060f6c1d182ed014e00542eb906512da29042c045d7840a02b405380150bd2175c57948ed8ce2325a2f4c205015a029c00a83390a921e042eb84bf10e621d43af85cd15de126c57345818746081451180ac8407080c558857997e22ada101c5e9156e39cc19d837107460fc41f983e5040a0bb405688e7147628d44b3895517fa2f741898875040615e448186d7034a1e042a4871f0b021f6408e86330da6196445388ed1559239e05682050a920e8c6eb888d0c0e1ea436a8179002a239a511cdd7111a181c3d488e68bd339cc05683e50bd2288c5588d2d1f962ada511c0ad040a0dc40538339002a2fdc2a48a391446181c51d8dd697ef2bcc7e58aec94470ce44b38a23164e21cc43a87530ebe173425f8b2309362bf251cc54906720e8c36586d50cb205dc51c896912c625b446d8bfd1482229c44687e10f5220f442187530eea0b744398b2f00462fdc78785610aca3c9a51cc339147117a610280ad07ca17a45544d2d86620cec21c817914d117a63c085490bae00542f48179108e1b5416e8cef8c8618fc01149d78a8233ba473c5490f0212fc36a8847107a14ac0b8867985ae00ba2f4c7d90c8616021b8c2050cf22ae41b88aa9186639ca1b8ce730ee60bb45598d03155a154437087f317da288448186710cda258c4eb8a0b1e76239c7d58ff91716184426384e106e217a2691c7751079329e2408dea96ff19c44534679840a02b433c8ab716fe329c55c4d158a921b52653c33b03fa3f2c1f58ca715b6298c1e88c1502f23994689c5470da9329e19d83eb06ce1f246538645024630541ec827f1fde3f1456e4ca7867639cc4398753182a151c64484330da92dfe19d8fcb15722ac41f28b7f1ce516063ec81770b012fc619d8fca96ff1e043e488a11cca0b7421d86c9108d278616e843a914b15442f34679956e19e455448278ea621ca33cc33b1f960fac10280ad1572190444c8c330f922b6a2edc2dd1085175e2a48bf08b0310ec41d86d4840b023c53842038626160443a41fd8ba634ca0dbc5c51ffd069e3b08a7e812b062c0db408f811e02b45bf8ab5012a41b205ac101057102566538ab5012a414c51d8a3517fa28f450c80b510da1a9c3d689b9067222941f883f3040a142c83788f7135a27340d3866d0aa214dc27185db0b0d069e1f983f11202278447d82ed114a41bc4dc86790a9e240c41384e30b1a4014374805d119902d645283a305da414c51d8a3d146a259c50c8bfd17ba0c4c0d3805d016a1eb480e40b58a16418a04acab5194e025419c8331114a0e8c1768aa920b2414c51d8a3512ce2ff405a866d155a30ec02b831703f605a63d68e7e812b329c45283eb07e20fcc55a886d07460bb43538aa920a628ec51a896717fa2f74189805718762ab4338866d1e7623dc478892f139a244c05a904b00be1f040b481fd012902d68128e74812b246c02c80950bae02d20fec20303fa39fa665c6e312052dfe55a908f156d209e1f883f316fd08164108205104d32ae3dd8820994f3a9c55a4c1b946a25542f24a4392a62902047c08f14e1262646e89288f5f05e4367479d866a34b23cac6410b3e166436a8853095e21f2047c08f015a1e543ce87af166e290c57147af956a19641b38ca71956239c3d7896912ca236c4c28c1b1312281c56d4c1b87d642824c4c3670cb2329c6558c1a91cf0cc447347af9956332c3d78aa713be2ac23d7c65905da3e443d789890aa2306c1f583972142261c4c289831206257c5fe83730f3622a260dcf6515a926265698aef07d642843f48c1b13051ebe7c882ed0c821b2c29887af15aa2bfc1f582c521421d743f48dff13111ebe3d78da499972b5c84d83eb2142) (q (ReplayFast.packedGroup 6 0x1fa8f2ce11013d478e6cc88aea3c3153c5104ec18cca153c30e85a71d82222a8efd0591ebe12fa8eec26704da108a8edc6591c0d476636c8730a3af07540d1511b866a446a8eac65f114d40462e19010a3a70d047e551d1949622a2776c7e51dda39da8e7c239046e06540e94d3b9a76068a8e6c8ab026e16a240cc9b513722ff451d88a710e2206444551cb8c4e223a4a8c2bd12a11bee37d846aa39315bc42e51c780c60c628e2c08d0cee16a233accc317fa19d25cfc571173d470e0e1832ca3831fa447088a6a37f292452389b91862161c66dc88b08c2336a8dec39d111946ee42d856d2373020419645098a12145c4104db59b6a106a8dbc2c5084546d619580431cad46ce22c84a2a36303c41c851af8f621c0a484c90900cd0a7614e8538a35b1eec5b651ab8c3a38ae3d68e2aa353184c44551a7a21a10728d2c4530905468e078860291af235c50a51a193e2270a88cc5571f0644628cfc7a910811d3e428874ea33b034406980430149466e03d8598a33312fc7af84c09287009c4a181dca32f0b7c41f5195878a0be41c551938f561e7a8c8c009010146261958327023e46228c7c2f9064e46361e083c30045462e17d86ef06560c9c38f8721023e13fc8c4c28300450b0614682c0a30f21541c68393024609d4011518586a20d4c00a5183877a03a4092518185e22e128bfc015097545f61a68fd11ea22a2a496c92d149945ee3778722a2f315c48bbc56f001945d6280812300453e8e2ae8fa2a2e721a424d8bf3202a3bdc8b8c0990de600328b7c5490eea21a424d8ee322e245cc8b7917509060f7427f917722f200bc34386cd028216fa8bcc8010d0614ba8bbc8030e9e0a8442051758eea126c8b7917310d215845f98e07029e1a0c0178d19001a010c2cc5173a2e21dd424d85491dc645bc27e8d0b0c862fcc7038023029e1a0c01782d11a1145c63ba849b0a9245bc25f88690dd63fa466e874d100600bc34385bf0136027400a81e3001945be434856b1dee16dc40185eaa2db45a43238e65190e45ae1e3889aa2d3227444c83c9190d459e71489671a5a1c128b2c5490d95458e3bb81e50e9145861ff88be941f202c1fe88bc92a70b7c42343778db61ed411f87a506ee254c50746af8d5e223c35488748d5f290446f88750d5e10728afc2fb22bb0bf4006515b91523164096828f16dd427e2b1909f1a51327e2e1806522ae327c6b951598a6a186c89c515782c2187c35d504b8982412c25e5155823e01fa8a9c32b0092395a4a8c2c312a115662208558a01f018c0b19131224a02dc80788e5002145460918117071d42ce8598d72a29f19b4453514d84f60b928a5c11501e545261ea8e66a28f0f3c08e889ca28b046421d5143823a05f28a0c11701e9387e1a48e1ea27f0ca41968351039d44f64348750a27719dc1f788aea273199435c5137875a225249cc46708ca24e2899c5ab0a2616a24e7cbd7139e44ca103c1db040e1cc289ad025113906be0d7913383522e12866c54f0b1606c48988465062a0c6442582f1219a1c0c466826d11dd44c60d582ef062944be3c68886a0cf419c5ee512d8f8e0ebc446512b8eca21e2894c66d1945449e3b18dfea24b0ea40d98318827b036c1f4813ca2470e5c17689c8a24305c421e511f82c602ca88dc61d223544761d482bd1e81446e69b884d1a69446633688aaa22f30c46a351158aae196c2d451138c3a35ea097c485097904b6096812f1155444629384d4a21f0b141d68e7ea21b30c44c2510b8fc6208a884c7890e490a5e14b828b0835441e36085090a71207640e8422a20b0f1419651038c26223a880c5510c2616227d4c3a91f5143fe200838aa1fb0ea41888265083543ee30e8dd6a1f3187469750f78eee1d2287ac2b1081943ce1d6841a9fef0eac7fb50f182820292877c8ab18b2264269bc3ad00c6187487749bd80c6171c4de8d36a1df0c4c4b38a3b1a5d43b63c58886a1d707a43a8508b8766422a874c5630b39439e2e28874a1cb189444550e386561096212832ca1c3110c2664bf78aa22fda86fc42b0d9d43761ac8bd4a1b7214c45d48858cce22124bdc76110e10ede469897b076d436634a85fca1af18746de426f8ec609ba5fbc06317ed42de01490b6a1ab0fec1df838aa1a70a9417150d18b8a35ca867d0cd083a041c0818d72a19b04340848d72a197215442d85baa1930d5479a50c790aa0fec862c67f117d430e3ff90148df730c44458c0b12e61bec2c350c182f210f285fc8e5001d1b7636e86df118942f61ad8880991f215442d8685191d289651283129a7b06c43b182c51a7a261c20d50bb81a6033c0a0817ea08b12f482284c0a173170c0b189b71a6d42de0158810a16b0fec45f50b3982206cc0d590ad80ca42a62338465170942965108a349eef141c7bb50a18dc2271a84fc5250c05426e0649097828a05fa848c6651e49423e1a28874a0df0d4c836c07b0651418e00f801d0fbd41663c584c0a097115c28e84a296e3121c2448b70a04b0f541eb802297b3226c44c83d507ae2f6266bc89b11321c7c0918cd6a03b0f1c1e48e67004613fc44c50059cde18dc44e8899078e0f247d9c4ff00453eae2a886091a693e462a785c7212d3dce51d888c9ec7153c2e38063137a162a7b0c549097d3d7e22784a29ea3171c69b4f3b84ee0e4276ac855071a) (ReplayFast.packedGroup 6 0x45040298390a67b15c40064c6d883631b4188533b90c637da99cca5506862a9a5c1c6d517061b2a659cd271966452644d914911314cde13a8254a66b0d345ea5333879e2154193889b19320a0428087daa66306f43904e0d8fe638346aa532f858a0cfa996c1bb064d4cae44e8cb311314ca64ef86d918814c9e0e1872286db29245238a0912060db43d05325802a12e2991c64111314c8621388b90da14c7e42990db117a48c60a8868924614c7642d81bf07aa0cb298cc80b11793cce98c83d507ae3cca98cc85b065a4c642c78201113d4c6e1c8814901e94c6642d807d06594c5e1de83bb00454c5644f931387924c461e38022a61f227444c930d87920802799c85700460804799530b864e36c419653098db6351c3d88de2a60f29e43b28afca60b214c42b8809118614a43a853038ac22aaa980c0f5004605241e392ff849a0e2a97ec33106563d5297dc06f0b314be697c8a7f0ebe2c8a97cc7570eca2a0297bcb1d0c122c421dbc26d076d45061c8838b0292450297ac77510024bce24c874aa5e31b643ab8700a5df18e431a8022a5db15842cd52eb90b615942b392e9865606ec00652e7838a008a972c5c510e14b8e19b8b68a5c301ec47351af8db646ba96fc27f03a54b7637986f100194b6e812889b25b30a0419652d78d264b5634a802ea5a723245c582ef1f514b4673387dca59f0724700872109fe4622966c85110a6339292dc6851da637cc158840524b6050c2df92cb89561b4a964c6851da637cc2018bc91bf616fc963c56d013d239e836832b11ce4b1613f812307bd24c61418281065d241e4838930a587187469852c18c3a016c44592bf82b6199c24752bd8ade008c5ca84d10bf935f6309861d14f635f453e52bb83920caa95cce7b10414ade29385690c0a2fec2fe92b5822e4942959cab3155e2adc6cf8ab4a563010c04f52af88020e2c15588c29db3054476c52ad90aa21643a68ef725570abc0f452a9915e36648ec51e38fd2478c63d50878586421a128c2a904a14a9e73c8cd699cb11fc5a5871d0e4228cc2808ce4a25f0d5c897503390b2215c0a7903297d31df45f452a585fe0032951c80b118549460a39250a54302e408c817aa53f1eb454e529d8ed61d2294dc0e907214a663ab8a9aa52f0ac40a8802ea52b125c2db52938f1e48a2948c15124ed33162a78cc4a51f0e74881528d901200ba945cdbd15394a260bc86d2a50f004c25c528587fe48c2941c2dd087d027604e800ca273187433285c30a9e29245238a4d1372271461889e91af635cc2d3888b111e44e4233810909121f1c14e51dfa3be4a061158014a4ff0d6c770527d812e00327f1c269153938ce71986ba874f37d466691bc84bf078c11a410f9b8234c202dc61d1a6228f45068bc5177e28d44aa8a19147638a451f87b10db646b46a487031042208c232818904be14cc1448f4116de252c4bc8fe311922f3c26680dd00b6183c1d386b1021d49ee2948c6ea4f309fc1c552778cfa00ba93ad1bd24e733348235271901600ba937c807005d49b63c5854921da1b2c1ac8357002a416425f926b889e342a934c78b096d499e2e1865b0d71499656e8ad915be2b6c5698ad50db218743dd92638a9e4986852888aa4bf2b1c0d88a72a4bb0ccc538525b829a101292cc6050bfa045c0795257803a195a92ac0291021494e56587bb158d494602580f2a45f22fc91788baa49b49345774b658db22d92927c6d91c59493654d8b1915ba446c532524b953a1f8c54d4b658e5e1d643aa8a8296132d945758613161149260d281d7056a08c2923c4f309a94916127838aa48748fc30285fd022e490627c8656a47f146c277854aa47b0f7430285fd022e48ee27e8656a473026c2dd4bef97de36da88fc5d102c626dc69a4cd580c60cd488f418182fe060408c8cd4a46f0ac44085235894648ce25e84bf09ee120a918c3fd005d48be0a68bc8a45b118425e522b802608e2914c013046d46ee157802ea3272d944455127a24e2a02783c8491e0d080e1828202811f07c40474df18f5637c2848c4112121081645182049e8f0c148c9480f8ac246ea406c8511e8d1d3e08980228e971d3c3a54651901a00b4407464d8c9a007c328420383e2080a69ec3331a79023e451808e9c67171c7194205860a08128c9c8a301592fde1768bf6a2471b6c8c9508f8666448a69bc3351a6d3ea61998fa8994f1f2c65350738ec641ca7c7c5cd211d3de62238f78889b11347c74d658dc235927a3c8571e8d31ae3ac8c6a98ef219c63b51639006458a797c6f31e5d288e2218a22a44f217c55d4a39809628e2912c461096d488e25e851d098148861998a2699e333c4017521f90122f1c637874ca43b173c43c521b877e227290cc61d1cb5485e00381c31cad485617f885ca427219c2b0885ca42306543a6520f800e01fa906c77f17d5482e1d18a24a41301ec903c34f06554816303888aa4070e8c446520190ca21728ffc76f0e911db63b68861110547f646d8a3d1a6147ee2e49114a3f3065c0e751f7878a227a7b9c07b06592fee2b48bfa9bff0eb46ff8f729d93302c4f88ec8a3eb001c04251f3869e01ec770428d883a108c14682c8a3e30fec45e51ef8f1639728f6c4a309753b267648586830f1b7c0c3870299db21943ff8ceca3d71f6c44f51e99efa31a403f51e78012))) (q (q (ReplayFast.packedGroup 6 0x500459d940d96522a845f88a86a8030f943a98f132836500451582b7281a0694a0a941d1606199458e541d9eaa2d9c5a1540d805a00ac14282e7085210b48ce54019e26506c1f28753281a3c4ca0d83e50ea64fdc5458f1925821994a008a7d03622c5aa0dca83164a2cd45f88a9ca83300b40158e070f2610340dc82d9050950469f5909f06fe227c07483890ac6086401684610bfa1964346867d096611ec01193ed07ca19643a98f13281250443c981b9050a0ad411682d9231e4f3ca0bc87110e628a415b8b43066e09a456e54119e2619641f287530efa50345159411034a0adca0ac8ab149238a4384941396862c9a15bcb21056e2cf2a08c007050a0b9c214842d1e160342a06d40d034a4fdc384940f90e22c9aa06c285056a4fdc78c88ab2817292c50c87e510454fc637981bf27e1502659c8b250db622aca02cc950e014fde4f78bfd10e2380c59e53eb8432002c230848307ba00849f5854d0ad24fdc32c867d11324fb45a0940527d134de69b8a62a80f09a458c540587ca1d4c9f385872807187455753f788c208641ee800b090600849f585690a9a215c27b82ff0ea64f8430093d307120dfc3f086510efa1cf40d181a503aa1b2c5a093f727f32cdc59d897b16514fde5a083e527c64fd49fc89ef27ee2ff457b8d6115d54fe678993f928033c6438493ff8cca2c5a9fbc9f711ba4fda9f5c5fd0c061a3433e838906fe4fac32c92b327d14ff6435885ca7f7187458b53f3864e0cb41a78080a7d72d0432c82ff07ca1d4c3be93f303aa47dc9fa93eb27f32d049fa93e927ce4fdc2a7887116054fde2c5858700ae1874194833127994fd64388b34a7e71bcc17f93f183464fbe39f885ca7db2cdc9f5cb3f167616b459453e995da2bdc57885ad15e54f9e4da89bb17fa236c4558f18a79b2c5c5b38b1ca5832c0c57e8d431601086634993e104321e1434993e10432217c96085630bfa149c45d52c180161a4c9f0821910be0fec17f802d00560f94230875309060f7400f802109ee17f430093d30ef21e4442b854d0ad20e249e681ed02fe068c0d281d519a62ae496085cba7ce4fa452d85cb15d54fa62e185c714c14f9e57d8ae70ba22972960cf130fc24f8c9f28d7d15a62bb452d8aeb0db629dc380932f11be27e26bed2c11c5618746be8b1715b239dc1cf8734a5832b7458c92c116454f965968b2515e22c6c36c861d1c694f8e57d8ae723562c029f0d3df099e4c529efc60106fe227a10cc2190e321bbc34982ff005a31d43c481ed03460e2430085ff0a4e436a9eecab727b73d5c43942198d2608641bf8601213e0f7210cc6930ea631d43c984af04321b2c9ed42198d260bfc84f856308f60e2407485fd0046149c0dc88bb050a214410c81a2a7b748f42b493d996824f5e4388ab6a7ab2ddc4458ad30c3a2b6210ec1bb043a427c23d838901d2463c011822d050908760dd82ff07ba48f4300885707120c9c10e81a298eb219463a53d38bfa158c24184f7094e14ba9e8cb3715c62ca419b8b66a79f2a7c5978b27166a2cec57083ad0fc637329e6d2970d954f2e43485bca537463494d53c9829a051c1c953c7828e012c05253c58db627ea9e1cb310c262c329e0c01f00420f829dfc78119194ef62e785c5164219ec58353bb83920d2419753b989ee13f436a4bef8dc22fba9dbc2df0eee08da9dac3d50fa2226a882c2f922093f26595848309ee12fc3d58fc8a05b158c84f902ca767457c19653b188de12ec277845ea75f008c5e985bea75b06ec12f53ab866221ca9d4cb6715614e9e27e8bd2a74b29542e68aaaa747152436853a18f064b3a9cfc5570cb617242d3539d85ea28829cdd15f10b94e6642c832aa6df1bac0f1936ea72f4c0c8cd5395a71e01ec2cc84fd1cce40949c9c1c5065d4e4604d802ea71f01ec9764be795621eac55a40d981b22f9a7d8c3411f614d3e24d934ea71b0ab40f4538b9e96381a8b9c77522e54e263ba874aa70f1bac3b78ce4a70b281c3d58d5aa70729f43b38b1aa7030e8c9018a4306e94dfe1d58422a15742ac44c537d88e216529bdc59b146601fa9bcc77d25e54dde34488baa6eb1df4118537385a608ba979c80925e543de3ff90f6a6e30eb420e536f8ee21d329b6c2a310854a5e2969296a6d74b743a853698ada15ac0065367908a20f413e82e0926f24dc47753658fb221029b1c7ff11814d861628e7ea6bf046c0bd535d87363d029adc76715014d6647b88e300214d5e0908080a6ab005425f5353846e08d413c82e49caf395c040801d039d4d4613c82e2a69f1df43a5534d99de16629a5c1c306554d262c48c831b7949c640492708af30cac19489eb0af22f4a9a3c1cb23121c8a9a2c4970b714d0e16a8840a6830bec0064ce38a9e338a850cb2516162bb45918afd165615443f490a0a2a30a841714dc78a02371c21d8437023a0d640118277071e0e2c745813f060218c407a4dc78a0209f4011811722a20e3414f8dc6a2b70d5c21b843905b20474011495b8ff2256a2dfc077065110661e291f7065201dc64344138b9218742df888f21ce1994209841918e231e22dfc61d0cca28d451f8bfd13d2439c63c84150d7516e62dc85be9fa71f5c1424bd3879a2f4a133ce4720ee047c7d94107875a261c51d8a4921e610745bb8d2f04ce456c0838fd2a67f0f1c42d889b04ee) (ReplayFast.packedGroup 6 0xa8c15883e50ea60ff445b867f0d1e180c4218f2f02fe153444c8d7d03aa1e449ec4d7d834a1d4c0dd879319a63d746be8b29166e1eaca2c4d7d8b963d7478993e527c651645768b230fc635f2a2cc70113f2237c5538aaf28af29c49978a54a8a7514ca2ac15102921802a29c007005e31bc07982a90c06216c0d1545180565126016840e97e33d1c5398bf1158d34f669e80ad15a22b1c56482691595427e08980f29a7b02b456742199a7a158c10c802b000e427c836c0f302261662654c2ed19513fae789920314e63fac563419d90ca1d440ce885c9a7b0864016802b08c21d4c69e86ef0e3241b4291851b0a4a41a43c0840f28761b2ca24544da89a513c43885c514f22c1457f816915a9513e5978a8515c22cec0b4c2c50fc605a2a26cb3515062b7c58085c528970d0443a544991324fd2a23c0cf01a20464042544595962b7c54e8b1b1f02299a9facab927ea510e55494418a9e2aaaa1fcaf10a9e2c02a1ec6e115dd50ee2b48dfaa8733834577506d843200ac016906d081d50a6560854f157d4fee25385b6a0db34f438c86ef043200b401580070d2608742fe80f310b600743b7878904aa504269ec219005a00ac005800709060f7400f80f3043a103a64ac70111161cfe9fd8aec843b1a4c3004219805a0bfc10c821d213e0e2439f86ef0e321e0c3b594108e7f08643c582190f1e087484f837f113e50a42928753043234f4346867d056e147c29680e907120bfc1f2943128721cfc0d28c95286a41b47dd4d79964e3c5c59d473f8ac611843a9873f08f635e4011473f8de61cfaa1cc429108550d65159435192950de1a5906c992b2c9c59d8b03163a46bc64a8c78a86b3cf443c54298432087484f837f1a7a03a41c485630ea617f426785230a4e146c3ba878f0d96008c17f8461285235e2a18c02d005610326bcc89f05fe0f942cc943105ba21ac6bc8284a863210c13c82b7285e50c49ed543397ca2cc2a18c07b231e28ac1988878a85f2c9c5978b3b17ca50ae64a8f16856f2cf415b8870a8533d74016802b000e0f9494a85b90b32214404f81ed00f6068c5e081a51f762c9c5978705192a2f928e8d3d311513f3e7ae91d110e23f3a9e9c7f3164534f684f80e90ac600ac0058693285e133c291851b09661e3c6fd86cb00460fec0bf8d3c9b631c145584d3d8b3236c48ce902b037e463a10ec2190f1608643c0821c86fb3d5c43c421d84320bfc016800b08c21d4c24183dd003e008427b87750f1e50ac42b8569285e34f433e852d0bf208740ea819707220ee4a11421d8cb20bfc016800707ca0df444f821d28510df617f837d282134f6005821907ba50bc3a984610906007c27b87750f1e50ac2b488571eba0f9430093d307120dfc3f086cb168234f40d2942d23a322a45248e290e0a503a69ecf5d05fe001c1f2821d0346075c5e091d114021cc469e542f8d2620149e9542b8c0617f41bf86590d1a19f4349942aa85b21c459e542b85fe001c1f2889f285221ac6bc821ca8532d0455c8bc11156292471488711e2e2c9aa11c2e1108534f658c8b2f1b522bba5e0cb3d15122cac5f88aa2843b00b4015832d01022e24206421985fe00b410e8d3d213e158c1c48bc104321bbc38c91e38f0e504210cc21d1a7a158c84f837f113e03a41c48219000e11843a994230cb21a34259879108f6166401191e3034a2ae455a8f131576507c651542786a24cb2a12c351064d508e17f821d1a7a158c5e0909f06fe227c0748389043200b401580070bfa130c267852300464cec25987910b32478c0df807f081a2ae43d79419156a3d747898abb1946291c50487e50f3d50669f0941928432cfc5828665163d506655d93e704d24ffe9ff8afca7cf2c643328afea7c32ce458086651635478e016802b050a0b9c214842d1df6467403f4bc18de62f0269ec21d0f0a34f27e4cfa1265d34f610e821905fe002c1f284610ea6120c1ee801f004213dc25984a70ef21e44a0086590d1a19f49f088571eba4f9ca0a8eb723ee227c0ea839506fa068c0eb8d3d1f92478c7068b22a3c7478c56e8df115013f265968b250fe64aa269ecb3915122cac7e48aa31a7a2b92a0acb37167e2c145948b1f0f561c0464a8d62a7cf3d7432c94189ebb1b6c7ae53e18cfa1a3432c83e50c060e241bf9415034a07548fb8ab91e264f9c9f088ab283f292471487091561505632c82ff005a001ca0a86d7113e507c04085cb065a50645508b37160a2ca457a8a6b0f56153c03188c6a83f00b4015840d1e163bec1ac8085019d50765908af70b862c1aa0ccf1307ca4f9c9f088ab1492505e71487011561505617f941183da068a9f5cca327c35054583421d843a11fc10e86ef04320bfc230875327c21a3433e88990ede505c2a693fca35746ac59a473f85fe2174301873f0712068a9f0c21d0dde0864230875327c24fac257876f28221534365941796824fd44388b3aa7eb2d049fa887123555056590921915ed46ae57991ab1639504617f93fca803194429753eb8e321bbc17f802d0ad221742ff886907124f3e0d1878903d908769f5909f282217ec28d86cb04324fac2b1909f07120dfca0885fb099e03a401194190966227c17f83e508c21d4ca008793043a06e414282b505b24f3ca0a93d115415056789941728132ce45808b1b0cca5022a00c77d27e2)) (q (ReplayFast.packedGroup 6 0x5254a6954d58e32129c239800d0b7a0bf402190e2a9a70cbc5e08602a94b45e438694a4a8cf2b3459e9467150953465678b3f150e023c55054cba96a109410c847f07fa1c34230875322f2532c433885f116e17f4720851b0f021b2c9fa54cf968221c2a66cbd30659532ea3d94a529931a4c01754b5a96a101aa63c2850045531656082051525530e3d68acaa9831eb459c54b5a96a22dc212870d0d26390410c917910ba180c02894be9b1b0bb46c654bf88e60032a5ecaf3159a2c0c5978a9f05da153c3708f8317c952ee57b8ae5160e2a8c59e833721cd52e65f28adca96f2bdc5518a6d03fa2cf2a5ac21922f217fc2fe81491c8252ce0168404a94b21742ff85fd00a252c228cc68d005d10962128519043240b407894a4a963114400654afa4be2a32a56cac715822b345628acb0cca16b2a55c599178240b2a53c04300195296238800ca8f700aca3d545b96ce2a629f1ca3d10e246f45704feb958e2b345b38aca9afb0d3c1944519884a40b40a48bc10a31109644c8d7d084a08641f294a527c6529c7f5945aa9531dec43090ea9fd7196423087531fd5529e10c84251afa1e2c9f1d4a507ba51541f2875327c6525c017545b87ba4f8e5cf91770bf935f621283dd04320f9415882ad08020a8c8bc86030bfa0dfc44f8d7c96af2d5c55b50af90e62ada6bec4af094e11843a993e31afa1de4a3f4d7d8cb24fa46be90aea7c71e2c3ba878f28b542be9f48abb215e22ac5248e2925824b9481f4d79a7c621cc6bc442584321094a5354a587ba5154a5254a787ba515420783dd294b00bca51c69322f217f2a4fcb290db65052a4bc6590d1a19f415b8b411156291c618887115e62c9c59d92c3163951e621386d4884b226421250afa6d622ac5248e2925824b9459390af16694dae58392e51679427e08a9250884b0f7410c91790c0617f432c83e508c21d4ca4b949f294610947f5c77928f13f3e2a7826e884b00a4259865922f20a8c15682b1005a12bc25383e508c21d4c9f48d7d0d46525421287931f9e0694117442580521df423093ed1e262f0415682b1094e0f943a984250ea221544f58abb115629245238e2918623eec7f58a9e9783011484f4425895e0f741f284610ea61b5c42c86f1234a00340108045039e2f04212857897832f044558a491c521c047dd8b269afb19649f68f130cf64dac7ae942f294a22ac5248e290e0235f2a52cb2b16724ef44bd536ba79621a4025936aa9470f748bc86030bfa101ca4fd1790ea60ff433f868f116e527c3bc8ab91eba11847898dad24ca114c006526590ba0bac9328ab129431c044fd88db285228f48de549f88c252763a993f4a93721c48d5cb4115e62cec581854f235552663a993d8a92f0a8c15884af1085525621586d4a9272ca48578b36a9233c4c4464f21967e2b94790948511b246f2a47c2691669523657a8da9163d522e78b8ab0a90b3c6459f4d7d9b522c5a113c01f00420f7a10cc21928f600bc6be82270dde1c649ef42279afa0864113947b005e1004816837f113e158c72085fd0cb20f942308753290952263d59404a90f2b6c1d68a9896f32cac5518b3915ca3c6446c8b78a90b2ae455d88ab285750ac55854839c523c5a6bec21928f635f40174169954e2a94538839d02d151ee0a8814928f552064558db1949238a46d854779e2651dc594506d9c5246ba6bec029044e158c003906d2059089e10c8d7d044e1bbc38c93df005e03bc0a8947b9c8218029efc2ff055a4a5e12781a2a3af10046f8c403005d089e6be82ff0432002c1f284610ea6120c1ee801f004213dc25984a727be054494b802f18de093c1fb84011be2089c3c8878b28fe47dca3d91d6a8ff1964a3ccf5d15762ac44558a491c521c0478994778f562cda113c151005e0a8c20083f7049e31bc17f80070ea651dc8fb808528f6068c0ea822728f202940678ab728fb4ce443954798ad251e2a3dc85728f3227c1bf8602a8ef3d7432c83e50ea650bca3b878f27d22aec4558a491c5221cc6d492e506624b04117867b034a517c58b5477a52e516aa3ac87328e70cc41935043a0862caa6f8c24f0cb20bfc3a987750ef23cbc379877d27d221a40d181a528de22ac5248e2925824b9459a8b27150a37c4570546f96562cf436d945ea7bf0bfc1f2875327be18042fe80ef0712215c4298569005e31bc15883f70802068c79781a528de1e443c58abb1eba2ac438289ef17fa2f945409471965a37c456e546f8ea650bc43886cb1681514e53c91d315a9410e54491d315c935f600580071afa215c386848307ba007c82185fc9afb08643a98d7d0e321e243c287811c82514aa36cf5510f151ae0568fbb1599518645588a927c21fa49f35453a8a651840a8802f18de0aa40d182fb28ca51a655d8fbb150a2b34a33c08f153d519633f868f27b1518630080e3005e31bc15481a310b617f26bec219095e129c005846109060f74a2a801f28a60084003802f01e60ac43008d7d0c06214c2b48f2f28c21e440ea8c69080d518e5448b3f16562ccc5688ae516720b143f1839d1b99518644c81a507ca1d4c7e7cf5d285e3f3ca2fc6590e0a21c44f78bfd115651769de8af6a85f50bc59e545b90861e4a9f2ca8915ca474c59e4fcf95da2bf45958fcf0b8a50ba9f1c9ef17fa22ac4398b3c9afb001c0798601005e) (ReplayFast.packedGroup 6 0x54465ca83c7202d543e347840aa98b4b94a628b06aa1b3584560550b959a375c54f5509864e0cbc17e80808817129ca1d437d881611cc1be54ff95122a8c8328a6ca98702b456854698c66008a1bec40b08fe0df2a32d4ff2986222a1bec37d0432102c38c870d09fa1d4c834876f0f121e04a3294691a02101aa34c75328d24ff62f6950522be4ff2a83caf50a9e2c12a82c67b0cae540e8af9448aa0319fc9fa437d881611cc1be54bba9762bdaa7fcdd7251553f63f0913ca1c7438c5e9808129f70d2c19354f195e62b345818b2f153e153c6bd86e105da2622a5dcbe515dd5126090812306590df6205847f06f90f6e15888ba86fb102c38c870d04320f943a99069094e12bc3b787890f020f6ca7886310c7a5124680837c9f372d04438946686fb2d045ec94bb28c2293c46f837d159a2a1459a8ae11f362a7aa78c4fd080e53c4090865729ee53cc5e98327008e4d02a7bc42b0da553c620394f129e752d455d54f1a9e2438aa24c569289153c6a739340a9d72afc57b820515210f6e834943b07b618c49ec43dba0d250ec30383e508c253ac31983db00ae53cc2a6885b0ae2020494494f1157253dc56694f9873a2b82a7bd4f1072a53d65aa8872a9e752045e086051c82149c01684050da622ec0bc842b084e21541938086a9e349944478a3b148226e446f858d15e22bcc53b8fb115a50f6e27e943b29d618cc01183db10b64bf655b92fd10e50f6ea4083db080a1b4c2158427065e53be7dd8ab6a9db2aac2e685c514b50f6ea40802d05520a8c1fe8e41050a18141ed80f300a242bc198832aa9d711849fa54e9a9621812a73c2fd21c553961d1839d151d334636c91ac916f2b1c6218ada8817102c10c88b719a218dc2c9862d09fa181c1f284610ea6101c23887910ef2539c8af834d286b2f4c194440ba86a196445b821919a218dc30383e508c21d4c2058d79a8ee4fb44458a3b146a38a45fe88ab2909102ea1a81510432334431684af0c6e22dc32c92ef0b2613f430383e508c21d4c20587751af20cc4238878f29ca539a205c40b26db0ac49b654e597a62844a72832ea9cf02b45638acf0f624742a72c1bf001950d666888b70ac650d4a40840ea97b28a4a56c0ad28e321c4566543584323344316802d095e390401484fd094e158c31c88b728924bbc31b860708c250d43c587910ef2101ca38887b0c0a03cc5088d3ca8e331a469e5435855a0ac4014856307ca1d4c15b840729ca3d74a3887750efa2154a568605015a03cca5e8bd3286e0694a1a53f7a7ee4f3433292c0a9cb1d4c2ed94e0a9c728ac4385449a1d616e4720814d289143ae2dc92510c0922de10c8cd10c6e181c8758151117222dc34984a718de12bc01794710546210c230875315725376a3b888b282e28eaa38c6d70ea23d72875ccd10ac6520410c92ef0c6e18e43168461094e12bca3894dd21d6217c3bc88bb0a4e18146d680f2a1d750ec3038753080a537ca7086d71eba20243be90eaa9c351dca37887116861c0446d8a3d11162c7c2e48b04a9b351dca6c50eb90ca067487554df900a176aa6ec02f290300ac0a48e410c0951c610c8cd1095e12cc31b85930c7218b42b1860708c200b401482b105460ff4720817f0c0a03cc02580cb11761d4c432885f10863d74a3e946f964e2cec8d68b3499a3086427e846107ba129c68591a5001215bca6b8cd10c6218140a8947128de5204a2486a2a903218c2de885d1a423844203546fa8e205442078631172a1d4c32c82b1055a054401686a3227a3d7415182a907ca101c60a8285034a5204a3754718ade002c00488b7113651668128e14a35727dc46e887115e635ec5814cd1843213f425991a51a1612bc25383dd0c0e0f942308753235653740a88cd1005e525c33e868d0f161de4a4f947723a1334632c860707ca1d4c768878b0ef22aec7ae9459166e524c6688b30a8bf2a04a388b229da319641f287531da22ca459f8b3b27da1b6c3ba878f16622a1c7068d7903ea517a768c2a30562196430383e50ea6537c421947727d2222c768936aa9bf0ab415886590c0e0f943a9867b227a195c090811d23a250bc6bc8f1306621e3c0698f3ca9bb08641ee8d0b0012535c2b78604a9b72ae4a2cd47707ca47467ae91d0a4cb2bd458292e5167547464458a3b146a38a45fe94850e0247428d5c00929ae15bc1f287530c0a054445c868f116e1a4c33f8c6f005e195c3a882a307fa0294090811d1eba210c065947723561e449328b2928b22cda8d5d47d235553664f88c311116524aa6bc117029203caa63d18d065952560a4800d0ae217faa47cb27167a2ceca478b2ea8f7227c1e383c922ef11f401144259b322f9210cc219084a1c64a4a94c728f645dca6594bea2ef2e7c8bb94d5973e52c42fe54c7805a0aa415191791c82468c301800d06fe03a423b94c6a99700bc29291a38ae2468aa4ac899084a11fca4a54bd97a636ce17e8db2a92b10943c29494a0bb417444754b5951652961028aa4a7030bb49c05495a99651ec207802d1c8208648bc94b5084a1c643a9949510aa17f43018bc121c61e04a34877110d619eca6a5495a996109410c83e50ea65294a4a876f29aa19ec3c494bca9ab1d4c3c4946aa97b2aec7dd94bca92b086421294b529965294a3d840f005a39048bc8719095e11f4a6a8bd30d46))))) (q (q (q (ReplayFast.packedGroup 6 0x4f5e30080f324a200ac014813f102a1b345a09423295a4f5ca95c34b01a154a60d88a7091cf2d0c4734bf182962f02473c83508c21d4c5f8865911ce1a0433d84b30f1e2adc55d887329760cc48ce942b82f23c94a158ab8aa2705e468a54db90e60cc41978f5691cf2fc441a875309661e3ca5d94db08f62adca358873233601ec19888e714224d02a6dd4bb1a16120c1ee801f0c062adc78d925110e6011419880cea9932ac46aecd5d1e2d52f6a1588a6a91738a4a4554bb956e525e79e8872a90b2c7453485d115e543c65ab8a8a97e320d4a4b878f17e24f8ca5c4bf1896611843a9923d2046181c2c991fd156e52145f893d70696034c50890f1019d52163a9859308f64fec42a887306623cf44738f54a3fb2cac59f91fd290952e625786ca97e352f40568bf11599525ea4b93e30bfa408c1ee54ab958e0fac56d5497906a48f43ba8ab908c21d4c811860706f628ec51a8e2917fa52145528f1727a639d2a3fcacf07d62b8aa17cacd15c20faca174835843220d442988bf25ae51c640388bca3a3474455c541f83622a8241ac8351687226431b8d0a906b12bca0f84a7287608645a1883525ae51be40382d7108520d6253943b0f1e12cc91e88bf118211ec42a8807100a20d48118e410b2618149e3946f005e04fc21e80cb06c551be5e994371d1610eaa0fc67f0d964f8e3168d0a96871d4c9f1869515721184a0f8b432955507e55c846123a14f8e55c84610ea648f48118b438c0e0dec51d8e291e2e2c9c5a18870a3a32d048e893cd964e2bb49728afca3a31ec478b88db27c651c2487cf3924050dee69888b684330dec239821886fb1f9448742b7869a0ca210cc37d06f615bca40845308a20adc10c84fd08c21e2c3bc87530ade4f34a0f860707ca45ac8e854338cfa14baa0fc3e5172a008c074947f0c094f362b793cd10be18141c3885c99433284006437b856e1e1410c84fd056e1e2c1be860708c21d4c24185630c6e4bbc3c8877928ee536c1bd90b19572130c4458e279eba28ec51e8e29141a1c045928f1d16450dee20083fb10be0b9c1bd87091c4e2172384c2f92a550dee1bd885d0dea09348eb82850d260dfc30242b7856e11cc384504385520a8c1424f678f5a2b7a384c2b708e208641be87091da345ac5ca4ddf968222d68d588b515da2bcc6a18af0916b46ac960940f25ca42c459a470986fa0adc2b79481043213f425984af1ece114c22784510c0e0f94230875328ee3b4491e8633004622d46ef8753116a15bc302838706fe0e243be94090e120fdc017852f0e722172384d00907ca2aec20682a3050a06943845009964e1b6ca374709a8ee410c804870911b646ac51e94531116171457a540990d216da821d043283e22a245ac56f0c0a0e1c200802f0a5e22d442e53f78e02236c4f88a3d142a208c6988b369da33b449e6c40129913d9e15b847127ee0df410c8b950c621e3c3ba84af056e113c228856f08c2520468183c7279a1d4c20683e505520a8c14281a5156e3d747b38ab110e21c144f78bfd297652e48e985cf14f93d9e7b38b20a7ef086427e877506fa0adc228844f095e4f34229856f0c0e11843a993f7247a18143198023070e0dfc1c4885d28124a24a98886aa81321744358f5d2a522ac41518285034a1c149fec8db147a34c455c53f786fa0adc228844f095e4f3410c84fd0966114c2308ed182a20f943a994971da200ba9e6c401080600bc34988050a5d0ade9fe847f04324ff4a8982b70f1e11843a9877d0c6e181ca6d51d1a8ee377e7ae8abb29b2474452394329af32cac59c8ddf167d0ade9fe847f2a260df49e6821927fa4bbc1dd83f907ee54bc31b85930c5a181c1f284610ea61e4ca9b94771af20adca70940927ee3eec81f53f785f20ca4a1b833114564fdaa9bc5191c0d4f369fe847f043213f41be93fd0b264bbca8986070c5a18dca97953307ca11843a987932a6e0adca3b8a8b1af25384a048b57279a199436d8afcaa6f0f9470386591af154ce17c918d2a6d54be9fe847f04324ff431b951325de164c1be84fd07ca11843a987752a5e0eeca9982f92a6f531c13981bf072254d6078800caa673eeca175531947216e2a97c4af2a264ff42b1936d2a5b1034a40c151290154ae17f81d0aa5310340a681510b71544e9fe847f2a255466347943b179237caa89c21927fa18b41be83fb0c72100c0bf92ef0c6e164c2b184fd0c0e11843a984a7096650eca8c827f04e6544ca9595270f2654a40e882ff240154ae139827f05f20714a9555138f1e544c17c952b86520e441b293c701955466a1d83fb298e5464a8995298dae1d4ca70551987f61d4ca8995192a4f1df4a92cf5d29c154661fd84010f260b9c1bd9200aa271d4c3c7835f01a64f5e51593d6a8771a3ca1d54c785f2531a9fec21906fa13f43a98d0b0e1a1c64257876f0f12544ca8c93fd29dd545e2e98a54a7fb18c417c918d231e4ff419694f72a2d5466a8c94eeaa470aa41fc802eaa430534017551f8f5a2ad2a8cc4fd05f251245ec8656aa27086468587810f121dbc257871906fa1d4ca8784fd2a2619fc31883fb2a32547655c83859f760e12a8dcdbd15bd0e165428b2f166a2b8454f87ad0fc6443a1bdc38506f60a12a8cc3fb05f246348c7832d2a2f0d9406186d2aa27544c6855515849a0032a89c46127ea) (q (ReplayFast.packedGroup 6 0x4fec2dc812110aa010c19380bb010153b62b484fd2a0a533442a93faa89b12bc25384fd0ea64f6ca82944d0b7204840218657010202e4369544d8ad212bc25384fd2a0a4fec2dc885528920cac32b8365017a1b4aa25d44b289a53145e9950310e253b4036834b26820c9aa81d15f2999513643983412899531656992e515a9512ea6294ea88170134028840b08fe512aa7dc88f29ca2a346978abca9eb5394ab58a8ca89713f4303871908c21d4c32b950f168221c459d8af3163a2c0c72d89b91476540ca85440b809a014410c84610ea619fc20584af0f121e04a7a862d15e62c0c2a78b35167619fc303944b251255c471554f58c5a19fca7d88bf10aa53d4a95d2892871543644587ad1596310c56f54fb8c5a13f4a4d8bd31f75526e439944d06822a9aa26ca7925ca29da026d49b00a20134a26889ea9a715a433d85fca8cf39d45525021a08e4084453544d8ea61e2423e8781204a30549ed9466809b01443c0804ca43b19f4365509f91561fccac4404daa1a526c0268050969b0cc4197404d8e321d4c3c48ab7009a2d34a26921d29a6427cac154d38ad21a344398e410662534c7aa544d8ad212bc253867b0d9a16e40bb93bda4a217fa5a6c04d0f122d34ac1804d169a15a43b7878908fe2aec38c8753213e1964346958f1e4a39041988a4729a630c4ab2509f8ad2129c38c93fb10aa17fc84f93d6969b19eca5c404d8f122aec55b847d0e324ef4a5a8bd3169a0294051804d29f52d3623f878908c21d4ca269587169a21c2a26cabb296a12cca2681792a5551363a99439aae221c29dec76f08fe1e2423e84af09661c6438684610ea64fd455b94b90daa4ef4ac794b506623cf40ba80232872033c19582fd014950e69de8659156e563c79e94b527ea19f4036802f001a457c1248b5503460e540eb944d2871563e439944ba8962cd2a7ccacb040a2a72a27c04b0019512ea278acd29f22cea9decb3d15ee2b9454493bd2895543602887812a19307e2b48c1eab1b214c818558b959e2b1430e8abeab132b241f58adcaa1b014423f950c828f053c0a38600a017402c57b55878ad24fd2ac2cd61155d5436257802b1c8211843a990310ad256049fa542ba85637d4a868ac4ab0702b455255818d02180409f86d0845b10e4116843aaaff01e49a6557d859e0a12810d02115bd55ee13d83e0a13f15a42ff909f0b7148763a9847f0f1211f45e994eb015a519c5398ac5151a0cec90e511395a62b8c56c911315a9526e44c949aaaf317fc30186931c8155de0fe8a54aaeb230caa08600aae72bac57d8a97188a2982ab8d4ed16062bcc2e38a68a36f2b748db8a80aadf2b04ab08dd6aadb2a4c5489113152d436634a802b043222fc4298e4121b1526e028847f293555ae1d68abc9dbb045476e549ba93619fca5c549d8b8a2aaaa4dc051293a15a45a084610ea61e04a4d55698b022c62ab3c85b1e6245e28a2c11f2289558e0b980caaac32bec30e8ae6a93b558c2309561293955961ca8ab920ba2abaab1c78100a15586347886727f5557e49b81b4aabb00bc797800c9e472a947918abaaab70d944f555598cb2555e55d8b4395622adc2d68ab480a32d0c02855558d025402aa9c61d163155461a4832aa5fb2bb497e8af4a0eb0cf452a4d79965641d46bc554f960a2bd45508c4514d552f655785c915554fc60dc81a2906b032c067835502fd014641a84610ea651dc02885630ad215c46858483095e0f74253801f297a1df47ae93f52a02196433f93f0aa031804366813f01e552f62b885690ac6214c3a98793297a19649fa867f0d0219f401793e922f23cbc9b587e1114e29247148ab725ca4b02a5ec60101e604fc36693f4a80f0df4a5e50b1918655042fe427588c25402028c83528ee11843a9805104ea501c3038d0b0c724f8c8fe84a70efa3d741be94e129b2291c4538659216243aaa03d023280d55360e28326aa9721cca1755499566551e55c95459562550e1348ab4aa7709a456f552785a610daa68d203152d501e13a84610ea6120c1ee801f0efa17f43018f1b1b5a284433d886aa7e34fa49b5837d114e292471492c10e024b9459352fd95e209a45774a118cb24fa49f6942d156e36a458b9407163509d6230875304ea181c9f184a72876549a13ad53d2a75014641a84610ea6014497e90230c0e164c97793e304ea02b4a688ac715961b6c8d642758ea61e4c13a90091422003213ac2fb27e206fc13a5023a04640b45f88598aa83149c720427584ea0cb2508d3ab14214bf63a98d0b09060f7400f80210bfa180ca1190311e36387400381cf25f950b659e945d285949de3409276aa7f2234a45d48b1475014641a84a709661e4c230875328762194a9d953d0c0e18e42c993e32012538436b885d2a7e202c40492d71c8218149288e1d00a2003409f82fb01963d545158874aa7f219480494e10dae21740ce800d05fa3eeaa9ed023205a166434a8bc0aa77129ca1d84610ea6342ca80c3dd2a0217f2a9cc43b086e0d2c8a1553782e23452a98c3a306f154bea5385bca95b0bec0df9410a8572b9456a8d6115b1508e2fe8bf10c054f5e5e0832c91cf3924545483588c21d4c41a88e70ac615a42b88d0b090612bc1ee84b30eea1e3c44c93d6a7cb4f9459553d78042007c9eb86591e162adc55d93d9297621cc198942b01a1) (ReplayFast.packedGroup 6 0x55b41858d5ca83f507c543521d90b6215c90e95a4a7b308742b18ea3094e0f7425785710ad2013410c84610ea61e4c9ec800d0ca24fd4acc9433005e488412781e104460aca9ecc85308c24f6499e8f5d10a6542c9108693117d542e2b48563034a568c33f86ca843b2264751856309060084113877d03aa1dd425383dd095e013410c8461043a15c442d8857001a5634ac887530ac615a490e93f4843b3a8c1138563090600843be81d507ba15c40268219043a0032982d50b15e1087642d885310ae4f6410e8eab260a4a5a10ec85b10a6215c10e8393034617e439e88c2a9f328243d05315875a32f2910c85b10ae565a751c563009a11f498a87530f022ec42309586976315c4006885b009a0864a5c867d0d022ec239cc38516762bd45988b37160a17145ae4227809a086417c82270e7213f42c992ef231a3a8ca63473b8902531a39cc219009a089c2b1859900ea01f417c847b231a008ca8a838a844f013417c8219044e13f4685918d0e320e2c6e4832d01e24882113c04d0432089c8d191f708c21d4ca7c8483095e129c00f80210e721e2c3c887790e760034ac7839507724f067ae94772aea1c0446d89f1147a28546a38a8716622cdc9e08ae2ab1f0be41c58197218955d67ae947716462ca45928a7f15b61cfc3f182c529b2563a9ecc0ef0d2a55d239dd1a323ee0be40289599001a3d743289433005e093c1c5839507725654174837d28be0acc0eb8731157227f461894908e7353e42418021003e129c0268219044e468c8fb82f908c24f643ba877d2b421cec006958d0e720ee41c5824f05c610dc21d834b02f91ce63a982e927ea15a4a04868d0e715636379802b005203bcac688130726066c3a8559b8b9e25ea39dd3d90eea01348fb95a1043211843a9873b27e91ce617c86f3005e079c12782b307261ce42fc885ca7b353e402691f70432089c8d182f908c21d4cad0959b0f1e00349ec85690bfa40c4346802f049e0e2c1ca83b92b52357459d8a871b5e2b8aad4cb2714fe36bc56d55a78fe644e46b055a5805e4a5c79882a11085568ea078b410e0a21c48d58af31676187458e540f9682503aacdd5a129f2120c00f804d23ee129c10c8227234611843a98793001a568c9fa85692b35568e0dd91a305f250ec13a885327e6087445f85f9072556860268219044e1d4ca69959fa9da2adaaced2e51555566e2fe942d0cb22d0aaccc0ef0d021802acbd29703c200ba10ec383049e55d410e92d4ab2b2cfc5998b3915122b94a6093618fc64d8294bd297005d5646429955d2ace00baaaac0ef005d46e617c83b9171246e25d8c5f9176200baa7cc04d0432089c8d1871905f211f48c694c707163724910d5150e9d089e17c84f107ba463438c838b1b92531c078874f049a52c2026d221009a1de411354dd815a53e45638a73151a2af43f29384844f01343c582269e2300b47884227aac211843a982270c0e2ae47ae94dcaa03215443d959504fe0ca2113c22709b3158c8114227844e01343c8878b180a53ca113c04d2ac21de43c58483180a1d4c11384610af21364a3b8f5d15720df4a4594911116562c39f810d074a1c044f78bfd1e3e22a455786691ef515e65958b3f16662ce457b8b210db218748d64227809a55843bc87910f16120c00f83dd095e342c6028219044e1e441a68c692972214c42a94230c0615e40038f1a844f342c1ee84830042007c11382e92b22073c0cb8195000e5554a8086510cfa0acc0174dd39ba636f2acac85510f60caa80fc5632846407c816559380562f02ac8c40b218a0cb42b89422980b01349108779180948860268e6f1132226c6858b9504fe1c348344c05809a3014ab0878b244154f65918a8115ba277c54d550391b21c02910cab908c21d4c910860715662ad46688ab0a7831f8c73b52218ac654f2602c219009a014442f84610ea65584685848307ba129c00f80210f161e44a1d8c0518d222fc45e93c10d2a434c21b843b06b205f2602c051180a540c9108ac7295e2b145648abf15821b64ab25221a4422bb457a8aef19a22bc2910d2212b222ca45988a87160a2a8436c81b12acb153cab25591a9f628ec4dc8e5b15fa2bfc6688b00a443488458d5503980a089c00f840b00425644028885f10ba15342b89503034a3d7455794dd16522c1457a95658b8638d2602c0512b1655946028aed15ea2bbc5788a7715a62a443dd908e980b5414a8592210c3a2ca45438ae315421b640d88c0513bd488658f8b1714fa2a5c9108ad8aacb089c00f840b00425594ac8c85728460cb40cc913eaacb0144ac5885f10ba15c4a8181a51eba55945768af515d62b4c382839d11b24172ab2cf5d28ee5414a8595650c3a2a1c5719493058a1f8c4f8958f942a208aab2cb1f162e29f456c8baf073a0b146e655618f0a0132aa9d50515dd543eab08b04aa172cdc30e8b1aaa0b554c5985503803e217c8628c69044d4316196832706a60202205c85b0c0640c470e405190be4312026c75300a21c64026840b0f12540c55b86312b062e541ea915f28e9540e026840b0ea6543c55b863729db2aaca26d2e51551102e028876f08151cee432943b0e763a4a205c0510f02102a939d2731885102e2058ab6a897310c6668df48817102c026805109fa1c643a984a708fe1e24a258569289a3eeca828bd329da))) (q (q (ReplayFast.packedGroup 6 0xbac55c8ab11e2e2aa455591e113dd1c3698b91e910aa0e2a116c21d08a215bc11685fc84eb452c9eb422d843a11442b780090e1a08b430190312296227a116c21d0ade1d4c116868f142209d26d7c865263109d62398274942308b433f8693095e08742b78451206200bc347870d08c21d4ca37847308e24742116c21d08a215bc301870d00123c6c08894232062196410c84610ea611cc790822d095e11c436a93e91b5e1df45084dafa7ca0e8489e85cf14fa36bc56c513d90e20e82116c0091e36044400e914b0cb2114c22784610ea608b43c984b308e24c4421d90d322a244f2988d3e926d64c441d050af866242ba790c219043a1c3422884730ade180c0048f1b02220074818914b2846002c230875327de1dd43c78f21039e536ca174f219e422b429f7c75327d610e43c7946b069652ea9f5c67d0cf210ea988d3c72ac6525a84fd09f114d1c3610e846f0e19326e54881b114ed1c3610e84510ade180c0748c9b0e190e865938b350f560e8264dd311113d1c3610e856f0ea6326c34784730e1a09d6238827499370874228856f0c0603a4818870d193611c4237875308c2561c01782190046092c3be94ef05f24bfe8c6838aa48b11bc01151e39d461c241c543a1964e2cd41d08f14a0370eec7514f1995e24b945804ea3849655f264dc70d0cb211843a98c9b1eba51dca0b8a491c162aea64dc47304392ec61258ea305092eae0d88a848e1b0874228856f0c0640c407482190e1a0be42378023231a0e2c1258271175600ba386c21d08a215bc301903108e603a42308753095e11bc3c780230e1a002c0e88bb1005e092c1688284976314b42ed93dc9757147c29688428e1b0e5498b958c87030b4c64d421d9762087402684610ea63c641ca83810bfa17fca6a953f1756130c72083830ef20f1c13f878b005a1c34a3b955915711c3638691e2870322640268f19043a3f84301838120622ec480d885f0d2600bc86c90b1072a11843a98ab92916524286cc70d10b942c642f8e50a0372ec478c83950ef21964230875320361e146aecf5d1aba0df44538a49148e38a461894912925406e3c58bb09e332ec410e804d0432227c78c94d52a7e0bfc97f4f199fc2468c8188f190d26003417f9245005d3c667f0860301d240c432c84610ea61e2c9f782ff1d560e2c126824f0342008c01785290a5a1a3433e901b0f0a51dc7ae847b282a3c64445873f260a3c5c4f789f717fa23749f54bb1aaba1e3c5d84c9b83c20aca5d8d41f009a087486c8fe10c0603a45d890b12a3a089c3a9889f0cb211841ca83c7077e008c23d942d27b62a7c5428b2719362cbaa0fd55d0f1e507a6aecb2b1aba2cfaa0fd51d044e013410e90d91fc2180c07490311762542c17f8f5d043211843a994c907163aac4e9824d03424a5c011868d0cfa11ecad18b41281e507ca41887114762c749618af2ab1b56a49ed8d5d1675532623094c8a1b30134a8582ff2a3a087410c84610ea654fc126838b072a0f1c86c555d97625474858804d2a16087411382190ea655747f08603206203a4ac7889f009a087410c822717625474a8590b12aba3f8430180e90ea640c4ac783bf0ea65632ac7c65905fe11849f68f1929220e541c5824d049e008c017847b2b0f1a3433e93f49e3328ec51a8e2917fa382c78c555d85fe1d4ca9f824d07160f1c1dd948f21ab43c443950b1a1aa1e3c86a804d2a1654745d882190ea642c444c82ff08c24b5c127838b29930e5486cd4c9157142c602682ff043a0864858953f10a2093493c90d8a1ab013410e957901de542c17f951d1762089c10c87530f2612cc253943b2aba1a4c017824f2b0e4354ac6d0f1215d561e17f957901de5574349802f049e0e2c1ca81e101d2118413a847b004606e4166822f066221ccab6cb3b1aba2c9aaaec2ff08c217f4a9f84c3049a0e2c1ca83c7077651dc5458ab727a255667139490aa3b1e04a8e50d9809a087417f90d92ab21a4c25795a4aab30bfc2fe953f1c8209340169410aa3b013410e950b1762089c10c88990f125472a9fc5fd0bfe13c40748022aa3b1c3417f87190ea611f4a9f8fe10c0603a4011824d07160eeca8e553f85fe17f42ff8e4101d200b401181ed1bc5542e026821d29aa4fbe7f091a300192ec63ba821d009a08645d8902d01e24fbc006540ba816328aa4fc5290a5a1d429f7c6f305fe40b4074847b004609341c5827f27de378a5d8c76f043a0134113846109060f7425380210efa468c81885fd03aa2ec4aac540185fe1bcc94b933d83ce00ba5d8c8650d264cf442c8bb0a67b003437992970e7a55726f1c24d03452ec69529200843b226410e45f9956a281c538421d8ea611842b48563043a378c3c5933d1762527c2b88779001a51dc113848300421e440ea84a707ba12bc42d804d043217e4077838d0c020e5432c8abb111a4f661be8dc08bf317e41ca953ea67b08742b18de30f221e2c24180210ef2089c10c81d50ae2216c4298857267a00326f1c785043917e642d8857071a3aac2fc9401252d32f63d68de319794cf645f88f90d26428e7988810993706c485187f322ce326a90ed0811ac13a8e10a82b2843b22640268ea3043a4f642b184830042089c3c781d50ad20f74257854d08c21d4c99e950b2b324872a85cf5d1682503cad1941f1e2e27bc4fb8a2111ba) (ReplayFast.packedGroup 6 0x216c2fa8ea6844f089c768821c844f0e143c084b30742087427e821908c21d4c25384af08e61e24a1d82270e724fd498b86330046431c944838b06c609c421b43858f0a0e1238cd18d05f243122f9c8630b6d0e1610e95110742087427e8219070a008c0748123071a216c17f830129d10e163c083a1043a086425384af0ca20e1429785f30bee17b21c2c219043a1e0423982270f1200742598719074213f43a98ddd13ee49941c291d1005e03bc116800c93ef1e2423987530ad24fec0068855049a0e2c98b93dc8d931b2421d470d911e222c94583ad1ecd12ce25983a10e1a08645c7470d89660e8410e89f7094e4cec316870d0c6e181c23087531eba47f4a6c8a472832382a4fbc78509651c363c584b28af3531c17c827325fd12ce10e862d0c6e181c23087530af211fc253943b2a4a11c425946c5900a2302259c57904320e8445f8855043a13f423f84a7287618dc31692ef0b2618e42308753009a461c25984af01e203bc9e386c502fe032c515800d049a0e2c1ca88712ad91b16a3794df005d15e610e862d0c6e4bbc2b183a10c0e086423087530af211fc2538793095e11c402686511eba17b4a7080f10bee03bc2db800d0a5e214442a802f049a07849f8457988e215e410e863708fe4bbc2b183a1043211843a9804d044e1e3c2f680f1001a0bfc126838b072a56322f6c605045a3a9c18094b08af311c410e92ef09fa0864026931717260e341c580f12a290e861d0865908c21d4c36285790d1e1e143bc8abb156a3d7455894891e3d15e61d0821d0bda13f42bc885f0e1a2e5444d83c7180a0024005845328b11c362bc821907420144362821d09fa181c23087530e1a195c00e811d02462de43c88779192a55d4a3b8f5d27fa1c02386c579043a4bbc10c85f10e1a11c4602470d9d4e11c45c945798d8a0e8410e85f109fa181c10c84610ea61c345ca86310c6e15e4788800b16f21e443bc89f704b233f41738ba99422409414281a5155e3d745588aa92aca2aaa508d4dd298527de32c8ea705d62acc55d8aa920722aaa2bcc21d0be208642bc470d96f21b141d0821d0cb2181c23087530ef247f47ae8e0b29b2291a2bcc57900991b163c583a194221a3c10e86c50e1a2ea431889f70cb211843a9847307413ebe32c83a1a7d23ebc1d08b3c9f5f19644388da928ba2c5c2d68b1a9a6f305421d90c9086d2ea636287530f1e340c55b8bd927b52d361e38ba894230874362863113ee5262362c9f70e1a087432c860708c21d4c3628a1127ea1a3c23993e928ee40249f691fd111628d45fe8da91f5d284610e84fd13ee1b1432b8123023a048400e870d001617c432c8607043211843a98a110d1e1a445bc91fd0eea1e3c0e78d3727de51ac5a6954a9a6f181c6e48ab91f762cbc59387f3021d284610e89f70d8a1c3430384610ea62d042399265281e46ac78b46c593ee196410e860708c21d4c33f867b0d8a2de49f4900923fa4b9458085ad15f91b1610e84fd0c66008c36286c324ee27dc303821908c21d4c16888430fc22de4508867f0cf61a0432c926523fa229c5238c3106f6223c1ca93ea942327dc10e84fd16f249dc361863300460b4442188030cf617c410c84610ea628447534b7988e61c324fbc4710e1b087410c804d09fa17c48c385ed0e1a120c5c990d88e1b17c49778579845a2e44753422d85fe09341c9421d843a15bc22888990bfa44f410e8451045a15bc0058009043211843a9870d0af20144abc86930d2a1a3ca118f1b229600bc00e811104ae11cc25984710f221de40e78c9505d23d74a3b95750e0227c450a89f711ba4f1c0f580cb0b960acc3f091131a6e0cb41758b79294239dc5434d378b963d74a3b95750e0227dc46e8a8b11ce34dcaa74c9590be10ec86988bc8af31c3489e8659043a08b4230875308e2325423987790af2501c55c4c9588a215bc00484af0c063c6c08886d48ef714b4409470d8e1a0874228856f0c0603a4818913d045a086464a90970ef61a4c347802f08e21e44830510b85f22172830c47328ee00242308753096611bc3bc80231eba55d49e0824b0e020e541c589f713e20be438488dd142a4f1c0428ab9050a032c92682b522162ad269bd3d5147638a44dc8f15222655cc69b8aec8ef7325410e913d045a11cc3c884610ef21dea64ac21d08a215bc30180e9206208b410c8c950d2600bc6ae87911d2f478400581d120c13256386821d08a215bc30180e9206244f41168e97192a00b4351879110c64784229885d0e12418623791d09d4741845574c958cb200bc2968453089e002ca548abb08c21d4c7058a49148e38a46188ab908e651dc7ae8c949d2f11c410e4d5d85f20ee41a691e896f350fc9e28b248e1b08742b78451206219f40178219045a014430180e9227a1c343c8856f00a2114c230875308e619643bd886110ba0be46ae8f1f16f22cfa6aed4771492291c7148c311e2a2ca45928a99262a2b6a3bdcabb2a8e517a386c65908c21d4c8f0870d0ef60d5c1698e971ab91c363868ea2a3d30e2c14f84369d47478400580091d460be41dc91b9071609cc0e74ea3a3c2196400581d10ef2478423087531aba11bc1ca8ea2a3c31c6423b91d1a62e3a8e75180228e1b002423a85990e1a092c011515185ae10ea76ecedd1e3544f63c5822c9e4345148f44a119eba)) (q (ReplayFast.packedGroup 6 0xdb6523836d20d53ec6249800c8e2f00849a3434386820d0c528457780ea43a2018cabb156e1e248898781006215dc51b87531f62080438b83d710e60cc44c88f3c9f630df4926889f072a0f3c55294671ce6293c46f8ab514e23ec4553524d8c762e5481281cb0e462164a3a40318aee00c410083c9202d48f6015868108b547f6261879ea3c328345254577957615dc55b51ab95de4b9457f470b96822d8c5154577a2261c2c3c08a370ea61e242bb499180ee0cba371c6e30e5d15de2ee837d15722a9443888731e7a2d8c4c88a471862547c446888b15662aa4370857706d9264670590c907e20fcc55a8ab32a3e2aa4284899096c7158c5b149919b5217144c845098a12144c50b89ff1ac9444e3c48fbca1c7158c03e91aa9f7f0e8c17683729ecf0cec1a28a5296ab158c316919a946f1c54113470b9f7e1e0401887170e2a1c2c3a9878916aa28dc55b4b5596aa1f7400f84f50a02468c86c91b896ab0ee417c8021003a09dc1dd821921c60fe41fb856303da378c7b34a3785f21ea488987dd09ea140427d90d915722aec8f086591e3e21cc5238a3716a9478636585fd236315a4a67511385f200849d59346a1b3158c2ca50c986fa22a21ddc3bb199f09dc1c54b79a5de34a24d1c0e907c523565bc94a28e1f1a4c5d345fb900a210a018c0312a2222622bcc3f907ee00ba26dc2ff07260accaaa4219860246c2018cabb0f021d4c2ee837d1f7e15e436b85fb0cb2382c5248a47149627fc5048a190e1e2cbc59a8b3b20f2086470687ad00621e7c3d088210a0a136c22384cd031a268a387c70f05f21d4c4398331195e0caca3e886b80da41e22fdc85705f20df42fd8b35167641e43d69061173e0f943038739999e22a22fdc70f0dde1bb442b88270662463c01085b3a27a00322bccfbf0f020df41b3804d0ea6177439181c90af219647058a49148e292c4ff8c31141228642d98b2f150a2cd459d8219210a1eb4370940b0f3e1e844108bcf0a0a136c22388d48b67013439181c322f2013439181c303960be442e87530e7217ec07886c5064a01542d9886a8bf70be42fd86c50c06444c8c645fb809a03a42fd80230a0612ac22f800c8e730be430385f125de32543628d85291915e67df804d0e46070c0e582f90f021d4c86c8b3516761eb439c88530ae215e239ccb3b227a0034864913d001a0be430387390bee222c22f8a3b090a27fc10c50d98386072c3a99179227a436443851aba5de167289ec2f901e21ce45cf50d9a27a0be439c85f725de325486c513d8bfe17f407480232227134400650d996820034249845e9f7f1e247df50d38ade43262ff85fd01d2134401150c78c0e130c2fe506181e22e7c753838d0c0a4bbc64a812309e6195a81cc6ed001940262b192ef0b293e6e64a86ce9ecf00bc5b9cb7300193c561dd8eab1bc53a5e1a593ae9bbf216c1c94c958c5e51a260fd279039930161fb915097b318b42ca4bb185f2158c00380f1173e01d439c86350396531a5d4cea725dd2de6269800c96db134c01749e18042495a39cc60509e64634362cdc907220aa41294579a0f22174391856f03860032259d07910b90e8613f83e284333594597404d844e1de410c82270742013443288be88a315bc10ec02f01de1812026c227043a15e431b87390eea18c4362804d089e18f42b783a108a21814928800901e612cc5a0860708c21d4c45a4739843a15e431b8631044e1b14026844f0c7a15bc1d084510c0a494400480f309661d4c3b5877117b23e6a362c21d0af218dc3188b95044e0e84303821908c21d4c1b186c5094e1dd4a048dde8af30e8410e86c50af201342b784510c0a045c00480f3027e11c425786d3247915e639c8227043a13f4362821925de164c2bc860708c227843a990090efa3eea4f0c775044d1ce6362821d09fa129c11383a10c0e11843a984830eea15bca049265201251dc4458a3b1c524b0478a92e515d91b163b78226896721a460f4227874208644f08b8f0d8a278467e83a10966087427e8227090615bc5b687910f160f7430286310c7a2e5400580090c0e11843a9873901e600a4173825917512786259822707ba087427e84830ade0e84362863d0e7218c425390eb0c0e11843a98bd9168221c4a784739843a3b44362c21d09fa12cc11384830ade0e8410c86c50e72014491e47398e7212cc10e84fd044e120c2b78009095e0f741d0923d0c0a18cc4f04b6d90c64fea39cc4b3043a13f411386c50f221e2c241856f095e0f7425383a10c0e08642308753247a181431980ef00461944297802f04961ce46ae8e968e731944a3b8f5d23fa53641be945f13fa285439881d705660ad49fb882316491b162598227043a13f4241856f001212bc1ee83a1247a181431989e10432087427e84b3044e120c2b783a1094e1ce4a1d83dd0c0a181c230875301de1b14a3b8f5d24ca2db49e646c58d8a00bc4fbc80711811ce610e84fd0966089c241856f074248f431983dd0c0a0024257873913c303cc09f86d28e7312cc39c87532b3d1ce610e84fd0966089c1ee84830ade0e8491e86330046181407784af094e08643a985b90e72523c3c986510a5e00bc43982cd17620f0498b90f08e7315bc3028a390ea61e3c55b8c23017215e47dd4227844e11ccab045f59ce62aea1c2c9e10045089e3c2822686c7) (ReplayFast.packedGroup 6 0xc411394898cfe4932113c0310ea6089ca41c871168251a6a1d85690d1e219c91785ba844f00c4a4187530f1e21c4439946927b628bc198822709fe01ec49887dea907158c347886728eb22fca35d5191bb71a3c0a68ddaa8d31d4c4388a2f0f1e2d8c9ed545f98622ae4a2ec37b2b161cfc3d891bd15a64b0c56c5459a7ee2aa2a1cc1770da150be1aa843ca85b5394446541f8ac617fca0ccbc10b39317e0708c5f0591438e00e90e2a82f215419454158d1e37caa07c3ff0d2a230286ad0d510e1501e04c800ca7ef36a455753f5940228643f691d90516208a7bfcf7f1ffd00c60188aba927b24f44c752e380ba24e2960c6370ac6227444c83c5204a13fc27a81f5a84643a2018c03103ea2ac27bacf750915262e4c58be483eb07d455b4ec98ba20cd44f88c0b12ca3b245eb8d35182224e44268ff6a40f1b645eb89390e0123a62a781f6845323a44ca41f58ea64fd411481f5240e4b8c960493d927a0772960d2c127ee30ec2bf902b205943567d790d514b54fde7c98870a5c741d443952c19522294c2e98870a40f18dc3188a8b155207f486acda914c141460fe8a669f5f17542e98aea9f272a5c2ea8a5283eb07d455b45af972a0b6421b44e1854e066c0f741f79f1a3e4a0facab3006207d43c993f50b5e4fdc90390510db207dc1aa80131f5e35645a084e121b1414636c81f706aa004c3a98aaf21aa36a4554907709c311ec27087db13de0b641408bdb20a208ba903c1f500621e4c9fa85af240e01340fb87531f5e4364a674faf806207d43c993f50b5e07dc3a98faea40f01340fb8753155e435483b8fd6a1ab1d4c31b8fd79b522aa20fbc355002618c40bc86cf03ee1a048ce45af8b5e2ada5d9c3ed1e812d5613f827b045d16be114875321a9102e20592e32989102e54892e5152508a655b93f5006207d43c9875316aa0f3c6b78fd71766227c7389207069208a46578327065e0bf420582fb010252c483b4229845216ba7ebc3cf1ade0d240098fd7113e39c4a03940f17120c9c19782fd08160bec03d92c10019503e0e28871004613fc38554079ce2004c1a485a1272e16bc5c483270816457c960d23f07ba115425c45af8ad207140dd802309f613fc27a84b90c0617f424985af1b5a00327ebc349079e2e540e282d926220c9c17d81ef055a10da5d9c349079e18dc5ca863d038a54225aad3f50ea62ecc5aa8fd6a40f28bc4384fd79f5e226444e902509fe3ece38588709f5f18dca674b558ea63ebc5aa947c9f5f4fd45d9803103ea1e4c3a994390ea60d3c0098faf1eba3ecc81292c1204a150c1e28faf002618c425c93fd0a061ea47eb93e91e4e15bc2059423240d4ff626784d109453ece318889f0f524ff40e28fb31fad4ff61be8327156a0be420594670986291c50491229faf06940e28703004627bc2a18bdb09723c647eb91aa9f5f0d3c03b81751dc12ece9fa81f50ad22ecc7d7863720ee166444e83c5203d3ebe3a98faf28f943ae02b92da9f5f4fd40fa856900621e4c3a9834f0026501c31d8b950c7a4ff40e28461094e0f748c78faf21d5501e2b48e6d113222743488e71078a40940bf8bad2846034a9fec013069e15a431d8b95204a0714193885905fa0bec8af8b730926152c25c4bb38ad219ec31885ff29a62ad41be84c32246283452588a928ce0f948ca91f701d22eca9fad3f515754fee58c85c915fd4e762b1919b00f62d8c9ce92eea6e74e3c9b9847122bd4e9e1348b1aa6e74e3c8cd93a7286d27760f093728c57006c4ee862aa7ef07d455a53f583ea00c4aa453efa4a2124c6b653ed90aa3a548af53eb94ae29646218a6aa7d318bc2a186caa7cb2bc41348af4a7bb2c041348b04a7af00e4034539d9262089a6f1cfcd273a23120fac1f5157535c617f8de2907320e46b88c869feb05447fa53cd8af20e329e2c2a907194f061768a209aeb17f46ba8600a75f092c1c54d278c6e349c44c8c871c7a045481690e8a6d705e49925347a62e0fdc21d5319800e0202988c349038a08ba0fac78f03e94bfe6c5830110b94a6e1cb8337083547e656282ed152d472e5469047151d438616f834917a610da830c3c1038a0be41934f9b86aa3c5e0bc843e9b472b246218adc9ae3046c3684d318242008a4d7c2f92536008a4cdc9af133507d60fa8ab6992f00bc0778ea716f131ae1809060976b006c5c589b317692f663fd84890e5d2ed65b785391ae1236663587c711b1266e5b7853902b61af246cc8d91a9d266663588d9225925fe283872e8f4f409444f46a9992e3dec45545a58c5e1b2a0edc1db0ffa47622d1c02302ee3e6a1dac3b5239515fe2b18bd889c31d4c2308da3044d112613991f887eb119c3e2870083eb07d4559436f8a1e43820fac0310ea64bfc5388873068207d46818aa683eb0dbc3f988a71c1a29240fa8e290b490dbe1a087f31eba17741fa89fd148e35944388be5262227bc46d8bbb06dd0fd62ee89f1186221c455c8f1718d634c46a384e70d5215fc08682b886df144c2d1836f05262ed42708447091613344bc899886df144c09d802711f625fc4cd83f50892122c47f844706de1e9a988cd5503ea16968d78ab88893144c2d28448a5ff00c455852c189fe089a93cc1791845499603283ab0631495e09f811102f549363169164a18f06c48d7506b941230c469890c7177d)))) (q (q (q (ReplayFast.packedGroup 6 0x32649998b9519a634f614089311a7a0c9aaa4cac115a22b1c5398ac5157a199416287ab281507665528aaf154e29c455881d915762aac3f48665196907665588aab0ea61efc3de86d915762aa43f48e731bea19942a785c32552271c5248a4d03b2121c4e2890313d2404401e915717093f3e9da8b95265534f6023808081af2acc213878501ad0ce619c8a5481af2ae4558950901ae109c3c88fcf2a9234f455a87bb154a239c2138bd506622a2c1d189c914e155262bf95258fae01327e7c4272a4a217c7e785692a013f3e06b88e72a12109c3c89549166e2ca457a8a87160a3f3c55055499562109c4738ab515521eec36c87911556153c51089ef1516550e6d58a70aa5706c41999066aa4b109c3c880d72a1253caa8ec2ad03dd545659b87e9167d542e59287e916555326a648a6a937b2bdc58389bd14d9035e213878501ad1a7e377869e81af109c3c880d6a8c7217ca3140d7884e542406b885f266a518e5c788bb242f376c91b40d781ae109ca8485630ea61f5c02690e30afe2d8c2ca863525de518c1a68bd3242e21541938279086e10fc0a1817ca8c7551ca3152179102109a06bc4270f0a035a0acc2fb242d035e55c80d72a160564558550b8ad2109c43195018b7648bc6fd5325a94e27aa0acd50902b14ae61348aba9adb09e413d832c81af2ae406b95090fae013495c8d6d15614ae6213885f00a222ec85b9237179214846148cd3264935b621387912a12035c21387531ada550ca314d6d869a31a49f4885310aa168c5e9801d2a020c9c13c8437087e51440bc817101022f040048d6c91eb4ae44454159aa862aea06bcab92a121d4ca3b80d715962b0455f9429158e2b14ac587e300b6170c4458667147628fc4e289e90b5204ac35d40d7884e1e445589509084e542c55d875310be51dc7ae8b8f19a622ec1f287e115522abc5558ab50c3a498c8d6888b05ea11942338a3b146a29c452a8e2900b602344e7866702b2035c47a55118db238a438084650a9e240c17a82f314e22abc4e788c9058a170c8ab816112ee107aa85d5092a862c9458b873f15fa23864708d62aa131e2c21354f1832a0032a77cadb27fe49caa15c7f32855537657a8ad3157e2bb457b8ebb0f620e9aa6dc523256952e68408aa2a7a74f4c59554a9992a52a2a59c5630c6e39b2a4dc7d30c762262a41d0b7281d4ad62fe92b50c0950662c492e380ca4b8a213c427156d50565dd8a12a4c7187493153ef9ff62c0a6e6c2bd0fda373284ac7d503821c8a213c227084e00c48d89094a56f01b400651b18c62305c85b90af10a615c46b788bf229646c491b50af8c6239b284ac753215e42528d8c5270c0142be2b191b0a12b109c736842700621d4c31b94829bb700aca5944d38056002426980f30c09305e31890db1cd92d565578aa9151634d452a47179552439c555442b95be0e5c54e442796aa305c1139415212a00c421390b708561c5c6ed875310e221ccab88331251205e425a919c8e2f42543a987170ad2526a38bd0950ea6526c43392b6885750547de44278062436c0188b55182e50547de8a370ea64fbc46088bb281e214442a8427192a42bc38b44278bfe1b3c5e084270856505a9f7c03116aa305ca0a90950ea64fbc433949aa7df00c45aa8c17282a42547de875329364adea6d85bb27da403670d84b29fa714ac95b4c178ea6305ca67900d282a2d5401887530ad2219c2dd8e1b20f221742b493ed1f75386e0258e1b0c0a13cc2ff4c179fa6089c8068811005250545aa8a3700621d4ca0f8c1710ce4fbaa0ac78916a94956ab78a92a3571b944624fd396aa28dc3a987891fa6305a806cb550f1200c451b8753182e125ca1d4fd39be600c278ec6e11e393c6653887e32019305e438870b1f752d56018822729e2305c3c98753282a376ca0c8871235655c49f4801324aa21cc1988f19237646740bc8175081600bc01182ab054a2d540e28fd2a833305c3a985210a561f5c02694dca82b00c411394f1182e1e4c3a99415118222ec42a9419156621c44398f192ae20cc49f4801329de53a40ba817918de008c20581c516aa0c9aa0cc03111825054a788c170ea600ac016853d2a56101260bc62d182e52e4367813f2831376e4338ddb117d53c601894f110ce1d4ca7054f180621d4ca418031044e22fc45d92370ac6149c30285fd1b5a535a6edc2b10ad2376c5e492b7005d53be8ce94e98286053406848b7916e494e445888f24a61eec1ce8adea86b0d24a1a53ef8c6a18e42b185bb27de50eaa70d4bd10e1537e16c8434a9bb21c49439570a9b715a4a6cc867252950662b1862d2832305aa69c01f0a0235d2a64caf5160a3d4455042278f02089aa62c80707fa2302a61c403001a31ae2b88c6a96f31f343ec80e916f152a62ff86d128d304fc017539d899e008a749c4f30c0934a669490e902922f02113c227156d28be4338e92844f00c4113939d0cfe28bca3487530a9254aaa50c3ff005d4e7651794a1006128be01894890f1e00c4a34875310e221cc5178331273a3eeaa51caf50b8a2c125d4c5f1175120b65cf89e12279089e0188227294619fc318882ca94700c41138d2729431d4ca415499805600b44028405118120b641688531cd920b645d882d113151ae5b684d4844f00c43a98227293251ac3c7949aa8d715a4a358ed2a933) (ReplayFast.packedGroup 6 0x7665838a6d15462b94590896b167104560ec81150c6255646b78899050635d472f957507b104560ec80d7022a39b4429887c822b076406b863b0c7a04541008cf919ad045608a93e501ae16bcadc8f951e0628422d7c1d9172a18ec303811527ca035c2d79581204a26f4aa58da50b962acc875910ca8c33204553510d958e2b2c3aa9548a1d72aa47ae8ab50fc62aac2a78abb1cea29244dc89030b120bac87549bd86a2509442a887e8b5f181c9f2811503b2035c4de94f3172a33f413e82810c7630541ab85af2af208c24decf5d27ca045406b8da511ce172c55295b30bea134c2a789731442291c4da94610b1229b40318aa2822b07646818fcf137a18c46b788991cbe321c08d81150da2150422d49bd83b23f3c9f289bd154a3c0c05649bd9b4e07647e788e727ca340c06b8aa50bea26f4801d00319f3214443e49bd9f9e33e40568d03137a56ca67cc8991cda227464387cf10a615bc08a887f0906180422d8cf90a46146c94084ba937b3d74303863d172a321c16d889b107e3b9c1ca827f0fc22054157823106622a2c4de88a91492259c48183130a9e018c52e44d389a62a4a801d49b0f92335a427caa915162abc8018a54898b310c88684c483b3213c2b4886303b2035c2dd85b7092e124c95a8e1b1c82135483c908ca87b462c0e48239046a0b4c0f7508d89ea1c726a8c851198d0db61a694dd15ee2bbc57887e915ce2bac33288a7148e28246188abf211a50f43d687a1048a0db42adc55b1aa1462e0e1918a9c672acc2e58ab50fd256145248a4d13d229545578ea30cca38ca912c4852449568e0e492cf1cc31c84239915e909f3984ad1884ea0cb554c5328dd719063d42427ce6103b2213c55c4c4586ae221a427caab154a2acc55488e71516153c06b8f95074629542e380630dc2213c510896d136a419418b8c4514e206942308c3710a21c82adec5c30a9e18748df8fd186fa35827b1c33115523d8c7e855bb8cca2fb2adac70f2509398655c8aa5154e076473093e52b6a2aec1be951f074d56e61a988869f13018c2e389b912ce31147c48318ab6f2ccc596837d0f5a0e9aadac0d727ca401aa15c35b110d401e2a4887d110e1b4c36588511ace05d464a8bcb0fb209e44234e61a8562ae24b5c39705da153c2e1816300c60cd47c0879d200e0fa41f3896312d6259466189e9130a39842118b6f05863f7aa15cab3154a4f945548aaf0c3a50ac6218aa6a85728d45fe942b157556ce5758ae715a62bdc5488a5b07d640f47d08c78ab630d4c6634f89834a3e22ad7cddb118556b61ad8cc683b3076455c53e3910e4f8c6b355aba9ee14f401741d99562076455952b9a87e09a480541d983b2035c43e8ab510be4ae2a57c3dd096e115429184a2a3bf121429884b683b3076493694af03b2035c8ef88630ad216ec2a493e30da61b2c08e814102f5477e0ec94af01ae477c9f1c54918461b2c0639059097e113c9f151df81ae56ac6b3c5490da61b2c08e817b005600a48ef8d66ab5701445db88072b531014ad2c143184502d613180b506e9542662a8ab4a883510448154dd90be220a0ecc1d927cb035c72e53a7977e2bb27fdcffb1491497e58f8b1716324e9c59041d995662ae455d81d92a8941c61348ab08afb4f9457641d995662abc55c857d03b241c4a6e861d24be2a2a838c33106a62aa45528abb0c3a2a9c6218a4111be131452a457d8afa2aba083d071020d53be2a790471b473e34523457d83b215f45988b332aa656246d18a3517fa31e4a778afe8afb035c604857ca9df035c604457d957207642be861d29b915f60ec88172a122aeca778aa483b3035cad194af06620d5c1ac8aaf1b4a076455c861d0af9568e06b9597869a221a089c045022602025d2c2eb109a2e94194559596e2169a92fc3312b2a565c5678abd29f60eb451d89b912ce446c52b835b11ce497c1885597ab2a02b41ad95971575565655f81d906b65652a84d509157d5686641911aab3f0d5cac155979ce6565c5358ae31f022a82acbce7329f6300451a559595ea2bdc52d8ad3152253ec886903ca9df53bc5558aa722724242a84caf515ee2b9c569866524e5518e2809462a95f035c443546389f2211a2bec8e703b202b4a148a8d295e15f452b41d9815a2afa06bc0d71cde0762213c599203e16520ecc4270f0a0762269cac115ce2bec56a8f8114b907662138791084e0764a8484d328c556461768adb04de29d2ac7cafd15262b549c28a78ab1b36b4ac35445953229bc73b8a8ea77b511457844d3aa12076406b8427171e2edc42f8d111ffa48dc2938521277a22041ac80150972342c2b784d2ab0f00242b891110c094ef65c788991ce24ef2ac0c63b172a4094abec281113555d608a811b08b6180428d86d083b3109c3c281d89073405ca4d902483b3035c0ec95750c6235bc44c8839050635d472f87da9aeb35bc3188ffd182a2eb427d95811ae955d621387912ae955e621f9451028631baabac1d92b0555be56d8ac715322cac5768b1714c60fac7c05565815a2b22ab1c20516555586176826eaabb26242c341d9884e1e440ec8ab2aab318c46b78899204a13d427d958129a54ef6a2a8d7483b3109c06b8fcf156a552caac81d910c615a42dd92b50b6e115429184d5003e18ec9de55599ade4fa4812554b9f9e33f41a68ffd079e)) (q (ReplayFast.packedGroup 6 0x2b3c0ec87a916ee28d45fe909e816b47140c9867f0cb202d43188899113a0a0c2a98d011a06155660a8d7509fe13ec33e86d528f210c444388810f22214c9b586030946002476e45538c62226444e8283072a0c141ec811b023e154c55482ed0aaa402c2a7943f15aa1fa44568205149249fc4b3879d14b915561768973148e155455d455b86ba221a2aac5f5156a1fa445845538c622274182889905060f64285c11b1a2902d68e2819315721a0433e867f0cb202d455485530a16156c2aa8f030f0a558a2aac7910aa9156e7ca8c450aab0e8c1768305040a402c62094fe8a170bb495c8a2112e628d45238dd7076a480c28586250f761aa459c4553816a134eac8878b089715248978263802a466205ac2ed0d4e177405a844b160e2b54582927307d60e5c3128627208e29245238967120630c44af85550aa615ec1318373062e23bc0c488cc8897153c176830529de288451a942d005e1ea40ec84d3298107663c5854919cd02d61768ad315ee2bd41cb927307d649d482384eb148e30c44af80b48327471432c85dd03b2212442586e116322bbc57f8ac90b86156c4958add072e3fec5999589208e327c5248a47138a257c80885a706ea0dcc225902917ea064c7cb4ffb90be1b6c61f8b228ab71b8457f8aef159219641828b310ab63fecab285af20c93fee5988aef15fe217c7ae90651eef1e141ac887e8ab72cc4a828b190b862b244248add1a5e28ec82b855b137227147bb85a69a0f0d5c16f8ee90d460544761492b9a023d722adc849060a170c30e94fb20ae28ec4dc89c51e0e169a122d0031eb9076655991c50cb20c140ec9441048a156c5608b0715ce2c043f488a703ee29245238a4b0aaa154c71489ff1862286492a8b051a0233f457e8d070f5231ec4d28821030e141c7ba455b848a3fec2ad8245288219642a78ab50fc607dc55d455b848a510432c8abf15e22bac57b87e9114e291c618855b15ee2bc43f488a7149227fc71483051a0233f457687a929d61d543818c7b28161e441ab92488ab7417c57a42458d2a1a4ca2082450ab62b04565802f21ba0c1452b907f12563ff40be507f959e562c3d68f639ea2320c445455ba8821a4c34a824521ba1a543498659060a156c7fe8f35005e24ae67e8d0110be0ff445e82a5087a10ec1ab8c1507a245d40ea84f52ace180c6d6914a8ab7172c176885f211e2bec582950f005e29741d183fd00c6375c83f88bd147605541528967125610f2122c85f157e00bc17683fd117a1f8415282451a0233f47fe8aed0f52156c86e817c8ab710f421d833106ae0e544e48a76848b0bb45758ae715e22bd41d18cbd0f5a41741228a3b147a38a44818a0d0ab63c744c78a231c5a2bb43c28f6329b95106a208aa4ab230d6487654419a062aa4555908f955e2ae42a795589b471a4c34a802f10be25ae1fe947083b32a948e2944115520c144b580ad03b216be00987911e921a8c0a781451e01134e6d1902083b30c140ec85af0fd2134a4b5d441155225ac555885f211e2b7c61f854f1e065642847d08f2b8b217c61f508f956a3c0c5588a710f56423a4b5d44115522aac5538ab514aa25ac5575441a8822a927fdcad1060a239c7fd5441a38a2aa432c91ef288153be5718b0529de2cfaa20c2ed15763c94a208a48a0071dfc80155c389f6152aae0c2d9038e48aaadfc27f0e4949ae25f926b0981322e2a28c8aab77019430f85889fbf3dc4ad98b8b1fbe01942c455b38f7e06cc5eb49cf8eb2273a213c563084d496e433925a906b004c41a4eed8f563bb207cc00701f156561a08dbeaae71a9c7a34897912e3ada9cac34f2729099e8ba8266a76b4ed4732932aa01f0cd48074f7f8b863dfaa56c34d1515389e7898e26a7eb2144a5653018b9655ca07cd30101f1080e451820288c71224231536b8d8e4daa6e6c7551b9947a63aa93f49e2b0fdc8f446c585f21b126e3c2ff1e290676379819c88330be420c4897912e371a96dc02125b54b2643392c8993f187c64f51598b864562712c2f91c49023e182808e9abb0fdc6ae4b73a2f22dca0edc75903b5407e2c9901ea92b0544a4a529785fe4a5a9cac561272933562e88cd4a55b002c95652678c12499a90fc865243d482e176920aa1230d9c84853ed90b64fb29b9c56126e556163459160a6230b64988553185da54c2a65d4cb173d509e17d942684cf0a0c13350f790ca43da97dc56725f547fe37591feaaf31d5c43b53978b424e5a968c50125a14a8e43292a2a4d315249344be990d22fa284ac6ef2129305e33f8c16aaeb18dc86c436f89ba0dbaab3c8572acd4d2e17d934a941f21945074ca78dd6329a8bac28322e95566176861d214a375a915c355245541f683e846aaa93019430f90d0a9e7056c3589594a95f199c9dec15b0d750a5e3f682970e61471608a8ab6a21b0fb43fe88ae937b53ec51d88e991ce240a20fc5cb0bea2aa455587e91cea293c46f8a4d13d2292452589bd154e2abc4e2854f0cca40448ac861f0b4e121c52a8163238a022c55886d90eaa240c1798b71119a0af49fa88ef04da107a269c2ed09a62b6456a866511d143ae44188530bfa48fca574d4d872a35327fdcac9158a2b04a1495ba9aeb13d43ed4a118a4612fa4dece75149a27a455786650d7629540b18aa689a70fac6fa8ffb09a516be56f83eb2779) (ReplayFast.packedGroup 6 0x2cc459b87550db22c7c2e19493140e36dc2308a87201e12143c885d714d5009620f85dd1552221457e8adb162e1cfc592854f0b860eb478991371c5628ec4d48b25262a28f451f8a0d13d252bc4e28b231eba266c48180250cc60bbc28a4885883e2aa4559885f156a1eec4428a3b27a922163dd86d91c5226e462a8e2d110a2b5456c85c30c3a42ca442c8cb110a2bea465c7bb1c5236ac4dc911b119629e485e8a5c919718744dc8e290a9e170cadd8c11119524f63aa86d90e6224f46c245158b4e14545b84d858eaa1b643978fed090e11a26bccb370a9e170c36c8b3f28421d5464f89c7090e2f3263cc6d90b86153c3aa89c70912279c50b8a4922b2443489d88f7210e23aa5e6c7550db2229c5248e291372256448195b31ee2460209bd25f179a4bf430e813716462b6c9ff950b1b8234ba09bc61d026e2bfc9f38add165a42e469787bb14ca28ec7819126826f09a409b93dc979b497c5998af7201650745728b2b167218741d687bb0eaa225451d8e29137235e4a0c8c5493372c947898bcd1e39232e3dd8755240d221655786d90a9e18742e18d2f147638a44dc89031ae60c3ca84441f90da064c46591690c7618f49899018826f170c30e899b227231e44428137083e279a4cdc54f0b863734231913918f2358414d897c9197368c40b88cb15362a4c5488a9715322a8455191392439232e55c8aab1b0a368c55d854f11962b6c58b93ff0e7e170c6978a3b147e26e44e289e92432169c35c84610f16477a465c54f102e266c58c8add2aa6170c6978a3b146a26e44ac8bfd0cea304463c83ed1195266e40b8aaf0cca266a6e6c6650b8618742a78d2f147628d451f89b9138a25645fe89e91822443435c94f30d7536166d18abb15ce2bbc6c28aec9b4721b40c98d4790be341a4cdc99b075a351c6284d8595d62b4c75d83ad1ac2351e6668d469337569c56c48cb8cca170c30e854f1a5e28ec51f89b913d23dc490c88cb1335341e858870f25aa42c46f88b8e99cf1e144434c41822a19fc6208ab30f1a311265ad3dd15f915f62be8af68c4f189c5524c41822a19f43c58cda8c4f189c620883919ce045432c8cb52042291c6188aa71572547c8de4ce7822a19f43bf8cdb8a92221c8c29198996b045433f8aba98832acc31381150cfe19646208fcf0c62226444e87a91ce2409427f84fb15760df455a85f5154e2ac47078cb5090a29c49438b829883045433f8c41188b2ad455d90711571310608a867f0cfa1a0432c8abb154e00bc55c92750f520762313ca9b0dc22a4c54781150cfe2a8c1f58a910a9e1964a5c862711612fd630e8c0b1862336c90c4ba588e64572508ca110e1e4b5c9429470942356d445f46a98392462c122436da47e2842122c239046a0a840f741af8f561f8c46d8a0d23d2404c1224193956e2acc0d781930dc22acc354878d15724cd408a892b0f1a19641b68b071602543c8e0436da66a24ac5d2836d0f0a2aec71995b110a256f4557436d8f0a0db25d2d545157526f68df8c5292570d34876478d9a02552a354c1150cb22a345498a910a9e1e3454e892b0d522a8a495d4ad17a91e366d180ad0f1a341a0d7cab30dc22acc0d78aa4909730c4a86448f9492107e4e29010835f2aac557841f03260454554892b035e212c24785f50cb226f43c28ab51576382c5248a4f138a237c8088089154e515c1a995b1231621445fa806d00ee2e940064bf5a82e03341eb9096974b080474d49bd883e064c554892b035e17d45588ab5154e29c47768aba883f064c08a8aa9125606bc425841f06a2045478887850392462c0f78231229a0b94193827d10b2380220fc193022a2aa449581af156a16bc20f8aba9097153c32c8aa311ce3e0c8e5448f835e212c08a41af9256045432c885f091e2aac5578a8b107230a45538ab5156229c43aa87ab0fc6170c2a789c71afe121c50b8a1d1c52240c4f48d490e060bd48ab81ae891f045442f892b0cb2123a482cc0b186225cc6c28ba489a7170c30e854f188628ec51f89b9138a240c4f492191ae6156417a82f322ae1aec4628163120a019a247cab909a62a2ca018aab155e2ad42478353198e2ac455387550f76494c1ce91ad147628fc5208dcd08ce27a446f9510891f170c2478aa689a72aac2a78c2909a5123e52a8c4302c6123a269c4d3152d24ae08a865923de212c7e78aa31526472c2a786269097196455c8aa715763a8c93944d38c3a26f2122d1231a9213320c9cab7016b47140c980b5048a1b8456442458cfe19f412286e11666134c102884986ae3ad2122c84b0cfe19644248d6f072a09143708aef16662b7481082051492259c3ce88ad9e062992424c67f0cb21b845998add1662562493a88ab148e257c2aac7971f7d07de0ec802e816b47140c9867f0cfa196405a8aef15fe2b24599854f1f1a291c42481f70aaa2cc20fbcaef15fe153c2698ac907462ccc1768a21146a3e345238b2d240607dc44783b5211622ac27587ef1ef521268238adc8aa71e34a1540b5a38a064c33f867d0d02196405a942915a200bc42485528aab18c46808cfd1a0635bc1418554909350a42698acb0fd2229c5248e491205154e56883050aa618c444c889d05060f6408d8ad1060a345456586a98fd2229c313c8e91491154e55e8acf0aa62b2c3f488a7148e30c498a4553957a))) (q (q (ReplayFast.packedGroup 6 0x164114835b0f0e27fc4e28abb002640440448d551e0206040eb802926a516be02b835b2b5a004c2d788530bfe4f1c067422983e2170c4ff891b13721bdc52a8063066a058c7a88f91016e186c2228011802208a4235405980b22a2a0b0c8c5131e001483e85351bce287202cc86d032600941488ab9006621b40c9802510be26e455483ad02c21eb45bb8a3d141a01643a9875d14fa56b453083351ea23e2430386d70dda1bbc00691fd234501663d68059221e29f202cc85f2b5a0eb44ff896713721bdc5309301066a3d443ce8059088a189430fc2ef0009058630e81610eba187c53841618b8626e430e8c11243227fc30f8161088a1aae37b8005210a29c2334d0850009111624384450e5d187e42f854f2b5a16164dc8b54806727144dc8aa90a9e0094436819300661d4c333861f152e2a7455185c32006404455080890c3a35846b991bf00ae215c42c86ed0dde32ec006444190be1612019c9ff138a26e4554854f004a21b40c983670882199c30f8a97153a2a8c53785c32006199480890851542169c30e84871ae600cc46888fd17d9187e5578aa90cce0094334861f157119a630e83ad111e28d45fe8d611575199e8f78ab48a2b03a41c94441955200942208515152e2a7455185c320061994550861d1ac2293478189e91b06294a28acf030a29187e8018ab48a2b2aa42208025156a400c55789b91572187488d851514d91106554802510da064c14884408b0b341c54e44cd8d2a11a620188be8883217cad68ab9155e26e42a7861d16a90ea619a81630d7e207c211842107520eac1f78bb2883f0b14a0542bd9046384c2114291a02e08d6a4d931282c31f0429a8621104239ec89b402595162ac40128aa682bf187c0af86ba804b107c2208b0115fe0a4458387e908d20094ac782351492285c5808aff160e1fa43aa8afb099a058435687ab1041058657d8b07046a292426686690cb207c450b89e7130e2c0457f87e90b0a058430f83ab0d8214c43338a5d066a207415e46678f22004c1ad926b21d5161657d8b070cd219ac5808aff0eaa1fa47f689511d3d133657f8c51160d08d65808aff160e1fa43aa8e29128a259c4ff95b3046a29e419981b1058a41cc8428735041a11949328b8b11d62394462800f05e2366a11acaff160e2c044ff8c7b03ae07c43c884cd00260d6c2d78235046e43ac13c8b94899b2bec52e85cb0999110623482910e62161458c866715022ccc3328c9f0b86110435547bd82b61afa220c763058a06c4199854f1c5226e44a28967138a41cc866820d0b4e0174031800f11c6239436e92d308821c12333cb191666199c355ca491ac5199e3c881f10cca170c2a789c5099a40442d38a6501121214009835b24660024a234585955e1cc4234829110da064c2c286670cca1fa464f8c7914e20ccc16286aa8ccf0d9c2ee8a8906660b1433386ab8362153c3aa85c31c5226e44a2896720e643347ef820d00c642fa2c2c4690e620a44436819306ce17743de8666857b0cd43aa882110461aac15e85848ccf1d5450b87e31fda282c36c854f0b861eac33347bd93fe1b643aa85c30fc61cbc24287bd0cca170c4ff86d90eaa1cbc243854f137256ec5e647bd9c521e440f886d9099a1eac5368e2d002648b2398c41f156911a620f829115ce2bbc5758ad315da2bdc57887550cca1fa43988a7719360ccc16287a30f7e11a44c38a17149220a489d910d1e8205849bf44698fd21e8c3df87bd058a0ccc3aa86d91c5225144ff8705040e26945ec9085088211a44c7899511ee231400d83ef05e20eac63647a39ab636aa398caf115a607c43f486650eaa1b643d58d631c1a502c5248a4b057a38a44ff8a190e02061c49e429195622a2c012886d032604dc3d4841f0bba2a9c5578291155516160b180631d921aec48c8cd5016e04e49ac44cd9372246c4b3900e85232aa47ae83670b0a261c4f38a0b142e2ad45598885115a1d5446385330a6a153c2e186ab0c3e1f8c41189c70586121c00d88f3134e253c26687a305221cc44fe89f1057a091c0009206915b1d542e1885f295e497445683a907563c62463c7e3104122b63aa8db505860af44634885915a181c30d861f113a0e5444248cb857a208a442c1f10eaa217c3c88f0310fe0cc46da82c3057a170c52a806302c63bd45c588e512ee004435f80b7110a245c0468cc31ffd22b62e194af1159231e3f18885104122b63aa87e31046208416182bd110916162e18f5d1c5226e448d8967118e16145038a81201e22b22c2c5c30a9e56ec42f8e2d0eaa1c0c46586070b0a22741ca8979240e0bc492e831292f31e4443f833106260bc449c48cb982224e2463c5c31372259c48d8e29165a36ac541900f1e06299a09bced11131009620f802515262a4454b8a8f15322a8454d8a9d0eaa18742e1928b24964afc02d4025883e21b40c98367004a497c09b8b0516622bd457195151af22ca228acd2f199a3582012c41f10da064c1b385dd004a2c1458f8b3115ea2b8c5948b370a9e170c36c875528ee14543f18a0b142e3fb4333c82310420b0c15e8533110a199c64f89c711e6006c243894f134e13343d18247052200043988cc1240d221629987e30eaa1b642e1854f16de3d044a5897900ca327cadd88c706de26d43d18bdb0522160228ac9ff12ce246c4dc8e291652) (ReplayFast.packedGroup 6 0x15f417b9263045218744458a3b146a38a45fe8fd115462cac59c830f0eaa1c0a222caaf155200444368193243633f45ca827d1576486c3038445112e0f9441c8a49137245f2222c5c32436181c1df8437087e0f940aa866518e220e217bc0611662551c59f4061802221b40c980611df60ee40e181cb05ee1dfc90688510d8a16cc07887cb0e3a11dc00642f7802201841a682f710be331a17bcaa900223404436819300c20d3417c83b906522ae402b8aaf0453170c30e8d73136a26e45fe8a3b11163f44a60406190da064c0308d47002201846808aa9155e2acc55c861d0b861dfc55d87f31ac21aac5248851137245f443f406195522acc55780111a02018442f886d03260fec45f8659117a1f8455c8c370dee1b8430e85c30a9e2a2c55a8a712a3e38ac3ae926311ea271c17782f10a6a121c002406180c22aa20d7cb19165a2ccc598955311c101860088d01155e018455d419193723d42030c5c30dee0df433288a71492291c4dc8c311572187482e928b1ae60c3479b403d8c0a03a432b401195562aa40d7886d0326351c0c88229002206bc7e7886d03260be41b385dd15662ae42a78f5d155e170c01e8353156218743d89263111628ec51a8e2913722ff490c8f711ae6119401b8c53151229b403089ce832308a400881af1f9e3d74436819305f20bdc0c88aef15d62b4c5768af71d762bd43328d610f62043c5248a470c42188c7148c311412223489693a7072a23bca128993034a288c38342f790be39520c8cab3002206bc7e78351045221b40c982f906ce1774557803d8a9e3d742e18445007a2ae430e89051116291c51d8e29137235cc02b832b034a1c0c0c88aba807b170c01e41919d821cac6b0403d888a00f43d88b1e807b11147ae83050f62153c5718b3f284240dc23188a717da1ed43d98a49148e29344e28a0913d240442d39157007a121c47788eb05ee267c0c88d40888b153c7ae8b1716562ca49e9861d088a35820d7caa9045221b40c98011119e17745598aaf156a2ac4a3b85c31572153c3aa88ad0fc636f471588f5147a28fc2328533035e27a4a578aa691a32c8c56d8a7f16521d749b048cf85f20f1444d889d1ce22e54ac0827704324312457ce7b1ced22b630e8ab89073199441c48859dda29f241cc37d115d207617c86c50722008400e84490e311cc62a78b9c8afb15f4577422990da064c1148d470e611fee34a94c28e6308a439887fb0f0a1bbc376885710da064c008883920f2207444283530e6a00844f091a3173e149426a48858dde1bb442b886d03260be49cc8327231e01b41e0913d08fa3c9c39284fb22fd207642f83511d091fee39886ef10ae004411490790396217c436819305f203c489e86c50d2a0c9402a95b101451cc64368193002208a441c885f05f221742b8917903861e142d74441803e11022d7c71f0e4213fc38c8441803a1f72114c86d0326004441c82f904521dfc2d784410e62215c37686ef20f203c439a8ea70f9a072c4f083c1292a410ca65473585f244f40788f2b0d8a0c8402a473185f21b8c398800b03862f2c00f9449078603a44d78dc9049e103401584d528a91cc637186b70b651b8e00e81cb179516ce8c6802301d21b12220c5af002208a43bf886d0326462c37180210d6e215c376844108fa15140e4917f1e4e16ca371c2f9231a463c19481cb02261b1235bc7cb1cf11aae2a78ab9156618744de45af845221b40c9801102c21f2c3bf8e7910a256c2222c905148d11068c787cb08fa3932114c86d0326004441c82f908822acc55d822915d62b4c5788a7715ea19943d6875d083d08a61148aae88830d446a881808453199478f8a4718622ae4105d51f1a9d05861a9816083031e1c1a892ce82c30be48c6918f0652072c03b8022816f54b4392401195560044559403398223cdc2ac861e804b181c20d8421072a1adc664889e802321b40c980110fc200943f98b2110be2ebc0198b1a804b21b40c98011004a02dc6a387e315bd02de3f98ae4804b21b40c980110fc200943f18bb70d261a5401790b1156900ce8588bb70e1e4b52012caa90022009455d87fb0ffa4204332861d0b8634bc85c8a3b147e26e44e289e918224044a578e3a804b21b40c9802500220a4481b8b3e80232aa4012886d0326004451d8a4900662b641488ae30c3a35845728d472a3500ce0198aae80b33a9c129403380662aa40088a3b004a21b40c980590522110455088170c3a4a2a02cc033002229246298aa280672aa40088a3b004a21b40c9829121f22ae2008caa715162abc01981610eba29c4554803302c2205c02c80250022170c3a989b90a9e56b442880b708c2396c2c586070b5d02de00985e90982147468f854a80232aa42e1803302c21d7402c89c5123626e401286f714aa018c19a81631ea23e4405b861b002215643328aba82c32abc5548033004a060437b82290a9e170c4dc95bb13fe19a44a28a7102c20ccc16290850c36082c2228b870b1519a624386e2888b238c475800f035a0832105c9ff12ce1bdc222846b0d5626541788fa9003505864ff8a71210a0b14199854f138a170c4dc89450dee161c608844502c22314467815b11c6244c0078091041644cc7db42298b8626e44ff891b00c60cd40b18f5119aa3e4405b861b011611143348010830300945548033102e)) (q (ReplayFast.packedGroup 6 0x2ae45238c31154e2ddc5454383802207b411a8785070600bc33e8c6b20f214545d981bd08822ebc3908eab08fa35c40114bb39ca614525d7c44108891456a5f8b72870708d43c2868101de31ac050815302d63b5443e41ed802208d43c28baf03da00b428a8009060203c447e8ea707260f8c00f8c9509aa0e0a28ad07907420bfc127838b0726145407484450e3d17b61808c9c874352fc7da41ed8f0a08d42f681ed074108d63188234874300bc33e8c6b20f20e845e68b9d08e611f438d8bb300192e763908fb513a62e725e6c71d0e3e11cc4e98b9307150e865e687210e3a11041d04bcd88e611f45c9800d0a2a1c7c5d9cd710fb914564e98515074117b634080ef02de31ac4a29079192a0d8c2f68976975f1e14a154ba38a8219f442282dd085a32543684383849e0e0c8bc8602973b0bfc1c54b8785f237241c580e901e211248624b1f9d4a22aa529c28103a5280e4d78ddf0bfd278642991870bfd273e13b8445072126f61518844935f2e7c127824b1353434c00649a7859e4d1a4d2c3572a4d08d611a889c933f25dc38e84f50045266e65a8afe93132994533826914c51c660e5871892f304b420e49778e420a0438e494581de566436684ef247904de3188d6f026e4c4c27d86ca802300442b48863061e1a3ca3a48af95722a9c55a8a711d4622bc44a48d1a8ee2344592478da16e2e8a28ccc4515650c3e0088519022a19646d38945061e057c28c878d1092560a4a2c15f0022146477e834d2b3d24f654d8aa315423f8c54c4519802224f432c85191b4e3d94187c57d24be51dc1878ab8927b00440af8863123b384423148cf8a021f7228cc15f0022218c2b48d010452384497f83f907ee1464467491b802648ac11b8eb1032a4b7c1c5491983de08da48bc0e911f9244e377921491fb4f141c848e38b7616dc04c849320f248540064897908e20f415282e0909f18f4643415f8022369c0af481f801a027c61c46578c3a2a2c32b8a548f3b2ff4310473f911e22343d8873e8d7f0b5411b4657ab4234ba231c5690b6e16ec231849711f90ea63ec871c82bf2aec32b815f0f3a00441d481150d22196443185691e4a293c46f8ab5109e2a947398ab11c1e12142de809f1a42362c747415f9576195c3ce801500220ea408a86910d1a19647928a4b149a293c50c89e911be2ad44278efd0f0a0cc40af8e7315522a9c4418485084a1d745288aaf0ba2058c35f881f0841220e25f84bd09ee152a0afc7e9157e00bc5628abd050e057a427cb1915ba5624540932f14c91e7655d80110cae0ea408a865910c61e74ac1835311062ad43a98ab10f56107a3cec3a90cae004443195b12b051aae1a98c088caf0ea408a86590022218c2b48c2911ce1cac55a8abb1e4a292448d896713fe1e7435586572add1aae1d4801110c630a43958abb1dfa0cc4427465795521aac4d284850b7a022432b479d958a2bac56c8a61152e0e5c3ce484f954e239c5528e73109d1aae3558adc82bf29cc52b875d058a35fc99781630ba2057c41491dd07de3d02355d58914ca2a6c7c08ac887530ea400886ab28ee497c2be88e31572225c32c830f861e2aea44bc8630ad216dc2dd84970926225c47eca3911cb181492385fe912f2ac44318cd3112d238e00887b390c6309a1d4c01110c615a435592ff0d56004443185690f66233c32c8691013e16f424283a915622aec470c37d0c42292452589ff14322d944718adc87533d740f883a916662bdc5728b2b16422ce453687e30eaa30a43978aa313fa280c6058965123a23821d4c1f10c4229245268a4f1372246c4b389ff13d2237c3c88c0707522bbc57689a515e10ea61be8f5d075223944d28adf16362a744708a6691cb2c6456e8a65153623862e8900e87532c8c56d8b17164a2a64531872f0ba20ea2467c5690b76118c51c809f0c0a17fc0159246903b12f42299232884b10946b247b38d5600442b487b31562233c55d88630ad2239447982f9078a2384193881d039e17c414091f691e70df441c8ab091cb0df455883531071238e5968a810f5639da467c8630b6e124c00688cf112e23861e28d5e919f0d4c44bc89715462ccc5728b3915121f8c9c2489786fa20e65458aa7156a4e1453847b380221cae1ad8c2c8d573d940084087823e021a32bca8b154e2abc66a8a548c433144559441f954e2ad420f8a7088ef18f45ca8201038e1c7a231c5690b6e16ec22a8a390c09111614183e2861f4f646a7401180222aaa0d7cfd9111d01864c48d3480230c3c008834d10da064c17c83b9065206bc6ae8efb00c20edc1c8959102250ede77c8448861f06bc43681931a8e2acc00881af1a062aa45578ab9157618742a795910fe635842c28a48835f00444368193035e3bec1dc834d061e0feca6e8d5d086e088c9a8430f835e00441a6886d03260be41dc832900ae01843c6830f0afa497c2e18b23165a2cc4aa987bb1ae6320c6a7430f80c200440d7878d0afa497c2e1834d10da064c17c83b90652015c77d81a5060a10441b3830f0c3a35cc4da89bb13722ff446d8a3b088a315444587c527c228ec30e888f1116170c08283b6888b2caca858d60861f00440d7878d157106be030801110da064c0d782f715522abc5ea8ab1157218748be8c8325850bde1fd8229912e486a0d7c0611eba1114a3b81af24be) (ReplayFast.packedGroup 6 0x146028807f134b217c4d1cc3f1b1501464c4885f0ac6014434990b516e9014603f89a300a247bc4c490dd10be00bc1fe89a5117e22f400a868f054a46cc4418f211379268e17b8fdc80a318b433f805121be2f5203fc98910be158c42e89a3000e0bfc03f802f0d262dd645d852724b101fe42f89a30ac6217417f8e6f05f6001c8f790dd07fa22f41528b75228a01fa4d1c56310be268c42e83011cde011c8f78b7590fa26f62b1859b146e54924d2c35710be0ff44d282d3117e10f408d8f349347158c4d1800c873f0e7c41049a3a1ba11c499a937a93131a541ff8b8e929721845ba493d83ee115411a491d9cae27aa48bc80b001a125477b48e388024a8a41cc4f90a951276404849d0e8d1d0e20680588d8f00a436347359a3200ba395cdc5114d1c66294852d0e8d1b1e5c9805980b20e4a313c2a705561d222f9c0c7002916be7ca84bf109200522d1c77900211456123894b16dd112e078844b173d13c63a1884089b7007c77944b3849a0e42225ce931bb9107e00887791f1600421fbc23518de2f243a443a18562204a1adcff31071060e3cf91e111510286050818302a50ba65558aaf0cca107a154c74d0e8e0abc4094263892a4ab211ac74d23761d1a0fbc5270a461d1a09bcb9d261a1c7208ac08701d20804a3d871c810f180422d84f12119004604380110cfe0454028840310be22ec5e490b5026e21f444087850f16475c29e86cb0da61f5c319804d02f6031c25c41ed86a62f520cfc60501e20e1c25940b78f220d6c91440b58a4612da043c0110106218c33d891d0022020c33d811510c615a42dd85f3026e369c04382f9092e403428c40878022020c33d8115026e218c2b485bb0be6021c24b84930ca24bfc00682ff10ba06840cf93c901460f9404f872b0551028e17f84db07160e4c13d89a2810f15a433d886311c6118a041c01110da020c05a862715160d346738c4081070044043808321da56443c58549069a112c33e926d29ee02da041c011010e212404182f91df60ee41a68d5d26a2339c21f8329089205e40898390810700440438eef01060fe41fb80a3005e19f429e86cb0da6181c0bc947703ee24f2051c3f719ce4a441fb83f92b55020e0088087109208a40f687d7046a19f4340802f010621540518263009a21ec78a93170c5e140c36a93fd26d5098e4248f9504c5028e2a186c7262e269c48b8022810707b400882350d02021c42482290cfa00bc3eb9477127a21f4440804d06b207dc00a860705d20bfc18087090106003405191d102ee460a174c67d05d23c9c8d991c885d34dac25c8543262e4d1c14f838a846b021c008822903da1f5c3288c6b27d24c5c11a885110aa27841c580ef01d23ac40118dc7203600345ec802e846b021c00893e9262e21241148c6b03da1f5ca3b893d1102168c1ac81f70142181c74486cb0a7a00bc4d791e28457262453541f78afa2ae455d899b1ec626220f6c011010e21243c28f9510fa005442a80b70cfa1a048cc85430d8e4c5c21d838b053e00ba05bc78510fa2154428884927d24c5c4f0838b01d2274c01183bb20d1021e00880870f16152444381ed016e336cadc867d1acd07b60f6868102861b4a05bc011010e1e2c43e8855110e45b42a481f727c619f43409199016e1e2c115802f108a211c1559063088a0e2a0fbc78b200e19f434081f70f9a1f6464a80e91a2a046c1c641eda1ea26f420640b78ab6031c68a862f0be2461a043c011010e02dc28c863103d70f1444e40b7810e07ac0088235016e11040f6918d0fba1c6413b821883db004404381ed03d602dc3d48abb0f0a18bc27a91a30742214c2fe86590a2902de3c282f905d2214442b86ef20f256c466380f10e6a0f040e588fd016d14562d78ab483d707b404381eb170e0f1428c41eb83da021c0088785046a194428a885105d22f342a1847d098200540f58aba979b0be48c68ccf0fb90ba638f871d0386072c23e85b283d70df428a885310a21e14008816106a6007c010862f08fa462c174899f0e3a07ac2fe87a90cb249dc45382b3148e08ec50485af165a2ece37087a0928b1d746bf45af956629c43ae841e8a2b1e1417c95b1198e0e84003857101e23a9c39a43a1802208d417c907910ba45e40e185ae83db021c3c881d586a2221a051c54309a2140a043c01103da0f9404380a31e060754154cc0715750756318889d11322f341e3931306fe13d40ea860310ae4f7c8bc40a3810e2ecc008408783da0f940088785046a021c55c8abb188a43243038a47156a2514618840d005a0aa43d6888d072a086483c83a100164f7c2518c39038203a4011854308fa12da043c011046a1e140f683e51e062ae455d8c450c0e251420680a30552302428a830101e208640438054928b1a040a18944988b43245238c310e1930e647e821925493026014802d22f206f49104c07a8ee0df447988a9148e292c6188a19111a521c60383ad288a2a72603d53b15b923ce5988b29166e2b8c55087a3150d07b600881ed176607b478188f315752ece5d9851897b314f42488b6d28652f3693b8136976718c444e83c926260e0e2a18b8283db1e140f6855b03da004411a8785070600a405185150ae20c040788055010e23f228ad079005200b428a800d03c206f494b451588e61c744bb87a9192a434c32c8abb1c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20242668c02977b1e7c5de94909807238c01742cf8ac6039c2fe923f008e4364a6a8e412a825364291819d168a52cc3eb804d1f7621c47728a2a81cf09d4073847f0d1e011c60192ef059e1c2c0e58c9f20f236cc8ba8d570e49327e6ab8976859f300c97780e708fe1a54349868f008e327c6838a2b228600bc1fe82cf10e221d43a98331086a45d4adf4d07808e039c23f868f0ac6166c037907919ca1d4c3c4887110e628a419d8f42993f011c3478c9f14562f6264fc0e708fe158c2cd806f20f233943a9878927b5300e84980e691672d7c55a442790ca1dbc601437f8fc62aca166c7a71ce21f6c70e84e681cf039c13ac047156d039e34a8693005e011c1668427117222cc34a86930d1e158c4058b4501ce327c238847b1fc209d4301837f10e621c41988a2b22be4b8213acdad001a0bec42e819904ea33568c68c4c993f039c02382cd10162d143478fb286ff0be45d440e7808e0b344058b451eba109c3eb86930d1e039c30386350a96327c230804d06fe356c65a422d8be24bbc11688f2993f350465a40e7859a202c34a868f008e158c64f8cb5145601bc2cb902d01ce012c41a8cd4993f011c166880b168a1a5434990d908e211ec7f0800d00a2313498b8cc8884f18dc44c889d193e0a0c3ed42cd8d2a1a4c01782cd008e109c31b85f10c6a1a3c2b18d071a2e0bf403a80551e564b84198834b069e21d4439941327061724a294d17884e18dc68382cd008e1f5c9778d4708e2407c026800d05f606fc68b832b168a4eaa6a3c427059a011c2f7868f0ac61c2c65a886525ba353c66dd34110b90b3621386370fae1a4c31a854b25de181c34a868f008e336c0038009005e23cc6af8461009a35746b38a2b282628a46a382cd03ca004c11b823306620d540d28feb20ce4f426b3cf53059a07943a584a9046e358619888749abf357c6a0cd411455357e4388b9b10ea350483a4cdb8d2a1a4c01784270c6e1f5c34986350a96181c347804719b61184238804d001a345c6aecf5d168a32d48cc8d5b9456504c009941b235a503268bc86525ba345a6a8c5c914f9336e6a08a2b196a3d4c4328cda9a9f4b746f04d41a97a35026a3cf5516ce506a6a0cf530026355c2604d078be218d42009187117933f679e887499cf1c1c55844e78f4e409496c44e389ce138c35c4cdb8efa079448b86f30e913356a0d8f5510ea2d9ca094793896e12e40098792999f4bec660ca2b10e22e6c83a887497372a743b08a98884f2e6c2134cbb8f2645fa5cdc6950d2600bc34a869308022e6c17c8cbb231a31341c5824b0b6532ee023868f0ac6466c17c847b0aee32ec5158cb499774b749004b9b8802330465d9317199e03c45cd4ccf8d261a5498b8c4d001a11c486c459780de165a660c04719822d14664cb4710e533062008ece9977158c6304cb5968a21c264fc47b2ae9325e1ca8c4c9423284442a94c507f623044028c96993b0b6c0e28238993736cc006421981e2112cac386050a362104138827b043131e637781c10e3d31b61008023113e09fc38f4c4f85b608e41408840989b0bfc017824f23ae0e2a622c34f259d310621c957b087930e67388c4e9813407444e4c0781da2392601c6eb03ee390438e8441133d2f6699c8874979b2194015838884230b6421a821105092e765938a8515c24e1454f4b91966e2a1c6bf8ae28e2b1c540264b8790ca202c45d4b75a9a22b12479c40111e6003224ec8650de2127246ac86511a92d962b186eb12261c744bb885d25a2434c5c848d583ee1bcc46a47b1964e1ec459d4a3782c629524efc9df1806281a023c85f1b2e011a4dec495096d269695a84d511ca007c92849a383ca1d2a479c301175120e617c94c7078209cc1c8438991860524472860508aa3bda1c3c8092b5d028607780a086ff3d7c44141d19c52315208cc17f023204742cc419f8fc639f2028c56300a101fe037859a80a3508c2cc404780a2217c2b18047005600b4349870f171e22ec5e485210a4e17f430292ef1072067c1c3837f071221740e888f3217a40ac03f48f386a241820e8d4b30fae0b9c142819903a21bd466980151e1920e6023869327c9011e42f804723de204496a88ba8607101445c81490c0a2394004800b08ba3852023c30323de011a191d53d15910c0e2b1862d0afe19fc72085fc808f014442f8563060622f42008e6f008e2204669807f0662239c5458057203e2ae42ca8607035e5394ab5404780a2217c2b1804710ba21f4440807f0f220c6c1ae40478802011c737805110be41e43eb887d110201fc3c8842706ba0c84191904325dd011e42f856313462174023807e8607014442f87e105620aac45f868f10720c0c468d0052ae90c0e03f806f1102031402b833119a621f485e8563134a21741758c3f28ee1f5c479804d0b2a181c31a85f10a9612e42428f2700160c0c1c7839511a2225451d896713fe0c4c5b28a9a934b46cc83c87d7009a402425c80210a9501fe43e8563189a166c03f95249073217c2b189a5137a20e442e8c3f10fa22043eb804d26f60c6c2cd4839856226944de885f117e1a3c61391b30ac6005483c87d71106013425c88390b2926f62b186372582227480291550b39269642f8051134a28c4613835d110101fe2b1887d146e166a028c05100fe26263498c7480ff01445078989005d) (q (ReplayFast.packedGroup 6 0x1a3c023870b01ce092497782d1135e0ff41e5843a8493028c871869516c605f407390e904920b5c1fe843d064210ea124c0a316c61a3c023870b135d08b63ab8ab281474b5c116847108fe011c073868f100e0034051863925de164c124824f141e0ff41c08ab7095b4be47dd424fa12e093c22240a381ce201c1168fe108f611fc69380470146283c16b83fd044e22f441f88550fbe0eec02840a3808e1a3c0518445945626ba1afcb75156d028e116902d08e20034023868f0146407c78d8111049f3c2c06680cb00260d7a051c0e7100e1a54349868f1a4e011c2008c4d01d2093c22283e3212e028c02682d103c221041af84b1233908b696b80e70ac608b43c0907919c9092e5a38874845b039c40380470ac6436431c92ef0bde0b441258227045a0ff441f9175086e10ec79a80c30b3508b62b180e721b217bc023868f0c72349c84b822d156e092c30384ac906b20d41af80cc895b2d1c473859b00ae2dcc59494871719092e96e8b64845b039c86c92ef05a217bc2f88607100e1a3c69380470ac610041258ba9045a3c2c1c7885905d6353c22f839522ea089c42084ad26f6166c068805706622e345b98bb1953e2cec3d88a24971b2a640d78b2896e739645b94b75a5f24f6a5b9d3fb10e92d966f08ced03ce0032518c757156126be5ec8ab68bef1d94541457f958a295c5c68abc859f45d496c42cd965231fc59842758f124cc20ced0751515039e2b180e70c5a19fc2fe819d1c82085e29e86ca833b15fc073c047156e0b3c10b80e704ea17dc023827508fe039c10b82cf033a2d1423d82cd10aa219c4d7887110e628ac19892e0935f2d142b1919b29c517de0ce847f08f6158c45d9541216e563492c419d88fe11ec1668b8710ca1f5c026901f08e2158c4d78639146248fc2fb95411c8206743c988c3070e4bcca5884bf29ce084c0f44a3190ca158c3028a3101da4b7466d4a318ac618144329259005e3874003838725e650d40f449af90ca17f4aa088ba859b407c2b186370bfe17f480082cc84eb0b3c10b80e716ca26bc87185631462035c13a8851133e25dc97785fc84eb035c2b1869f04ea4bbc0e589770e4a1bb48ba8c9a84eb158c2ff8275283d28c643284270dd61a7c6f08a31001926be1678047135e2d145b988671f652dce4d78b730c6a011c5a28217059e438c0738563117642dcac6925901e61e4c2db8fb296e7011c5a282cf20ee3eca4d7c0e710ca2e1c70b8809005e458402380e7059e381c3858b6317b10b3e0238ab7059e11fc2308217008e2d944d7860716e63d745a2947715722ac4a81946496e7039c5c38865059e158c5b98809005e520445f4b7381ce385a4d7c21716ca0b3c23f947708c2039c02385630bfa130c72094d9157226bc5a28e2710e252445ba8a290b920e8c56049af8ac6039c2fe82cf1c8253640238b6508fe1f5c0268ccf11a926a6558889596ce2ad23fdd23f096d0b9e3b786eb12ed0b3e86c821701ce158c16780d705ce48fc2fb84b70f27148c22a88e485cf039c2b1860505ce158c10b80e70c0a0b3c86c925929ae42dc46042cf81ce158c167860521b2219431a819d0f26561c45d419d80161354888852303391e4e2b18865042e00343788e14859f158c16782e7808a166a167d0d901ce219410b94d7117d09d685b8149118509361aa8cd8842f039c167821717621e4c12682f925de0f041b68c03112a00ba126c0e7042e0b3c23f879317620be42b185fd0bfe43a4077824d00420f04601889528d509363a784f51352070c8bd421784ea0b3c07387fb08e211ec5b287d7042e4bbc2c99532842f11ec8c6847105f2158c2fe94d52a7e26bc26a8527049a06fc45d838b050a463c42883fb042e0b9a3fdc2cf05f22dcc97783c118060db402380e70ff62d142b1802f29b23eca601c401275d2dce5b287d7008e039c16787fb16c60be42b185fd0bfe15dc91f80ef16e600841e089af16da003488884d5049a06fc45d8523231e0a144288cbb042f085c9f849af935e43fa5b9c5630bfe03bc2fe923f21d241dc2bb8b6305f2011c3a784cf27fa32ec4d491d7005e07840dd89af0346214445f4b6581ce52ca3fdc2f90ac6219447192010de61bc45b288bb0ff64a325b2c6370aee0032167c047156e039c167879308fe436497785630b362d9444a80f100de181491f8523096e12e43c4801496cb0b3c5b2911325992d962b180e708960b3c23f90d925de244c00686ed222625da44ac02d08fe41e45b989770382093417f93ce8f2711fc432876f16c90b3e167827486db100c0778ea6859f0b3c31b94770fae18d431c860701ce011c2b1879308e2300c7ae8b4515720db444a8c9729b2538a64bc5632aaa23921b6c04701ce0b3c31b87930fae01346018b451eba164c23894770c6a18e430385631572225468b802b29b23eec0098835278e0db43024895805a00a464f844b1476003464b88949807158c43288e311765504404821c8f27011c3c98c03168a0b3c31b80e70ac64dec63583fb28f9300e07380471c0e33023c9c0e71806341c02380e7168a345c3c988c107f633223c9c52b0a421e4a68bc2cf0c6a039c2b188111176555430289e111ca100c5b64d0781ce300c16786070c7218d431b8047168a3d74a3b87d7157238bc64fce2910e62ac45a38703034a4742601c8651176) (ReplayFast.packedGroup 6 0x349c02385630492013402880a3298a03b423f847108f602d45e982190bfa181497782dd19ee0deca3494d7087503b602680e70146531402880470492349c2b18b6303ea28ac076860725de0b741e58cf7043a15dc01787e107fe22fc21d843710a2055409f8331069225dc30280150f2612ec2988875163a2c9c59d86c120d6279210ec3cb05f20fec1b6817fa28610ea076c04d01ce028c0288b6303ea438ca6280470492158c2fe85ff1d1603b42bb8d290ffe05fc5e9838482ff151427a93fd108e12ec16f801481db2d8c07394c507f60ee40778cad26c6230421d8b6d002a201441b91ec814701340238463009a014405192ef0c6a087423885932a66011c073847f0ac603b43ff9541100e201430292b528d228b48f983310e1503b6026805101464bbc31a821d08e2164ca99804701ce0924076853f1bb6230c42a82cf1ada2102076c04d00a2028c9778635043a11c42c99533008e039c124856311ca05fc0149481179a03b409f800d118647cc17d81bf27ea4cdc196417f8ac611c44d288e50b264bbc31c817f1c3a00bc06582cf05a212c4420421d80a22d8c18140a38ac6436481180470ac601448cd804d0bfa436472094d9145611ec17c94d52a7e46340df8327066225d2028c04d008e039c1248d270ac6014423f847108f6028ca6280b5043217f430292ef05ba33dc017946906f65204006843d26c622fc21d885110aa219c99b827f28220d544794219aa82390429f8cf7107a0b743ef40b59422039a051c05108fe013407380470ac6028c80f80b50ffe550440388050c0a4ad4a34835f060603ce00980ca816b0c0c02880b50c72028c80f8471009a011c2b18219118652042b18ddb134a03ca10cc0510c72028c80f847108fe013402380e70492158c432835f00260864015853f01e6536c25f42198ac623944d280f3027e032a05ac05109b2028e028804d01ce158c0519541100e201410e40a380a211ec02380e7009a0924051863925de164c2cb84a501ce349c2b180b5080200bca6c93c7014a0c044e78218816b31ac51780a481470134028847f008e039c12485630bfa2e7c720852311aa14fca6c8445097e004c1af4051809a011c07382491a4e014405a80a30aee1ffc40290d925de0b7401783ff117e214443389770ac612b4479ca2b156e21d44388ab120ea4a62256c8e702da166c21e843b00ae0cc41aa8395095a2ec22bbc0e7281e507c97782dd19ee00ba1bdcc07005d028e0518303808e013423140a3a1b24bbc31c804701ce09242b180a30fb231e44bb807f80fe40e2051c0b500a2013402380e70492158c05187ff100a0d7c2eb801306f60c0c45f437b81ce436497780471a4e181c05a835f05b6239c02882490ac6219c1bd40a3816a0144026804701ce09242b180a300562f341af85d7002615dc0a488358f2618122bbc0e721b24bbc0238d270c0e02d41af82db11ce01441248563145e0dee251800b0b3607bc02b823704662adc19881a515720dec51d8967062a28a443a40a381ce158c01780a300fe496205ac051009a039c2bb80b507f6230445f880510aa4364977836d005d15de02380e70492158c5bc90d90e4a3234977863503821bb410c800c816b011c026846300a2013402380e7049202d431a857701de100c8c388be8aef01340738047049201442b18577005e14fca6c84c1096e28a4009849916ae1c2e55b85efa5f221ca2cbc0ef0806461c461457784962ada05ac5630bfa17fc077802f014714fc05a4051808e039c0268563005a00a4a6290d90c72014405180091c3623945e084a581e6118e22281f590ce118a079c17f1069028e02890d90c6a18e4014802d009a011c07382490ac6496426a845d133e011c0738249100e00b486c8635005201342b1805124b2135431c80f30f26028ca62835f0bae027c5fd84448147219477b405181ce4364977804d298a201c023824911c610044618a2f10a225dc55b8b4716e62ac2026c04701ce09243498695009a00bc40381f51fc2028c17e807500a24bbc16882cf107d01468d18050814707d407386930d2a01340178807008e09242b180a30c724bbc2f8859305a212941fe883f117a45d442a843b086e015405e8f34894b011c3478445014618e484b80e71a4e013400386930d2a00bc00488f325de0b440fa860708fe201c34780470492129442284b1233a0cc455b887310ea504c3ab93fa894b12942bb8a85153e2b345938b3b2a562b822bbcf5710ea15dca0944a585a207941c0874b0502129442045779f963544a29438183ca0c860098232814707d47f086930d2a013401780a300a109263ba822683eb0134347856303ea0bf42bb807516c617c4795805483eb039c3498695009a00bc40380470ac607d431c92ef05a2092450783fd044e20fc8ba843b00fe3cd2124c04d0d1e011c2b1807f088907d607386930d2a013401788070012011c2b180a30492283c16b82271d8a13540fa4249808e1a3c2b1804d0b2e1112051c00901ce349c07891a3060210041c684d50a8a13d4a3784da809b4b5c124847b08e2028c34a86930d1e039c0238807001a0bec66a901f064218e497782d1037e0b3ca66804d1082425c78584b101961112190c6930d2a11ec238800d19aa3f8402842498d2a1a4c124802e849f1ffc9c442498146438c34a8b6302fa))) (q (q (ReplayFast.packedGroup 6 0x11c5a0805110ca22fc0c980e7299e1d4c553803d080a21d41988b4716a2462c60691792901064e0288865117600f4266928c81430d8c0508d03156902860238b41014201441b18d01102e2d140c983fb077e22fc44d885507762e5490d4363956e2aac1b18219156a3f3c16842e589120b92161c2c321050d8e0508291843a1112050c03d00a2219405081f5917e31d4a5040e38f561f9c1218d7f282a2f12050cab700a200f40508865070e0a4401781f5168e2d4c375877108ee380404380e304010a460288e19156a0a4455b42e58cc6413a148c0471682039a0fac04716c10456432877d179a215c704917881430a440508403007a4a340288e190142100c08a81f5166a2b7c59291d3150507d655b80511c3202842018115008e2d040d38870826f38c4538411590ca00f402880470efa00bc678849d0932045442b84d91941045637981e30811028643280511186202409b885701421dbc08a83631729028609b85710ade216c432805111861f8470c8047168200f494680ef0d8e0db46248393071a0b940cb819b079202842d9832103ea09260d38b350bee2c920d3ce43034e2a120fac1f5156904de43280511186202422585ed12261dbc375910b0492003423981368bdb219402888c30fc23864023803d251a03bc3028c490f2613642d9cab516821d4c3be81f590e22e7201ec047007a00444058051176d00f655b81f5007a2aac028802d06c1165e375929c89b30f743fd43859c320e121b0c8670ad250ec2dd8493134907d601e840103ea201c5178aaa83eb2ad455781f5008e0c066cf8aa883eb01444718ab2807b2adc2d081f5008e2d04028803d01ae0c0426c94c515661bdc438887517b21d7c1988b4706c22d442bbc0130d510d8643a833106c1136602381f525662aa2180c1f50b42011c5a084ac83cf3564558403d8b4207d402381e7168200b402884010602201c11388c310a2214c25684d90a461c7472084fd0079148e3ec87cb01d2278226cc02d140617f40748e41133d12b6438846394622aca180c1f50602118a252cb190eb62c6a0fac051170d064e438819283cf01440f381f5070b201c11389f721b60e120facab5008e16845a081e703ea2d7c0c941f5956e0a440fa44638b42111602394ce83eb16840f3804703e90e16151883f109e39b2124c78908ee04520f3c05125460ab470c880b10ca011c8ff8ab70b422d040dbcab501cf25ec558405180a24b5a055d1bd157d014602380510156283c00840ab956e039c023868f168201441fe81b7008e1a3c0558ae715f6039c57f8d9f160102ae34780e7008e2d0402883fd015606de681880705ae089c762883f1ac2056e21b843d262e2f4c141811b07c102ae34780e7008e2d040288411050e19640ad81e704922c6c9828b37165a4b945a2875f15060e144e189e5036e413c35d86b921ce122409580ab20810e162a78c0b18623db46b9888f00ae0e5418693bb16b10926972875b0ece2c6459895051502435c51d8a3f137227144f48d73036e439c35d80570152022419881551d5e29920f3c05101ce011c3478b411a0232d20adc04701e32bc45ae8aee81cf283c028c04701ce01443b9801080a31a3c55581e70d1e011c028819301ce089c5a0865901e2056c1828aa921ce4b941988ab31ab21d7c1b086e104910d8656d8a7505aa072411c801317b109265578ab909a62a920adc04703ce1a3c0288249032503c60f3868f008e01440c980e716823f3c12540518d1e079c0738227008e2d0440b82870cb201440788b1d16062b845978af316761b8430e854f02b62a7c1c28b27258628ec51f89b9138a27a47b8904f0d7252bc2448b7c82b718745978b031a5e28ec51f89c527de27a40ad904e81e3011c07381e7044e1a3c5a080f115fe2b546748a93070a356457e40f1808e039c200868f03ce089c5a0869506c20be40788385088a439c972833125f20b545ec80a500264a4c64e8239054e07842d9838b003e0c9484d444595de3564576438581e21a5434990790d6e1b8c66a85b286c3011c124c24905a32d1c873415b890e122417882ef16e22314a57815b135a186c502424985a22baa028c40100a245a20f3c0470d1e2d0407388070d2a1a4c43282490dd6458c0f3838484932194023868f01ce19641b08fcf0492346448b80f115622d045548305088a2c745818ae116762b3436d84d2888b0c14432880708c611142428f2d0dae2ae4438876514fa29d4a2984d314e5118e05a8485088b2aac827945f138503c6403840101e217b46e4829f231a1514420917509ea468a1b0c0e70d1e011c124836116820e167a28ab686c3219468c82d503ca0e141c0836126e90e1640381d3050220fa1bdca710ec62ac2073c0e706bf011c20f430395622a2c4ef8a7081cf2adc3478aab01ce03b60768301843a2ad2076d2e50431039e55b80ed01ce2ad440588650d2a1a4c3b08ab103cf1bac8ff876f03ce08d48bc8495273503b655b80ed15690b465698eff152103b607680e7043b1d6c5594219808e2aa20facb41196903b655b880b10ca011c3478b4101da47fc0f28f4481db533c5cd81f50ec203b458b41f596362c0477f8ade81db2bf477f8ada81cf011c34794ce816b1df44d140a3913a30e444c4051972a17c45a6404781ce5224023404d8876030c21b404781ce) (ReplayFast.packedGroup 6 0x12fc25e807b00da529c2908473103a31cc052470f8efa0d5400993ad012e05340b6800d1dc2125403b84bf097a13dc385cbd329be008a37cc1e505a608da34ac4990d2714ec25d468fa7f2198c51d89c50d1e1a4c4bd8b111606445458e4693961e2c6c88a8b008d1f2c2c58b911515f919fe33f8cb5166a2c445978b2716062c7462a91a1222919fe5988b291ab22cea331cb09111d18e63c4943c8b4b2d142d2857d25ca523a30dcb090c122c4a300c2fd286917de48c85f1805a00a4169823718de10d22f6c35500263b8425f84bd02e613dc2dacbd32726008a2d9cce1005d168e0f7802d0052168a2d5c97b156916964cd8b0688670d5400994170b4a08dc2198ee08b4b0d54770835510aa0cac10781bb286a004c0bc816d019e004c2d281e50e8a00bc29d84be8b4b07bc01682af1d8a220c2da85a3894615c600480a48adf2c2455c45238dd637f226cc89909f61b52244c5210a5a1b4a22ec1c308b715942b3800c88971e14966429f85c20a7c151838a8817226c44c864520490ede1048899023e08021c4c6eb1dbd0e16230955686bf2b542e28ad285a306242828537036a24ec4d94227968e2d9a023c6db0f565014651403d808e397401e4047807a011c2d1421983961c7a088c7711c0103b611d8bb2814304a407e8932807b2adc01e867f022202840768fd31be503b65558111007a19fc050898901ae0864076880517462302076c0a1131203b210cc111007a19fc0508989008e52641c440a1870a00f433f82191da60284017421995560d7c1c28227007a19fc1688853005e2a9c10c83ff290605c4a0790e7066210f441b82dd29510d7e113803d070a2194168caa72b0a00ba113c3b702220e141138aab008e00f433f84110712035c554840b117e214c5528ab30dc20b441af94691845102e023803d0cfe0e24ad2802e86bf17142a78411007a19fc47286050bfe11743038c431476240c8738bd91ab20bac5a88c451561089e5558385043200f433f886511761ffc2e2841106be1bdc43a8b510ee21222088c03d08b60444a8c8ed282230e14205844b08b600bc55a803d0cfe089c2a0870f100a20f4422885304fa325436885fd0bfe04449ce44cd8f6e1ee4477440b808e102c225c45b089512763ad8db6868b29d41a28a5889130cc40178b4726722d44558816f002630348c580d101a611cca5344778f8243921dbc3b71571116e01e867f080603bc26689e110a618bc2ff43b7870a00f433f83b70c62305c01785210d95112e4c4802e876f00f433f83b7117e18c40a49455175a48f2222c1c30e3d0e1601e867f084e0e1455b44279da60ac46f94385808e00f433f8385170e035c1c4880711820a8c740440b902e0e221c2cab7007a19fc20088c1055622fc42a838b10a60e1498b862f0bfa13bc3654385807a19fc20088c1100e0e1455a803d0cfe100446082ab117e21541c58ed3170e2acc3ad8395007a19fc02387ad033e14c420585a523190e162138ab9007a19fc60b8385101646c2213c03d0cfe100445f83b71571102629b83bb858e25744d943b790a600f433f90ae87132aac55485c511650db6a4e8aa886c32aa4555835f956a2ac43b092e4861305b4a17403d86be00f20c9caaf115a2aa2043d449218901463e68840807b00f404388670ad2014494a41159f5e296c2e78a6081e3078c87b40a18ad205340a4883517f500f6043805106c2014401e808710ce00bc07785690c0a1e4c2db4087956e2aac0438051022a035c0508193008e2d0401e80f104322ae4256854f10e22acc370875f155e29c455283092ab22a2a1b1d22b032a07ba184c2df06922ffc8c581ee81e32d0495980f0822b011c0288b410142064c04383fb18d600f408a8ab5044e22fc460885110a620141b183090a461c72184c3fb117e2154023830907722dec1c580e9076e46e21b1c0471c8218142fe80e924750c2643a83311eaa2ac416f8d59123641d454d4115808e021c55488172565021e0288e19156a2aac0238b41014201440c98e1904320d8c0438115155e039c5b083310dd6153c30e90d71c5628ec23089b921a221c402b8753084e0b9c9a5871d0fba233c8bc903129a504560288e1911ce2abc30e9465147626e44e2887510e21d4c555854f2432240c36b86f915623d5401e805106124a3408a43099eaa0cc430e80470a9e4864868846100ae2d5470c8865008e05b40098eaf011216ac242936f097645e4921411590ca0454678408786c60864028819310ca011c0508b41007a22ec404808707720be41b6802e810f2aac02883fb1c3200f41848aaf0c3a153c43a8f550ee22ad43758e2b08c25554043871d12ee233a1c3cc3104150c26a3b8aaf0c3a222c51d89b921a221d44388ab117361b6c184926286c7028455c40878bfe021c300845b10b61c5427a80591f5a0e4a0c9c193156d0a4637989ea8327011c050829103262ad4113836315562d0455484ad15662ae455386e10a9e3a8c5528c4319d228ec54589b9120621d45ec90d105d60cc45a88c4500ae07249cc436d81de100c1c643638326011c5a080a105222ad41138051095a2a9c6748a8b05f20d8c43a8bd9188a2d421b1c04710ae41e4377882c83270a440238b41007a01444328193070e2ad43ff88c3080a219443a88710ea60e2442b91790e92078c5a942918522)) (q (ReplayFast.packedGroup 6 0x33c036807b08a233d412b803d061e051c5a0825507ba0b64011853b098211f465a948e87bb0a9c04b801319ea0d54067807b007a0c3c0a3806d08a208dc9158195001a07240e29179092220749d88022854f1144009877d093212fc29d8023038a0b6491542579e06013404b824d02aa004c1aa80cf00da01ec02b8cf503de0954a1e80d684ab0d5400982df0a7e08dc91584bf032a124400640d7968217b45a280d683df2d043a987890f1e17b406bc87116822bcc5888b0325ee186c32d89b68063013404b801306aa033c03d8cf500623d24294851f0ea61e243c7877d0f22051c25c846101ae1a5c5a088711f4e2cd45798b3b164e4bdc66840d7a91e16942be4031812e09340b6801306aa033c0368cf5016e067c7d8801306aa025c126816d033e33d4067806d08a200c406b419f8376277401740d780260d5404b92b7019d00c605b800b0ad620349e585bd10ce218c3508031048a4ec4973404d812e09340b6801306aa033c036807b08a233d41e78433001a013406b819f0046071416c922b27e61df43c883dd10b6051c05b82550d41035e2498491016f1a7401e86a2809b004c1aa8097019e01b403d8451086600341e7824d02da33d406b8495092200bc16980b7009a4a4c1568cea816f00f418792bd00620714122404d812e004c1aa80cf00da01ec2288433001a09340b68491005e0b4c2498495090a33d402683e507fa31bc7a78e1f016e2d145a090a1168216ac59e8b351c1e2cba026c097049a004c1aa80cf00da01ec2288433001a05b4248802f05a60f3c02640d780260d5404b80cf00da01ec2288433001a0f3c67a85b9033e008c0e2931117120b64915877d03de0a9c06b878f050a004c0f7802d2b86362491587530f121e445a08aa9116a21c497b419f88de12f425c878f0a76570c27c889e812f0d54009870f085a1e440a3809726e60264228819f079e10cc00684930ad6129c9f685b7064e21440e2802308de095c25c44a78e1e10b43c88147012e4dcc228819f013210cc00684930ad609541e7809b00260f7401786a105a63e6a1eec02d0a3e07bc25c9311248909561e78c991bf6226c34282158a02193a0cfc19f08a210b43c8870f012e1e249b9809b0132051c3c7875306aa004c7ae87d7042a457c00684ab0376118425784a707ba120c4ee8021005e146c1fd869709de0954944852f27e61f841ca863913fa2acc42b8d3a8a3715f4a4786510a5e1a0c2d244ef8d2e37ea10ac451012e1c3c2168791028e004c00584930ad6085412b84b908de2f4c01181c52622410c0f7445186aa01dc159c1731dc1095e257845f09de146c26b4215812e15ac249809b0e1e10b43c881470026214442c84531d2a12e428f802f18de0ff498886a10a863a5a0cfc42d0f221c3c04b878926e6026c04c81470f1e1d4c1aa801308a212ac00584930ad612e42988601003e00842a1853b09de03d4017845f05a6214474a8b7b28ee095c32c82151dc210d41ca8325045e075c1598663147627fc0cf85811b5255a458d4581966a1604597419f95de067c57842b3a91a2cea10ac8590dae1d4c0aa80b927320ca40d28215072a0acc3f0867f13e230c43818663165119fe4f28a1510424c1435e8b1a8c7327c46188663292518061aa86011dc205cc2da460186aa01dc05c870a8957457c00681bb13ba00bc24b84b90a762f4c1934451812e026c04c870f06aa004c22880b902e612ac01785b508de00340dd89dc895700b4255800b08de07bc98880228957457c9744451812e4dcc2168789094e12bc23087910e1e026c0a3878f0ea60d540098ee100ee1c2c237915f294e06ec4ee802f08a215f4a4784ab0b4b36a492f44ab8d061692228d37317c20c9c1ca956d291a522c331409786aa025c8f9807b25d605b42cd919b014a13f430040978e1e10b43c881470f1e1e243a9808906aa004c04b919d02aa05e45a0845110e22bca228cb410bda21c45888b0325ee196c4e09114828f00f40184097885a1e249e3878f0e1e0d54009802b0052025c0a6816d029e3b8403b8147094e12ac25184550c724a2433f84511892193233fc0d70c9a0f3c21c4639829a1c2c2818c990fad051e0a6870b0f221e3c3c48753011218e4a53846f097214c42a184f909de051c5a0867e8c730534385814f0f221e243c787530112002c2d28b410c7212e4298923f09f2051c33fc5ed10e219fa30dc5f70c36162233fcaf316222c0c88a8dd524cd18e62198b41001602241ee8d0b028e18e41ca868e8c7306ec17d93f28bef15442a78af88bdb2c7458d897b162d16962a184b91a161b32219c1bb05f60f3c9f9442d8e1e0d54009842d0056026c0b6943d23e610cc005923488670d54216816d1dc201dc8f9809b0e1e004ca1e802b2332053404494a70bee091425e81a5038a0c9422a8023195a150c27c84fb028e227c21985a3a9ba1462219cb410cfd10b6387835500261d1477084330bda18e40b98c290b4600bc24b8f490a56147405284c1000e0bf4679824503de071411b802305be10b423d88c10b49168e2f6870f06aa004c169922b046e06ec2d180991f611d163878355002601ec036807701721c54a5385f7097a124c0524715801606ec8c58cdf005e029424b92328bef529c2378bd300460b642fb470f86aa004c3be93ad0df21c3c01784990bda) (ReplayFast.packedGroup 6 0x2d1a111c223087d2d1e1e78349168e0bf4679832700e20a04011850119312d1e1e78349168e4eec64c85010b6a047460e8e70968f07dc9ab8c98961721a46584afb955a18245574af982a2391249ec6eb259d07de1a481f7086613fc27a850115f624f41e78af9064d24f60fb843309fe140457d8c0d069224f40f181bb0fae2c263bb82df04612bee03a85670b3924f60fb843309fe13d449e4af9837624f600686f10aca3782219c3491e7e2f4c21941f785f60bf4006847105fa0bec42c800d10b62bec0fb877d181a1f5c16f885505fa0bec42c800d10b60d245e98de115f224f20fbc77d10aa0bf417d8859001a216c1a48c3308e2303458487db050207da584c85b10b22bee27a8de083ef1f6c16c823103ca12546f0874703ee204c01e84d695f310fc0a1815a959b4c5c1fc843a946305e41264a2f95e6184c5884a29982a10e2512c4991e59129e4518f4f060a129a508cb3b0e562cf2502c5491c9d280e34b8699093627de05a802e93d72bb43b08af093c301f401149df8d0a2302459c013116527762a89260939f4bbc8cd471589261c52354c34f00261e240e48c4523161aa45d28d049383229c14d88aa936f0d5462549af8b921aea3c3c78729b926961e382010c8e0f2444e49a39576453c555499f889630fa4c4c5cd10e9238627e8cd690f72ad455887551565163e56b909914f51166763890282fb41bc393808702fa217c99a8c291136227400a85011cce4b6c2c7859310ba0ba42a591b309710ba66ed88bd0a5a22fa0bec17d10a630a422c834d05d11246733858f26391166429888085d32aec5588ab50eaa1eac174417da0de262403e8459005605f42484459931201f44d184592afa0c9a22cc727131201d403e89a30042152c470800d230a267c8cc845910f62172470d06f0016509c25180150972164c44e4491931201f44d1807520de021c248800d284e00540df8327069a227431b85931e9e226c39387a915622aec4708e8d0e4e3c941be8a4b14322ad43aa88209347399c011889f118f13fc2ca4491810e5144016906f08e212442ca8e67133e0c9caa69351002a10d425e8f0d0ea614c455a8ab10fc62aeca338a4b14321eac463499f88e2021c1a69185097a3c343a9853111361ea455a87e315763744a3349898b324b6c7334087878a22744c48087133718dc20f4989878a226c44e8501122e0be400381970046389402292da832f0074090913e810f0f1444d889d0a02245c17c914104ee399c01180870242065c89f491b85f20f1448d493b872224ce47e891d832e3ab248dd31b232924667a48882922f0be41e2889b113a08043ea81172892070c36248f38f763aa2213c685084d23961ea889a91ab1f8c4a248b5888611aa138c271046522ce2a4878f097d22b616f878f1d01213e1769328906f1e2c7b0483580f205d4065482d841219041418898903b150c787480d8f9222623fdc64116951fd624d85b88f6f18fc7504793990e01f40ef471580260d3c04d80990e2a00323a2c8690b62053c11a470f8e3208d40a793ca8df7218c66946a389363684826852105511a76955874c8d270054260468f98b6405404d8bc28cff21544288349259d19961e78de88cc746640158f4909d31b2c369811d02f50c3626487f50f3d09b62b284790b3a45d4391410986924182001cc3118161544881888b0b0e09b408484e911d6234c00d890b132a000c033830d2076198a001c003006e1bea331cc0b18220d8c46246518cca196c55d8639807a2ab230dcab315761fa48ea437787320dda300c9eb008624722fbcaa902c62aec55690910c1231c22f6c6651989169e805803d0af916961c8838b029243d22d1c3e5071616022bec57d0bee2b9a2c0c5f5154915f62fb8e828a77297457d8d8315a914be571861315a513165578aa715762ae452a84c51549146e34286ca89e3482cab58a2489df190460444b39f8e2aba255c8fd0e85129e7928a4f11be115e5578a8b14aa2a9c81e8aa488ab181c83b445185fe12ca219d54d004510b671492f110e211842e493030b2907ce5eb8823030e09940f9955e87bb1a0c9a243c7913622641e38e6486c70bbc3748972820f0eb4083430f88f6167a153cd7f1b9e39d212bc901133a153c7ff85a71c76000c2464255ab8245da122c01306aa1be4a74802e8423125423984ba83df008c1008e78833f004c1aa86f905be4edc915802f02da067c140827304fe53a4108419f802600c416f8355276e48ac0f1819f02da008c184843f029a047c064419f803e00842a281d308fa1f6427884ba81af151434a880109fe210204bc85910b6117a036c46f005e1244349404d86aa004c1b182368063025c1aa8013019e33d4228824d00ae01ec036815502da01340188255033e095c0f782a701ae00f4187814704890a9e12a8097049a05b400983550efa1be401740d781ae09168cc84bd110613dc64e802281af1e243c7879101ad07be04b801306aa033c0368031049a05b412a819f04ae01340aa807b00ae114467a800d092a115c22a82a7048a1e440f74245812e09340098355019e01b467a845100f60134018825502da067c12b800d092a115c22a82a702aa015c8cc8245287a071401185450b46035a153c03d061e051c2fe92412331095e7d885b884ab00c404b9345054e01340098355012e)))) (q (q (ReplayFast.packedGroup 6 0x15f410f83239eba0c8a0eac15f0fa2399c5ca821f190e1f3c0ea815f0fa2399c5ca88630afa087c68788611eba21546438121022e45d430387a90a7e0c8c1c681970b7e002c00a84a309790e36431857d10be3d3c430885508ae0e341c883e504762aec4308f5d10be11645248a471c5228245588f692a8652e43d0445990be218c7a788b10fe63da222bcf5d11ce240c4948a4911ba2d54ac88f228647181c0598f0304a2239c49488dd16a909461a8832883ab218c2be8d0f10be3d3c4308f5d10aa048408e811722ea181c2308d0b0a7e12c4004800b110e065c913825103aa02cc2a984a71515094621d959104a2172c1c888e72aba2aa20eacf5d06ba032c052814d230e239c2c08457144229244b188b10fe60c8a0afc8991136057c01094630c8a192427c845917be075444b445988b210bc44344598246225c05983d882bf21f444c889b02460e540119025182a4c4c13d88470a92057a22bc8e712ce1164191415f907e1f8442f858110c6087c0af8f4f110e0cc491388b11492293c4b388df129e3c0c22b494f91ce2a2c55889d914e1057e430885f1a4e057a10fc77f0f92253c4d0885110fe226444d812304f610bc01184fd09f2393410f889693431f243bf92a691c3238444c494f8f921dfc423894f1a3e335a4a7c77f19f1143e3bc849b129614b43cc436f90be47c2123d3851515009e2878247129e2684013867306dd1ade3c086b697c30b5c1fe843c979b39941e89282978305e436a4bb18cda411a1f4c64111410f9e1f383e907324d7234ec69d0e8d0cfe1f58d6b1f420cfa4c8c34f1321085644e8215113504e61eb8138891f123c6b14bad80ee32e2441c919110616dc2dc802b258d24b649685e48d3f1e14ad8885110aa08645be83d70b7d15ce2b9869e9753054405b4ba78dd637aa5d2cb9f07aa0f5c1008ba39cca22625cfc89b113a1f54732407180e2003210cc7d504312b9e3448ae6973b15cc4894585971e161445e4b8d8a5a02da5c4cbc90b7116fe1a985be970f10e421f82a305c52df63c281ee95cf1a2c0174a5f8a52053c017497f8016001ca78873d0e3d247e892831522620c6417883ab21511fae9b483888f7f306c44547058eaa1fac4bf88208d83218c9b485ba8c9b0be41c8460b8746272214bc3ad238d063e2cc84fd0b3500fe36c846513fe154463d87e91206229c0c78a4712c22824452803f119a25343d5940b178a34ac5e741f3831e1d5436c86110c2a07cc47790a912821c14aaf830b052d07ce3aa95b30f7e07ca14bc18f2abe0c1c14b81dc82930e441c5814908190efe3f4914e81671ecc5578aa901660efc20f864d010e181c7818a55154e2a2c85c8aaa8b0b14b485b80b6827339c444d40b3883e02cc5758ae90cb61ecc57340b38cb20efc20f864d010e181c2c2885f117622fc15883e5080600bc5d387b3155e15f47b580b31e06297c32d8a5c816717443c8887f0662018c69a8aa7137e302c0b1891f11be279455a80b302723bd43608421075644722c2c41f0f663d3a1dfc41f155a107c3268eb70a020efc8ad83fb06ae16146168f4e8b0b2aa45be841f0c0e19340438eb70a020efc8ad83e507f61614524860a8b0b029c2a8858496fb3c0c52a4b7b8cbe370a039c07300191ff68d48c8322010fc63fe83f111512de63068c1b1d51159e2b38565001a215c5bac47f04e909c60dc827127e12db624a8b6188e212da59eca670b9a2c02534c6f1093e2846a0486830f334f2c3a2940885fb1dbc0218081270d045603e86430b3102062b38565001a070c3cc4043aae22d84434804b0086215c42d856b0ada003417e876f038605649b78fe91a0a1c7c1b2801508fa0454a6684bf010220bc220460194ce174c57842fd96c255c4434804310ae15ac2b6800d05fa1df43a994ba85fb48cc3a681e30029089673286cb113213ec3ed4115879e326444d9357059e3992021c04b2ae221a45b085bd2812053c33d86850086027a025c1152909010e025877d002a2d84ab88869281216f40a7800900862db430082fd000e24f432c8225164e29a45798b110ba22c741c28a111142352c9924a11967a2cd459d83a18f76184c6e543859a161b0c25c422580961df479e8826843700bc0f4949e80972d84ab88869281216f40a7800900862db402582fd127a19649198015043608941098329269e0e542969271005e0e8435082ab07262adc1c28bd3204a1604a3b8b7916e9086e0048b612ae221a4a0485bd029e24f4919801500862db402582fd0cb246d4196955104360e549a787e10a5a49c401783a10d420aac1c98581070a4094a3b8b7516f22cec5178a1096f3174c5544b7594da2c7c53543858a860e147714b6d927a1dd45e18b6524661d2c00a821b04264e62300d57110d22d842de9409029e180449ec6eb0ede2d92300c00716c218041408b730efa1f6c27f84fb096d180649e957110d22d842de804305fa0024a04814f0c021df473887d716ca48cc0bd9399065a086c8ba9025269e136429692710d41180617e800706ca180249ec009000e55c44348b610b7a50240a7893d002a2db43b78b7316ea13fc74e4b7580860bf4a664b738502073a5b6cb650dd648ca5b2c719046924f617e8349168e1f5c3b8893c96c7216c8a94b61893655c25abc1e303452d361fc838a84a3548c1284b478062) (q (ReplayFast.packedGroup 6 0x9e4f18f391562009c0d48773156644bc00a8a710eb20b2c55d87f30a9220dc82c848508c238fa165d12f14e21dcc55993351aa20b2c5ea41a99f0e2acc0d48759109229c20d4c1a9225e29c20d4cab303522aba165caa511ce2a2c198860a835347bc8768abb069a2a2c1d389f1218d009e55886db13c63ce41658d5d002a009c557877315661e2c8f78abb074e27c461881a90e02222c2308607209616521d3ca4713fa2fa46298aaa804f29c400a8aa70f16009a0d4c9f118621c04445846108a9009e3b98ab30db6397455d87f313320e9c6af89fd140227c45048a4b235e1c043cf8bb318a22f940d48293004d357e6b28485106d35766ae90ec85970b2c3a9888685972ac41658d5d86a22a2c5538f3923de2aec5bb8a3517fa369c3b98aab0c4219643368651249a2ab2165ca710eb20b2a4f1cf3915621e2cac88aa70aa6221c3b98a7106a62acc3ac8dff15151e763ce89e28cdf1e2c2a48847110e4a0433145a98aae19bc04685a88007184c0014bfb90ce3d2c0729239005d1c561a78bfa8b67124c24b80130e2a033c06892b702de16ca5b0c49316c125e61f789789ab7469c4474b91a16212c45c84d5190be42c457390b48baf124c23885d69a7f0b7c69f4d4f99de459269fc5491a7d1ebe67787ae8bf715042fd4d4b9ca22b9c45d4d478a7e00ba6a0c6130e6134ee68586ca9a6b20fc77388149a5321a45b585bc961306ec584409990d22dac9e585b7013602645b24b6b90d2215c5b593689a4f2f0c4204d178cee4732686c2dd0045230657388c09a0f1ffc1fd8ece9a072aa48d48aac9a03214c2ca438d82e20e3267cd28928de2b9a679c67307de22aa675c179136d2fd61d691028f7b2fd44f241cd832a0732335c66b0f792e5e7a88b97077d1dfe3bf887c99c31bb40064cdfa45e4cea14fc85f053d336e634834d2665336632f86090aa21d541df8a49137200fc2c34cd58f1e393a28bc517051e23da668c5e50d72138c221850508d63ae429c4ccf85be15243c788ad108e1f243e88c871a1e2ee6a1c81770a5a3fd45dc843a998b32243e48c151fde22840e38e6488bb11747994cc18d0e026c3fa4cbb87de39a21f6c3ed115132e632c85b129fa229a001cc0b0006440265acae7117d281670c8777140a2b9a658cab119431d8455a4c9f8de21bcca534a4394863efa64dc6e90f41325e0fb8e0080eb166403a806e99232224a2e426984d244e22f6c5c30bd91c1636c87048b0b020c2c2433590da080a071c76301c50a5e19a8296861b1b8418642e58b860b92363c56b1d2903ae07586c699071d54ad94c75a6d254ba534c56b14d1273e2b189ce876f19041db40e58ac2536203ac565204d003603a800c810b0394006406b80d60032037c06f0019014e029800c809301240064045808a0032027c04f00190026004808481eb002407a4007800e03d204fc007013d029600380a498e314bc56b4c6b82aa1b32626cb6910e61d7c5414c4b8c124ef21e6c349079930e603c864308fe167a61ac66d1b852e4642f8b0d9e9611a6234802e958719b45554945956a2aec55987e91152291c5258c3114322b0c3ae894517222b5c8d48ad295872a1c53b91a914f50cfe5968ac9161a2a045328add16320b1419f42a7869a160455d8ab9186a30e45548613161e29ec3ae8b0f14f62b0c56b87e9054d30e69e18aee986b0df439c4bff887e2ffc21c4c2d96322c545324c1b872a2c7a33ac54f0b8a19d24dec4731379246e0bc86cc84e70484733863700ea09cc48d4c17909a173c2c44c09879e326444d81212b02080414085011a1e4b443274c078a0210e421b811d04fa008a5a3c3cf168e226a601cc990a02226a5ffc2a326a124c603d8c99069645244988e6696f718345bd4949a15a0c62287c77918b6143c04cc09925b90c466488310879b0f3421a43f782a20fda462c98f132a252447b88c500362f3c330855f0c1d2fee03d90ba97d331446b28659090a4cea5cac8591c464b725c4cbc30e95276652a8a8b066a2a9a328caaf0ca22aaa287c50f18e526865068bbe929f10fc21b81432285237624f8ef690ff047c13f832507b10d6e1ad8ab09077234420f481f872223f41294795a61e399c3ea916a8b7f00bc04d85b88adb1a146f9422b845629b2258c697100a37ca22cc56d10c656147698685263e47945c444578ad6002c0048863092616dc2de814f103d10a60f18be88647219461a429f8f2a2202041c78b0105087e3228c1482bf3e1455540b3805600a440a408382be321c059889d023638f41e9932b22d2087c473887d10be218443185811eba0a7c041857d1206292455d8d1508b10a7e429859880ab015400641d5a0664b72059c15f0fa2087c6878e6703aa20c414f885f1b4e22f445d84a710fe10a415180b705c202cc174429f82be321c09087d11cce2e5410f8d0f22ea369c14f887d0afa087c42a886106450a7e10f815f0fa2343c5ca8da71cce075441d8c870242045c8ba87cf0ee60a7c6869185069a0b840169198853f3d3c2be860710fa115c42a9187053e10a444341d583aa21f2253c8bd02a222ea1c6c3ff0875094656882ed154507560af8c8702421f44733821f22ea1f3c42a81d5071a065c2df8251001600542419058871b057c3e88e67172a218c10f8d0f10c221546438121022e45d430387a9071a) (ReplayFast.packedGroup 6 0x1e2c443866320b2031c36985290e12003c3b98da700221a94014881526cd1c26331878b110e152463288530e12166c06290588e131e2c6d287730cc6221c2a4800f0e1220dc06280c718761de636987790feb00b401486a48ef34d9c24488148e133d7c016852b26cd198e2a4878b002a1dcc6d286628c3f1c242ba861f0edb107c5564747802202f2384c99f1551187e55a837f1572184c6de8a3517fa187c384886313451c2655a90bd1eee028a30fc37f0f0a1bac3b689a310c2126c35182a9017e1c649a2403b955e1e1455d883b155a197c01d8ca5136900ee55d86f706fe154432f860910fa218c4538a4712c2179c2f284c709962aac2478e5b1e6e00ec30f46c3918a288a345c6411a02082420584ff2049182e5568aa916aa170c6bd92670026118429884c08a1f00b401480b711c50dfe1bf8f8b0a1d0a4642c86f30de2003414842cd8a1e1f84166885720990b36305850f0fc20b34501894a859b0b34305800f0a1e0dfc00a849b1232252a305cff315750b3628787e10599128642b93690e8e1d24250933c8bf3280c70345a98de21bcc006450f95661f8c55a430386062a9a27bce6722ea09f44a744af8fc62cca1bfcab50ef20dfa234c07100a9116622c88fd0bfe180c292802e88b303bc5d04455805a078494b44318fca448a1e8c3b3211234b21e1c75f10f10f061e783a797fe0c9a1c7c34b14590e164328a0f19690cbe67988f712b62dfa136c32b04da0cba18fc3bf1b3231ea166c77918e6215c287426d90b209b48af41cb9cce0f540e5429f8dde33820e5c64b1cce08040e5829f065a21648af84790e450a7e73381cb0c9608042c98723212a3382054c5d50cb6445405489ae841b21a462d809b127a50220f6cae708d105ee0ab87f482d31c8439286ef0dda1f643e683bd010a207a061d1e7241e31d205ec2cd01472a9c5388ab32a3e235c46a400fab8a003a046c61911dd01060118cef0d9613dc2ca400f801e2a2c106885f110239743a983a7008202340618ae710163d7440386890d1602f4558803d03da46140b480a315720a7c20581390f5205ec18f889d1cca191426b838523220b3c42c885b05d627ec2308ab508be2acc2428bee863f40948ba84d8841b217c4408041011a030c57382ab101622e4344868b017a00f4106831f03da461417c838b072646341e1935f01ea150c36a838589460e1218fc00f151508360078041011a030c57382ab055e22e4545885f110239740f682f907160f0418f83c319de12bc5c1400f817a00f40af803d155a0f441d38041011a030c573880b100e2ac40078aa52ac2213a007c3d1071e282c182885f11020cc472e8753074e010404680c315ce202c7ae88070fc22ac41ae80a7156a003c3d483c728ed003e0d88703154e27e4162826f2246251c10682f105de132c75e800e87a30e9c538438f95620e9c04680c315ce201c02942cd955a022e3098aa880a738a42fc40419092217c634808d01862b9c4058f5d017a2ac401e8e5d110243743a9833100a6222417b829f01462a944738a211552258c5558a8b1ff201043d4889b07a22e8a020c8ff11b624a44fd870325c606c449c8a7b14a20374045804080a702f404680c315ce202c42f88811cba1d4c86e884918d20aac152880711721a2c3f0803d114651dc3eb805311ce182c5554053802a3d74029885b05d62e4c38482cd003e05dc9a342cd81ea479c8e8838f0a8611bc1ca84310daa12e42cd8607090a169c47f8a21140228d444982cc80a70e2c1c983bd01ea001c0298d688187023442f80c3110231947c388bf29ee14f491b40c3811a2e3c42f8c651f0e485c5c7808d0562116422a8e5d0ea60e9c7c3885f18ca220405e8ab1007a228c20183c7018648dc7ae835d17921ea42d3853d09121b2c0638e650c8a12e499f91a508c2217417589fa88b339743a98f8710be31944408b8f011a2ac422c91d708063d7429e84890a561b2c27480c70c0e2ad425c8461235a2ae222cc85f1f0e31940469217171d055e1589520817b023442f86851102055c01584970a7a0f742448dfb017a116427441579cba1de40468157216e109c01741578d0a201c4028833005e1b4c09ec1431da5028e01e857d053e2c142ab8b12811b217c20080a318d239743a9888106a231943bc81ed10222ac40b48bb715ce0a1c32c9185154a00f45598aad156a29c45538a5515562ae40af86d9058a102c14f87a91552171c3f189c7090a1b0c17a82f316e2055c2d4808d027a272a361c90313f6285c2308e87104912be36184af0b3e165418d88570346116a408c85f0802496a0b4cab302d22ad22c7cf391125028e42f8e5d10223e1c2008aa5007a228c3c583a7133223e49bb88bb094e0f9401786590d0a0ff47ae80a30c0e19042d38a211206258c545858f154e0e5c7d24999874e39743c5885f11020cc43a98f8708022a945588f5d28ee29c454581b10e0627e44b68bdd1571182e1d38e5d0f16217c44083310ea62a94558803d1516182ca3b8f5d0aae28844f795290e05182e3058a7a909f2b7c541884f1659204642f88e7080322f445d840115cd182e5898a27161d13be0b8802e81871904104829f10be220427793130b3e030c26c4455810e217c63482e901062b9c45d8f8710210ce619c8a8a874f1e4472e42cb9486375a0d4cdcf229d))) (q (q (ReplayFast.packedGroup 6 0x3fc457946e9a20601a22fdc6a70571133661883a3111e186490184eb12be0bb43a3809512e50e1643283850f8e2024942418b831641521b1cc310746480c44786190e31062e3a4803d12ca30c41d182ed2406223c3d4818b1e720f442fd8bdd06263b34266880706c60bb43748ae90af6017483d897286c70d8c374857b15d1201e3a48c3124061ea40c58f3907a220442fdc30506623d5416f87830bf620fc403802f07fe4482408cc31240615d43dc83a3111e13ac353896517ba3b3415c8719899a1ba6275895f07460bb4374874712e51b9e5f08ae68317062c1e8c6fd156d062e38c881118620e8c447920309d6257c4b282ed066e34e44b983131d9a0f440c588ef0dce1e5c1bc803511991c664088c310746223c90184eb007a0bb456b89730dd31ba43dc8718902330c41d1888f0c0e1d2401e895f11120bb44088c7115ae155c2f08ad506ea1a1461083e50a361b3c4ef8541028249ba408cc310746223c90184eb0e921a9c01e86fd12be25941768811145e0cdc69c83131d9a09ac2bd8824902330c41d1888f0c0e1d242ba88110d0a308436781412542391a408c7490d4e00f437e881118620e8c447920309d6257c4b283371a723b34135882585721d1c47748119622155c58147c7917a48c445d47c58f06465a3bcc78320691d2631c8c3107462fe4557471992be3f043cb87188e8f17847d181892a611c6606c83788dfb1bf4384409584d624dc04a43f78e320fda19cc305067229c2384cc31121d1bf64cf841f155a2aa461883a3220518a66188d2f12be0fac654810116ee13ac1768f4712e61a9c2f086288d4730c4829469f8eee465a34ec057062e069480f8724812b1bf404a466385ae05e478b843d22ea4db2322c021003a195230fc1c72069051e3b581468bef1ddc0a345338a66197435c45f390b6470c9b445a59c0e2fcc0a7809e8ab730c41da45298e3a25dc3ee451388ba11fc0e5859d053e01f41008c4711410e2e3308c4a867f122c28685130bc90cce1798a20860709fc08f8022856f3e1c05142158606229a097c7c513e60fd2051c0250a3100ee1e78139042900963c2803b2b2e107c7c380250c3e005455d8ff30f0a3d94051812f15222a5494f8a930c2630d2097cab5155229545568aab1566184c5cb40bd999a46a2051cb13166e2bd45828a6b2252171c52489b9138a553c7658461025d00ee20f80250076005415b8333017a028c55c8747161d02f655c80bd15e1028e55c861301462ad2199c8630f0a1bac35142b7804a2ae455a8abb056e0c0e5618aac856f2aec78f8a4718621eb468142198a8611f4260403b8c3e0096012821915162ad401d8aa8855b396c2e184610d72477c8274033949a27a452489c51372396c2e19159006508663c2869b00a5009641d80870d3e1e1401286d710a21bac5f58ba515763fcc552801528ce0cfc52489ff155e2ad4553821911061214397875d14e108662e58f4f155617dc52a40258f0a08645be83d7004a1c84239915f28922272038c8d514e100963c2821916fa0f5c03882b7174a1e14043869f002a0ab401242b7869a2fac6049416804b2aec7f9946100490ab64318493110501c63c2821903862df41eb869f22be01c415b83290662070c55d8ff3010e2e94012886326d22172012c581156a172c7018aaf149629345278a1913d2237c5548aa7055a182401282c514f50ab67a78a370d7507060e088f284c706c419983ad1a5e37fc1888a3b0f8e0bc417789671292459a0e8c26322bd07060e88a3a8353070401140c78a8e18fc5c1405383b2031c2a1805310fa21440d483c70816335c18141a99f0e076400781a9055a00420d4c00f1576076455a81d91fe62ab443e88631f0e031c298838b15c62a1c5988b05058a1d740d4438b83b23e1c05e81d9001e0ab64cf8518854f440c55441a9835220a20cdc74d03361a720cbc38b0b4a0524156874880a707640cb95b9018e150c0078f8710fa489c15385f310aa003c18193130fb62a2c13b85a321922ac40298a4889472344008430386062ad2153c00f03b2187c54589a52949065e3d480c70a86221c0ec800f032e3e1c43e855b10aa44d43eb899f00221f74153894504ee0a0c6094197a2ea0054063853d03b23e1c43e855b10a221544318529097a128c0cb8977173e233a0cbc00b22ea065c5b9832d232219043eb452990aa14a48ba800b08e611c40cb8b7323220cb2294cf870a521a2c5d28d0a8a53150c3eb899f0022110432a40c7818e005433184e9005614a2063c1d90c8a003c06385f38c3e1f5a063c887018e1b2c36a85f30cc5031e00788872b7221f442a8da503b22ad432291751cca18c45cf82770606052401680290a521a9406386d286070c0c5524645910e076432287090d961b4c30385f3098212fc2278f8710fa214455a87790c82335c6854709910e198c00a9185018e1b547c381d90e1221f41e394b5244d1c260ec8ab51572181c0514645910e076438484c1002a031c55a86d50c0e19147c3877981462ae2384c01f110e13f49dc86cb1706031c331cf490a533e1c43e8863233107663c585490a52076401084ff112d076629487090cc61e2c44385490ef2345436580c702de05d47a48837005e113c0ec87d909051de6384878b0cc61524041800f0ee6369c008865502ea1de2294d2690a92) (ReplayFast.packedGroup 6 0x2ad42a48d1507820db4150843f08720b741f28c9511562ab40018a468543181c1ca91750e561f846ab883c809f05e49b9807b286e0e3c1e5814f0ae24d34052804e83d3205c0e8865902ae2aec1a580d1066a2ae40bc803103d20e545e985430daa181c44841e9904a2ffc5c3843920860544017851f0cfa191436a41d181a205e4018834b0da649e42a18bd3074d055e41980d1066a05e4018834b007a055c55a876703a24a24367854317a650dc33141d1869605e4573868507fa2aac21c8bd30a862f0431f944c82af05e4373927881a320cc4088aa9006220dc9fb883310222aa40188837069605e40688d1507825672068c17900620be44148833106e457c42d885906962ad418e81d10ede2ac43dd884f157607a43f0873d05421d4444382b5086a0f94a288157081e1ce406881510c0e12d4366488795762ad4408885b10b2208c6a98a1306da2ff49f68cb918b51d463dd8395111a39fc51d81fb20d90a863f08ab515621eec15882a5086a1b6c1ca888717a507a655a803103a21dbc55887bb22be125417d885510b621641a5875103d24e341508435072a2f4c36d87e5110f2ef423784c31bc1213e42a95850f8e283c244802e863b2224408831d0a32323ca76431d909e05e48af885900620d2c2398723063a2ffa427c84f17a645d42a18bc0909f05e4018834b104920a64088aa900620d2c55c83cf109e2abc0bc93b51051213e41980311b5220de3a9875f03a22aca419c03114e120a644d8825887e09f45c34811a2be216c03d8de48cc719145c343c18a924a2433185ea866b05e4018834b066a0f02403cc2f13851fce9588d2106591ee67fa86d28f63531401747af85be1ddc662479992fe1d323cbc6eb03a21adc3718e968ef3126c3be8b6b1c0902663be849b01311d2643383b905f242d478a8f4a8e8f0d2422c878303922f4c3e58eda8e3f40d40e38e668e3301ec8f9834700260d3c0b7915f0ae2033a03fc6ef00fd1c263b786eb10d2126c639874d096e34140ca852126d21e62151c7751a120a8c19144478fe6109422381828dfb1d4c38e8b448dd300a40a446a38f1e465a34ecaab14aa2aa455680630b8e19b46a046258c4a3dba314c86503d9188e9b4820d893608322fdc47f0ace28ca2fbc85726d2065438f45e18a823ba4365457b8c7e344a2aac1cb0b3a120423c902527651536470852289d71e3c2a48e4f15ce22b469f82df100a00bc0b8838d22ea1b420f6cd4b1ca220140f644cd8ace2d2a1dac2df076911663c481c9064e216473043f380260d540bc8a31233a053c0a687af05b20c221e8cd3f199e1f3c60a43b586aa4a4a1bcc78925990d1e1b1834686eb1e0c6444363a41206ec22d434780f648240e2934c866b2f3468a431797863fa215cc687256109ae19e89888317457c2194147a20e1aea085cb210b9e2bda080c349195d038616c8022812b214c631408f804633bc630408d81d2116202fc7d90f9a55fa01cc4610b3d00060c58abb1862017c0f88039076a000202fc08d18620e8c02f888f12ca0c14ab98f571e8e042c19a4039811a30c41d186fd00be223c90187a90d46257c4b282ed06ce07c4000862302023b3430c8375066e2b5c56f8ad315b217dc88b808f2955000661892030746223c275803904d6257c17688d3124e0002046cc310dfa017c90183a3111e13ac01c826b12be0bb457083eb1f7e32a40c4810111a623ac4ed879712e63f3415c81f10c51017e046805f0072257c61883a32406223c07080951f7e062415c81f10f2e00e461892030746223c275826b11d6062c176830506c625cc0568fcd0bf5025601c8c3124060e8c44784eb04d6017c04680e111a625bc48586fd014e10444b282ed040602541a3831312e615ec9eb40e18dfa257c4b283a311120bb4182836701f6188c0808ecd163a0dd4198817907ca3102046c41112be259461883a305da223c82a808d0c460404766837507ca1532046cc3124060e8c44784eb007209ac4af82ed11a6249c0a38f4703e2000604682b9000206241b9837907e6038215cc0391862480c13583a3111e13ac4924147807230c490183a3111e13ac13588eb20aa017c4af82ed060a1a9c0bc810b012a0c5c4b98f55136e0f947df8ca9031217847e682b8811f1a7461d405f80721a8c37e896518620e8c1768147166a299c0479203111e023419e81fd00be09ac2758b150571051e1e881471e8e30c41d1888f24061ea401c81a50e1213343bc8aeb162a296a266c61d03fa29820a3cc310dfa22241e892030746223c01c87a9034a3d3458e814721f62bcc81a87b087a31bf455b86a712ca30c41d1888f021641d419acecd062f0bb401c8c310746223c90184eb012a25cc13586a712ca0c4c2bd808d0571042e01c8c31240609ac1d1888f09d6257c4b282ed066a0cec65483131d9a15542bd810a811b00e4618920304d60e8c44784eb099a02320a3c1470bee2eac5934133a2ee1c92085c5e1057100e64b282ed07460c5c71b895f1862480c44784eb021600e438c88d3124e242c1e8833d12e61e5c1b98379026600d437480e08aab30c490186fd12be0bb44b982030aa91536182854d1ea91c6661887b9240515365578aa719d641d201cc70912ca0bb41d183171862223c9018e370dfa1ee401c857b0a9a042c30384eb00ae234c4858069067a)) (q (ReplayFast.packedGroup 6 0x2fcc3ba88010e890fa63c983e88a3b0d5c3c3415182a249ea25ec47f097a130428e91b320963392286c7ab15b50f6e01f800f0b0a020c1ed9237094d142601f8cdf17a112463c4849089cb1e2484e84918bf6080438f448b8922116a072c69701c9112e17d86f310b9111e1a79392884b00342cc44178ac23392204d043275d0f6e01f80b7005e0f6c5c743d58b3e166c733909508b50f2603d834f25d6466a1dfc6f11bc10d8e42d836286a30d443b18a1a86a32a0c3ac8b2c84db01ec1a781c904d90c7e3038e46858f120418f42c188fe140427c8e6320690a2e00e805104f22f2a13fd4070195098642b932708b507e60e48789206907ce43f872283bb19241b8418d9cce09fc0abc7812069049603c81248277053c690410d8eb6043437087e90a12229c5248a4713fe2824397850d1e3904363ad87e905160b1c651810d141a282451e8a1510e2222c41086ad02ad04363ad81f3058204ec47d894116de1fa478e8bb3021a28ec51e89ff143235544398823031a07e40ee410d911a222c086826109be2e2a163c75b148e292c6188a09143221c44458f1d1042137c359853685170b043ad81f30fd226b44d9828b11ee257445388731c1a502c1f78a4703f230c450482c7111a09845d942c18eb607cc37087e911521ce42128b69030629245238a4b09be14344ff8c31141228646aa8871111a2ecc41188210d66098420b81f908110a2e370899711ee04ec33b8425088e122a0f9c6e10fd20a2c5258e0305820a4c0f98dd885171fa450c8a0110460a2c6aa429986fe0a6218fc7cb0e490ab60dd810084df29942e68afe84d3298c2e68afc81db1ce455980ed0b45091e79c888a842b1fb446541f3a9f228520eccf55156d06064f482ac82fb30c42b78dbc82c3267c01240fb82aa1082046c85319de231c01140538502462201fc053157220ec01f40479516239c137403f81f62abc4318aab10be2aec556866d02be02340298ab91ed200fc5d288e717d900fe0298ab90106218c555885f15762ab43368861011a2a947058a4702be3da455886d9007e3e34545403f80a62ae40418ab51ed2218c555885f15762ab4558831f10c221ec07d8aaf0cda02345528e0b149e237c5258a19149227fc714815f0fd21a2c66d8aa9154e17d45f680471dda00fc17a81f281f7014c55c808310c62aac42f8abb155a19b4430808d154a382c523896102be2ad47b486a70c1e03ec55882151516058455485c319b105860298ab901063da4431885510a605f41ea90251cce318207dcaad10c62aac0298ab90106217c55d866d10c2382c52486a7149a27a44dc815f10aa21442258785004a2aa40c08246811b217c55d8f6910c62aac0298ab901062ad40b0808d155a0efc52689e9149226e44308087151603ec00f801d03b22abc0af821508961e140128aa9048f2bec3054215956a2ac443d8214811b0f2442a88531336023210ac6d90fd20efc5248a4b1c5227fc48189591432320c33482f11fda2e120ecc083078e26943ed416180a62ae40b0860724362a9c0438a8b1ed2217c55d8083156a1fa44318aab10c220ec556815f042a1b84524890313fe0bc417781d910f6091c3348b9883b321445be8785004231b20b0c0531572021c545836701062ad44318aab1ed2217c55d886110762ab40af81610cda0efc5238a0917da132c17882ef119a23244a6893f03b23adc1e38aa7155e091c37b844b00662aa2123cab5077e292c3f48ab117ce0c7c12391e903b9076655a87e90f5208045d9887b179e502a0b0caab155a057c336892d077d014e029844b02c22ad4013805282c3014c4448f6910be2aec40b844b2a8d014e42f8abb1112218c5558f6910c22154428801115522ab4309866d00a6551c55a80250fd206043958a8b075a2124553405390c6217c55d886100222aac5568aa91ed2058454583511562014c557826909c9014e5558aa900a61e2c0088aad0a92076452a869d00c612143fe85af0f5219ba0ecc5532b220762029c78b0b86171c5578a550aa65644029435182c22a2c3c5886310c200445548aad0c2615f4555885106a2291c8df8c310b8e34bc52a8f95154d0d464318aab10be2aec556866d18a23da20b0c78b10c6217c55d886100222aac556866d1552184c42a885112562a9c9398aa50ae20d4455886b7030205840ec8a55155e1ef46ce45718b8e56e452a43519ed21b64495886310be2aec430801115522ab4309857d155613945238269120a2abc1a881d889cb19b462844b799de27842cc44b599de391a21fc14b1719103e3c784b687832b048738abe807700f401d43a78de21bcc04e438f8692116219ac1790782345218ec75f16590a8625887b083d31a3c24d89ab22e24f2a0e8c3cf170e209447241a790da21dc0d38a8322562c920abc4e50a6d013e0278a791b7e2c02027d0e710e629dc3b38af08007000c027887281a3158c556404f806229c43a9875f0eca055a001c0d1000650dc0e8400380062abc1ca8bd3079e0f2c55c81d126e601ec23d89cf009e2aac328859f155a05543038bf91b7226ba0e8c8330062000c5578aa90b9e36a46a987530ebe055e3b38ab115661e5c55a404f879e2ae41e5839500062abc9b9838f139e2aac0448aad0b92201c88a400381a20cd455c815715760d2c0bc80a703a219640278aa903d2) (ReplayFast.packedGroup 6 0x26e450689550b0e17942f3860f01ba036c00287bb059a154430e8a3512aa179c06e8a3b1372161c307801b21521b7c7ce401b8aa2187451a8955074a34ac9844005888611ac002898f132a23dc00d87e7047a1f0c64d4097954a028c01e8aad251e2a9a02ec84b13c9016e04b8aaf1f0e0164328805b154a0c1402e409781464cd402c405b80c20164051834d05f2194401e8aad0aa22abc30e8575007e016cad887850b96025c2c4858700ae118406680b7070e270a05bc5750c3a222455a80b702fa2792066c015230a4aea02dc06106fe3e1c3288059014600f45568551155e18741238a3b147e26e44e289e9156a016c1a98aab0b8644542c486bb0112015c0aa80cc80b718741238a3f13d215d42e58ab3154e2ac41c5875500b502de2ba85cb0d7214ec2988d45209d025e030820b155d01868f780a280bb2acc5558aa70dc2134a02cc05d1eca016202ec05d0f66016202ecf9f1516017455880a3007a2ab45578ab52a52070202eca8b00b23e1c0518f5d00ba2e44724405d814600f45568551155e18744818a3b17222a941d1858e80b33e1c051803d155a2abc3288059014e018405b8aab1516170c2a8861d00ba28ec51a8a3f137227144aa89e90b12486460891150bca179c35d8559012e04ac48195591f3204ba04bc5c3209e3044226818080bb187469788f300ba2c8a030caab0dee01647c38651014600f45568aaf007e2a2c04b80b700c23ddc56e40b78cce028a04bca8b00b2194405186670dee029c051803d155a2abc030805d8b86154430e805d181630c44b0855b0b0e422c032c4770bca110c6f6405d8b86154430e89c313ca01742c489b9147604148458f7e80bb170c30e89e50d76270c88a812b209e121c032805d1efe05941d9892f23560902030c5c30c3a15d44448d2f075a05f451d8241138627944dc818080b32a2c52a85750b963e1c32880a3007a2ab42a88aaf0c3a00fc0318fab136a26e45ed8cc312aa28ec55985e50bce34bc26180d5154e018419c8bf7154a0dbc1fd90b50fc202dc5c6812715561cc4172902914e2121c7db805915621d648ec4059807a15d401f8b9d0e62121402c80eb08e6025a030c0a3007a2ab452a8aaf1f5618744dc8a3b1a5e2a9c28e8ab1014600f45568a55155e3eac30e89b9147634bc55383570aa23e1c559803f0db208a40308ab51c920b7c1ec836f07f63b0c5c6420b937228ec10542418aa218748818dbb147628d451f89b912aa27a42c485870bca179c29984e3006a110c094846b000a263c49088f7025e1f9c1208cbc8303170c8278f0724cd04be01a80ff01bd028e0978aaf067e0d64051878b157615d40088aad0cbe187455581810c4104be557833f06b2028c3c58abb0aea0044556865f025e058413186ab0c4218745238c31151634bc5534263825e05845578abb0aea0d640088aad0cbe187452a8aa70f3a3672097cab106b22acc557833f06b2098c0978aaf067e0d64131803f18d22aec2ba8011155a197c30e8a55154e36741b489e4825f1b64557833f06b2028c40b8abb0aea0044556865f0aa218745388b5514aa1d6446c89b5181626e42e8812f17fa2794082872d13822ed2131c0a30f1656443558ab3156218745458a71154e1d6413140a38aea22240514359867e22242ba8773056d0cfe557833f0c3a0d6452383699862091a1accf87155e2aec2ba841f155a197c310433f807e56b455781611852195c553430b88b2303423e8bd284531b643dd89b5137626e451088db147631541858892840f2ae4041803f1f0e21f444087850f22081c6698359156a2ac45458a71154e003c55d8083040a2a941e3837f15661ea43d14207957200fc440833110fa1e443c28f8701061c54634837f1566081c1f28229154a239c55a8be715162ac45388dab06d22722103c083156a00fc43e87910e2a29c401f887d0f0a2ac40418f870946003c01f887d0f0a22041988c6915660dfc7ae8753155a2aec3d58a8b140e06c44f789f917fa2f6c5dd8955128e22c463f820708620c3433686731202178c2ef84cb133a0cfa38ac00f007e220443e87910f0a2aec041835d010e2a9c55a858115623bb45384181949206045264615948e258452489b90c2a162407f85e68dcf33cc4e08b6e8d87158423f86b380fe339233bc7d90ced058601f8c65186e05820e1c2f9007e1bbc0e191d72146230a34ec0631c6a26fc4b6891e8ad72d4c02745658052100c02c44d98dda15ac433910a85f70bec8e143d9917e22ec402928486130ffc18440cf80de501c06742b380f20aca0a2ce0710d2126c3488b64811b190408f82830046136427d86cb028a13fc2ca856508b602341ec935f1932483a1ecc6cb028a047c0118bc100f603041ec881d08022f1c793469796562d9c59c468fa97a1a2c08f87fb0402215c2c888270e391a2e10494bc81f319247338637262603e4228467788fe4efc337c85700fd19a642b85988cc71e3c2a284c085670d54159464587d64462305c013069e2eb438a45f5893214fc25f45c78fc63c745d98fed0d86208a2d7c75715f910fe3ba87ff05464d9a1a6c34d001e00fc61590b50e9210fc1b74181937227140c045a392ee1c742608d1f0fb916164e98c1e812f025c5c940b7805a00a405b457d82de49f4065457190ca202c8ff456f982a22822a9d0151c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x465c0a18bc2804b36bc573401188fe2d6a002c005157200440138abb001e2abc01e8aad1f0e2acc558802514e200fc99a8a8b03620704333403f804e2aec0028ab9002203b2002c0271576003c5578f8715660094538801115621d64002816514aa00fc0418ab511020cc402385090cb2038c553835d058a058c0439149154a0dfc5f382671cee0af444e8a1d143e181c4f488df1e520f9c99740e3804e2aec7c38ab3008e00142848f4b0d32039401f88810662020c007801115620094538816518d20bdc9428be71516239c45e89c9054a0e5421d91431139011e0138abb007e22040418ab5007a00445588f87004a29c40b2815f01c631a417b804681c700fc1ae808705d20f6a013cf871566009453880111562009c55c8083156a081c55788a301c62ab430d8a4913fe076c52788df149a27a4259800502ca29540b086071cce096c0c08aa702fa4cbc4ea8f29010e0fbc7a083ab151506067c380271572020c55a8207155e228c0718aad0c362924714801115620094538803f18d2281c5454161804e081c55c88a3004a00fc0b08c692436560a0b0cf87004e2ae40418ab5040e2abc45180e3155a186c52788df1496286455987e9004a29c40088ab10eb2059452a8aa71afe35344ea40e382c2009e00880051f0e2acc44480272a8d00160028011807e30fa002cab11552001455c8083156a3e1c008820715f62ab42a8802514e2059401f837f17ce038c5538c6915162d544fa8a0681c700945388f8715662aa40028ab901062ad43ae816514aa081c55785d100222bec55685511902058c16281911cee0af40c08087143a198455289e901c60e6c1cc8fe6832300940b28c811f0e2acc36c8a711552001455c8083156a1d7452a8207155e17440088afb155a15445458b5503621a720c0caad155e0094538816514aa2bec88f8d9d151627944f6808712c2237c55285e7265e0dac4ea417d954e2aec0128a7102ca29542c08fc91e49059601f8f7d217a334c43e8aa714e22a2c3c58c3f15622ad41bf938482c320ec55c413788fe01c202ccd2f190a0eb418890670632213417785e70bca1cac07f851100b103b67c3803d155a003c5578ab1000a47bc55a88f3146a255451e8a0d143228ec71487bb154e00fc559887b042a070492780ed14e230a454581b3025706ac082cf1d061a132c2e340ed807a2ab40078aaf23de2ad44798a3d14321eec553837f1ced03ae5598b5d03ce1d1c55a40df90ce12c47288b0c81bb126c12740db839208048128990819b0d0c1a240b790d64e62051ca4f11be21d435a841c812f1e0423f854900ca13040e3801480e3080403c83d480cb1e0423f854919de13343494063962a2c62030c4c70c22179202ec3551dd5016e6288a8080b334bc51a895511560fbc4e083ad0dce23ec4918fa30bce04bc0d782f101bd009601f8c2680370024a0340058aea1db400d803f0efe2ad43098dbd000a003c01f801b0efe15d401290bd157622240b0805b00b2115c55a87850c262a2c51d896700ba16045c98a3d141a26e42a88aa714aa018c14b858d034a118438487250f520dfc5d780ec80bb28d45fe88ab115219643f48779156501665458a550c262a9c5fa8a3b03222aaa00dc575083e006c02c8005001e2ab455d8ab515622b0c1d0405b807e30a415b4059807e319200dcda7111200140078f870a3100160308ab500b2028c99a8aa700b2028c99a803f18522abc7c3861d0036223c51e8a411432237c00295b128c2016c5328163236d016e3d68070800b2abc30e80a3007a2ab42a8801b111e28ec4dc805900b64cd4002865927da00fc61480611f0e01942c48057156218744478a3b147a286471487bb06a2017435880b706620cac0d28096816f18744478a3d143201743dd8a4111be15d44448423103622ba032c61d111e28f450c86ad156201763dd8351026d006e02c80050cb2016c9f6803f18522abc051803d155a198432e80611f0e15441ca83b1075e006c4798351147628f452089b91432237c02e86ad059a32aa02ec7bb0c3a1624312805711d6254419488f71056208c19886b10536108200dc0a31f0e0164030805b000a19641ce8aa527da00fc1ca92af156200fc61495b109b21e1400a8883092e00bc0e1809d0d81001655780a3007a2ab42a8861d003617440028d9d02c6279c4f28dbb137230c44b083b1075e161c47980648037295402c86fb00b5001602c800501460d345534005955e018402c8305014600f4556861d007e2a9400285d1266a006c3dd87c30f82295402e95b1116d01762a88a3b146a26e44aa85e50bce183c06e88d311de242c4c98067116a163200dc005155e174452a80a3007a2ab45528551155e18742ba9193146a25542f380db01ba183c51f89e9147a286451d89b916f200142e8805b00b20c143558753016e033400d805d19561af44158951051e40ba066c61d016e137429a858d11ea20ac033828f1fc902de282851111e9006e02c83530035017655780a3007a2ab42a88535154a18742ba9193146a25542f380db01ba183c02e88eb1e821b743f38f9c80bb028c01e8aaf0aea464c51d8e2900b601847c383a500ba025e5eb8ab280bb09941668e7e803700fc6638ab0800b01640519335154a2abc02d8061014600f455685510c3a017435c85330a6a025c51d8a3d146a) (q (ReplayFast.packedGroup 6 0x163e1a68099093629645b58d290baa50240a78ad90bd616360f28b88851305d426986cc84bb0a2412e4225a76a0892243c2bd090d009e3bb8026811b0234991403f8ee200fa0f4c78903d113de32084f688ef007423b44e78042139a131c45d04c504363d6810c8aef1c6406445738bba1a922b8c5dd0ca515a62ee86a08ac7177432a455b8bba193a003c5dd000d03d62ee80f489af177426b40f78bba03da2aac603155914ee2fe8aac8a6b17fc5564533aa6a2ab2294c6351559147631e8aac81d303a455640ef81de2ab2288c637155913462688aac8a1318ec55644e98d222ab2271c6811559137633e8aac89b319ec55644d38c662ab2267c631155913163178aac897718b455644b38d1a2ab2258c4cf155912968bc8aac894715a4556425d84ba2312250c34f0b6510b63ab842c890f064c26240278692009a046c08d041109163be82448277204409d42c18aa218520f4c2c1099905160a28fb8818f02640f4401f803e031a23bc2831a7911aea06834284c7072c13140618aa2018222cc0710979115e5a686e881af1dd406b42558f1209520cfc77d033d11561a4870a87031df41c04453804220e2226d453067d110e3ba85f4887f00a422a44378ac22fea214c85309410a463758290884b0f3c6014421a2ea301a20fc76f13790ffe4008a2487f71e24ae043ef869216d2108c76f042109d6377827485ff00844d342f78ac213b2060c34f018109a613482e681f30bfc07c426f84de0bda1b6c36d05710f9e379842887c721a446e43df99620ae21edc60106890f664f5832482231bac08843d597360c2a1afc35f06990f2ea51834287933e4c1854351a7060d421dbca4505cd0ece5a7832487632d6418543539eaa0d4a1d7c4730bd10eae3028aac874b343c36543a195420d0c19b8ae280ff21cc43a84a50baa173c5a7847f169601fc30393ea8737501c2de439990e621d43ab8c2d1f25001600290f083b300140ec4249800a09221c5c0052ab50e1e00286fc86ff001481f4043800a010a17ec00505f9012e002804a86eb0014a0d436f800a2d0a1b5c0051fd50da6002957086cb0014a5b435d800a4c2a101c00504050d660028a2a86af00141b24353800a2a121a8c00516390d360028ae0868b001459a4343800a2cea19fc00516050ce60028b40864b0014579430b800a2a7a17bc005165d0b9e0028b2685cb46f47548ac4859b35645594297852e4e5a162c78f0026466215ec00526722ada15cc005156d0ade02b80ca85431d7c782429b8a8612ea0ccc0050ac2166c194832d08a606640e2940706c9004642888690536004456e429b800a51f45704297a71e13f41279209272a46349624011800a2b843a987570ebe2b6c0088a74852b072c44e428f929e2282120c24103e904ee8af93ed092604ec5f1422384462ffa142c52d0a421b32133c501118d061e09183e2820b061c082413f853e098a08cc875297a175404c8a6c81e7175c5c9806f280e03cc02a813f0231099616d828484c716742aa84810e361e9a051c39d0d5e22ac051927284bf0a7c389873a849f01ec6be40f18de603c2120ca0f1e9507d6507886503e908f67e190aa84531b1ca03421590ce08544b58f4a842b219c8b082a081f3192c07c420b8a9213a2039c45b26fa01ca103c7890c3d079e2a4843e83b73ce458f41cd88b64df404141c388ba1fea0c8c82f10621f3c6438c150c8e2ee20c0c2df06e905f62a487811079038660a8a29086e05dc07041658a8630520b1c2df069210da0b0c3490615057e5ef8c990502343a09ace0717e60ae4723412980f60d1c42d934d0796111a081c45b187a020a07fc1bb064a116c2cc40c98062031630583c88183072405b86a880d70d3c3c48576806b0e5c1768987130a259c4af831306e6363414a8135006a03fc62b4049872e0bb419b8a49148e293c4b3895f11be34e4189887306e6363420e90fd083607fc0818289025200d462f403d86aa01ac064400f80e21dbc375803d10ca0fdc06087ff243e05341ff840302be003c5ad81c91c0215cc23e847322be2174024832d204a0a0c22083de801f01c4375876f0182487c1ff80c502c2003c55b8aa92aee2a2a0b0cf8713b201c4025897482bf10a424d93690b8103163b786eb0182487c1ff807101322194ad690f10e2e2ada060c76f0dd621941fb88ba80e31dbc375807119c902065e1859680e311fc173876f0dd6323403880c100e2214c2b3847f05ce1dbc6828081039a47fc3f089d30dd632343e487d919da167c42d87a90c0e33bc8ba811720b602b41c88ad11b862b3a060d2d10b3d01c6429856708fe0b9c3b78d05010207348ff86eb191a01c423f87d9105e01e434940718ace11fc3b786eb191a030403887d3002a0edc82240c18ace1dbc23f80810ac2214c37580c10b4600540628cc702bd03060b0800f018105862b3876f0102158422d81610183214c2b3847f05ce1dbc6828081039a47fc73585610ac6116c3758c8d1026110429487f5241e086406087b682c31dbc23f8d0505ce07343758c8d0ae21104294920f1a3e1304060815f15ce1eda0afc1d9156e03b6a5e887481cb0d24ad140e38dde2dd2043c1bd0ee2097a039c45b0b2a166423d80730045020e22d8424808f004c119838103c600bc037857c807f1bac64b826d2671009e16f8437183a) (ReplayFast.packedGroup 6 0x33dc11c91bb1d8a31bc0ca919702b61f24529407f8c720ae40ce80e1155e07640098a8b000a0cc455a81511572183409594bd0b9e21bc2e4809915522acc03f843715620b4c3dd88f303821b6451d8a3d034a06ac18389ff143208bc930870503ae15742af8f750e6504ae15c819d000a04ac0b9816d156a0764009833112f62ac41fd878904aa008c438875b1566074e37c859682a3001415c819d025605cc55a80e1155e07640a88ab107be074c5548be7047a538421b81dd05a60ff469b423d8db62aa431c8aaf057207d455987e304ba12144388df92979074e6d482b882a305cc00983fb0f1242ac12a802309f21302095c2b9156a038455781d9000a054409581d3155236a46cf875307be2acc1fd90ab0dd604840f741d382560ae455a80e103b20014198823d1562074c111d4bd12f5074e21b81dd05a60ff460a8434825718e415c80e1155e054455a81d915162ae40e9857500fe2ac41ef87bb12f623cca5e8a3b147a28d404c84371c522864506895515660a1c62a8c8302564bc20e9caaf0c722ae4306805705722ad455485510b9e4d220a8c1d906623b82070c1d900260ae4002833102f2054418180d30446150c07081d308720b6408f931707c10c0e0ce815104460764002817906620c0c169843c8607004c67a81792512053c2f5919c846f399436a422386620764009800502f2034c67a814d233a0d0c11b84b906b21a0c2f58c6f05a64ee4111423783b2001419885430a7a00bc1698c6f044708dc117830304450d66009891b097e12e409085930f120024685434383b2004c198800502f233d40a6919d092e16c40178c6f05a64b2c11b4151833a0764002838124f222cc0a883b481d303a42aa433b95522ad42e48d9f10e21d845588ab30d4e48fc29881d9033a004c0028331010e0d641a1833a86b317242d086a701124f1c3288fff138a279c93386b9094a181c2aa4343802611cc01e825486771e2400986f90dd61a9c19d88530a46570c015852119e10cee00980870f121bac353923f07f60efc01e8d1f00450c5683b938f0936381c00a84b909f2147c2a5426f897603445a541f980c60ae40fc8015104e11620fcc30506760d4a031c47f0ace018c248859483d30d6443a40e3876221e2031c0630f12159c23f81f916b6216414f859d059e233a031c1e905720c54038806301c609bc43a4315857207a45b48ab483d301fc54540e38f1201c400984bc80ff1e242b3847f05721acc83a406389ca1e2423f90770c0e105c42c82f7053e038c376804506f231d424284970ace529c2dd865900fe0c5433783430572018c92583a10f12105c23f866f20ea07a21d0c4af167107a62b3837901c60bdc3c484170dda529c2dd8c75092e139423f866f20ee181c02b85fb0c724a146108f4b0ae23cd4169850103d21c9421a81a5072a324a031c4e50f12105c36b82f7053e11fc33780e306f21bb463a848520ee181c42c8045092e159ca5385bb0cb201fc18a8ab506860e845998a9b14ca308403143a18eb6374c397434386862cc45508a6b166e0cf45b4431586fa229c5248a4713fe30c418a83431662127459b43158e5651941ca93cc80ff159c1bc80e305ee1e2420b86ed294e16ec32c84e5053e11fc83b860700fe0df44538a4718621c341a18b31166e0e845b4407f89ca0de407182f70f12105c37694a718ea1214022847f0cde0a7c42c907700ae17ec03f831518422aea18ac789157618e454585710042140426d82bd103e1c9447381a5062a13c44b4834316622cdc500849c80ff13942b380e305ee1e2420b86ed053e011442c805708fe41dc3d482b9040e1c946778187034a0014545881f11ce0c544b38a3b00fd111646689b087231bbc22240d98aa2258406c88a5154a03541c845c7997e171a199c3331bc5182e010801d0ac5181626284d30045180e0b88bc28a831504296883c81eb03d40224601898a134c6868ee7108e15e436445ff89c605c49d145fd8a82137436845f5899e47da2f4cc05005d178e2a48dee8bbf1e0c16f817119122b322e3c7810dc6152444b425f8f06097a2dec329065a07241ab4585972600bc39a86270b8d00f60b9803c80a30b6c02845158af21612149c2930a2911e637684790e39097e0e48cbf04be1c9228ec51d0b79177603d921304be4bb2114d369045216ea2e8c6eb0ede21a43118fe909361e622e5c00500d602922e3c5330725170e98c82fa8b7b142401145b5926619322d9c029123a115a2a6c775018d143627484b3005d141e44d88990a123052265c53b17e21552246cfe11c82564c29a40dd98de037206cc96101b2132c2f240d992c225cc45282f301b10c362868ade804b219401288be82af1dbc375854c8123141c2ab848d133a245404890290bcd025e3b786eb093648443f5406580ca30e433b4065812e01943e68156831b1f246f4818d101909766db8e3f13fa27fc4f889611412285c381879f178a0c347f688230996288c0c4825c8b47026403882491f75165e34a802e8933026454d4381833a33ac0ec41d3866243040ce41b98aa2429488140a596a20ae2040cc6f010101be56a834d06be52f42e680710a92296445980130aee130423d804719de008c0ba88350d9a053c52f80a505aa074c1c0404791661264009854916da0b6c023828103722104037857d1785))) (q (q (ReplayFast.packedGroup 6 0x30e4100885703830e1c43941ab8022068600489a8823f190408f854917061b5408d889c823f0ae400886410342077c02b902b0022427483b847103ba158400486971516047c473858106d606ac524896706260e5c2158b6715b506ae78f91db2191047e9898b93023e3cec44f41a180220024320813f08fe018c2cf801508b21d4c347946c827f2f64a3e82690ec22cf2008c011204a19240ca813e833b2c841f58ac481231564048419394ba295c5d88a6c827f004481282b9032604fc0ee81e8833321a4225415b81a2072c2cc413f8022409432483d70705004615c8011196604fc104815b00f620440648f73033a399c24581bf0b3611c40d0921303321bd20d0c24929c10676408807b032a227c27387da82b7056c0d0416590b6067422d415b802204fc65982b903262274324848b03ae18e443285a90896480400682f902ca135c29285272b5d004615c8193002201ec408815b049e3dcc14a8449034a22742888e67091606fc2cd846108e206ac076940717e62abc55d92f91eba36c461241ab87ca46542c040118022068614a889d1cce122c2cd847122be06aa0adc641038607342cc859f263a11ec9da91ea8023074c14a81c1113a14442c9815b1a4a077415c819303b207bc03e80230ac217bc0e2878f05b609942708231063607cc0d0885d002221cc558875714ca361c58c41f3801a0964249802d00524ac42b485b883df16a42a941d99a4a164c288807d03ba008c2b082f901f209cc204835d001a1e3c2498b610a7e135c017845f1db221446fb415b852a0ae40c9815b03af21ec439415b8ac2126c18a85a90efa056a0e9c1c107d20ae40e18641026a21eca3e41cb81a2132c246859483830ae43458bd883570cb40df832d038a0e2a0cfc10300450676196832903760d5a0cccbf30b52066209fc1cb08ba098c09f879500fa08043d3889f090207ca0cac07b061d03de268800c80ab03dc02a4193857a02949ca8576814b02945a9834c823f1f6c08f41739c0e4e2c4058a02823f008c7338599023e227a0b6c49b10d2200c3ba854907c602d47978429097e0e6c00a416588e20efa0adc8690e1e16da0a8c78f046104b68af932d001904aea1b885b2335041642d932d08b5039e30989dc81c31bcc70440d381320fca05cc0b9043e05945e040cf9f46332c466407f82f201fa05ccf9b11420b64732404d809a1a8a019c2df0066321a044c2671829021e0bc87d7007a1f6c27d823680ff004c770824d010e529c24a83ae80bb004c3c484c0807b0b641418f9a80670f4c02e401b8dd63372004c01b1566039c15c819d01c2076400d8ab30132194455594bd0efa00241ca80cf156a2abc03f8abb15160cf400284110dee0fec3758071155200f455c819310321cac6dd80332a921fc43f7812d205d00f61e981ee8037002415c80cf156a06740708aaf00fe0764009800500362ac43c483010d86116200dc727155e0ae437b8519182a367c55481dd02a1002615c80cf156a06740708aaf03b2006c04c8ab30eb63f5c044846101720ae40ce81d90036026455980e1155e033c55a8005001205cc03f8abb0fd200f455886d90a321d6c009857520ee07745f385110a96360412e4089819e01fc15c819d03b2006c04c80e1155e2ad4002800902e62acc55d87e9007a2ac43ad80888173033c15c819d03b2006c04c80e1155e2ad40048ab30eb6004c24b80d30972147c2dc80b925da3f5a069c0cf00fe0ae40ce81d9003602640708aaf156a0014004817315662aec3f4803d15621d6c230808997ce0dbc6a18d590d5a0e7a01ec19d03b2004c00283fb0f12095401184c109f24274180401b800a0ae40ce800902e605b40ec80130662006c1fd878904aa008c0e9815a80370ae40ce80e10111002615c80cf156a0674070812b15661d6ca7080cf00fe04ac0ca8519156600f415c819d03b2004c0028331049a034c004801b20ee399c12d94df07ca041200dd1f50035041655882b9019e2ad403f8abb0fd21d6c0ce80e1155e15d483b8be70a22380c32f92a91492291c52585ad1c5225845048a1923d20412004c331057206740ec801301a6001412680cf00fe04ac0ca8ab1156600f455a80e1155e2aec0cf802329be0f94004859317ce10b477840098012120a0cfc47b08de47d4a034195825600f415c819d03b2004c00283310f1209542f8815b049a488c9c8415b8572033c55a8ab3033a03840a8d4bd16b904ae01e82b9033a0764009800506621df407383fb04aa008c34a82450871039e15c819d01c2076404c8089a97a033c0db403d8572033c55a819d01c22abc0ec800505662aa42e780e7057206740708aaf000a07641598aa90b9e033c55a8b5f0572067400281d905662aa40678ab501c22abc03f8abb00260cc404c808715560cec2478211011200f2067c2b9033a0764002833105be033c0a887d900ba0ae40ce81d9019e0cc400281510fb205cc095415187f601343c783b500260b7c11c8195108214fc2a2819f004654740b984350257047c77040cf800a076415c819d009a0cc4070878f076a004c16f8239032a033c558812b239d01361da878f05be0abc0268801033d04ae009878f189e14fc0cf812b1565033e5578013057252f42e78aa90bae033a095cd59057101fe15c819d03b2004c002833100fe0b7c3c783b50612) (ReplayFast.packedGroup 6 0x7ac4388d8f04921d84117c09914c507aea5e81b681b301840f58917000a0364008822f049608c62e78aae845f2bac5788ad310e6361c3b38a5b013229da0f5c0d900c200440f581cf045d07ae06c886900c20044738822f078a0be40f585010ab6008c25182cf033221740c686f1256d08be55d835b0496026402540d980c252f406c89170495036603094bd01b2092c0e7c3c5113503660e78e710a020184a5e80d900460a0417c8d612311073e0f580d882fb0d047e240fb8b8a073a030c2b91576018407d817d045e08c42c0801115522acc2a886e117ca292448193b511cd08be267821189b245920bec06122de03ee030817d01f62aea0bed3b5001103ee1178061042245b42c087c9002215243c0817d108e1f8405982b5054a519c0178a4f0a5a237c43a835f01f61b4a117c06104221f243b586eb11c22e9a113c33100124b3c0524211957600441138009045e0844554422f8022089c004806104621604473822f046608dc87391190db62bb211bc44d15f908ce2678549113a2264643811b0da908be03082270012004443a87750a920da4117801311662f0c2608495107a1f3c2414231a2da0182117c7750a920da400988b302de130424a8d0b0da908b607784e30a69089e9da8060842321cc87381cf8b5e2aca030c0610571066e56f8a83165a0d04626409f802609fa030c19b0b02073c0308011013e089c1088abb001221cc1d983b103120df44548a4715be2b2c59686e1009215447c64227814a087e6268ab2842301840e7809f0022030415e81cb90e621d41d985d307b62da4532409f9fd21dbc24d86eb10d21d3450882a926d217dc01583dd013e1f541008e6502ea0a120cdc1cf00c2066c108800903960292108cab50312066e0e780610ede1c24534847d17264c4c0cd41cb85f20f140088789018207242de81131892193447e943118ba2604270802f046605342dc84a904ea3894392419b8ede126c37588690396066c0cb41cf80c2073c00482bd03f7030405241cf8572004438b40bb9fee303c86740618022018405d81cf057107ce2518e04839f073c55d41df8936077a0e7c1cf03e62c945768ac71532001410281fd16d2298c04c8b2283e733241ec83d510f609243b0809920a1077e05a85eb0ef1073e5588ca10d4e073c569858315be0c3455e94671492291c5258e29141228646a481df16ce10c45e2882110461414121823f0a6e07ec1dd41cf8d4e2aa455a83050fca1eac0e78a49148e292c7148a09143235240ef91d308622f1441082c305a1073e3f2946681770ae4008836080c32aec03080bb039e0ae443d8cc8839f0d6c0e5c49b0ef20f9c3be86870bd629a469480b51726513c15590f5072502ee5f3801100c202ec1be887b156a0ae47ae8ab1078a0be40e58e03149238a45c08873034a51ca0e5c3c505f20f948ca823b15662ecc5058e2917ae2da40d28b4881770f1417c83c71ce2072c8828327031a02ec66083dd18b650049b441cb878e39c41e282f90b6a0a042d980231aea150c27f81cb1dc6001c3be81ce83bf1b6c5c0406180c2036615c8ab5044e2ac2030c2b900c20044555887b289901861e282f90022077c8fb85f50c0e399412d81f315760d14192829905ce0dfc19f91290cda291c4b08a0900c22f1411d80d883e700440f9824929d907ce1e282f9002207141938b49069e07a61b4887483bf0ae400881e903be2ad4aca8a7083d32b7c56d835f12f5077e1e2813f0efa0be41a78d7d00260c9c9d685b505024adc3a7849508de0a6a0ecc4e3005d074e2a88467214d072e26c84cf0357128c29d418da632044c712415b956255e4559408d90ca475c404840080230ae4046818d00e20044002815b03130874439415b80c601c40a7cc4d165903ce70c87ff1406053a046c2b915620044046800501bb08b4439408d802202340e980dd02b62ac206ec0f310ca0c8c3ff8c77094e03720adc24b000a056c2ea8b670b46299a0adcb671635053e43283231c320ba45d440f98b2a192482240f3957603cc008808d029e03442b080f90355053e15c80f30022023400281d303be056c56d8abd15b202b44398b150eae053a0adc011011a03cc0e9815b0396077c002857503b207a45248a4712ce257c4398d8703e60bb41f583971a7236341898373031241220f9cac714ae3f2c3ab8a7301322b220f4c011011a03cc0e9815b03963c920efc00515322a34056887510e60f243ab849883b300148fc8b17158a2a5c0ce8397208e2924527896711be0c4c43a887316ce10743ab8b1b01622c642a68a608397001432c865f1c0e2c5c72c8b1882b703cc288815a829f296404c8adc81e7004404680f3057203e62b081de81e70ae4008808d000a074c0ee9313039621d443985d50ea6053c008808d000a21cc3a985ef01e60e6453140f383b203e4079414f828a2fcc70386f10de621640a79407147212aa0efc00501d9076663093131139074e04694bd0022092a0e5c08d155d06760ce8ad883871ddc0f1874a83570d3455d830b067e2a941bf82ed0c89047e08f8b6704d221d208fca9d14ce2cf4699408d8c82047c1048899035602342858c868357158443386852a01023608f8641113220b4046859f08fe11ec3ed411f8c82047c0d585490daa05d4643889883570ae408f81ab002200243fd807108fe)) (q (ReplayFast.packedGroup 6 0xae4008c00701c6326401e801d0d36190400880f306d23cf40d34011800e007407183cf00222f7c64c8e6504fa0e3434d815f0c8e0e1476988670d0a15b468892370a424a2440787f30b81007601e80070022038c21283cf193218e4095855b003a04745c38087066200ec025812e8077038c008800719322f7c21286390256156c01d815702420f3c17d801d007a283c0fa886505c63fd410d415790b21c44a24412b807a038c2898157066204ac071800700222f7c64c8e6704fa122c1e788672a023d2c34c83fd2a7100f6003801101c610945ef8c990c720d240ab815b0ab6008c01e847682b7001c0718c9917be0f3c09093bb1ce1055e0038bdf193224c427b41379fb62aba097ca7107862aca071cab50012038c0c4412ba97a069a07cc00910ed038e0048011000e0e1412080ec8023038c0088003000d02e603080a480232ad405c8011001204bc43a85cf1b7e29da008c0b901c60044004812f01f221cc7ea83b281f3026407640b98012038c05c8071026e11fc33781c081c700440958f3d027202e4289812b1e7a02e400880f9297a01c40fc80e281f3158409580150172004423f8fbd01f104ae05c800702560f3c1c7412b802204aca5e80a482570024008812b0273012c43a412f80222aba095c4e501732ad455880b9000e000c0048b6681732ad405c8f3d275102e600880b9009606da05cc011036e52f41db80b900122d9c07aca670baa2c6a05cc00703ba10cc044c855027500460088aba810f03d4003401180221a6c00340259ece0d4a008c02510f6048c04380110172001c079808881eb0d2c0e84087800e021c05c80110113545c55440258112092405c802501ea048e0048872823728844f789631b2903d6003804301e70d2c0bc81d0804b022407980070c82486c0128009156a0dac102945a804b19049cb802481e702e41b68249000e19047dd8873079e04ac79e40898172022407a8ab501e6002455485d316ce08ba07ac007010e0da2044c0f3000e03d42b08641000e0824044889881eb00241f9811e81e72d1c003407f86aa01fa05cc0070d3606da052c00910e9021e04380b8811b154476b4037993e19a2012c641026900460d080070c823262003c0a5000e00946f4880d0f92048c0798007006e00946f4880d02460234052863900220ce42ad80df1cbd03ce8b68e4b0bc5009615c808d002201840798025006e0234008836d10ce3b4c2b682e9246d00960038037173e2194375802502ae08048ba811b0d9e1dbc1fb40f3811a004403089a5000d023604682b88153153442b90c2800f0ae4003801100c20236052824a800f0ae4079808d006e001c05488670d0a3b4c2b6842705d256a491b40a9815203ca003c0370c7200448b6836d10ce1a14769856d0f1a4b24a8091d726d2148424483c70a3605d47329175000e1142079c08d014a00140ad408d806e00940468ddb01ea02a407940f58d0a05ec2b640f3806e06dc50281e6811b023401240d99472529c22986c4814b0ae4052801101b22e9403040d981e602940088061006e219c9da840b0d0a3b4c2b6842702720894a8080d905060a041748405101e330491b40f3814a02a6008836c812318242c385890cb64e7c8fd926701520242052c0a510ea07ec5ec40a5956206dc09780f5006e21d46ac80a501e62aca097d32b078a0be40e78c872892045c2da40f595624ed42d540d9881618e41e282f9113a399413b82cf232a1934201800701e900de01b82b880c308c4554403780c200dc1188238806f2a9c03080d9155e08e401b8fd50b962f6206cc037049603643e4811101b7029443a4067a2be4adc195403785722aec553818301b6036440b8061002200dc58b8aed0c12173c7ea8551025e29245238a4d137225844f48cd10b0d00de00880d901b6060c5548d8f0aa2205c36d82330c12173c7ea8337025e29245238a4d058226e4481896113d216240e985e50d7200dc264853900ce24344d9412f8c12154445388ab19e6411c3fb84150dce1aec49189e713ca26e44b08589025e22920c1c18304790876554823b155d060e5538ab1047208cc06d85cf01b2060c251821c8307173c39380d9102e00446c391d31faa36a45ec8a710662001419b87531556510c00986db193a4eb41228581154a3c942f68a49149a26e44e2890313d23dc417a82f322ae3de412681830f6a1bfc47789090b15093680887f70ff2095c335813106ee0a72122c419078a0be436285090e9e0ca2121c65f155d036e06d823d84660044554823b9562173c166421d8a9a2f6206dc0db043a08ca11cc011155108760088aa90b9e3f545ec80990149036e030865081b30ae4030801101b22abc06d8ad315be367c56e40db81b2036c11c821d00220184a2c4239802201845578d8715e2299c2e58fd48467018455740db81b2018400880da833b2b4c2e78ad881b721eca2c40d980c2004406c80db15a62b6456f85cf1b5221d43b380052672030453a40db81b201840088ab501b606745578fd51b520cc400287532672462c311419d95d6361c52d809914ee02946df40db956a03643758061002252f443888750ea61d9c002933901b638042b540db8fa6036c53840d981b2018455d801103d62aa40ce8ad915be566c56d419d956a08cc2e7804b033a2c5c04c8884846700440308ab51552) (ReplayFast.packedGroup 6 0x2a9207ec4ed099a015c30381ae81a7034c07e41d380d20ae2003c0070c1507460038570839f001c2b14187800e061a0e0c007045506ce003852e8363001ca8341ad800e121a0d3c00709b5068600384408323001ca644183800e0f2a0bfc007206d05ee003947e82bf001c831415d800e346a0adc00715c5055e0038aa0825f001c535412b800e2bd208fc007166104660038b3e821f001c5824107800e1f7a07ac007150d039e0038ace8163041c058937080d301a455840c78a9222b46bb840e80d3396400b8ab2809b12ec10840258eea1524073812b19de0a0c13e8845178605c43dc401780d2005c58b8a8b004a21cc3a98875162a52f41db8561045e031c1bd8374802f005c02689a880d32d9c034408785da3062034c069010e043c43a80f5013252f2087c017004a1ffc43a85f92979021e55a804d002d01a600b8a8b004a01a443982490eca1ffc0bf8a7c80d3005c4398249070a079a023c7ff0d3d005e9d48abb156a021c0348017004a007402380fd01d9011e087802501a212ec1168777008e152407984dd005e0b54684410f804a53d402385490b0203cc32c81da81e712ec06886cd24ae14d2043cab1010e21ca034c069002e2ad401280fd01e603b207ec7770aa6381c24d8bf3074e163428640f3956a009425d80f280d32ac40348fcb150501a60348025002e034407e887510e61d9453e854d0baa294207ec0ed00d3009400b84bb01ce00e61248872802f2ac400b8aba803304645904017802e2a2c012801d10e621d43a98069003252f404c80f5297a163c0a2809907ce381c5f980f901a60eb479c8859074e196451c8a41056a0b5493a874311be15fa00ccab5002e009402c86a700d221d44398753003a005c0f88a8b004a15d403783ad025e2ddc51d8e2912ce00e45bb8a3517fa33cc1d68a3b12ce290446f8955147a283436d8157125e255c0ae828d0032131c0b38bbf0f4a02c43fc87f7241644c4164829321e501a6439875310ea007400b802500d252f407e809901e903f616f80d3800e15840a28e0717e60e9c64f86690b362f0c2b484fd0a7e15c4831884080d321cc3a9802500d2034c08f81df14d20f9c7038bf30fc2529c32c831f021d034e069802480d33ce40348a3517fa0b7c4568d3f01e61f845e19175115205c471040f98b42154c5f98247193e181c3b440699116181c07940598eee15245b683e701f2077a01bc553006e2fca00bc007151600940af8b29164a2cac53f817b0306521c43a88730ea6005ca5e83b70ac2031a00bc00716522b6c5bb8a3b146a2ff46798a4111be25544b38b250aea1a9c07e85570cda3e3c00b80590c2e131c3df4017802e06b415f8fa90632108c1788167120e01a207ed16f15f90166003887315b62ca42ab866d02b6186402c85e703fe03f42114183800e2c9459488730ea6060c58b8b7b0fc221d4a5e9173076d060e0038b2901ce04ac3038cef22ea222c16e8a351d022ff43f08bc3229e33ec5f98afc82f7001c79c8b2882bf2aec54580250aea04bc0af88730ea609243b281830d4e05ec53a83ad16ee21d451d8a35148238a44b38bfd12aa237c6798191125e255c01c828d02ba00640b3826b22de08da01cc25b036644946778d2d00ae00e4383419182ae29d20aec957139a23ac146861902ba03f42ec85570cda179a0abccf302ad060e53e8b7b0fc205fe43a8b15297a45cc528417b81ce04ac3038cef22ea222c16e8a351d022ff43f08bc3229e33ec5f98a7882bf001c235415b99e623ac0abc95b07da0cba097cf39003904ae3ba80e70a9211b4677411d8eea152426040478a9203443bb8013008e130423d957f0045046e1f28ebe81f32fcc04e8bc281e7345430188ac806705dc01940e78eea544ca9b80151786110c33c8e8081c71524691402585722ac40048025112903760038518804b0ae40048025026d02d669f87a901ce498426c860722c9009615c8ab1004a002406e40b38a9e338c912955c804b009415c404d8ffe1dd42a482a3108a20f4573827d0749009601280a506da00f666087750a9a2f0c2144025a2de009201dc4d903e5009601282b880670ef401d402586d2029200ec0071571004607785ff1d4e1812003c0b3000e1a6c15c80b3003a4ed4008401d857200740718c33000d007600e82b9007a00cc5388ab1016645b40598007004a05e40268331016901365458aa911ce013205acbcd2a2500960198a7114aa00cc0128ab115521d946c840b3857202cc0038c33002102ce15c80b50166001c3328010816b00cc05a8a708173000c02540b5955e2ac47ad8aa881670ae40718007186602e2043c76514e101362a881b10eca1b6c08d88768067007400383d1003a013400482b9006603b2026c007079e0d2460e9147190e001c16f878f1916013460a828e807b021c0034033800e007408e803d00661f24079804d016a02ca079c0070f061f243e287af01e500f600383cf18ce3072019c007003a30cc00e8007007a00cc02640b3800e0b7c3c78c8b182a1a8c69a88a101660ac40bf403d807a012c15c80b508c603e208ec215000d03ce00382df032234d44a982b10a8e3054364856e816b00743bb800705be0f9c24d8c8b26d230540798bc3108a02d46a340f399f63fd458540878a0e1f44643851d19fd00f600e83d1000d00ee2bc843a803b)))) (q (q (q (ReplayFast.packedGroup 6 0x184c0b7809b00260adc0d740018002055c03a811f007602b40e98065025607f40d8812f0d0e05bc04d88730ebe03d4009840701963acc0a94001954a01d401a80ad00022a3c0e980651522184c840944a80032a9403a803b024e00d40568001148e21d4a7a86a703a601940538093010e1684336904706bd024e0008a4705da53d45778add2b12184c0dc8df50f360b2a043c001148e21d417683f111da23c44e885d90c26440c0d78a3b012628fa040c1710a92016a03ac03b015a074c032887502e215241b6805b8d0e1b4a01dc2b90076181c01a80ad03a615243c0806500ea016c0ab80e705da0464087866d030604ac08f86e10165016e05681d300ca01d41128075015a074c03280c300ea02b40e980650f02152401d8607006a1a9c02d8875154a029c050405b80ca1e040f492790cb215cc2a0852d0f5222b44458a3517fa3144455805b04062b2203ac0ad03a6019401a8075166604645518ad104a22bdc1d186e1037101d605681d300ca1e0401d8035010e055c08f80e702560bb42a8808102b605ec1cb8075083a106c0fe8155056a04bc439875f01ea22cc00984970926086401781cf0242027c0f081bd06410206032812b023e21cc0fe875f010204ba043c0ad03a6019401d8607006a021c54d8a8d152215440588a8f29f621cca258a3b0e5223a2058c1d300ca2a442a886e110e61d7c53788e70169021e2d081d300ca1a9c55282ed10ea00041d18dd7035e291c4398a3b146a28fc4b880bb213e19cc053867101262bbc56e95890372512c3cd80868127000452383f1012623ea053c0a70ba602c2049c98d12220e8c17680930bb20aec0dc86e5019d02ee0e9806515661d7c04095771551020619a835514e100ee05681d300ca00ec11280bb007602b40e98065006a030c04081e881872bdc8738b068103029c0e980650f02152435380a10102039a050d4f5014102ee01d80ad03a60194a8981e880a3295c4c48ac0807702b40e980650a9200d402480511546055c5468a91151e53d430983eb24e600ec6ad40b1800226141768ad314b60fac05840519576074c0568049006a2a94028808185da01942a4811f02b605ec09583970aa201d420e81550d9a19645f64075930e260c4818bfd10e61ca46fa4051815a00d40e98049154a0bb403294f50002291c43980510cb2411c4538add15a61ca40dc4051809215243668155000226142c0841d154d01262a48d150d9605dc2f587d905ae178a01ac035057100ee32c8c6a806b074c02880ad006a01240e9803b00e9017e0f286be809301240b780ef09c600ac3b58549083e0a2436687d9098a181426a83ab18f21292024cbc30ed61bac2a4841f0092214c35b828b0c0a008c14480e909ba1352024c6eb07fe012202ec4d3077a17f42f440498ed61bac0408584806b014405681d3006a030c583898921ce29b402f8af6806b014405681d3006a00ec0388224806b014405681d3102e0174061819102b6043c073817b072e01248238df519760bb462c80352536107428b892f0176262409740bb821e1a9c053805f02ce04ac0c180ba8323030c056805100ba074ca7a819100f3074c03ac07103d1017e65380d10976017c2cc8fef00ea01e40d44191814e1dac353854900e202861e08001130a291c43a835f07d64a6c20e8df50ff2316415a80a10fc2467c9c040c3815a00ec028405d803a00ec0e981f3044207cc01d80010186439c560405185722a2c0ff80ad03a6064402e805102ff076c577405182fe21d4102805106d105fe569887502fa0da453b80518a921e0410088b300261374295821905120144011405d9566074c05681ff02fe2aa443981fd0ebe29543c08549094613641448a711166004c02e84970926086472080230756071c0778533005e1bbc21f420590e6439c3af8a788403152416241dba1ce2bfa0c8c0ad02fe06440ff820103d1064693c81792a261374271860505fe00ba0bfcabb057208140ff80ad03a615243c0817f032204ac0d8d0e7021d064611294f503a62a940008985148e21d41b4835f07d6411c6fa841b0cb21f8415a828926c905fe35381d303b6055c08f812b0362039c0c182ed02fe1b849e088ff136a258c5068ff910ee1d7c07a8d3f0f521f643d0879f09a608fca89819109be18aa0edc1d30442076c112ca9121ce2a4a110c549148e21d41b492792a2619642698605114e1f643f085da840b0074056854904021364a7a820515362a3c54683eb2102512c4c5821b8c0e31aa102c20129ea02b42d086a7154a16041028ab284231d7c5384209957a2b240be8a72840b0004523898507e22a9c4bc90ee840302b40e984d922ca080426987d8840313648b285e305ba18120ffc0ad03f301940e940ad85722abc056801c83e701c40e940ad815a074c0f981f910ea0ce40fdc10b00963fa42e887e10f522dea0fcc0ad03e621d40fac3390096128c2a641f383a601c405641df95ee3f5459041699f8a29da056c0ad0571030e0958001157d02b65578fdb057203b455781df015a074c43988750ea6175423f81dd14a229640be8a64815b03b40ef80ad03a607cc2b0847f0f020bdc0ee8417259a28cc48980c310b2125c28a816883e72b247e28a7283bf03b40e9878308fe42742fd87d9040e40d401186630442518a0eec5610cde28cc1d441db8002) (ReplayFast.packedGroup 6 0x21a4703856103de03e42a6813b0b4a196451a838b17fa3c9400c4069800201a4007808781da00de000807110d2154c2b081ef006e03e409d86d71e72166c27e8a3b08c2533471481a519cd003e007808701ce028c0748aa910ea2da406540e995be2bc46c78a668147000405180c1001e087a073c0e7001e021c05288730eb60ecc6c98a64810f028c0078063010e028c0078063029d039e0078ab4816b21cc43a8753016a52f2051c00f03ad016e000847f00f613b42cf845b04c245d417d405180020d3c2a4878f1166004c66a84c1089e32745738d4f1a75003e02880a301ce03a402d800f00ca07a2074c0e701da21cc3a980e9001d037e10880de81d302d409c40e78002003c43980c10185037e58c8fd515dd02c69d080008147000400787470186014405880a5001e019410a80a2816302c4a5e887681630854028405b8d0a016a051c36910ed024e04980008107295c2e68ac080eb13ac10a94bc80a300740008051001e01d45968875010e030403180de80eb0004051805195762acc058858100ea01445538aa5073a300451a82a680a300040588581001e03a402888730ea6300451a91bd18861ea430384790722020a028c001001e039c3c1826d016a0142074c0b1154d039e058820881bf2bbc065c5d314c901d603a80b101962b24adb8adc8197000403a80a38162003c5b4819b10e63c2406081ca80eb2aec55980010196003c03a887506d203041028aa880eb02c42c080a301961364439875f180228d44c180b110ea1604007854901be039c1ce80751885039e0008ad314ea174c0358a5881bf000455e8abf14e6363c0358a568147032c0ef80b10196028c439875f01be29dc7ea8a7c81bf0004007806b0271032e007826f0195028e5648add2b12028c58c40cb81da003c4398753016902c600e8abb019602c2067c00103924422065c8730002003c3a380c384222aca05ec50301ee167205dc31d150502d60008417053e0bda058cab3021a2ad2052c0030001024e408834680ff0734000407980020d2426c800322ca34fc23b860480eb086c20e4069817221d201dc001038a06ec677819e802f000416f83490ac243840b18cb70a8e18fc13380ff02e2275c42191bb02a1003e5598e59156100262948370800b0c14000c2b915160004007836d0149000601d8009001e0004002806902461d9c04980b514e1003e000800500d201c4004c0750571000615c8009001e01d400b80b1000201c4027400f801e02c403c8074801f01d400b807f001d02c600480b100ea02cc00b40b590d21de424d8687127902ce52a8d9300e22aa2053c6eb10d2029a058c00100ea005c3758869001e05e4053ccc10ede3fa424d820d0e12174411a847d03420574142400f803a01d40078009014e005a04fcea9013d003e00780750012005c07680ad8ede21943118fe9093634744048f4b0b7d003e00480ed001201d400b800f014f21d4038804a801f01d400b800f000221d4439835100e208340fd84a2813f46a45754075801201d2043cdbf16d22a0203ac1890077000455a400f801221d4000800900d2018c03040018012000415c40078ffe079c2a4800f05462302000c001000e1c5a000c0010039001e0fc80748003000403a86850076001c02dc549041604f402d4007800201d406f803b29ea1a14545863903a6239c0fc878122ca308c303800702ea0c440d2809e80eb03b400e8075010e04e2050c60d15d5021e03a80010c72074c04380150f020bdc23f909d024213042a281d0810f01d401d81d30ac200044338a8b0c722a9c17b909d0bf60eb481587d903a203f410381a7010d01d601d8a8b0126074c3c08074813f1f640994093954e0184674408785d63924489881e80eb11fc0ee403b857200ec0008385007600045458075010e024c5598aa914aa0a84538409382f21524a89927919f245d43448ae7250a4542043c03b09d6000203ac1f9007703b410a8001800207fc38b82b88003074c000876b015a00ec343803d0093152424d877926a900ee18b81d28003000415c4035817a229a000c001007602b40e98065044a019401a8075293a33a201ac35f10e90006024803b000200d405681d30a921e0403280871536027c0538092810f02b40e98065009200ec0008035010e0284049c0650f021524343802902de026c86586cd0b72001c0c3809308ae12a44e987210dde094a043c0650f02152405380871551029e343816f0136004c36680070127086469880ca80932aec54580ad03a6012404940a19552364c439875f14a1027e5778add14ca174c674409380ea021e6c98a5480eb019455440499566074c0568035007601241088872809301940f888b3090a125c0178287156600745548551154e2fd451d8a350dc227fc4818bfd0e6e0bbc4768cf3128500ee55d803b003900ce0408032807702b40e98065000200d401d808102fe02b404081d30bbe0814032816880770194019817f006601945548613040a060469f82df115a4c5c3d487d90fc2046c39c40338f02012401d8033002a0cd403a9317085e518a019c04900ca1e042a484bf0432125c0e7802f05ae00ca03ad27902f230142f5403b809201940c082df115a073c0bb84890065000615c803b006a02b40e9807500022ccc08c8aa304a22b94a7a817d1512019457b83650186)) (q (ReplayFast.packedGroup 6 0x6da015c0010efa126c5b58089028a16a40c784328037002c55d80070662007455780dd000207243c4838f01ca2f4c42b939908fa0df406787a909ea14045bd84ca8017001c015800b00362d4c15e802d8eee02ac037401b80562aec0058001000e2d4c00e82bd0132032406086511e4a006c523402b8002001c05f802b0016012400e8001005a3ce40348d3f115a0e545e985010fc22f0c44685ff199a268a024c001001600b401580070662000c55d801d155e01240038aaf003a2aa430e8ab1297a205c79c8247147628fc4dc89e9154a295436d80af24c62aaa02ac46900010126000806b05be00b43bb81f71e7201245e980268093000422d854508f621043f08b7b0a5202f2015c001000e02fc00580490002001c018801d001600b45588abb066201ac9b482df0eee21a424d80d31e7202e4554802b10b2457c8b18c7319ba08d43f08af900aa2c2c0a083cd014632b202ac659006a1432015c001000e2aa424d801d005a2ac4198806b26d20b7c3bb886900aa00ac03f814d013a05041f183cd195a1f84051c455072a11bc39f83bf147a130c4d0402b80020b7c01583ff25ea4ac49cc94350426035a02ad3691616196424d87771e72015403f84e90ffa00d402b87e103aa405203fcbc313ed015679c93690056200429f84b307c621043fe815f00ae0152035c00103c62c22005c001000e002c5a982bd0b022aec03f80a300d60db425640a380020af42bb8b5280ff001c03f8b53057a007405182bd16a6039e00088b30f1e1282051c001068e0d8c136807b271e21548af84b5089e16dc22386591e72306a03fc07f043a000400382bd00d62d4a03fc001000e0af40628b5280530a5c000400b803a0004003800b017d005e26e81d88017005c0518029001501361b4887080530b7c2a488ad0f1e0134a3185e10d9600a440a400b80021d1c00b80a3014a002c1b484ac809b00045e990e1183a514415884ee801712ec06880011a7e01fc133800b0315005e0008007017e0004051800706621d1c0268abb002e2aa403cc613115a34fc79c87e1006a1ce432c83e50842459200bc00105be158408a803b002e0544a28951d18de002c0b8857b03150136051804d00f1028e0008007017e000405194bd01d500c601880008147000400380bf0002028c07540e38f023a6a057c84d05ea0bcc60b8f710b0e02bc2328445028d028e0008007014602fe0018f3c8147000405c800700020b7c2d0930306621e3c55d8089086600242a2847b04ce2d8442090770b361f84303812d072a090c395408981120002050c0010ee20392024c03d0091016600087750a922db48af81ef00b200f42d2838a812b15842a64007800e0072027c095111500b6000876b0dd6039200cc00103ee011a007c6130141001e0078007003201c40278001001e006401680ad014500b6007801900e2001c016804f809e000400c800f0182028a016c001001e00643b786eb005a001c434849b1fd20aa4290852d0d8e457c1c487eb16d6462c1ab9345017e12fa051c2fd10e900860108432810305cc07640538b860002016c001001e0294051800f00e200664d48007801e1dd400c8549010200b43ff80070546038c4228ae7118209f420281431a1e4e8a016c001001e014c01680a281c3000437586e2805b0064007803d00a61c5a014c02d005215ca055c0010a9203041a78013193a130427f8106812b06cc30980aa80df00042a48775069e004c45993ad0886125407792b70af9014e000808100321524007877500e22db48af806f012a057c070801506ae047423d8053020d038600080e105020a0c7b940e1800233bc0ca8022812b00040078019010201bc07080711e7215243ba8b6d22be1604073801506ae04747b0829108f6126c04a88410e822174981859102ca0e5443a888d0b9a28d452c8bfd0325025600085490eea2db48af809500021dd467780f3096d039e00085490eea2db48af80f510821f845e1816f01f203dc30380e681ef000403f86cd037e196407b8f7281f300040b78cef032a1b3401186590296049407bc395163e2aea07ac00100f615243ba8b6d22be35b4677934d01e70b8403f88531a31038600085490eea2db48af80d10976045403f919b0b2a023c0df835701e611ec1ae918909c609ec693409584f609e41ae406f8002003c00c85490eea2db48af807101020d1c02c8f3901d201bc4d187e1010633bc0e282db108209dc16785a916ae0032041c0010a921dd45b6915f00fe1bcc0f181c301c2214c04a8595096e12a4138406f8102003c3ba8a47186221d404191bd00dd03be5e19343005d03a600085490eea2db48af834701a212ec0798599022a01fc27185a90076023c0f18bc303460b6c13b883e81cf1ce455d40cb8a9245945c186d502d615ca040c001001e00640018025014501a600088ad0c063072024c775010201240b685ea804b000401281f71a7d0066007801900d203b400080a90147010c43a4069800201a400c800f10ea52f486180a902e60d5c148409b85ca3aa456c4019803203b200dcc311921006600c80690b02003c05181ad00021bac35b87750dc6008c434849b003608d43a6854d013601dc2fb85b90be61ea432c839510ea2c7c08540a3801e324451a8bfd10ea07d4085819d154a35ac557401981da0004007807100d2) (ReplayFast.packedGroup 6 0x1c005c00528f9001e79c8003009202bc04680a1034a3d74558870311b602dc51e9204800b0074052800500060124009801b00161d4c00380210dd601fc2b54021801600141ef40078016001c00280030092028c02d82488017002ca2680208017001c05280030092028c005402180262aaa00dc021003600aa010c01b0026001c0018049014653b200dc005005a21ea009c007000a000c0248013003621a437580210ea608347f48709015a126c31180a7012e3cc43bd847d055205d40ae8216805b02c4014401b800a006c0108029806a02ea010c0a50016006e058801380420264010802d0052006c045800700721a144338013045200fc002887b111628ec51e8a1913fe2ad40188ab30fc631f47488dd88073001406e402d800e13642518e05000a18e406e4029800e000c02480a30041001e003802d0dd600a4052800500060124a2c875300fe089c7ed8350805b001c0028021013207aa010c0a5004100a602d80a5005200865a980050071006e0028be6801f0124068885c800f02940028007001e15ac058802c801f02940038029297a036a003c007014a2d4c43980c3000f02c4010821c800b000c0038005014a003c0f688510a92030435b87d900ee015c0ba80a90daa045c037400f80060294024800700362d4c0768005000e02b40018007000a012405e80a500362d4c06f800e8003036400040c9831a0002062c105000103062e38000817f097c00040bd8bba000205cc199000102de0818000816303040004027804e0002057c2ad000102ae2d4800081530bec00040a3868e0002050c1010001027e1488000813b30ac000400d801a000204dcb950001010e0218000812b07dc000409382220002048c2fd00010236219800081130424000408587de000203fcc45000101f660e800080f7531c0004077a31a000203ad18f000101be712800080db3cfc000406b9d320002034cdc90001019e606800080c332bc000405f80fa000202bc077000101461968000809f0ca4000404985f20002023c3b9000101160df800080830724000403f8376000201ec349000100c61a78000801f0004001800705f2029400d800a800f0014001800f0c520294003800500a2003e00e8001014a000c002863911460be479c802d006252f4287803d001e169c04f945910ea28d43a9833116a619444aa80f10026179c64e80d5103e15948c6802f00da4de406b820f00cd00f601894bd014a00a406d4031805a02a4002402d814a087400380298002029406240218002029400182f90052001a00dc001069e072405b80b0800b000400180050042152401680c10186006a016c0010f021bac070841f0d6e4634011807705f6021400086eb0d6e46343c080e10d8900ae052800a80430004052800501822d4c02d81368037000400280a50182002e5a98872800b006c002802b014a2d4c005803d10e6008443a402b800a02945a985ef000201ec00280a50036152400182f90eea03d40158cef059e211a015c00100f60be40ca919b0cd24634a6388530892065a010c0210b8a4c1a010ca770eca2bb200dc0a5000a2d4c09b80a516a6002c04a80ec80170294003cb530bdd001600e8005000e00b400584ac803313640d5400b800200b400182f9068e006407380fa800f21c4000800305f20d1c073836c800b2aec000878f069e004c64e80a5018a000c17c836700c20014256809900be4eb41298149072a1cfc51d8a350ca227145fe8aab155e22ac4e0854f0cea345c209897c800b000405280c51551000e003800b057a002c0038b5300020304005800716a6002c00e81f1000618e400d83df156a2ac43dd80210d4e024c0278a3b147a28d471489ff143221c41b6886701321a1455482290aa206145528ab3000a1eec62a86d9249e1c141fa846506662a9c49a89ad036a14dc71c402180020324a2c401b8002002c00e80030c72014479c80c9013628ec51a8a3f137227144aa89e9043a1c9c04c80030c72023400e800f0ca2179c0308aab1eb204c4557809115510066577875715d9002e003801b0002000c0038331001600c400e8aa9003200ac3a38ab3156a1d6c86a8001039218e41c78789072a2f4c072867f2206150c23e93991476033c3e38057137245d499091011da60da200cc03100162aa45588019156a545c4bd4019800613ac00080311562000c31c801d00162aa4309804b12f62ad416f824710e228ec3a9875713722acc88080470ffe015c0af8ec507dd002e000800b0e8e018a005c0030016006455a8ab100420e141114021800605cc005c00b10f600c455a8ab100424e9443840218002000c2b0803f0d0a323c08a8021008100fe557897b0baa2952005c00300ea12b2001c00700062d4c0038003057a00040608045001600fc1b04045800215dc01fc0990002002c06080dc806b1d6c9ad40038006001c00dc0a51e79000e000800b0006006c0188043036e00ae37580a080370004003801b0056002c55a8003007e2ac401a93a512f500d6000802b011204d431f84328007006c0058007009201a400081c90662000c3c4838f157600740ac8b63155203945e986ed273211f42a1804506fa033c3d484f522ea155401a86590d9501a600580dc8093002c03180dc805704a4000401b8002006c0b0802b297a002c0db402b8002006c005802b0172))) (q (q (ReplayFast.packedGroup 4 0x140248009004e1f6402980210c021294299800a804f05dc02e40238032003c009813680431bb4071400f8032001c00780630051003e0108019000a000c00780cd00ca02d2010c019000e0014001806b0052019479e80b48033118c00340178ac2001c3a98003009201cc00b80770046045c51988fd00d211c4206814d00a9005e2b0847b0a8a166c5b0800c800f21cc0038013000a0af2009c003000a01ac79e4011800a2952007c0410f0602fc16387d900be01ea003c007003900261fc8010800f001400380090041002e02488fd002e14d2004c01300160014004813f00060124023803d011201b4062808f29c200260038005000651f42b08049008e00f4057808d0136013c0068475093e117c27980b680030344001800510d202e40078bf300121bc403b80008017002c00380050032008602188708033001c0128007003221c200dc003008e02540134019806e52f2003c00700270014a4b4007800a001c009947d000600140248047007a0274089804e8027002c0038005009a001c554803d000a004c438804b0ba629b403c81c0802703747ae8f39000e00145588ab30026222c51d8e2913fe1c044388461018e012a009c4a300062aa401e8047000a0124303861d155e01f426c80190bfe3c540bb8535005e044c2588084800f) (ReplayFast.packedGroup 3 0x140488bd88003002400280030002341c31482bd026e000c00480011a0e001415e8629010100060058005001200040218bd8801700f40008003008e00140248061009e044c49d40018002002c00480070ea600140018049057a21d400780590a922db400880130c8633bc01d8051015600340f18d7080270024005800501062004065401180160014001801f00ed003e004800b000e1d4c00294bd01a6169416d801680030024000800b000a0af400480e901d9002e00d80098012001415e800b10ea174c008400b801e2aa2004c005001e001c00c800300d600a4011800900660da400988748013000c02380070ea6)) (q (ReplayFast.packedGroup 2 0x540048753000601240058357013e154c0078549023a2db423d807700ea013c02f8591001a0114047400f8002001400580cd01d9002e00080070492001400480251e7a021a000c00b001e000c02080090126019c27f807b000a000403b81a10191003e03880088017000465880068003000c000806b0012) (ReplayFast.packedGroup 1 0x2b9003a00140008f3d001202cc0008003000a00240218cfc800700040038249000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h53 h58 h59 h61 h64 h91 h100 h108 h122 h125 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2838,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,Z3789,Z966,Z966⟩,Z1575,(R Z2326 u125 125)⟩,⟨⟨(R Z469 u66 66),(R (R (R Z3101 u108 108) u122 122) u128 128),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1102 70),Z4042,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,Z2412⟩,⟨⟨(R u6 Z642 6),Z3390,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u121 Z1261 121),Z4128,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),(R Z2562 u58 58)⟩,⟨⟨(R Z790 u72 72),Z3613,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1460,Z2130,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2880 u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z3833,Z989,Z989⟩,(R Z1612 u64 64),Z2343⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R Z3210 u122 122) u128 128),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1142 71),Z4061,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,Z2432⟩,⟨⟨(R u70 Z677 70),Z3441,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1307,Z4146,Z1307,Z1307⟩,(R u71 Z1994 71),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3663,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1487,Z2170,(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨Z391,Z2908,Z391,Z391⟩,⟨Z1015,Z3879,Z1015,Z1015⟩,(R u1 Z1644 1),Z2367⟩,⟨⟨Z564,(R (R Z3261 u125 125) u128 128),Z564,Z564⟩,⟨Z1176,Z4080,Z1176,Z1176⟩,(R (R u100 Z1851 100) u108 108),(R Z2461 u64 64)⟩,⟨⟨(R u71 Z717 71),Z3501,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1393,Z2045,Z2637⟩,⟨⟨Z878,Z3716,Z878,Z878⟩,Z1512,Z2222,Z2767⟩⟩,⟨⟨⟨Z434,(R u121 Z3027 121),Z434,Z434⟩,⟨(R u6 Z1065 6),Z4024,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2386⟩,⟨⟨(R Z602 u5 5),Z3341,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1210 u72 72),Z4099,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u6 Z1915 6),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z755,Z3560,Z755,Z755⟩,(R Z1424 u91 91),(R u121 Z2093 121),Z2658⟩,⟨⟨Z925,Z3757,Z925,Z925⟩,Z1532,Z2283,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z3803,Z974,Z974⟩,(R Z1583 u91 91),Z2330⟩,⟨⟨Z474,Z3158,Z474,Z474⟩,⟨(R u7 Z1113 7),Z4047,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,Z2416⟩,⟨⟨(R u6 Z650 6),Z3415,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1272,Z4132,Z1272,Z1272⟩,(R u7 Z1967 7),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3617,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,(R Z2140 u58 58),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2884 u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z993,Z3840,Z993,Z993⟩,Z1618,Z2351⟩,⟨⟨Z528,(R (R (R Z3233 u59 59) u61 61) u64 64),Z528,Z528⟩,⟨(R u71 Z1150 71),(R (R Z4066 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1829 100),Z2436⟩,⟨⟨(R u7 Z688 7),Z3456,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1318 u122 122),Z4151,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2002 71),Z2595⟩,⟨⟨Z849,Z3675,Z849,Z849⟩,Z1492,(R Z2193 u59 59),Z2753⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u57 Z2926 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1031,Z3883,Z1031,Z1031⟩,(R u1 Z1655 1),Z2372⟩,⟨⟨Z574,Z3319,Z574,Z574⟩,⟨(R Z1186 u8 8),Z4084,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u53 Z1866 53),Z2476⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,(R u100 Z2054 100),Z2642⟩,⟨⟨Z886,Z3722,Z886,Z886⟩,Z1517,Z2229,Z2790⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u121 Z3039 121),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1074 6),Z4029,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1715 u2 2) u36 36),Z2390⟩,⟨⟨Z616,Z3359,Z616,Z616⟩,⟨(R Z1215 u72 72),Z4114,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u6 Z1924 6),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R Z763 u8 8),Z3568,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1430,(R u121 Z2102 121),(R Z2668 u36 36)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3762,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1537,(R Z2301 u61 61),Z2811⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R Z2855 u117 117),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z979,Z3823,Z979,Z979⟩,Z1587,Z2334⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3182 u61 61) u64 64),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u7 Z1122 7),Z4052,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1773 100),Z2421⟩,⟨⟨(R u70 Z661 70),Z3425,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1291 u58 58),Z4137,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1974 7),Z2574⟩,⟨⟨(R u1 Z809 1),Z3633,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1479 u125 125),Z2152,(R u100 Z2693 100)⟩⟩,⟨⟨⟨Z368,Z2889,Z368,Z368⟩,⟨Z999,Z3866,Z999,Z999⟩,Z1625,Z2358⟩,⟨⟨Z540,(R (R Z3237 u59 59) u61 61),Z540,Z540⟩,⟨(R u71 Z1156 71),(R (R Z4070 u27 27) u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1838 100),Z2444⟩,⟨⟨(R u7 Z697 7),Z3470,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1375,Z4156,Z1375,Z1375⟩,Z2011,(R Z2616 u59 59)⟩,⟨⟨Z860,Z3691,Z860,Z860⟩,Z1497,Z2214,(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u121 Z2936 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1051 u69 69),Z4015,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2378⟩,⟨⟨(R Z578 u108 108),Z3325,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1193,Z4089,Z1193,Z1193⟩,Z1883,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z732 71),Z3525,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,(R u57 Z2070 57),Z2646⟩,⟨⟨(R Z895 u66 66),Z3729,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1522,Z2236,Z2794⟩⟩,⟨⟨⟨Z453,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z453,Z453⟩,⟨(R u70 Z1086 70),(R (R Z4033 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1721 100),Z2396⟩,⟨⟨Z625,Z3376,Z625,Z625⟩,⟨(R u57 Z1226 57),Z4119,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),(R u121 Z2528 121)⟩,⟨⟨Z775,Z3589,Z775,Z775⟩,Z1442,(R u121 Z2109 121),Z2677⟩,⟨⟨Z951,Z3776,Z951,Z951⟩,Z1549,Z2306,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2860,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z3829,Z984,Z984⟩,Z1599,Z2339⟩,⟨⟨Z504,(R (R (R Z3205 u122 122) u125 125) u128 128),Z504,Z504⟩,⟨(R u7 Z1129 7),Z4056,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1778 100),Z2427⟩,⟨⟨(R u70 Z670 70),Z3433,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1295 u58 58),Z4141,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1979,Z2583⟩,⟨⟨(R u65 Z828 65),Z3644,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1483,(R (R Z2166 u108 108) u122 122),(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2897,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1003,Z3875,Z1003,Z1003⟩,(R Z1636 u128 128),Z2362⟩,⟨⟨Z554,Z3257,Z554,Z554⟩,⟨Z1168,(R (R Z4075 u27 27) u91 91),Z1168,Z1168⟩,(R (R u100 Z1847 100) u108 108),(R Z2456 u64 64)⟩,⟨⟨(R u7 Z704 7),Z3495,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4164,Z1389,Z1389⟩,(R (R Z2034 u8 8) u36 36),Z2625⟩,⟨⟨Z872,Z3710,Z872,Z872⟩,Z1508,(R Z2218 u108 108),(R u53 Z2762 53)⟩⟩,⟨⟨⟨Z424,(R u121 Z2943 121),Z424,Z424⟩,⟨(R (R Z1056 u69 69) u117 117),Z4019,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u65 Z1682 65),Z2382⟩,⟨⟨Z590,Z3333,Z590,Z590⟩,⟨Z1200,Z4094,Z1200,Z1200⟩,Z1905,(R u57 Z2490 57)⟩,⟨⟨Z746,Z3546,Z746,Z746⟩,Z1420,(R u57 Z2078 57),Z2651⟩,⟨⟨Z902,Z3739,Z902,Z902⟩,Z1528,(R Z2245 u36 36),(R Z2801 u117 117)⟩⟩,⟨⟨⟨Z460,(R (R (R Z3078 u58 58) u64 64) u188 188),Z460,Z460⟩,⟨(R u70 Z1095 70),Z4038,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,Z2404⟩,⟨⟨(R Z631 u69 69),Z3384,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1249 121),Z4123,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1946 70),Z2544⟩,⟨⟨Z784,Z3596,Z784,Z784⟩,(R Z1453 u61 61),Z2121,(R u100 Z2681 100)⟩,⟨⟨Z956,Z3783,Z956,Z956⟩,Z1563,Z2315,(R u53 Z2821 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2839,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z967,Z3791,Z967,Z967⟩,Z1576,(R Z2327 u125 125)⟩,⟨⟨(R Z471 u66 66),(R (R Z3102 u108 108) u122 122),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1103 70),Z4044,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1744 u66 66),Z2413⟩,⟨⟨(R u6 Z644 6),Z3408,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1263 u91 91),Z4129,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1952,(R Z2563 u58 58)⟩,⟨⟨(R Z791 u72 72),Z3614,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1462,Z2132,Z2686⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2881 u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z990,Z3835,Z990,Z990⟩,(R Z1613 u64 64),Z2345⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3211,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u71 Z1144 71),Z4062,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u67 67),Z2433⟩,⟨⟨(R u70 Z679 70),Z3443,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1309,Z4147,Z1309,Z1309⟩,(R u71 Z1997 71),(R Z2592 u122 122)⟩,⟨⟨Z840,Z3665,Z840,Z840⟩,Z1488,Z2175,(R u53 Z2723 53)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z2909 u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u53 Z1019 53),Z3880,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u1 Z1647 1),Z2368⟩,⟨⟨Z565,(R Z3263 u125 125),Z565,Z565⟩,⟨Z1178,Z4081,Z1178,Z1178⟩,Z1852,Z2463⟩,⟨⟨(R u71 Z720 71),Z3505,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1394,(R u100 Z2048 100),Z2639⟩,⟨⟨Z880,Z3718,Z880,Z880⟩,Z1513,Z2224,Z2768⟩⟩,⟨⟨⟨Z437,(R u121 Z3028 121),Z437,Z437⟩,⟨(R u6 Z1067 6),Z4025,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1698,Z2387⟩,⟨⟨Z610,Z3351,Z610,Z610⟩,⟨(R Z1212 u72 72),Z4100,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u6 Z1918 6),(R u57 Z2502 57)⟩,⟨⟨Z758,Z3563,Z758,Z758⟩,(R Z1425 u91 91),(R u121 Z2096 121),Z2660⟩,⟨⟨Z928,Z3758,Z928,Z928⟩,Z1533,Z2287,(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2850,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z3805,Z976,Z976⟩,Z1584,Z2331⟩,⟨⟨Z478,(R (R (R Z3179 u58 58) u61 61) u64 64),Z478,Z478⟩,⟨(R u7 Z1116 7),(R (R Z4048 u27 27) u91 91),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1768 u3 3) u36 36),Z2418⟩,⟨⟨(R u6 Z651 6),Z3417,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1274,Z4133,Z1274,Z1274⟩,(R u7 Z1968 7),Z2568⟩,⟨⟨(R u1 Z802 1),Z3619,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1476 u125 125),(R Z2141 u58 58),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z2885 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3841,Z994,Z994⟩,Z1619,Z2353⟩,⟨⟨Z533,(R (R (R Z3234 u59 59) u61 61) u64 64),Z533,Z533⟩,⟨(R u71 Z1152 71),(R (R Z4067 u27 27) u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1831 100),Z2437⟩,⟨⟨(R u7 Z691 7),Z3460,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1319 u122 122),Z4152,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2003 71),Z2600⟩,⟨⟨Z854,Z3686,Z854,Z854⟩,Z1493,(R Z2194 u59 59),(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z2927 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,Z3884,Z1032,Z1032⟩,(R u1 Z1656 1),Z2374⟩,⟨⟨(R Z575 u108 108),Z3320,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1187 u8 8),Z4086,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u53 Z1869 53),(R (R Z2482 u108 108) u128 128)⟩,⟨⟨(R u71 Z727 71),Z3519,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1413,(R Z2061 u72 72),Z2643⟩,⟨⟨Z889,Z3724,Z889,Z889⟩,Z1518,Z2230,Z2791⟩⟩,⟨⟨⟨Z448,(R Z3050 u91 91),Z448,Z448⟩,⟨(R u6 Z1076 6),Z4030,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1716 u2 2) u36 36),Z2392⟩,⟨⟨Z618,Z3372,Z618,Z618⟩,⟨Z1216,Z4115,Z1216,Z1216⟩,(R u6 Z1925 6),(R u121 Z2516 121)⟩,⟨⟨Z769,Z3569,Z769,Z769⟩,Z1431,(R u121 Z2104 121),Z2674⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3763,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1538,(R Z2302 u61 61),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R Z2856 u117 117),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z980,Z3826,Z980,Z980⟩,Z1588,Z2335⟩,⟨⟨(R Z496 u3 3),(R (R Z3183 u58 58) u61 61),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1124 7),Z4053,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1774 100),Z2422⟩,⟨⟨(R u70 Z664 70),Z3427,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1292 u58 58),Z4138,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),Z2577⟩,⟨⟨(R u1 Z811 1),Z3635,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1480 u125 125),Z2161,Z2695⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2891,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1000,Z3868,Z1000,Z1000⟩,Z1627,Z2359⟩,⟨⟨Z550,Z3254,Z550,Z550⟩,⟨Z1158,(R (R Z4071 u27 27) u91 91),Z1158,Z1158⟩,(R u100 Z1841 100),Z2446⟩,⟨⟨(R u7 Z700 7),Z3472,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1386,Z4157,Z1386,Z1386⟩,Z2019,(R Z2618 u59 59)⟩,⟨⟨Z863,Z3696,Z863,Z863⟩,Z1499,Z2215,(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u121 Z2937 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4016,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u65 Z1676 65),Z2379⟩,⟨⟨(R Z579 u108 108),Z3327,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1194,Z4091,Z1194,Z1194⟩,Z1889,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z735,Z3534,Z735,Z735⟩,Z1417,(R u57 Z2072 57),Z2647⟩,⟨⟨(R Z896 u66 66),Z3733,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1523,Z2239,Z2796⟩⟩,⟨⟨⟨Z454,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z454,Z454⟩,⟨(R u70 Z1089 70),Z4034,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1722 100),Z2398⟩,⟨⟨(R Z627 u69 69),Z3378,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1234 57),Z4120,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),(R u121 Z2529 121)⟩,⟨⟨Z777,Z3591,Z777,Z777⟩,(R Z1450 u61 61),Z2112,Z2678⟩,⟨⟨Z952,Z3778,Z952,Z952⟩,Z1550,Z2307,(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2869,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z985,Z3830,Z985,Z985⟩,(R Z1609 u64 64),Z2340⟩,⟨⟨Z507,(R (R (R Z3206 u122 122) u125 125) u128 128),Z507,Z507⟩,⟨(R u7 Z1130 7),Z4057,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1780 100),Z2429⟩,⟨⟨(R u70 Z673 70),Z3434,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1298,Z4143,Z1298,Z1298⟩,(R u71 Z1988 71),Z2586⟩,⟨⟨(R u65 Z830 65),Z3645,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1484,(R (R Z2167 u108 108) u122 122),(R u53 Z2713 53)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2901,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1004,Z3876,Z1004,Z1004⟩,(R Z1637 u128 128),Z2363⟩,⟨⟨Z556,(R (R Z3258 u125 125) u128 128),Z556,Z556⟩,⟨Z1170,(R (R Z4076 u27 27) u91 91),Z1170,Z1170⟩,(R u100 Z1848 100),(R Z2458 u64 64)⟩,⟨⟨(R u7 Z706 7),Z3496,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,Z4165,Z1390,Z1390⟩,(R u100 Z2038 100),Z2626⟩,⟨⟨Z873,Z3712,Z873,Z873⟩,Z1509,(R Z2219 u108 108),Z2764⟩⟩,⟨⟨⟨Z428,(R u121 Z2944 121),Z428,Z428⟩,⟨Z1057,Z4021,Z1057,Z1057⟩,(R u65 Z1684 65),Z2383⟩,⟨⟨Z596,Z3335,Z596,Z596⟩,⟨Z1202,Z4095,Z1202,Z1202⟩,(R u6 Z1909 6),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z749,Z3550,Z749,Z749⟩,Z1421,(R u57 Z2080 57),Z2652⟩,⟨⟨Z905,Z3746,Z905,Z905⟩,Z1529,(R Z2248 u36 36),(R Z2802 u117 117)⟩⟩,⟨⟨⟨Z463,Z3087,Z463,Z463⟩,⟨(R u70 Z1097 70),Z4039,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1730 100),Z2409⟩,⟨⟨Z633,Z3385,Z633,Z633⟩,⟨(R u121 Z1251 121),Z4124,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1947 70),Z2547⟩,⟨⟨(R Z786 u72 72),Z3602,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1455,Z2124,Z2682⟩,⟨⟨Z962,Z3784,Z962,Z962⟩,Z1564,Z2317,Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2840,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z969,Z3799,Z969,Z969⟩,(R Z1581 u91 91),(R Z2328 u125 125)⟩,⟨⟨(R Z472 u66 66),(R (R Z3103 u108 108) u128 128),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1105,Z4045,Z1105,Z1105⟩,Z1746,Z2414⟩,⟨⟨(R u6 Z647 6),Z3412,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1269,Z4130,Z1269,Z1269⟩,(R u7 Z1962 7),(R Z2565 u58 58)⟩,⟨⟨Z792,Z3615,Z792,Z792⟩,Z1465,Z2135,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2882,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3837,Z991,Z991⟩,Z1614,Z2346⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3231,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u71 Z1146 71),(R (R Z4063 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1826 100),Z2434⟩,⟨⟨Z682,Z3445,Z682,Z682⟩,⟨Z1312,Z4149,Z1312,Z1312⟩,(R u71 Z1999 71),(R Z2593 u122 122)⟩,⟨⟨Z845,Z3668,Z845,Z845⟩,Z1490,Z2181,(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z2910 u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u53 Z1022 53),Z3881,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u1 Z1650 1),Z2369⟩,⟨⟨Z567,Z3317,Z567,Z567⟩,⟨Z1181,Z4082,Z1181,Z1181⟩,(R u53 Z1858 53),Z2465⟩,⟨⟨(R u71 Z721 71),Z3510,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,(R u100 Z2049 100),Z2640⟩,⟨⟨Z882,Z3719,Z882,Z882⟩,Z1514,Z2226,Z2770⟩⟩,⟨⟨⟨Z440,(R u121 Z3036 121),Z440,Z440⟩,⟨(R u6 Z1069 6),Z4026,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,Z2388⟩,⟨⟨Z612,Z3352,Z612,Z612⟩,⟨(R Z1213 u72 72),Z4101,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u6 Z1920 6),(R u57 Z2503 57)⟩,⟨⟨(R Z760 u8 8),Z3564,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1426 u91 91),(R u121 Z2098 121),Z2662⟩,⟨⟨Z931,Z3759,Z931,Z931⟩,Z1534,(R Z2297 u61 61),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2853 u117 117),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z977,Z3806,Z977,Z977⟩,(R Z1585 u91 91),Z2332⟩,⟨⟨Z481,(R (R (R Z3180 u58 58) u61 61) u64 64),Z481,Z481⟩,⟨(R u7 Z1118 7),Z4049,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1769 u3 3) u36 36),Z2419⟩,⟨⟨(R u6 Z653 6),Z3420,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1275,Z4134,Z1275,Z1275⟩,(R u7 Z1971 7),Z2570⟩,⟨⟨(R u1 Z804 1),Z3620,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1477 u125 125),(R Z2142 u58 58),Z2691⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2886,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3854,Z995,Z995⟩,Z1621,Z2356⟩,⟨⟨Z538,(R (R Z3235 u61 61) u64 64),Z538,Z538⟩,⟨(R u71 Z1153 71),(R (R Z4068 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1832 100),Z2440⟩,⟨⟨(R u7 Z694 7),Z3467,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1320 u122 122),Z4154,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2004 71),Z2606⟩,⟨⟨Z856,Z3689,Z856,Z856⟩,Z1494,(R Z2196 u59 59),(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u57 Z2928 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1035,Z3885,Z1035,Z1035⟩,(R u1 Z1659 1),Z2376⟩,⟨⟨(R Z576 u108 108),Z3321,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1190,Z4087,Z1190,Z1190⟩,(R Z1874 u5 5),(R Z2483 u108 108)⟩,⟨⟨(R u71 Z729 71),Z3521,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1414,Z2064,Z2644⟩,⟨⟨(R Z892 u66 66),Z3725,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1519,Z2233,Z2792⟩⟩,⟨⟨⟨Z450,Z3052,Z450,Z450⟩,⟨(R u6 Z1077 6),Z4031,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1717 u2 2) u36 36),Z2394⟩,⟨⟨Z619,Z3373,Z619,Z619⟩,⟨(R u57 Z1223 57),Z4116,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1926,(R u121 Z2522 121)⟩,⟨⟨Z771,Z3570,Z771,Z771⟩,Z1433,(R u121 Z2106 121),Z2675⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3764,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1543,Z2303,Z2813⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z2858 u117 117),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z981,Z3827,Z981,Z981⟩,Z1593,Z2336⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R (R Z3184 u58 58) u64 64),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u7 Z1126 7),Z4054,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1775 100),Z2424⟩,⟨⟨(R u70 Z667 70),Z3430,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1293 u58 58),Z4139,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),Z2579⟩,⟨⟨(R u65 Z821 65),Z3641,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,(R (R Z2164 u108 108) u122 122),(R u53 Z2706 53)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2892,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1001,Z3873,Z1001,Z1001⟩,Z1634,Z2360⟩,⟨⟨Z552,Z3255,Z552,Z552⟩,⟨Z1163,(R (R Z4073 u27 27) u91 91),Z1163,Z1163⟩,(R u100 Z1844 100),Z2448⟩,⟨⟨(R u7 Z701 7),Z3488,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1387,Z4162,Z1387,Z1387⟩,Z2025,(R Z2619 u59 59)⟩,⟨⟨(R Z866 u2 2),Z3707,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1500,Z2216,(R u53 Z2760 53)⟩⟩,⟨⟨⟨Z417,(R u121 Z2938 121),Z417,Z417⟩,⟨(R (R Z1054 u69 69) u117 117),(R (R Z4017 u27 27) u91 91),(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u65 Z1679 65),Z2380⟩,⟨⟨Z580,Z3328,Z580,Z580⟩,⟨Z1196,Z4092,Z1196,Z1196⟩,(R (R Z1901 u69 69) u117 117),(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z739,Z3540,Z739,Z739⟩,Z1418,(R u57 Z2074 57),Z2648⟩,⟨⟨(R Z897 u66 66),Z3735,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1525,Z2242,Z2797⟩⟩,⟨⟨⟨Z457,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z457,Z457⟩,⟨(R u70 Z1091 70),Z4035,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,Z2399⟩,⟨⟨(R Z628 u69 69),Z3380,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1235 57),Z4121,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1941 70),(R Z2537 u117 117)⟩,⟨⟨Z778,Z3593,Z778,Z778⟩,(R Z1451 u61 61),Z2117,(R u100 Z2679 100)⟩,⟨⟨Z953,Z3780,Z953,Z953⟩,(R Z1555 u27 27),Z2309,(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z2875,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3831,Z986,Z986⟩,(R Z1610 u64 64),Z2341⟩,⟨⟨Z513,(R (R (R Z3207 u122 122) u125 125) u128 128),Z513,Z513⟩,⟨Z1132,Z4059,Z1132,Z1132⟩,Z1784,Z2430⟩,⟨⟨(R u70 Z674 70),Z3437,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1300,Z4144,Z1300,Z1300⟩,(R u71 Z1991 71),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z832 65),Z3651,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1485,(R Z2168 u122 122),(R u53 Z2719 53)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z2906 u128 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u53 Z1008 53),Z3877,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R Z1638 u128 128),Z2365⟩,⟨⟨Z559,(R (R Z3259 u125 125) u128 128),Z559,Z559⟩,⟨Z1172,Z4077,Z1172,Z1172⟩,(R (R u100 Z1849 100) u108 108),(R Z2459 u64 64)⟩,⟨⟨Z709,Z3498,Z709,Z709⟩,⟨Z1391,Z4166,Z1391,Z1391⟩,(R u100 Z2042 100),Z2627⟩,⟨⟨Z875,Z3713,Z875,Z875⟩,Z1510,(R Z2220 u108 108),Z2765⟩⟩,⟨⟨⟨Z431,(R (R (R u121 Z2945 121) u122 122) u125 125),Z431,Z431⟩,⟨(R u6 Z1060 6),Z4022,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1685 65),Z2384⟩,⟨⟨Z599,Z3337,Z599,Z599⟩,⟨Z1204,Z4096,Z1204,Z1204⟩,(R u6 Z1912 6),(R u57 Z2496 57)⟩,⟨⟨Z751,Z3551,Z751,Z751⟩,(R Z1422 u91 91),(R u57 Z2081 57),Z2654⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3749,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1530,Z2276,(R Z2803 u117 117)⟩⟩,⟨⟨⟨Z466,(R (R (R Z3099 u108 108) u122 122) u128 128),Z466,Z466⟩,⟨(R u70 Z1099 70),Z4040,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1731 100),Z2410⟩,⟨⟨(R u6 Z635 6),Z3386,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1252 121),Z4125,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1949 70),Z2548⟩,⟨⟨(R Z787 u72 72),Z3610,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1456,Z2126,(R u100 Z2683 100)⟩,⟨⟨Z963,Z3786,Z963,Z963⟩,Z1569,(R Z2323 u125 125),Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z3801,Z973,Z973⟩,(R Z1582 u91 91),Z2329⟩,⟨⟨(R Z473 u66 66),(R (R (R Z3104 u108 108) u122 122) u128 128),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1110,Z4046,Z1110,Z1110⟩,Z1760,Z2415⟩,⟨⟨(R u6 Z648 6),Z3413,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1271,Z4131,Z1271,Z1271⟩,(R u7 Z1965 7),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3616,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,(R Z2138 u58 58),Z2688⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2883 u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z992,Z3839,Z992,Z992⟩,Z1616,Z2348⟩,⟨⟨Z527,(R (R (R Z3232 u59 59) u61 61) u64 64),Z527,Z527⟩,⟨(R u71 Z1148 71),(R (R Z4064 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1828 100),Z2435⟩,⟨⟨Z686,Z3446,Z686,Z686⟩,⟨(R Z1317 u122 122),Z4150,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2000 71),Z2594⟩,⟨⟨Z847,Z3670,Z847,Z847⟩,Z1491,(R Z2191 u59 59),(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z2911 u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1025 u5 5),Z3882,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),Z2371⟩,⟨⟨Z570,Z3318,Z570,Z570⟩,⟨(R Z1184 u8 8),Z4083,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u53 Z1860 53),Z2470⟩,⟨⟨(R u71 Z723 71),Z3515,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1400 u27 27),Z2051,Z2641⟩,⟨⟨Z884,Z3721,Z884,Z884⟩,Z1516,Z2227,Z2771⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u121 Z3037 121),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1073 6),Z4028,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,Z2389⟩,⟨⟨Z613,Z3353,Z613,Z613⟩,⟨(R Z1214 u72 72),Z4113,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u6 Z1923 6),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R Z761 u8 8),Z3566,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1428,(R u121 Z2100 121),Z2665⟩,⟨⟨Z937,Z3760,Z937,Z937⟩,Z1536,(R Z2299 u61 61),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R Z2854 u117 117),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z978,Z3809,Z978,Z978⟩,(R Z1586 u91 91),Z2333⟩,⟨⟨Z487,(R (R (R Z3181 u58 58) u61 61) u64 64),Z487,Z487⟩,⟨(R u7 Z1120 7),Z4050,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1770 u3 3) u36 36),Z2420⟩,⟨⟨Z656,Z3422,Z656,Z656⟩,⟨Z1277,Z4136,Z1277,Z1277⟩,(R u7 Z1973 7),Z2571⟩,⟨⟨(R u1 Z806 1),Z3632,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),Z2150,(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2888,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z998,Z3861,Z998,Z998⟩,Z1624,Z2357⟩,⟨⟨Z539,(R (R Z3236 u59 59) u64 64),Z539,Z539⟩,⟨(R u71 Z1155 71),(R (R Z4069 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1837 100),Z2442⟩,⟨⟨(R u7 Z695 7),Z3469,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1321 u122 122),Z4155,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2005,(R Z2615 u59 59)⟩,⟨⟨Z858,Z3690,Z858,Z858⟩,Z1496,Z2213,(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1041,Z3886,Z1041,Z1041⟩,(R u65 Z1670 65),Z2377⟩,⟨⟨(R Z577 u108 108),Z3323,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1191,Z4088,Z1191,Z1191⟩,Z1880,(R (R Z2484 u108 108) u128 128)⟩,⟨⟨(R u71 Z730 71),Z3524,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,(R u57 Z2067 57),Z2645⟩,⟨⟨(R Z894 u66 66),Z3727,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1520,Z2235,Z2793⟩⟩,⟨⟨⟨Z451,Z3072,Z451,Z451⟩,⟨Z1079,Z4032,Z1079,Z1079⟩,(R u100 Z1720 100),Z2395⟩,⟨⟨Z622,Z3375,Z622,Z622⟩,⟨(R u57 Z1225 57),Z4117,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),(R u121 Z2523 121)⟩,⟨⟨Z772,Z3585,Z772,Z772⟩,Z1439,(R u121 Z2107 121),(R u100 Z2676 100)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3775,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1544,Z2304,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2859,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z3828,Z982,Z982⟩,Z1598,Z2337⟩,⟨⟨Z501,Z3204,Z501,Z501⟩,⟨(R u7 Z1127 7),Z4055,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1777 100),Z2425⟩,⟨⟨(R u70 Z668 70),Z3432,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1294 u58 58),Z4140,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2580⟩,⟨⟨(R u65 Z824 65),Z3642,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1482,(R Z2165 u108 108),(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2895,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1002,Z3874,Z1002,Z1002⟩,(R Z1635 u128 128),Z2361⟩,⟨⟨Z553,Z3256,Z553,Z553⟩,⟨Z1164,(R (R Z4074 u27 27) u91 91),Z1164,Z1164⟩,(R (R u100 Z1846 100) u108 108),Z2450⟩,⟨⟨(R u7 Z703 7),Z3491,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1388,Z4163,Z1388,Z1388⟩,(R (R Z2033 u8 8) u36 36),(R Z2620 u59 59)⟩,⟨⟨(R Z868 u2 2),Z3708,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1502,(R Z2217 u108 108),(R u53 Z2761 53)⟩⟩,⟨⟨⟨Z421,(R u121 Z2942 121),Z421,Z421⟩,⟨(R (R Z1055 u69 69) u117 117),Z4018,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u65 Z1681 65),Z2381⟩,⟨⟨Z583,Z3331,Z583,Z583⟩,⟨Z1198,Z4093,Z1198,Z1198⟩,(R (R Z1902 u69 69) u117 117),Z2488⟩,⟨⟨Z745,Z3545,Z745,Z745⟩,Z1419,(R u57 Z2076 57),Z2649⟩,⟨⟨Z898,Z3737,Z898,Z898⟩,Z1526,(R Z2244 u36 36),(R Z2800 u117 117)⟩⟩,⟨⟨⟨Z459,(R (R (R Z3076 u58 58) u59 59) u188 188),Z459,Z459⟩,⟨(R u70 Z1093 70),Z4037,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2401⟩,⟨⟨(R Z630 u69 69),Z3382,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1237 u27 27),Z4122,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1944 70),Z2541⟩,⟨⟨Z781,Z3595,Z781,Z781⟩,(R Z1452 u61 61),Z2118,Z2680⟩,⟨⟨Z955,Z3782,Z955,Z955⟩,Z1562,Z2311,(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z2878,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3832,Z988,Z988⟩,(R Z1611 u64 64),Z2342⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z3209 u122 122) u125 125),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1139 71),Z4060,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,Z2431⟩,⟨⟨(R u70 Z676 70),Z3439,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1306,Z4145,Z1306,Z1306⟩,(R u71 Z1993 71),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3661,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1486,(R (R Z2169 u108 108) u122 122),(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z2907 u128 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u53 Z1013 53),Z3878,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R Z1639 u128 128),Z2366⟩,⟨⟨Z561,(R (R Z3260 u125 125) u128 128),Z561,Z561⟩,⟨Z1174,Z4079,Z1174,Z1174⟩,(R (R u100 Z1850 100) u108 108),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z714 71),Z3500,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,Z4167,Z1392,Z1392⟩,(R u100 Z2043 100),Z2629⟩,⟨⟨Z876,Z3715,Z876,Z876⟩,Z1511,(R Z2221 u108 108),Z2766⟩⟩,⟨⟨⟨Z433,(R u121 Z3026 121),Z433,Z433⟩,⟨(R u6 Z1063 6),Z4023,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1687,Z2385⟩,⟨⟨(R Z601 u5 5),Z3339,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1207,Z4098,Z1207,Z1207⟩,(R u6 Z1914 6),(R u57 Z2497 57)⟩,⟨⟨Z752,Z3557,Z752,Z752⟩,(R Z1423 u91 91),(R u57 Z2083 57),Z2656⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3756,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1531,Z2278,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z3100 u122 122) u128 128),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1100 70),Z4041,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1733 100),Z2411⟩,⟨⟨(R u6 Z638 6),Z3388,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 Z1260 121),Z4126,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),Z2553⟩,⟨⟨(R Z789 u72 72),Z3611,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1457,Z2128,Z2684⟩,⟨⟨Z964,Z3787,Z964,Z964⟩,Z1570,(R Z2325 u125 125),Z2837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
