import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471394 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195149) (lf 155653) (lf 155653)) (node (lf 801734203301724323) (lf 16644104312) (lf 801734203301724323) (lf 801734203301724323)) (lf 17114325167) (lf 6376087639)) (node (node (lf 647215) (lf 3359031) (lf 647215) (lf 647215)) (node (lf 89464347790445215167578120) (lf 12214403126) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 98531217785703672605851654) (lf 61029808365607)) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450033) (lf 7449862223) (lf 68726792429645)) (node (node (lf 1946378261) (lf 3408255) (lf 1946378261) (lf 1946378261)) (lf 855785096552530086) (lf 1540282755446358086) (lf 8523849851))) (node (node (node (lf 1089541) (lf 3162391) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 14228267092) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 105785658223678075989245982)) (node (node (lf 663569) (lf 3473729) (lf 663569) (lf 663569)) (node (lf 163830319906859) (lf 17046683720) (lf 163830319906859) (lf 163830319906859)) (lf 12101424440460528091144) (lf 1071984270166769830)) (node (node (lf 118207768879251) (lf 3408231) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 663625) (lf 8523735087)) (node (node (lf 8117414157133615939732) (lf 11275378728) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424628740264) (lf 999917878962176150) (lf 140754468700348))) (node (node (node (lf 1368199) (lf 3359011) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 98966247473176) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 193520355377184)) (node (node (lf 12013707411) (lf 3408201) (lf 12013707411) (lf 12013707411)) (node (lf 90673421238059478307651620) (lf 136354072559706) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13893198019) (lf 66527500738633)) (node (node (lf 18143619751945) (lf 3506545) (lf 18143619751945) (lf 18143619751945)) (lf 1387141674136125476) (lf 14295916739) (lf 7315529777)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 104466222497946) (lf 12765696389844703002650) (lf 141304358756543))) (node (node (node (lf 9887797121271134814212) (lf 3424553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 119858042454056) (lf 127005338427555) (lf 127005338427555)) (lf 125908377247941) (lf 13134550210374361710628)) (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 14832771277) (lf 136355080077480)) (node (node (lf 1269787) (lf 3162491) (lf 1269787) (lf 1269787)) (lf 34638307680295) (lf 119311307530437) (lf 1720498)) (node (node (lf 88521290481808) (lf 12080701492) (lf 88521290481808) (lf 88521290481808)) (lf 16980091037) (lf 999920078253801626) (lf 3260675)))) (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 17046757502) (lf 29140078338083) (lf 29140078338083)) (lf 1144019320927797406) (lf 6376054863)) (node (node (lf 1695889) (lf 3506487) (lf 1695889) (lf 1695889)) (node (lf 101716168335525) (lf 125356540198966) (lf 101716168335525) (lf 101716168335525)) (lf 127008023044291) (lf 13208364209916567371814)) (node (node (lf 30238650343447) (lf 3473761) (lf 30238650343447) (lf 30238650343447)) (lf 3288703017) (lf 14966972615) (lf 15906676941)) (node (node (lf 4093878293) (lf 3539327) (lf 4093878293) (lf 4093878293)) (lf 855784546461073558) (lf 1540282755446259734) (lf 2072701))) (node (node (node (lf 565253) (lf 3326231) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 14630920282) (lf 125906229469349) (lf 125906229469349)) (lf 5033746499) (lf 140202699612367)) (node (node (lf 1712273) (lf 3391811) (lf 1712273) (lf 1712273)) (node (lf 1417387) (lf 126458065109076) (lf 1417387) (lf 1417387)) (lf 12101532530700077006856) (lf 66527500755045)) (node (node (lf 100615985488019) (lf 3539303) (lf 100615985488019) (lf 100615985488019)) (lf 12148170915) (lf 5839167571) (lf 17114718439)) (node (node (lf 4228128799) (lf 12214902838) (lf 4228128799) (lf 4228128799)) (lf 12819341491) (lf 136903762043093) (lf 69827243663455))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 117657945423896) (lf 56628540137507) (lf 56628540137507)) (lf 55530505150531) (lf 6778806339)) (node (node (lf 14161207443) (lf 3539273) (lf 14161207443) (lf 14161207443)) (node (lf 15906218155) (lf 136354743648356) (lf 15906218155) (lf 15906218155)) (lf 1679437) (lf 8121032745)) (node (node (lf 1261025489527668744) (lf 3424627) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101716973740181) (lf 14430134419) (lf 13577299093589848621104)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 4094074925) (lf 122610379350227) (lf 140754602934462))) (node (node (node (lf 1286277) (lf 3162411) (lf 1286277) (lf 1286277)) (node (lf 8486285992611741450374) (lf 138549740404776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8412670172895966150788) (lf 130307766132901)) (node (node (lf 86321931657363) (lf 3359063) (lf 86321931657363) (lf 86321931657363)) (lf 91277957943850287122169894) (lf 15906611405) (lf 16040681643)) (node (node (lf 1270064574955225115) (lf 3277179) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1396149973036711974) (lf 121510599237829) (lf 3080313)) (node (node (lf 3422855203) (lf 1105992) (lf 3422855203) (lf 3422855203)) (lf 1564735) (lf 139103053766869) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 11275477032) (lf 55528894308389) (lf 55528894308389)) (lf 4094042145) (lf 8523603999)) (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 139650191573046) (lf 128105521160357) (lf 128105521160357)) (lf 1035945575395639430) (lf 13208364209366475784230)) (node (node (lf 47830836371475) (lf 3309923) (lf 47830836371475) (lf 47830836371475)) (lf 97318524526761) (lf 1712209) (lf 139104127590605)) (node (node (lf 12684861595) (lf 1106053) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 119311441748119) (lf 1711436586065690684))) (node (node (node (lf 1613957) (lf 3473689) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 15436226662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97322144410151951708749891) (lf 1144036915530088654)) (node (node (lf 3422724115) (lf 3227973) (lf 3422724115) (lf 3422724115)) (node (lf 1400995) (lf 119861129461846) (lf 1400995) (lf 1400995)) (lf 1486230763086635074) (lf 7047274569)) (node (node (lf 6715326495144419672198) (lf 3211631) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 6107619411) (lf 17114718383)) (node (node (lf 6375596059) (lf 14228168788) (lf 6375596059) (lf 6375596059)) (lf 12685041819) (lf 136354006221012) (lf 1720444884832075870))) (node (node (node (lf 756683911430455428) (lf 3326245) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811120685952352403462) (lf 136349643374616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55531042054213) (lf 13060754226330580041762)) (node (node (lf 1220629) (lf 3260747) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 138553901154406) (lf 12684992677) (lf 12684992677)) (lf 5436448837) (lf 136904835916005)) (node (node (lf 119309428007063) (lf 3252619) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447589) (lf 1744981) (lf 1007715)) (node (node (lf 2214846489) (lf 1187847) (lf 2214846489) (lf 2214846489)) (lf 8389107741) (lf 121510733439131) (lf 17249059068))) (node (node (node (lf 1679517) (lf 3440941) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 116560312827956) (lf 1384489) (lf 1384489)) (lf 56629748359235) (lf 129757943210148)) (node (node (lf 117108525670547) (lf 3490135) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 5436465223) (lf 15839346858)) (node (node (lf 120407060603027) (lf 3391869) (lf 120407060603027) (lf 120407060603027)) (lf 101717107957927) (lf 990910679573217428) (lf 141303956185273)) (node (node (lf 6644129827) (lf 14362402902) (lf 6644129827) (lf 6644129827)) (lf 8523341871) (lf 139103053717709) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 12215001142) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1441185969645944864) (lf 69825364451407)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 15301640264) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 40136939708425) (lf 131407143297191)) (node (node (lf 84023517438318590189256710) (lf 3457381) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1466419) (lf 663631) (lf 8523735143)) (node (node (lf 14832378013) (lf 1187973) (lf 14832378013) (lf 14832378013)) (lf 136901614280873) (lf 122609976631495) (lf 141304224522429))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 25841275035683) (lf 16912621692) (lf 25841275035683) (lf 25841275035683)) (lf 13624729795) (lf 1144036915261587614)) (node (node (lf 3422773267) (lf 3227975) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 138552827412566) (lf 7315267629) (lf 7315267629)) (lf 120410282221763) (lf 57731273269289)) (node (node (lf 7896026205551422750854) (lf 3408241) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661834789) (lf 6107586579) (lf 7449976937)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (lf 12819194011) (lf 1794139) (lf 1720444884026638398))) (node (node (node (lf 237573) (lf 3309863) (lf 237573) (lf 237573)) (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (lf 97926681115943859833552900) (lf 55531981545509)) (node (node (lf 46731190509587) (lf 3195219) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (lf 13758980293) (lf 136355080093924)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828761849185206420) (lf 1531270608053633044) (lf 811059)) (node (node (lf 2214830105) (lf 10201653272) (lf 2214830105) (lf 2214830105)) (lf 12685058221) (lf 122610245001371) (lf 3187075))) (node (node (node (lf 385041) (lf 3424565) (lf 385041) (lf 385041)) (node (lf 57727649128487) (lf 126455917625396) (lf 57727649128487) (lf 57727649128487)) (lf 47834057990211) (lf 1892455)) (node (node (lf 117110136316053) (lf 3440987) (lf 117110136316053) (lf 117110136316053)) (lf 12819226791) (lf 6375989323) (lf 7315693645)) (node (node (lf 14698111123) (lf 3506557) (lf 14698111123) (lf 14698111123)) (lf 105015642841255) (lf 1761367) (lf 140754200363192)) (node (node (lf 12013838499) (lf 15301927012) (lf 12013838499) (lf 12013838499)) (lf 11732696719070564040734) (lf 1135028616763703452) (lf 3260681))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 16912449543) (lf 1351717) (lf 1351717)) (lf 17114325151) (lf 6376087631)) (node (node (lf 9961593105864873607174) (lf 3408183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920940888539839889416) (lf 116560447045686) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 98531217821735768159698950) (lf 56631493189671)) (node (node (lf 1237015) (lf 3375457) (lf 1237015) (lf 1237015)) (lf 3288719401) (lf 13893198023) (lf 68726792429613)) (node (node (lf 4093878299) (lf 3441023) (lf 4093878299) (lf 4093878299)) (lf 855785096552530070) (lf 12617996332616565440534) (lf 8389615707))) (node (node (node (lf 73733) (lf 3211543) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 14362001425) (lf 125906229436579) (lf 125906229436579)) (lf 5033730115) (lf 122610245099727)) (node (node (lf 1187977) (lf 3506497) (lf 1187977) (lf 1187977)) (node (lf 11745468587) (lf 117661971955796) (lf 11745468587) (lf 11745468587)) (lf 99135754491495030974873608) (lf 130857387475110)) (node (node (lf 100615985504407) (lf 3424615) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 14027440272) (lf 69826438291535)) (node (node (lf 1302559) (lf 12080021509) (lf 1302559) (lf 1302559)) (lf 1116994424628740248) (lf 972895731106496662) (lf 139104060407996))) (node (node (node (lf 1630343) (lf 3391779) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 100065759117336) (lf 56628540153895) (lf 56628540153895)) (lf 46734143692867) (lf 193520355377184)) (node (node (lf 14161191059) (lf 3424585) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 138553095848026) (lf 11879686315) (lf 11879686315)) (lf 14698537163) (lf 66527500738601)) (node (node (lf 1261025489527685140) (lf 3539313) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136125460) (lf 14295916691) (lf 7047094321)) (node (node (lf 12819095707) (lf 16643981317) (lf 12819095707) (lf 12819095707)) (lf 103366039781530) (lf 12765696389844702937114) (lf 140203773386943))) (node (node (node (lf 1286289) (lf 3457321) (lf 1286289) (lf 1286289)) (node (lf 127005875298467) (lf 125355600674856) (lf 127005875298467) (lf 127005875298467)) (lf 954875284410613892) (lf 13134568224772871192612)) (node (node (lf 46732801187861) (lf 3473749) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 15906513101) (lf 16040960203)) (node (node (lf 50029859659795) (lf 3187075) (lf 50029859659795) (lf 50029859659795)) (lf 30239992635415) (lf 119311307530389) (lf 2039929)) (node (node (lf 88521156264080) (lf 12214255623) (lf 88521156264080) (lf 88521156264080)) (lf 139100905971885) (lf 990912328639266970) (lf 3326211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 10200743953) (lf 55528894275619) (lf 55528894275619)) (lf 4228358193) (lf 8523604055)) (node (node (lf 1302663) (lf 3522871) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 126456051843126) (lf 128104447402149) (lf 128104447402149)) (lf 127008023109831) (lf 108202919607636519910162470)) (node (node (lf 47830836387863) (lf 3490145) (lf 47830836387863) (lf 47830836387863)) (lf 3288703017) (lf 16040714439) (lf 15906676909)) (node (node (lf 10478020867438799962132) (lf 57349) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 101717107974313) (lf 12617996332616565440534) (lf 208915598884972))) (node (node (node (lf 1122437) (lf 3375385) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 15301640209) (lf 125906229502117) (lf 125906229502117)) (lf 5570617411) (lf 140202699612319)) (node (node (lf 1204243) (lf 3490115) (lf 1204243) (lf 1204243)) (node (lf 11745452195) (lf 136353669906516) (lf 11745452195) (lf 11745452195)) (lf 1663051) (lf 57731273498697)) (node (node (lf 118208171532435) (lf 3211625) (lf 118208171532435) (lf 118208171532435)) (lf 12148170899) (lf 6107603027) (lf 16040911055)) (node (node (lf 6375612447) (lf 589829) (lf 6375612447) (lf 6375612447)) (lf 12819341483) (lf 119311441764505) (lf 69827243663423))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 119856968712216) (lf 56628540203047) (lf 56628540203047)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 12013756563) (lf 3162443) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 5436448843) (lf 7047028777)) (node (node (lf 101715094462613) (lf 3473779) (lf 101715094462613) (lf 101715094462613)) (lf 103915996995749) (lf 14698569923) (lf 1657385143260282928)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 4094074909) (lf 122610379350219) (lf 1153061708313116862))) (node (node (node (lf 1417349) (lf 3195179) (lf 1417349) (lf 1417349)) (node (lf 8486322021408760414342) (lf 139649252048936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1026937276964839556) (lf 128108474179749)) (node (node (lf 99516071190675) (lf 3408215) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 8707854109071898132676) (lf 15973843146)) (node (node (lf 10671595675) (lf 3309947) (lf 10671595675) (lf 10671595675)) (lf 1396149973036711958) (lf 119311307415701) (lf 25233924200)) (node (node (lf 6644080675) (lf 14227767303) (lf 6644080675) (lf 6644080675)) (lf 4228309039) (lf 121510733455517) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 12080021521) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969645944864) (lf 52232909938767)) (node (node (lf 1695903) (lf 3309885) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 14227767368) (lf 128104447385737) (lf 128104447385737)) (lf 1035945575865442438) (lf 131407277777095)) (node (node (lf 47832446984211) (lf 3375461) (lf 47832446984211) (lf 47832446984211)) (lf 97318457409680) (lf 5436465229) (lf 139104127590573)) (node (node (lf 14832345243) (lf 139269) (lf 14832345243) (lf 14832345243)) (lf 136901614297257) (lf 122610110881991) (lf 208915598770236))) (node (node (node (lf 1105927) (lf 3490073) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 16643981329) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13356277955) (lf 1004422578034032798)) (node (node (lf 1812127763) (lf 3342661) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 1486237360290627659) (lf 7047274537)) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1466531) (lf 5839151171) (lf 140203773452495)) (node (node (lf 4228112407) (lf 14362001413) (lf 4228112407) (lf 4228112407)) (lf 12684976283) (lf 119311374647448) (lf 1720444884832075838))) (node (node (node (lf 237585) (lf 3162407) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 138548666662936) (lf 96218610196643) (lf 96218610196643)) (lf 55531042086981) (lf 1876069)) (node (node (lf 29138736029715) (lf 3293515) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 139653412798566) (lf 15906218149) (lf 15906218149)) (lf 7315529805) (lf 128108608659625)) (node (node (lf 119309428007061) (lf 3375481) (lf 119309428007061) (lf 119309428007061)) (lf 103915996881045) (lf 46734814781461) (lf 1007699)) (node (node (lf 2214846489) (lf 1105937) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 121510733373595) (lf 17249059064))) (node (node (node (lf 1679533) (lf 3457327) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 117659824472116) (lf 26940786663461) (lf 26940786663461)) (lf 47834058006599) (lf 127558718357668)) (node (node (lf 117110136283283) (lf 3539287) (lf 117110136283283) (lf 117110136283283)) (lf 11745452199) (lf 6376005711) (lf 15973564586)) (node (node (lf 14698127515) (lf 3416479) (lf 14698127515) (lf 14698127515)) (lf 105015777091751) (lf 972894631594852500) (lf 141303956054201)) (node (node (lf 87650737709102135901454371) (lf 14630469639) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341855) (lf 139103053717661) (lf 3178761)))) (node (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 589841) (lf 99517145063587) (lf 99517145063587)) (lf 175926021586976) (lf 69825364451359)) (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 15435874376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 57729796874311) (lf 130857454854342)) (node (node (lf 84023517546408279781031942) (lf 3506533) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691421747) (lf 5436448841) (lf 7449927759)) (node (node (lf 12684861589) (lf 10200743941) (lf 12684861589) (lf 12684861589)) (lf 136901614280857) (lf 122609976631447) (lf 139104127525053))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 17046683665) (lf 30239321546787) (lf 30239321546787)) (lf 14161600707) (lf 6376005665)) (node (node (lf 82814444134824463330082835) (lf 3260743) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 139652339056726) (lf 4094009381) (lf 4094009381)) (lf 13758980291) (lf 8121032805)) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (lf 33538661834773) (lf 102157552558725185994768402) (lf 7449976913)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 12013887643) (lf 67626341195803) (lf 14093884496544365527102))) (node (node (node (lf 368645) (lf 3326247) (lf 368645) (lf 368645)) (node (lf 127005338443943) (lf 11274879016) (lf 127005338443943) (lf 127005338443943)) (lf 117111747289283) (lf 59930162274341)) (node (node (lf 46732801122323) (lf 3342675) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 14832738507) (lf 1117020816129425576)) (node (node (lf 7969822186296669536392) (lf 3473785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846776247694688404) (lf 1531270608053633044) (lf 679987)) (node (node (lf 270365) (lf 11274616839) (lf 270365) (lf 270365)) (lf 12685058205) (lf 120410684874907) (lf 3195139))) (node (node (node (lf 647185) (lf 3473717) (lf 647185) (lf 647185)) (node (lf 26940786647049) (lf 136351522422836) (lf 26940786647049) (lf 26940786647049)) (lf 56630687883331) (lf 57731273482279)) (node (node (lf 117110136348821) (lf 3490139) (lf 117110136348821) (lf 117110136348821)) (lf 16040452263) (lf 7449731147) (lf 7315693613)) (node (node (lf 981871590655615122) (lf 3539325) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642841239) (lf 52232641470535) (lf 140754200232120)) (node (node (lf 11476983971) (lf 15435874311) (lf 11476983971) (lf 11476983971)) (lf 12819292335) (lf 1135028616763637916) (lf 3293449))))) (node (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 16912539772) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833775) (lf 8523604059)) (node (node (lf 1302673) (lf 3424567) (lf 1302673) (lf 1302673)) (node (lf 10920940892388331929608) (lf 117659958689846) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 118211393151171) (lf 61029808136231)) (node (node (lf 30238247673875) (lf 3408225) (lf 30238247673875) (lf 30238247673875)) (lf 3288719401) (lf 14966972619) (lf 13429788191944442740780)) (node (node (lf 2214830101) (lf 3473791) (lf 2214830101) (lf 2214830101)) (lf 828762948696850582) (lf 1540282755446358038) (lf 8523833435))) (node (node (node (lf 172037) (lf 3227927) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 14362484822) (lf 99517413531813) (lf 99517413531813)) (lf 5570601027) (lf 140202699612375)) (node (node (lf 1319057) (lf 3522881) (lf 1319057) (lf 1319057)) (node (lf 11611234467) (lf 119860995244116) (lf 11611234467) (lf 11611234467)) (lf 12101532526851584983048) (lf 1908841)) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (lf 12282405043) (lf 14027423888) (lf 69826438291503)) (node (node (lf 2214846491) (lf 12080685108) (lf 2214846491) (lf 2214846491)) (lf 1116994424628641944) (lf 999917878962077846) (lf 1153060608667254972))) (node (node (node (lf 1122313) (lf 3457315) (lf 1122313) (lf 1122313)) (node (lf 30239724199971) (lf 10201137176) (lf 30239724199971) (lf 30239724199971)) (lf 55530236715075) (lf 23622975520)) (node (node (lf 10403111059) (lf 3457353) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 139652607492186) (lf 11611234469) (lf 11611234469)) (lf 14698504387) (lf 57731139051561)) (node (node (lf 1261021641035644936) (lf 3359091) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1387137825643986964) (lf 14698602707) (lf 1657385143260479568)) (node (node (lf 14966579355) (lf 16644087928) (lf 14966579355) (lf 14966579355)) (lf 104465551409306) (lf 12765696388194831515674) (lf 140754603065566))) (node (node (node (lf 1417361) (lf 3506473) (lf 1417361) (lf 1417361)) (node (lf 127005875364007) (lf 126455112319016) (lf 127005875364007) (lf 127005875364007)) (lf 1026932878448541828) (lf 13134568226422339960868)) (node (node (lf 83417800140907063963435012) (lf 3490133) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468967) (lf 14832738501) (lf 16040960171)) (node (node (lf 1270031589472165906) (lf 3195259) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 34638307581975) (lf 121510330785989) (lf 25233924200)) (node (node (lf 1335331) (lf 12214919222) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 999919527894007962) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 10201735192) (lf 29140078370853) (lf 29140078370853)) (lf 4228358177) (lf 6376054815)) (node (node (lf 1433735) (lf 3178813) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 136351656640566) (lf 128105521160359) (lf 128105521160359)) (lf 963883583311200390) (lf 13208337187768711561254)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (lf 401453) (lf 16040845519) (lf 16980484301)) (node (node (lf 10805813403) (lf 1105925) (lf 10805813403) (lf 10805813403)) (lf 101717107974297) (lf 122610110882003) (lf 1711436586065690684))) (node (node (node (lf 1220741) (lf 3408153) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 15302008932) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644359235) (lf 140202699579599)) (node (node (lf 1543675923) (lf 3178821) (lf 1543675923) (lf 1543675923)) (node (lf 11745452195) (lf 138552693194836) (lf 11745452195) (lf 11745452195)) (lf 50033081294923) (lf 57731273498665)) (node (node (lf 118209782145171) (lf 3309933) (lf 118209782145171) (lf 118209782145171)) (lf 1499315) (lf 5704933443) (lf 16040911023)) (node (node (lf 2080595991) (lf 1089608) (lf 2080595991) (lf 2080595991)) (lf 12819341467) (lf 136903762043033) (lf 69827243532351))) (node (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 125354526933016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 46734412161093) (lf 6913024067)) (node (node (lf 14161240211) (lf 3195211) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 139653278580836) (lf 12685025453) (lf 12685025453)) (lf 5167996997) (lf 66527500509225)) (node (node (lf 119307817394327) (lf 3506547) (lf 119307817394327) (lf 119307817394327)) (lf 103915996995733) (lf 14698569875) (lf 1657385142991847472)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107765) (lf 122610379350171) (lf 140203706269886))) (node (node (node (lf 1679493) (lf 3309867) (lf 1679493) (lf 1679493)) (node (lf 8486322024707362447494) (lf 100067638165556) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1630279) (lf 130307497435301)) (node (node (lf 117108257235091) (lf 3424599) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 1695823) (lf 15973843114)) (node (node (lf 120407194837147) (lf 3342715) (lf 120407194837147) (lf 120407194837147)) (lf 1396146124410372118) (lf 121510330671253) (lf 25233924200)) (node (node (lf 3422871587) (lf 14228185172) (lf 3422871587) (lf 3422871587)) (lf 4228309023) (lf 139103053766861) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 12080783412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 175926021685296) (lf 69825364451415)) (node (node (lf 1695919) (lf 3277119) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 14362001480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 131407277777063)) (node (node (lf 47832447049751) (lf 3391845) (lf 47832447049751) (lf 47832447049751)) (lf 97318457376912) (lf 5436465225) (lf 1135037413527748780)) (node (node (lf 10805813397) (lf 1187845) (lf 10805813397) (lf 10805813397)) (lf 136901614297241) (lf 122610110881943) (lf 141304224653533))) (node (node (node (lf 73735) (lf 3522841) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 16644186232) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624713411) (lf 1144036915530088606)) (node (node (lf 3422740499) (lf 3162439) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 126458199326806) (lf 3288703013) (lf 3288703013)) (lf 113813212455107) (lf 66527500755017)) (node (node (lf 7896026202252887867526) (lf 3342703) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1466515) (lf 5839151123) (lf 140203773452463)) (node (node (lf 6375596055) (lf 14362386518) (lf 6375596055) (lf 6375596055)) (lf 12819259563) (lf 136354006220952) (lf 1720444884831944766))) (node (node (node (lf 368657) (lf 3211559) (lf 368657) (lf 368657)) (node (lf 100616656707747) (lf 139648178307096) (lf 100616656707747) (lf 100616656707747)) (lf 97926090784102505085681668) (lf 57731139264549)) (node (node (lf 46730922074131) (lf 3342667) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 138555109113976) (lf 15906349229) (lf 15906349229)) (lf 7315497029) (lf 136904835915945)) (node (node (lf 6789122479188201341064) (lf 3408249) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571364) (lf 186922681647172) (lf 1007667)) (node (node (lf 270367) (lf 1187975) (lf 270367) (lf 270367)) (lf 68723570810909) (lf 122610245066955) (lf 17249042680))) (node (node (node (lf 918828892453732484) (lf 3375413) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 22542605918217) (lf 119858847760436) (lf 22542605918217) (lf 22542605918217)) (lf 56630151028807) (lf 129757741613220)) (node (node (lf 99516339658901) (lf 3359067) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 7449747535) (lf 1941613)) (node (node (lf 10671579283) (lf 3441021) (lf 10671579283) (lf 10671579283)) (lf 105015777091735) (lf 990909030104334484) (lf 136904835801273)) (node (node (lf 11208532131) (lf 14630838362) (lf 11208532131) (lf 11208532131)) (lf 69823216672815) (lf 1135028616763703500) (lf 3211529)))) (node (node (node (node (lf 1597603) (lf 3227925) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 1187912) (lf 125905424130211) (lf 125905424130211)) (lf 175925887369248) (lf 69825364418639)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 16643981384) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120437257) (lf 130857454854310)) (node (node (lf 87421443301523) (lf 3539301) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 5436448841) (lf 7449927727)) (node (node (lf 14832345237) (lf 10201636888) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 122609976533143) (lf 140754468831452))) (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 17046839422) (lf 56627600613411) (lf 56627600613411)) (lf 14161633475) (lf 23623090256)) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 125358956118106) (lf 7315234853) (lf 7315234853)) (lf 14698520779) (lf 7047258185)) (node (node (lf 18143619768341) (lf 3457393) (lf 18143619768341) (lf 18143619768341)) (lf 29140480991253) (lf 14430150867) (lf 7449976881)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 104466222563498) (lf 12765696389844703002698) (lf 141304358887647))) (node (node (node (lf 368669) (lf 3375401) (lf 368669) (lf 368669)) (node (lf 127005875314855) (lf 116559507521576) (lf 127005875314855) (lf 127005875314855)) (lf 125907840311491) (lf 13134568226422340206660)) (node (node (lf 29139004497941) (lf 3375445) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 15906480331) (lf 128108541542568)) (node (node (lf 7969822190145161576584) (lf 3506553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 186922681532436) (lf 1666398938913718322)) (node (node (lf 270361) (lf 11275395112) (lf 270361) (lf 270361)) (lf 16980091061) (lf 999920078253867210) (lf 3219847))) (node (node (node (lf 385055) (lf 3506485) (lf 385055) (lf 385055)) (node (lf 10920688686960707141640) (lf 138550545711156) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630687948871) (lf 57731273252903)) (node (node (lf 6641530511650192507012) (lf 3277151) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040583343) (lf 6375989319) (lf 8389501005)) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 47834326425623) (lf 136904768684216)) (node (node (lf 12013854883) (lf 15436144742) (lf 12013854883) (lf 12013854883)) (lf 12819292319) (lf 1135028616360984732) (lf 3326217))))) (node (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 17046683655) (lf 55528088969251) (lf 55528088969251)) (lf 140200551833759) (lf 6376087583)) (node (node (lf 1433745) (lf 3473719) (lf 1433745) (lf 1433745)) (node (lf 10920940892388331913224) (lf 119858981978166) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 127007486173379) (lf 13208364209916567371846)) (node (node (lf 47830433718291) (lf 3440993) (lf 47830433718291) (lf 47830433718291)) (lf 401455) (lf 16040714443) (lf 16980484325)) (node (node (lf 4093911069) (lf 3506559) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 1540278906820018198) (lf 1702429936701104218))) (node (node (node (lf 303109) (lf 3277079) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 14630469649) (lf 125905692598437) (lf 125905692598437)) (lf 6644342851) (lf 122610245099679)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 11611234467) (lf 125358553464916) (lf 11611234467) (lf 11611234467)) (lf 12101532530700077023240) (lf 7047274597)) (node (node (lf 118209782161559) (lf 3506535) (lf 118209782161559) (lf 118209782161559)) (lf 1482931) (lf 1728595) (lf 13503584176538181550126)) (node (node (lf 2214846487) (lf 12214255621) (lf 2214846487) (lf 2214846487)) (lf 1116994424494424216) (lf 999917328870719638) (lf 2089087))) (node (node (node (lf 40134926082057) (lf 3522851) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 116558433779736) (lf 56628003266595) (lf 56628003266595)) (lf 46734412128323) (lf 6913040483)) (node (node (lf 12013723795) (lf 3490121) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 126459138850916) (lf 12684992683) (lf 12684992683)) (lf 981897982156300482) (lf 8121032777)) (node (node (lf 1261025489527685128) (lf 3391859) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136010772) (lf 14430134467) (lf 1657385143260479536)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 104576584825607806998102042) (lf 140754603065534))) (node (node (node (lf 1679505) (lf 3522857) (lf 1679505) (lf 1679505)) (node (lf 6715398561535624495238) (lf 136350717116456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1026937276495052932) (lf 130307766132933)) (node (node (lf 83418980732527781374738436) (lf 3539285) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449600047) (lf 15906480325) (lf 15906463915)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579116744491030) (lf 121510330785941) (lf 25233924200)) (node (node (lf 2617548835) (lf 589831) (lf 2617548835) (lf 2617548835)) (lf 1135011022027194524) (lf 121510733455565) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 11274616849) (lf 55528357437477) (lf 55528357437477)) (lf 4228259873) (lf 8523604047)) (node (node (lf 1695879) (lf 3195197) (lf 1695879) (lf 1695879)) (node (lf 128104447402121) (lf 138550679928886) (lf 128104447402121) (lf 128104447402121)) (lf 1035941177349128326) (lf 13208364209916567142438)) (node (node (lf 30238650327059) (lf 3539297) (lf 30238650327059) (lf 30238650327059)) (lf 401449) (lf 8781650092566125297862) (lf 16980484269)) (node (node (lf 10537361557) (lf 1089543) (lf 10537361557) (lf 10537361557)) (lf 136901614297269) (lf 119311441748167) (lf 208915598884924))) (node (node (node (lf 1351813) (lf 3424537) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 15435874321) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644392003) (lf 140202699579551)) (node (node (lf 1812111379) (lf 3195205) (lf 1812111379) (lf 1812111379)) (node (lf 1433771) (lf 139652204838996) (lf 1433771) (lf 1433771)) (lf 12175256455500821782594) (lf 8121032807)) (node (node (lf 118209782210711) (lf 3342701) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 5704933395) (lf 17114718415)) (node (node (lf 4228112411) (lf 14227767301) (lf 4228112411) (lf 4228112411)) (lf 12685041835) (lf 136903762026649) (lf 69826438225983))) (node (node (node (lf 684626317392527492) (lf 3309861) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811084653856798556166) (lf 126454038577176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 7748434236364146507923) (lf 3244363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 136354877866086) (lf 15906250925) (lf 15906250925)) (lf 7315497035) (lf 108807751456828358694338600)) (node (node (lf 119307280507017) (lf 3539315) (lf 119307280507017) (lf 119307280507017)) (lf 99517816152213) (lf 8043744303020015894674) (lf 1657384043480219696)) (node (node (lf 1318945) (lf 139271) (lf 1318945) (lf 1318945)) (lf 8389107757) (lf 121510733439179) (lf 141304359002361))) (node (node (node (lf 1417373) (lf 3391789) (lf 1417373) (lf 1417373)) (node (lf 8486322024707295297670) (lf 12080185396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47833655337027) (lf 129757943210180)) (node (node (lf 99516339626131) (lf 3473751) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 5436465227) (lf 130857723052202)) (node (node (lf 10537361555) (lf 3375485) (lf 10537361555) (lf 10537361555)) (lf 1396149973036613654) (lf 990910679573217476) (lf 141303956185305)) (node (node (lf 6644097059) (lf 14362001415) (lf 6644097059) (lf 6644097059)) (lf 8523341879) (lf 139103053766813) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3522835) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 12214255633) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 175926021685280) (lf 52232909938719)) (node (node (lf 927837191354318982) (lf 3309887) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 14630469704) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 84022336846697872777953286) (lf 3424613) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 97318323159184) (lf 5436465225) (lf 1957999)) (node (node (lf 12684894365) (lf 1089553) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 119311441649815) (lf 141304224653501))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 16912449553) (lf 1368103) (lf 1368103)) (lf 14161584323) (lf 1144036915530023070)) (node (node (lf 5570224147) (lf 3211591) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 136353804124246) (lf 4094042157) (lf 4094042157)) (lf 13893214411) (lf 66527500754985)) (node (node (lf 7896026205551489900678) (lf 3375473) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1482805) (lf 6107586627) (lf 1144045712428351662)) (node (node (lf 6375858207) (lf 14630469637) (lf 6375858207) (lf 6375858207)) (lf 12819259547) (lf 136354006204568) (lf 14093884496544365527102))) (node (node (node (lf 630801) (lf 3227943) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 98967321215016) (lf 127004935774371) (lf 127004935774371)) (lf 97926681079912863791333380) (lf 59930162520133)) (node (node (lf 29139004465171) (lf 3391821) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 139654620758136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12249124497688531386436) (lf 136904835899561)) (node (node (lf 7969714099905612644488) (lf 3424633) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571348) (lf 186922681647124) (lf 811091)) (node (node (lf 2214830105) (lf 10200743943) (lf 2214830105) (lf 2214830105)) (lf 11658900734476825231388) (lf 122610245066907) (lf 3162371))) (node (node (node (lf 253969) (lf 3391797) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 125356405981236) (lf 26940786663433) (lf 26940786663433)) (lf 56630687899719) (lf 1062977070777794724)) (node (node (lf 117108525703317) (lf 3391835) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 5302214727) (lf 8389501029)) (node (node (lf 14698143899) (lf 3473789) (lf 14698143899) (lf 14698143899)) (lf 101717107859607) (lf 990910679573102740) (lf 140754200363224)) (node (node (lf 11476967587) (lf 15301640199) (lf 11476967587) (lf 11476967587)) (lf 69823216672799) (lf 995415378645057692) (lf 3227913)))) (node (node (node (node (lf 873787397950718084) (lf 3277077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 14227767313) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 69825364418591)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 16912449608) (lf 1400875) (lf 1400875)) (lf 12101532530700077023300) (lf 127558852591782)) (node (node (lf 100615582834835) (lf 3359079) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 663629) (lf 8523735119)) (node (node (lf 14832607389) (lf 11274616837) (lf 14832607389) (lf 14832607389)) (lf 833265998702641304) (lf 999917878962176198) (lf 140754468831420))) (node (node (node (lf 1237127) (lf 3490077) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 92369177608216) (lf 30239724216359) (lf 30239724216359)) (lf 945866985711370435) (lf 23623090208)) (node (node (lf 10403094675) (lf 3375433) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 126458467762266) (lf 7315365933) (lf 7315365933)) (lf 120410416439491) (lf 7047258153)) (node (node (lf 18143619768329) (lf 3482023) (lf 18143619768329) (lf 18143619768329)) (lf 33538661720085) (lf 14698586323) (lf 7449747505)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 104466222563482) (lf 12765570287405265141786) (lf 141304358887615))) (node (node (node (lf 630829) (lf 3408169) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 117659019165736) (lf 100617059360931) (lf 100617059360931)) (lf 125908377182403) (lf 13134568226422340206628)) (node (node (lf 46731190542357) (lf 3391829) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 14027432133) (lf 136355080093864)) (node (node (lf 7969822190145161560200) (lf 3539321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 121510599237843) (lf 1728691)) (node (node (lf 88521290514576) (lf 12080021511) (lf 88521290514576) (lf 88521290514576)) (lf 16980091053) (lf 999920078253867162) (lf 3227907))) (node (node (node (lf 647199) (lf 3522869) (lf 647199) (lf 647199)) (node (lf 10920940892388331929636) (lf 139650057355316) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 98530627489893313900199942) (lf 61029808365639)) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8781505959783715651750) (lf 7449731143) (lf 8389500973)) (node (node (lf 2214830107) (lf 3383707) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 52232641372183) (lf 1153058409375531192)) (node (node (lf 12013887651) (lf 16643981319) (lf 12013887651) (lf 12013887651)) (lf 17114325175) (lf 1826911) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2471394 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa44834b3b967625f2647c6050c7d3236236868699170e3c3bd4c8999062272643c60f0c86321627a87b0990725cc43b4c8198d21ec263fc02900461a9463ec521095124564b9891498f72c5442e4c79938631de3b4814912ba31d6486883297ab2b9c38c8bd4964f2c9c4d94c73972a240a638cb730ecd31be440897f113531b63f4895698d32f4c5734c5992c620da5b9c95712b2227a593c9a703ba04ec0818029004a008c0a4882b105a20cc3f887e70fda22044be88df12ba2c9c1f48c690ed2270c5b989cb0f6a0da42ff875b18b12dce1f48369132a263401480250eb62dca635c1cb08112dce2ac89af16e618b45c64c69905e1fa444f882b0fe225f40d683e9132a263402c89930002262c20d82db02ca20e43ee880d010613b45b989cb18bb1ed428087b298b715744d74c218c4a177a593c8330fda257441787e9120e227c41687e711be21dc41587f112fa22040d68c5b164e271c0818029004a30844e583ef0f6a0da43b485ff0eb6270c62cc559171a26ba610c1ad02c2040c4ca80591326009c01280011316319c20b834707d6268c0b2832710720efc3ee83db101a020c0f185191842190c30189b6964f058462c8b2713960fbc1b48319063631144d14c5998b2272c1f787b308360b7c62e4c5b835a0d9462d89c7105e1fa444f8161082e319e1e383cd1346317e19383be98b720cc3f6895d105e1fa444f882b0fe225f402c89930002262c62f8b271396106c3da87b305b6316a0b3c08302ce2034632c9671071318e3528027004631861878286964f26544c687c70f9218bc5934c5f88360b6c62e8c591395317602c89930002262c3da87b318b71404041880d0fba20e4302816698b31f3c3b489c298af0164000816498ab1bdc3538b9098a3182c6284c53898a178a628c76917a61ed2627c58109fe1ec2626c71f0f61312e3c08c4987fe272a623c39304fa267a622c3dd077d310e1c98c41865a0e0a61fc3530ce930f60148025186130ee252899f08ee09744df4c398e5e1f1261bc95b186b2d9c3444c3388c201d2618c5290ab130be2ac89ae985b0c941c78382985721ec1418c298fd6218a613c623184b130c2f24c238e2601d2610c995131a18940e68b270f99307e3b58c1d8f1e306e4aa8c1992e625c260bc5a90ef930562d4877a96f32de44be4b9d805200945ce4c138a7a168a608c027004a0c6c1a28369181f2c5443a4c0d922a1a243f38920981718143da4c098bfe16825d3cba705052ee65dc8862980f30044404c058e2e1a72601cbf7068130063f88bff92a61da25fec4c50bc921fe3f7887e97f72fd446f4bf9868a2fde43b8bf58fce25543b44bf397a61da25f8c76b12aa25cc43b834497df0c941c5838497db1fb44724beb8ab22fa648c893f11c52f9e1a28be591ca2f8e486887c97c323045efc97311bd2f7638c84a90f662f4445f4bdb87321df25ecc3cd17152f5e5a9887a97ab1ecc5e9c95317a325fc4be4bcf8dee26ea5e6c68717972e544a94bc98cc22f1e5b8876a978b255c5e1c95912752f0631285a6977f11d43434bbd8c8e19825ddc8c5177324fc4ad4bb786620cbc00f4bb59326000c4c5808304a2203c42bc95110ad2ece4ca898d07fa0fec04b4bb18fe2254c3b54baf804e00941a24ba7974e218a5d6cba910c92eae368877697531fb44634ba78fd6256c3b54ba58e0e1e7a5d1c47d0b0214043434ba191da25644c148b992a222e25cfc5310c2611f42c04b9d8a5615625b7cb6f10ed2e6e29589ae97330c941c78384972f0c6c12183450d1a21d45cac97f123d2e4e22886609723191c32f4b8f833e17ec26d84e90de12dde26d8b76971b14f42d485a097170c6c4be89830fe21fa443a889b110a0d0c20b813d06d52e26339867109ce118a5c0c50b17012e1e39a850b012d2e1615886f29707095c36a869e97030bf404b4b7f89ba178a5bec6a70ea20c3c12182110d122dee13f891f16f325fc42e4b7789ba1e725bac75f0762177a5b9c4030802025a5b8c91516df25cc4aa4b6d822a044c5834b6b86d21a245b4c88716cf24fc4924b6581a2155a5b1c0c70ec12d86201862f0f992d7e2a1876096bb0fac0414b5b81a20d125acc3bf0396177a5abc1790bbd2d56225865c96a71fac48c4b51821a0daa5a7c753169b11442aa4b4b84860da25a4c10d01c22d1e2c28557168b2cec4744b4389d21baa5a0c3b50ec12cfe3f388df0aad2cf606d855696771fc446e4b398cea19bc36b822c966f1fc447485809633002c1098b18966b15342a5801e966717b403a4b3187c22c3a597c333066a007a596c6ed0de60b5426e807496570be41004b29846e080c1004b278e621cbc04b4b25901a200603087dd10012c8e3ec80db16431f5c0054b1f898a1bc258ec0e31637002c58cc0610fae258c3ff4b1786d2254c58ac97f11012c4e35d865e9623247c3434b0f8e1e1c3403a4b0d8dee2c2e1e6878c961312fc21f4b078492092c582c00b01061f6c4b3880c960720340414b018f162bfe3f4897495fb25144bf895295f710d43754af98a8e152400f4af784ae1a7a57ac1270b452bce12e869e95e31aec3b34aef84460cac1a7801f15db117c2b94aeb84360d62574c0f90ae52b9e357876495cb03e41ac4ae3845219ca570c6af14f12b7e3578aa895bb2b6c56486a7159d2b6e35d86af158d) (ReplayFast.packedGroup 6 0x1a94081802700460e0c1c283e9046e33644cf89ab188e0a0a13ecc11102a268c013802506360d1443a887710f21fc43f387e912fa217c44e897519d2272c3e7827d138e1df44cf8b0d0dae26ea62dc97310bd304640a89a300b2266c0138025072a0e743b889a7133e0c6c1a2887510ee1fc43f3897d10be227413e89cb07de30443d9823704861c5c34e89be84fb009c011830f04fa0d943e78c5b082933a63058ce49767270c40a89a300b2266c08189b30b5a33a45d94cc3906e271a5d9cbb3135e332c3f388c10052008c3be86a51985332e0148027004a332a41bc3cd106d2ece0148027004a008c29e8b8d0b461df423685090d4a26ac25288c10fce21dc1a28bb30636269a5d9c027004a0d1418c8bb3070533ae4bf8912906f009c012883699d301644cd85ad102a268c0818027004a0e544d3831b068a21d443c887d0fe21fa43f6897d12ea2394014802519d22e342d089af0a4e156a674c5ff19ca272c3e789c719cf0f343c74ce587de1ed2671cba10b0133864ac88ec99bf2d142c04cdd92fe23a263fc5af135e26ac61e8bdd8a422384648863c902b205402c899b07362f74606c7790ef616bc4d789ab187a237c3f38c7e97bb20545ee876f0d4a01644cd839b020626544c680270046008466d899f061e0a1c42f87e711be30f44d780f91819336e35286d70daa26ec4df89ab1072245463f4c0d80a2056a5eec05913360e6c01480230efa16bc4d789ab187a148446f87e711822414250857f0c7922362d789af187a2cec4c94861804e008c3598c60902b26cc02c899b073616b43be86a50ef6040c4ca8027004620544e587cf19b6271c4d7883311be23843f387e910be25d43c586f713761b5c630899e902b26cc02c899b073616b43be8103131a008440a89a7185a2e641f489ab17ba223240ac6a50206009c01183ef181a267c187828710ba218443287f10fd21fb44be889f118e1ed440a841a981b1a9436b86d519b226ec4df83650c8e1c64606883899ab33544df4cdb873616b407c853d171a05642b8862f0332077a66cc6a50dae1b544dd89bf10721c6448c87b30fd6261266ac8391375332640889331129223e4b3888e994311dc3434c858a7e1d8262dc3cd138d312e013802517f30c6c5fc4c3b89e63212431c02900461b1c63e4833805200942ae48158052008c2ff863b0c0a26dc2a285a708da328202cc05913860094011876912ba1fb44198cba8fcb020c3f2881480b3040c62d810d00b2269c43189a30eaa009c012802319a9218e62580250046332443188c51875312e3aa8027004a008c62589a319ab0d1466a8876989730b462589c70f9e272c61683e9004a008c0ee860b029220ac41787f10fd225f444f890719af1ee464cc41b0e7e190a620c5210c852ed648f897f117d01660818c5b021a269c02c810b176a0774014802500460524415882d10621fc43f387eb11ea237c43188c51876268c64c8c41078e271c3d0855d135e17a44db8c498a6218042e04c478052008c42e88650fe21fb44be88c70f6a15fc2524c41879a32625dac9a7176a1dcc0ee8023004a052441587f112fa31041f4899318912ed60ee8023004a052441887eb10c620bc3f48907113e20ac3f8897d134e009c66b89a319320f344e387cf065a272c30587b50c861ec41f483f10816146438c8383176a311a66bc027004630b45cc8325071e0fa411b877d082e1a941e3828306aa0a2c4cf4cd58fce20b465d4cd387d230b264acc950ab9334646f8ccf92e624125eec029004614843588bdc999b32444614ccb90ee237c1a2875b0ab131fe4608c7e99931fac4188cba998f10cc2474c5b9366040c0148025004607740a4882d105e1f9c3f488df120e331c5c68c5a998f17fc31f4cc586360d12661cc7d1355330629085ff0c8532fe1c7877c997b1f9c46f855c997707740a44cb987ba1e8a63cc28310cf1fbc4334c578e461ec257cc95910c122364df869704c62be42d14837868e059e57f878e80b3040c0128023035a07740b38cb9021a269c63c8c57106e1f6444681610eaa016c02c8027004a008c0a4882d105e1f9c3f48877113e0d144d18c2d07d2105c1e383d718ce1e044e54cb983ba00940118c7902ce26cc0ee81030ea600a40128023029220b43f388df0ab226bc5c685ff196f20bc3f48c77920e18fa5dec60f0f71059e0ee816718ee270a41cc029004e2ef20b3c1dd107204344d3810302ce0fa46168cb713452bfe57f8878996f0fa40b08c99078e32d619683be82cf20e408689a703ba06b4081816699672bfc4704cb18e3232be3238686995b191c3464cab987a26ba653c6470e32262e353868882cf00940118149105620bc41887f10fd21fac4be889f10c623144c58c3b134632640b38ca7139532a612e869c987700a4013802317320e3c11b87790d4a0a0c61d89aa994f05841e38c67865a0ffc1df4167804600940a4882b0fe225f441787e9113e059c20d49938c161ed24c5c161082e106c0b389cb0f9e271c1ff8c6682cf01644c9800113161ed43d9861d0c2a0b7c0b34ca58c5a328e39987c4994312844d54c77804a008c63b4b2784ba2fba41cc059035a00044c58b2706be046c41187dd1072059264fc63f193b1ec464dcbd1120532660138025004605241a38c831059325e17c8096992b2384649c6451923)) (q (ReplayFast.packedGroup 6 0x23943f6cd670fda250259bc5291b6a114451885550d3e23742368b369baf28745128a21011227544cc801d03fa12345c4869f145a36d45184dd580ca26640fc822c9ba723c46e8c90d1111369e6d387609b9f23ac4b989469b9b28c45108a25145a372e50e8db58a5211dc2288581168b2d142aa4da1864a1d8209bca21144a36d451a81370bfe02940518dc9141a055c0688da09b9307743b48dc78c7e324664889569b6b0224042806700c636d431c87cf0bf936d66da877a9b8b0f1c3c74cdf99be35f2630c047042231826e1c6a50da228c46e0c2431b7f0c3c1424db5826e369c5108a250a5217fc044808500ce018c31c85fd0f9e36d450a8c8b073628646deca0d1b7704340ee8db98b0a36de47487f1120618fa6daca21014a028c0318999066e36b45068157020236ce06087609b5b03846be88df0fce24146d1c1dd0c7d04de5128a210bfe0224042806700c6040c31c85fd1b5a28d43e78137142a368c5068db181c235f446f81dd0fce20b40a14dad944a040c6d5c5291b531614600cc0111d1368e50a80a50146018c4cc8da3023e0e54080815e9b47040c5108a250a520294051808513aa286409c831b017a057c1ce8a111b4622243f688f10b09368e1b6836b04860fa41f78a31147a2d1e39487c6826f0294051808513aa2d1c6d18a35191604dc1cd815e9b47040c5128529014a028c04289d50b0a23a43f888dd12a615546d1813702be0e5c6d54da39b520cac6d68a1d08a228b41ac82291b4628426d7c6a50ed536b61c58dab8ed628443668a1c9b530294051808513aa04cc09c838d02bd2d1e0818a2501a214a45a34da780ce018c2e485f69b4b33744a94da38d9a1daa6d0cbfb1af9367e3378a2c9b3b02140318d9b819a05ea6ccc10d0b09365e05280a3010a27540ab815f06ea032409c4d9580c6266406181009b271fc447485849b231f1c3cf8d8f87561bb26c6cd190dd5362e18787469b1314a42aa4d87814e028c1c98d0c9b0b1c5c3e24d8387260e126c0c3990ef135fe3058a3c9afb14a42ab4d7b978e197a57ec75d15fa1daa6bcc2630d4535de3608a1c9aeb07746204d7383ba105a3f7c7ef114935c630587b09adf14a42ab8cb30f2135b60ee8cfa9ad70e3c19283549ad314843a24d678a421d3a6b2c0a701460e4c14e4d638d521d926b0c4770d19357e05380a304ba0a526aec6891461356e13984149ab3113c32e4d57814a028c04289d501f20d640aa832b064a04e26aac6f50f45354e121868c9aa314b42978b1a9a9f0ca4195801e9a9b22044bf882a9a9727444ca809901aa037c58d4bc3978620ba6a4c5a9143a11445104d4783ae03740a14d4592ce1f6a6a1c1dd083935060ed8b25964a020a69fc46d0b0d34f608685869a770aec15a841c9a7304341b64bb5976a127a588c4770a421d1449b897f162134de18d836a9a6b07541f6841a9a670e6414e4c3181c230c2698c1dd0c851ffe3ff80609a5f18945124b019602255a696c5291a5703842ab4d298d822c86228865c8fb31f645904d2788ee1602692c76501c23486690895c9a4725e4690cbed0aad347e07083429a3b114432e8d1b97d21552613c545184d34663b0843d1a16173c3ce4d1797ae197a68ac9631195344e21a84d908d1344629f85de9a1f031c0984d0d84ba0a6a271c4e309be19ba685cb77098d342627284629a0f341452d86bf1531341636586bd14c5340e55986a71569340655086c5159933fe352802f006226b43628cfd8ce626f267dc047029133e655d85a9155d2cce2f78b3298b7316c43b4c138b56304a67bcc4b134d33d63c28ce499e7237c3f389050c7d33c612a838499df260c676cc6d0ec9336e49f88c499b31bd43374ccb864e1d82661c2370d4532ae131838498ff180431f4c7d88da1a8a431c27d0ed2256c3f588c510c626aa631c23706d1311e16f841a985f2f7c4aa4c0d91ca1d9c3f6895c97670b4403a486187de1eca13ec27d138601644cd88610eaa009c0128c0d176630444d1834510ee1f9c3bd885f073a318c4cf4c1187361dea606c7550ea600a401380251232268c1a2887d0fda1ddc4728c2e92330e6c3bc4861938609f43aa87510052009c0128c0d0d4a24644d1834510ee218443d4919938609f43a88c0d12321dc43b7875300b2266c0818995131a00a401280210ab226bc07c815b19b6014248cc6a50052009c46f88e310c31f9c3f5885f123219844dd86d10dae26fc430899e981b30346084c2f8b5e30ba608c9c30efa09f43a98029004a01644cd89c30b5e26bc2ac88df0fce23042d689b31356008c63f85210afe1282606c9c304fa1d5402c899b004e0094011839b073a268c4cf834510ee1f9c42f830f050e1b2c4d54bb38d4a00a401185af0b5a26bc4d589b3176630f2446c78b106f2f444b748158b5a1df213ec9c304fa01644cd8815134620dc4d9888d18192ece46f87e7118231f2446c027004a0e541ce89a7133e0c6c1a2887710fa1f9c3f6885f11ca318c3bb85af195520de02c899b0b5a1dec02c899b0b5a20544d18027004a0e541ce89a7133e0c6c1a288770fce217c631877684fb270c5d98815134601644cd8027004a09f42d789af135630f4665883711ca1f9c4e387ed120a1f3c43e89cb068e1484446860b081a190a13ec27d134e304440a89a30efa330c3e789cb065a) (q (ReplayFast.packedGroup 6 0x14fc51c813713aa019c03289991d0a0ef418c8b2f064e39a450a86f50e2a0f3422f879312ea1fa443c83430682034410185730ede19ca742c9d513321b943b08e69165d39ae11483a48fcf1fac3f383bf1cd636743b04e6b8ba21d82646cc1b0f251f9e51a8327142a0cb450c8335066627544cc8b2f0ebe0c6409b87cd0e2e1fac0448087010a019c0318c8d0f2a39ac2fb817b07821ba43948a3104de2b9c4a9895512ae1fc43f387e9123e21dc4838e8508be10fc33a8203068a034450e84930ae614842d58e0f9c1e1912742ca3514621abc05380a300ca266451682330c8e1a241218e7b942239d636c82969cd727544cc8b2f026e39a63af84c5163e0eec2f24c8d93aa2664597875f0e2e04dc033806500c628e42fe85fb0e52131451885e50d5e2b9c1dd895312aa2c7c3f887e70dea1c5448f897108be1e2c21f875119191fae03280630f321fac19383e69c3b0ac41e24dbd8dee19723f5c79900ce018c2fe8c850bf504de04289d50bfe04dc70e8e691cea28d43f58a191b7a0e3c1928e551cd61f046168df10266241407987e706ae25c473d4e6b8fd628646de83251cea28d409b8c8b0abe1d826dec7eb143239a4735806700ca018c1f38c670b9a17ea3f5c1371cea28d47358e691c3a28942ff8089010a1fac3e087bd0c66172c2e68dbc9cfb08445084dbd947236f46f88903120a1fc43f388e912e239545068d990ea61e3c1e38c5e9cab0294051839b0b5e394a6deca39142a0f347428e050f251fae70e8a251cea28d409b8e6b147217fc04480850fd61ddc2d78dbd141a18cc3a9875b021a07742e6863f120624143f887e7110225c41b5878f07d239523f5c5ff026e38745128e6b147239d451a87eb142a0c9c7438e7d190a28a273ec5310f0639f43c586f714593a1e2ff8e8592e21f9c4828df09d07148450e4e7f8a4e1d823f5c6a5079a0c6c73f8a11061e1fac1a0887510ee21e43f887e70fd223a442f889d12ea09fc20a878f06ca3a063a985849cff1a944e8899501321b5c36a8a2d1462287437b84770c8e1e4c4b787f111d2247c2c085890d1a1a1c299871b16d91fae3528211145a28743688a31048611dc73f858111d223bc3f887eb12de24943c787510d1939fe3a987570f1e397c3464e7d9b7a1ddc60886d7141a28745088d99008e23cc4338dc29b7b16bc6de4e7b878e04dc7358a390f1e1e4c3c186f51452172c6428e79875e1bc273bc1030b0939d62ff8dfc9ce70ffc3e34e7199ba240a737c75506d12fd65fa89709cdb1f9c4b8878a9cd7387409b8089010a17a43194e699c3a022404286389ccf1c643d84e6595e2398e37b8b009aa7191c6a94e61879a394272fcb9512dd395e3ac86889c7702144ea814b017a04c2716c97b10fe0d0270ece3b1c3a38b42ff8089010a18dc2e68e569cbb25f472dc97f126d395e72b8a389cb31cdc3754e57943228f43c08087010a1024672897d0fe225bc3c78e55878e0f3462f8a149ca703e40af4e51906e1e3a727c769146939363c58e4b906e1ec2722cb010ecd38ee70e8e2d147238ec51a8a3d026e1e0429e8e4512e21f9c4aa8e49943a391e36387669c8b339c3b08e43864a2852720c719190138fe67787b09c77387471681370b5238ec71ec7d10ef538ee70e8a3d1c5a28e43c085ff011202140328063071e0f9c50a83cd0f1e25bc3f8897d0f6a0fa419686370b9a0efa71cc1dd079a38de31f878f1c6b30644824e338fa21dda718c0a50146049c717c39502b938b609b8089010a17a431b4e2b8daa284270ec06300ce18942fd81370bfe38746fe8a349c53007c713c32f0ec1389639d863c9c3b14f404489d500c626643e785a90ef61ddc70e8a11073a1b5c1cc83930daa38942d18cc7091e15cc00d80fc9c4b02144ea8067133204c400d80bd08ca15ca711c31b068138860b085c09c3f1bd43cf4e1d8b5217fc70e4e0d81a2383270eca1d0a421f3c3bb86a5061e364449e87eb121218f23f6c7ed1215386e1f48e190e8d36463e7874f0e9a1bd438b8d909c331c5c3e34e1781e60d6a70ac1271825384e206863e9c230e8407c83a49c1f07745064e0d888215ca6fbc211172133ae6758880826f019c03181371bee18942fb4e0b8b5a3042704c7b9196b0fa41f78cb5143137de09b87dd00ce018c2fb85450b9637dc703ce031431381637a86ea9c070cb43b04df7947a28842ff8089010e37dc3a98dfd146a28746f589050fce237c2aa844108a228b4383866f0dd6380636887369bff1bd432e4dfd943a37ee3638df99bd6324664887649bef28746f58df596ba240a6f9c97d0fe2240c6f8cdeb143937be07083449bdb090c3444deb8a4218f26f4c3951419379e3c2831b048637961f78ce51bc70da46f0c983110b25644424ddf930637764ac89229bb708441a08bd71725372e4c38bed0aa9369e5fd85569a4334843b54b5d8fe225f4672480d81a2156a3eec06700c617f209bc089010a18e40338063026e17f23edc00b0fb61f744068b5c826f021404486330b9604dc2ff8da70b6228843e78b370f9e1de451285291bb628b46ee87291b9628c26eec7c7076a1bca6edca250da228c450e8dd988ee14842c08dd791d21fc4481863c966f28845128529010e27543ba85b312320e541ce8a1d142237546eb8267166e28b4339867108821bd42aa830f0d96) (ReplayFast.packedGroup 6 0x2874290849f08a228b43838e689df32754044848e9def37e41bd4ef58c8a1cfc20d4ef3976e1d825ddcbbb093d2ede4cc89d5176d3bc600d84890262169a777c5450ec1390e1e683429c531d4c6734b218c8e1bdc590486186f621846fcc5451c052d6e38b874490c32d6c51c8df906f604dc714886114621d942a2859f091225544a9897312fe25c44408e429d3f11442ae4e43820628644cc89d51c8628f43c0878f078e3a2c50a831b06d62cbc1f483bd1bfa0ac4090801e9d1726644ea8d4f0ec1390e39487cd07d23a2a430cb5b147237e41bd8545026e167c4308a3d0ece390c38b8e898fd61f12721c46d0cf225544ad8973127e25c449286870ea21e2c37a8e429c93343c3b04e438a8a2754044848f1cd21d82430ca190f021c643b2895712b2260c4304e2986f6151409b85a096b70dec2a281370b422d6c51e813706f615142f48a211bf21d944ad893f124a25544b988df133227547248127025a167c506846d1c8628c42448e289c871c6434387570aae1d840708e429cfb0dac3aa87b29c932d6c51e8df90eca254c4bf88811432040c1bd85451d160fbc50c4dfd810a27540988d0f196b03141df4b5b826e0dec2a28df90eca255c4ac890712a625fc44085a1020621dc0938a191d120dac1f487e78fce1f2243bce9f14191fc674186448abf0fa420d437b80c6019c2fb8a29196a28d472481370abe2d6c5168cb5146a1aec05380a313322754033853d0b3e16841bd8a31091211942b9876d01a202f44aa801f12e61d8443b831903fa0cbc19481f91c76285414a8e7d06890dee09b855f14522d6c5168cb5146a37f451e853d0b3e11b42d086bb0c8e2b9c4ad893f124a1a1c38b87cd0fe20dec3b04dfd8c0a37f2776c7851c7d3bae23b8ee58b021a1c76ccb6711dd2ec65d8891e9be32f4c3d84d1999de1ed265acee516b6157c09b8df1196a28f43e287290e2e3b6437a8d189db31ddc3bd86a5143a1b74290839d0e8a283449e81dd127e24243224cb59dca37c45ad855f145218143c28cb5078e3b6450c83ef19ca25f44bf889b0ef63ba620b841503ba0c3c506839d14213b663bd83950726283450881dd061e1074452c8a5114e243c31f4cb5945218143c28a2d0f3e1bd476c83ef196a28646ce8e029db33b6451886a70e321ed44c2893f127a3a0c3a24ed98eee1a9436a8a1d14220c3c6b38937127a25fc49f897d1142264c672841b144a28640ee8e31141937c67728b5b145a157c514813700c6266403387990f2a1f3c51e87850c0a37c4512853d171a3b64774859f08da3bac518848908ca15cc05e814b1c760e3c07e4eeb8d4e32c46ef87b49be33b9451487cf147a18143cc8df10a6218143c28905121625cc48688f7130e17044c9816119693ba629e8ed90b3e1df4352846d145218143c2808900ce1ed44c18959124632c451884890d263b9e26386ea9dcb018c03385fa9dc71c5c3754ee184ae1a725adc06300ce2d6c2fd4edf92aa3b764b9897119cd3b5e4ac89570ed13a8e368869c9d2b11b46714df98d8e28725adca1d1d4628d45ad855f145204dc03180671dae17dc6fc853d0f9a168474a8a0d024e1fc276bcea30fa63b5a76cc3e91db13b6e244859e9db3021403183ef14320cb41df817b1b3a03142d04ed79d4628d45ad8a29026e28743e28a3d0c0a37ea751cb5b1d453b563a68ed3927e24f2768c441143a1ac4767c4771d9b148424f4ea380ca266404480670e0e1bac263801d086a10f46658b3896b704dc043806313322754044806716b628d43838d190e6e1b4433785f708be15947514d1981121f3c3cf87c907560ea468c86f096b71c1c5ad4ecb8d8e3032764cc2f0aa92d6e2af806700c604dc2fb8b5b146228a4764866f0d2628747608df89d93157c0338063026e17dc5ad8a31145226644ea845f0aca28743b08df90b3e168434980c70ce207e400f4df98d8e28943008df896b7018c03385f7011219e4357855f145204dc4ea8a1d16b6331c2b2859f144a3b1e29886011bb13b16738858096b728743b1866f0cea1b7c1018229142a1d946fd89550c0225cc51288770a7a1d842b9831916b53b0e35a8a1c9d8314f42cf4be384521b4c33948e591ca2f8c1a14ebf8d821144606cc0d0aa93af623b86a7195d3aee38c84771d73338c3d84eb7821a36641f78dd306d53ad61ee8ba48a9f006400e854e9d670f1c3cf4eb18da619ba757c3650d1d3ab63ac83689d570dac5b68368901f203c0414ea988ee161a5e6cbcd0ec93a9e068810302a9232e4b188cb09613a1639487c48abf28a403180670bee3a142af4ea5920e37aa742c5af146a16ac724ce851449126e2c0876d093618f22afc55f141a392451a85a9143a289430085310a4218f4483895911da36647034ea3965e1d82750c3ff143139265068e4912ae25644838e9f943a3a762908e9b83ba191274cc6011b453a5e64d863e9d2b1b1c749c76d12ae1484649c1dd192532460ee8c910c7d3a4618d8e8f980e0daa746c6451b2f243448547f194320fa409b876912a61fc44408d971d0a28942d081031d170dac744c3190ec13a1e04289d501f203cc0984e858c0237f26cbc5670a7a365c5128a0d0c0237223f5c06700c617ec3f3813713aa019c03189990bfa14fc3f4c761165e0edc5fe47e7826e019c03187eb0fce1f3c3e685fb0bfa)))) (q (q (ReplayFast.packedGroup 6 0x1f9c518871906f623143058e090ba61baa4bec8c5199e25f44bf89031df1333e46287e7146204fc51e8089010e1cdc30587190f720fbc50c832d1b1a28f43f3837b027e231430585e90af21c1c6e64b378f9e1f12597c7811ae12bbe3c0878a918f1a9c518413f8fce28c409b813f0e3237f459a47eb8dea1f76187874e827f23143f387dd199e2cdc1bd853f146226644ea8a1d0a4211dc09f8a2d0fd6247c4bf8937117e1d1476886f515de19ba3f5c7e71462231450e8477027e28b451c87dd06f6333c59b853f1332275434387510fd625cc4b8878b118e35fc37a8aef8dae1d8433a8aef1ba91fae4758b2e827f28e43f38a310c8e2cdc3438f07124228f44b989710fd604fa59bca310d622872597c90513a202940518099132a1a3c34387570c9a28742908deb166e161c3048a0d02062db4597815c9b3f11dc50e47e98d4e197209fc8c50fce28c451c87dd06f6333c09b8b350fd204fc463c78f1da2287446388c30a421ac448689591282241c3a684110c891fa651c837b0fba14fc09b899913aa1e0451e87e90f9104fe6cf8e890d4a14fc3c586f50dee28b436b8a1d0cea284423b813f0d1e090c50c8c8b1ded04fe290813f141a395477bcdd50ec13a2635287570f161bdc51686d7143a284429084770d0e247c4bf89371ba30c3c3a64ccf94721f7446287e7146204dc2b485af141a287429084770d62333c3a987571ba22cd4343891f12fe240c74d4dd18d62029c05187730ede367c4ba89591186248c253868d008e08dc6e84d9f8f161bd437b8d9e999f1f9c51887dd143a1ac4462847706f614842d78a0d0ad228e429f8137166e25cc4b8813f199e1dbc6bf86870e3237f63f58a3c9aff1d44323878b19b228b2667c6b108ee2cd46678686827f247c492897f127e240c45f88ef027d333e3a88647145a1e2c37a86750cde1b5c3b083271ba92cde46088eb120a04fe2538587027e191259ac7170e321f1451e490b865a0e223f3c37b12161f9c3af899913aa2cd42e785d105621bc43cd83c28fcf0dec48585e91bfa3c2c4628579026e1d8466784c50bca39a41db87950fce1ddc3bc8d7f166d333e5168a210a5215e44ea8089143a1234228869b0aaa1ca446f8ccf1ded353e4cc89d51a9d242e6fe8f0b06f6231409b806300ce28e42fe853f0ec23a242bc899913aa022450e848d0d361ca44858a3c9d13019403387151cd137f6785837b118a26644ea8e89147217a43838a210cde19c429484410aaa237c4b989051bfa1ca477ccef7143937f634e8dfd1df13a261bd88c5026e018c4cc89d500ce1e242fe853f143a242c51e87291d11242e3c0860b1bd624144858973121a25c44c3878b1dfa1ec2470c95911c2155278ac6f708a21e2c789ccb30aa93c464ac88e09e1f0eec3b04f0b8da228b47858a390dee01940338715143a1a941bd80631332275429085fd0a7e3be438b87290e8a28f449c8f0d8f0239b2785ca1d0da228b4462837b026e17a4510852908a2155446f8973120a3bdc3e78e849def28f4779c60b1bd539265f4865c9bfb07d459a4dd18536284248bc959122d2cbe1ca8a18918b0dec09b808513aa28942a28ef7146a23142d68b2f0b4e1d841968d0e965f0dec5128545026e021c4cc89d501121d846e885e5076e0eec59787e709121cdc3794dd186f628942a287611332275421c8b2e918b3bdc51a8e4906f628942a28137133227542cf88c50f9e1f243b083b71bfa2cba462c37b144a151470188c4905f256441748c5947a04dc1bd8a251dee28d472485450b3e16842f480a50146021c04280631332275450c840907de37443cc8795118a3bcc3b04c9399262612779c0c71a1e057c19381009bfb10e42f248c59432040c2a280871332275404487711bfa0dac46287371df123162368a211332019c2448a1d08c6148446286bd1b3d37f650c831b142a0e6c6fe48c5910e24fc462849f08a2367a6e8ca19026e0dec51285451dee28d472485e9144216842cf846d07de040c3bd87770d4a3bcc3688a1d0ec228b429084510632127c1b58dd1118d3bce3528a1908da040c04289d514623bcc098839b073a2854508831b04860dac443893f124a1c643474ef393aa022400d848e972f08445cb4e499c923bdc51a8a2500c6019c2d485fc9c933bcc51c8e49142a3c2c1bd8a19026e28942a285a10206167c4cc89d5165e10e42f283b70fce28f43c08f0987de3c22785c37b1dde2892724c37b0fba3bdc51a8137144a15142d08ef3010a275472a8e489e130c6c77d8ce69e031d6c2ab4ef3944a3bdc51a837b0a8a04dc031899900ce17f42d48b8d0b3e38c40968f0101fa15cc2198ef29e030dec7808a249e0f1e0437b8cb11cbe1e2a782c4a712ea3c0e4ac88c29e0315146d04eff830e18fa77ec6f50e2e3be277dc975110a0daa445c8a711153be63b086eb098a2cba77bc8611449324e5b38686910311b408185a690c322044308a1d0a421b1c2d58a0d0eca324c4ab488186f6151477c8761026e0dec2a285a702063bdc50c8319143a1b1c3b2895312fe22041b583e90fce0fbc51e47e7826e1f9a77cc37b0fba28842a2899900ce11b477c848908c6287436385210eca256c3b0893f118a127c2288a2d1d161c1c33786750da6375277cc46d06f61f745108545026e28c43578ae712b624fc46287611df2) (ReplayFast.packedGroup 6 0x2ea41ac8a7106920fe486883e831724340c548d9921a23ea46bc90d11e10ba649f82e883e724fc0f9478792d21e1a455c9650f0d22a64b0878690e725b43c3487192d61e1a3aec94f0eb921be4a6875c908f25243ae4845928a1d72421c94b0eb9194648886508a77236429d484191b614ea26bc8d709ad10c64548430907f22ac21842e990e60ba2160c86f0581205e43882c083e721140f94813908607ca408c84703e5202642081f2831720fc0c540bb902e02ea041c81301052016408808280c320240304803900601823f1c80500c1002e3f1800a8fc31f8400547df8fbe002a6edc6c51bb534763558d1c96db00dc5b64b0780722c1a590c6b116413bc600b8ef08faf009c3eb4bcb8c8e2f2a78ec0431e393c961978f24988b0c9c6224df78d5a37da5c3c043170d046601b811881cf00940734219804e086210ac0270429085e0138216823700dc08d4117806e045a127c039049d093601c824c84a300e4128447f807611fa241c03b0905120601d848088af00a422b44558052115222cc02908b1012e011804a8093008c024404d80460132072c02501c93efe3c08b0a9eb31e043d94e31858a3d62161c0a70585361e2d68e30998f010c6634d0980623422687c6d51b0d148e01f8d0e815302a4291449580861252246c0430919124602184908927010c249448f8086123a233c03108cd014601e80508a4b02a429240fd805a03f207fc02d01fd04060168100862b029c18a4317814e0c5a0f0c0a503c1078e05281e2809f00f40274b8180862e02098c03f026104ce01f8132826b00fc09a426d808209b2133c04104cd04e601f813888c700c42314313814e0c4a11ac02f0469077e05281de84d70104135426f808209ba134c04104d111a6018846888cb00c4232446b806211aa119c02f046508be017822e846300bc118422d805e08b2689c0311a253ef636b877c9a7f0dbc1b582370eb634fc35047d78c8e1934327800b042e1f5c4b188489f771d6419082150cbd0b0e16183129f730cb47944fb78e1219c27dac19f0bfa3ece03983e69f63130c2ee4faf89861bc27d6c48b0d453eae72e87b29f53130c3754fa789861cac3754fa58986143a7d1c5450b3d3e86219869e9f273e4c3b44f9f846e11b434f4f9d92be1da27cdc6e70bc521e64ac88789f3318545524f97844e19c27cac7090dd613643374f9392e225527c8c193077d3e3e0e283be9f1b14c45514f8b81a6050a7c4cb0f0f3d3e1e15483bc9017202c0414f85896e1baa7c1c47712ad3e0615e83409eff0f543c74f7d85ce0b941b44f7b87ee3de630887b49eef03741ea83429eeb35543a7480780c223fc4034f738c2a3dc629885809edf1d5c32e493d927a24fc4844f6d863604341b68dd30b113dae11b8f6982060db27b3c7810f193d963238aa6999333240414f638fea35166a2800a85ff0abc17f48b192a222c27b0c2dd05b60da27afc2af07793d761e383bc9eb71d6c6cc48af92ce22ba7acc1f704653d5e0fe81fb07793d5638b846d0d353d4e3c1878a981f303c1b64f51821a291a4b8c97312e21e327a7c7290f993d3638b87cc91d323a43b24f4b85e60f127a4c2490c9e1a22776c6051dd93d1e15883bc9e8b080c1a04cb5866a32d27a1c5ff0b3d3d0631287cc9e7f073c321495792ae1a1a79ec6d70ef13cee37b8f369cb71d1448fce5b123d3ce6260843e9d0314c455249578eae161a474c95312fe23a44ab895913063a043d84f378e8e1e3479acc1912713cce1e283bd03222cb2798c08310161fca797c6f50e9d3cb638386ec9e571bd437648b592c622d2794c25d0701248e4ac89230d113c9e35f8d8a9e4b098c1c44f23838e072c5c64f218d6a11dc3b28da50b113bfe4ba89071dfe1e3a78fc61f0f69324e3aa875919261eca737c68f124b248c4928959127e260c4438e6f0f65366e1968761077a0f0c1fe8d9a9e3b0ff45c04c038eaa300a78dcb6f06813c662f985f100e93c5e3028dc89e1718243218f0789e216025e5c6a90ece2f2c3464efd86b20d540cd80fe97132e2477cc0310ce534763238d1c928f251c3ae4ef788a22a5a5b5c24316d5325e0208c9692170ffc4854ee9805a00c42b94b4d8a562d32768c5450bbd3a2629e85a90ae1398e203862f0f9138261088dcf1bed37f650080969be7071c2d3480b92c6202a6e7cbd7068137363ae8dcf0b01364601680310ae935c65188d71147a230c6c6c13f026e1ca46bfc7d50f8935c64618a390f0204fc51a8a2d199e398c3b24ccf9aee28d2461c13f146a28b46bb88c506f617a45108529027e230c51a4be1841a0f2418e8340966b020c08b88111266209a4bec55517d21982461c8c3181923b61ff838891bf3b642c047e78d4e114424f8be10aa904fe09f897d0f9e0dec09b87c907d223142f48a210a521f9c490892312e6256446f8ccf145a1554461c45114391f9e1bd813f12fa1f3c09b87c907d21f9c5188b35118a17a451085291ae2256447688c31b3e16026b8cccf145a191c3538d9f0d0d333e49d889f0f9e1c1c3cf83c71dd21de435286d7143a2844290830f1b21230e09b88c50fce28c409f837b0bd228844be87cf166a182450e88ed11861f3c3e4852913a202644ca852108ee1ac424f85870d1e110c5b68ea092fb23143f3813f010e022451e87370c1625f43cc87951be6)) (q (ReplayFast.packedGroup 6 0x4346383879ca19f03846b98c89068543362948584a197076c31f50c981c60d0a863c01700260102862c047050941d6339866f03ea41d2861c70b0ce9430602384a8a17f1c1c56650bd8df2147c3a250958422191c6fb8725212942ee1088664a173261c6cb90b79bd629ba85ac64d2167193c58250b1878e2e92857c441215b080c855c7070ce942a61a285538eae154c33050a799b620c2852cef70ab9428e5eb8344a14311444704be781c22f9c6954dd18a42374284fcdeb152d4276296852f0fb1426e6f58a92a1330f1c3cf86f51acd425e29c87dea12b198458184d51001424e2f98b0ea1231084241508f8b521dda846ca2f13f62c92845c2111c1942263668a98a10f07740a34e0d922a320c3308e0d0689421629e85ab2107049c2d050818a6e23c283fc241047a2c1283ec5ab0add41ee28d863ca0f3072431b50778ce619bc83ac2d3045941ce0938382a0e308341a0506f850e0a140f38250a0db22d4456506b861e350a833c70720ce3c643ce50698a4226147698dd0a0cf1c4c3cf82d1058e19d437686f108be141c685504b8a42412a80ec5291306261c7888ce1203a211a832ccd10aa9418e6cb863ca0c31e743cf8b7720b1327638c8c9d1bd5417e220905d840619ca82dc7070f3a1e7c33784e520b3067c2fb50578fc2209a82ac01d03ea2e22829cba10f61414675d8a9ea09f33744818deaa09b368c520504b8da22a6a824c81d1075411e23b8a96a08b23c44c087b0a087206407350418a16123281fc6d10d3540f61878d66a07703dc2bb50398a82117c21f5037860a1d3281ac13d0c7d40ce07387e1103d40c626584b0a05f16bc816c3950ef540ae0818382a053039c1a15027861e1052812c81d1005408e29084a6a043028404e864291a320f446884b0a03f2acc3008abc945328a400b8013002a23ea80ecd970b02400c31e501b908a2ffa80cc457001622ca80bc457202b232c4565003885a13c42ab855501b6125c2689002a027191c3948abea0231144537500f8ed22b02806c98313023c44670884711b62e742c085bd09ee3fea805c7df107540260d380b302fe0592803c44b090140161ca87789ffb191c3258ffca007115c45688b50fb2193c2405001904a203a7ffc8f113013fee32586490c8e00ec2aa8d7d08a2036c7fd4ffd807613dc7fdc4811ff3002c45e4ff788a615527fac4b10fbe233a61ac24318693fce53a860114e53fc6552860115453fbe3948ab49fdb23342584feb8a6216127f3cfe71fd318143058ab09fcf2aec3008ac485470a8c3774fe58c5a18bc00b4fe385623cca7f0c51f0a322c927efc10d0b113f760e2817a9fb7011c1434fd988c219d27ebc2f705f608027eac2610d453f4e2848505087d3f46021803f0b453f3e3ee8a3e9df300bc77c4fcd8a42011c2534d53959a29ac5698d5315213f2e318850d0c6e02440e487370d26168a7e4c50d0e6e024431c4635805e00b41ac46318c6a024c3184fc7811e022c31c4fc58a821d827e1c1c902653f063a987550b0a3eee6e9836c9de3072409c4ee78d7e1b245644e3186521d82704c35706ba0ca4117405181460142658ca4b021a2a1a504c01d03fe131c3794a058ae606742b74a0186562d7a4fec12d070527e621a845b13d1276600c832b13b127d6370869c93e300bc016835c93db010c02086a28afb191c12188f10d1a15f41b649e98dd625fc38a497383ee25ca4f2c6c90ecd2786520839514d927763538a6493b303cc4eac35906ae0b4411749d38ffe069c40549c988ca15ba4dcc2110681264629f845f131b131421f497f8dd60b243794973858a08b24b6cc6f082925ae57d84611dcd25a612182851b32012a4b3c20f17212596320893d0e9d258e18d8fba92c31ab470449598a8e3bc24a8c6a71961007e4da801e929f26c44a7494d935225324a5c9c9129525264e28948928f27344a34945935a251249fc9a5127d24ce4ce893292232704488490d937a243247fc9a111fd23ee4dc88fa812f266404b48f7933223da47ac99711e900f6015803c8067263c019489980422262175c02f1c610b0e17582c280a300ac028404f8056013a025c09b0095012604d8048809b026c026404b806a012a024c0350091013601a804c812f264404b4017802e025a00ac015012d004e0098096803f27c400f494f93da007a4a6c9e5003d252e502801e9293280400f49479412007a4a2c9e9003d24fe4f0801e9267276400f491193fa007a486c9f9003d23fe4ee801e91f727d400f48f793aa007a47ac9d3003d0236046801e8117022c00f40438086007a020c041003d00f601e801e806700cc00f4899931a007a047c08f003d00fe01f801e80c32264030400b9132002a428c89910a120a644c882890b7226442d47fd91321ff2041c8ff0105234e47f88d28ff723fc3fd4805926620123f1c9330fc51f8649987e091a324cc46848bb926622ea3fcc9330ff11f7e4a887de909b2544426482592a2209240ec95110391fde4a887f69157259c455453b92ce14ea466c967119921ae4b3886a9097259c425481b92ce206a454c963115121a64b1886890a7258c429482192c62082423c959108d23c64b9894689af25cc26b443192e610c2160c9730581204e4b9881291b725cc47b484592fe2112404c97f1011229e4bf88f49023229c40840bb914e) (q (ReplayFast.packedGroup 6 0xe7477c89ad11fe26f41088cff08a20d045eb8664a5331f3c3d085ff07521f2294bc8350286038494ac32713494a4e39887c6a5231d7c2d48ee8a51f06f43e4528d837e077a945c1df02a94a2638183cf0f254a1e385870900e94a16121864d06da044c3ef528381f20d5a940c3c706b549fe2c38ed99db21a3293ec243021a11dc35c80471a7a23bc4798c29106a222c1428147081e0dba93dc47b08fa2c1293cc3e307ca01d25d9c79f0f3a19c40cf8bb2a4ef0fa41df52758a5634aa939c1730bc549c63048fdea4df0efc16383c4a4db0c6c935c3cd12c149a63a29267978a1d9a932c2290ce1498e18786c90e9949861e6821124ad497e3b080c10666010a77dc3ef06363bec7df525d922a24e292dc3d103ae107292cc36b24660fb44055257922e21e432f92558eb20d02929c3ff077949462668454a403480432e524f84521c2c384835506b2066c03a524d8c960c744234b1984162c62925c3d30e061e32924c64b063a23c291fc7810dee191c353871924961ecc91f86871242377460c893b0f1a102c3a3523f8f021bdc924923ea48f0e3c1c052458076491a91fc7810e32492c3d884fd248a00ec3d9923f036e1a9c32386f723f61f9445e924309fa1084305847ea4971e0437b888ca48b49143c086f7249339b449c5247900248da922c7190d4e191c3c086f70e8a125c921c65d24832d4c4bb878aa47f1c6435386f705c60b74653891f0e8d48f61a18be50aad48ee31687330f9948e60e08130a46f13f491ac1b7160548ce1b582e306d948c6299846f0b0d48be12e839305313dde7bf87551eed48b6069831f068530ce2b88573033e30ca915c6c30ecd48a600a8017007d489e30c8c56a44b00b40188576a447168c2848cc6a443142c663521f8142026c2548a1aa43b1854559521b8a5617025b7cb6f06853ae638f84731d71486635d8a62a42f03840a25131804a008c13e8baf2262266a90ac83511e5484e37b874ea4231bdc3a2520f92de229c2de520d88661192905c4392413140c24652079bba33848f2520597ca1562901c47715252036220880ca4032d4c42151ff9da61d128fec211050547ee050809f0e9947e639087b298471c4461151f7a1da084451551f588da14748f9c44d093d47c649c8744a3df00bc01890aaa3db254455451eb807600dc2c351e98fe6012a591cb230ffd479e22986f92175479623b91e38d0e1d5c2c051e18dfa1e2a8efc4591162200a8eec6ff0f19476e6708f11219a04f46be51d9888236228ebc2df05ca0a128eac6d10ce1474e0ee841aa3a314bc0568da6a39f146c32251cd8df61d1a8e5c64f047a1a228e4c43509b211928e3c477093d471637c86fb23871fdc40151c1883a1fbc487519ba336127a8dfc63d237b06ac32251bb8a3e13543a250db8406436a8dcc52b0aa945160689144a36f11bc8d151b5815a04628d9c64715a546c62d58570a35f0b7414251ad8a7e17a42b851ab90f20d0a8d4c6fd0e89469e03a84d90bc52bfe57f8342a34b14f429f8fe6a34714cc2c051a19c6a18f28cfc0a11fc146762c4919b99ba22fa8ccc6d10ef9465e3808703100146560ad815d032a077a8c9c5290b01464629087190e8938be09385ad1c5d10b62168480a31f1b44882518d8a4243028c5c46d087d45d68ba85dca313207407351878cea46164b986f0a307147c31e51818a9a45fe1988760a2f714848bd517d91b6171a8bdc6cb218131f611b8c7ca2f3011c2525177a2e2178a8bac1c50bc545ce34d8ac6a2e3063c05f80fca2df13fc24f516d831e15d2848c047094e42442545023807600d481189e6a2d71c1c3d151698fde106a8b3c46d094d459659e9000a2c716dc2d0516184ee1a3a8afc049094d45762a29082a06f1c8481b515b8a2a11cc25351598e06259a8abc6b70486455658b8766a2a728540098017002a24fa8a8cdeb1541453e29e8572a29b20dc3da514b8e322aa24e7c4b111aa01844e7800aa29306dc3048b02a28f191c3568660a28b2fdc1a15143802a23fa8a0c87b19b6127a89fc015129144f6368908ea04b4094073513b9042045a89cc0ad0a6a161289bc5150c8544d62d485af14910166012802300b20512899c12702b544c643e8c75028944be1028b1aa25b14d40598584a257117c2b751298a8a16b48414b3d8a5e2cf2893cb671085313e30e8c4ea24b13fc2c04c3b8c1e30ea891c71914f1448606f8148a23f261c0ee8d970c7d44763d0879f0e262cca88dc1dd148144664058b032216369c2aa845308961ffc06c8d44a22f1144252511588a2442c6065113878e409a888c64b0c923512887c60b21994436695910b8a5a14bc6a2510990fa2fb443d8b5321d5441e2208672a20b40fc2448b88a207202c40787df21be1ffa604c88313020dac3da81031811440642f827ea1ff038c06d87ff10061f643fb823d21fb012c14150fb88c619d287cc7070ce143de2948abaa1eb23946be50f38b5a40b2878c5150c7943be131848b218d43b604d809f050d43ae22886c50aaa1d5c5c950e985be0b9413f50e38ed225545ef90e2a1cf109c47850e590161ffc229855ca1c7202c40787ff21be1f7c870c52f01b6369a86fc52d088e1552800c36b1efa400408c50dd8aaa436e2208674987730ec31e50d9943228346c38a24a1af114433250d58cea26f2869c7071379) (ReplayFast.packedGroup 6 0xbc970c299053a0bb418952df93e24a444d880e103ba4b3c4d652d38022003c00686a51df226f435e894491cb27c447287770022003400785ad12664a444d88ef9137a03844d692d188a20774967c521192948164d68319042233fc84c48e5801a003c00889b9129627c4948806d005e2394945509988a22e4c1a28757240923964d689f1252226c422886a5001a003c00889b912960c6484c86d51222191c959893301c24b3c32e86f50f3e0f1c472855ca59f246c5f6855ca56716b4957c39d0ef542664d689f1252226c4352800d001e00444dc894b063223fc108830f255e247448a887f127242641a052af8422114418c90bb17261bd43ab879f078e4aba953c30f04fd49ae121827e93730044007800d13722512590c6f724d526e695989b913e24a444d8831900d200b401592a7137a2c843b892d301c24b3a590d2b30ef60f344f8929113624a9c4de845113721a9418c8011001e003437b8b210daa23fc1088dcf21752c86008800f001a27c494889b1254e26f422889b912221b74590839d123624cc5f680e125a14b762918093091d4b6e3c087191e6d4a9e4f89291254e00444f89291005e01b487d86f525b324e496bcc1925ab0f343c952b3937227c494889b106320044007806d001a00bc2d689ad1266038496989bd21f61bd496a893b12723c4460c92b30aad4b564f89291254d4b4e008800f001a11442ae88e311ce2d4c43f83450422268436a8b21122144ce016802b22654b464f892910aba26c2951c7570ab126e64dc887912ea4a8a721c6490c962c6a4dccef9137a27c494889b106320044007800d1c8603844ce85ad0efa0e7447f83cd1371390e18c8e42a5873b4c6b352b78d364ac634f872d04cd403610886bf061e495c44f84149b0b185467a49f1936a1d7c0348031005a00ac008800f001a4034958894b25864adc6c2877b0ae61e644d889f1127e36b4967c99d21a7057c0ad81bb03bd36164da800d001e0044958894b2586361486989b0a59736b449f4dd98a5237626c2c5af1b094b2664d8dea9b0b26d40068011001e4034958894b0bd223ec2988d85139a24cc961832d06324b3a95bc9b51b0a2734006800f00224ac44a592c3201a0c643af92c90bd23ba42d788fb0eea26b449987850a623be496889bd127e4b4c47588f311e2222c32389c1259611b4246872b0d3a08dc1b892b6a5971dd418c869f259608dc69c89a8a5a70044007800d1b32349c2c0894d138211b496552d186320c94967ceb713514b264d892c321a70044007800d21a626f44a2852908a22f742aa50d3802201b4017865321a643ea945c9bd0e0e43ea79fc451042225f26c2c9b5001a003c00892b112964b0c8068069005a00ac03687cf25920c9c196893f13523bc46c28f3f136217dc5a486290c56267404b8401251a1f1c0ab87350eea244477c89ad1b6a26f279fcd85136a0cb44d4900d001a003c00892b112964b243e792c306321d7c2f48ee90b5e23ec3ba89ad126614c477c810d1b3226f4479888b06da0dac11b83e90f8e1c5c286848d0d3e244423b86470d563b926c2c9b5065a26a4806800d001e0044958894b25923bc4193893f0f9e4b0c18c87790ef61a946c289111e7e17a42d788fb135a24cc29884771a4e04347b688f30486222c4d0836b1e7a0fa44de87c70c8e1c5c7724f3f865a26a4007800d00220c9c49f8069005a00ac03689b10bee2d24315928b13393616006800f00224ac44a587cf0ef61de44da900d25920cb477889a925860c64016802b135a148496789b10b6636140aa89071e7d4b3e3e78011001e00342f485af11f624cc298810d1b3223cc445836b259b0fa45a352cb86e21dd434f52c98f9e1f2459b82fd08064b1e3978096a5871d7c008800f001a17fc3058601139a23ec3e78b370f920bf420183b7012e141c2f252b1a01a26d43af80690022003c036800d0f1217f477485af135a24cc95892c313794b166cb8e9aa5870044007800d064e24fc960c6f7257f148495ec1dd25770f343228e350f254ae6673893ea56f3db44d452b59bd6241c4828ce118321604959c7530f154ac60188011001e003401786730cea1b4436b86a50ede1bd448888ff08ee011c29084a719b63c0c484893b1bd61d142ff860b0e2e1f144e652af86822f942aa52ad967a084c10580e32557114c2258b1aa01b00340078011201a252c4da875f1b2226c429492a312ea25dc7888ed30aaa4a9c4de92a988a22512953c0310022003c036800d005e43ec33986f50d4a1b5c4d68d67254b0c3c47f52a380620044007800d005e0c9c49f83cd0f264a8637a86f721a9361635285290022003c0068f1119c237742aa8451137a1b4436b891111fe11dc69382430bfe3614347529b908a25ba94bc731012d2d262948b48a01b0044007800d064e24fc94b89cd136a1d7c6c889b1065a26a4294860b06323adc4ce8069005a00ac008800f001a403447d929f254205540ab87730f3a1e8437a83c725354a863af8ef1027207042ef529f8ebe077c0dc928d0bbd40363058529131e00843c28ce9201a407294ec1cf0c7d4a6628285e2a52f0cb43e787a1078e1e7437a89b50ebe36444d8852900d20044007800d13524a6419383a9127e1f24778928d253624cc08681dd1b324a5c479529b863200b40158011001e00340ab81550eea))))) (q (q (q (ReplayFast.packedGroup 6 0x36e60068011001e36c400f9329136203840ee89a906360f54034806d028620b44158c83162a0d0c1b583c707d20fbc4e683bf0f9e1e843e485cd0bed36c60ee89a90022003c006810d1b62253c99988fb0a6218046dc4db1935204346d85349879249129a3c77b0eee1b5c1cf53458dee1e4a884c0e122114d0e0348031005a01b42b992250a7e17ea9a0c1451a9a0db299fc36d162a240a84cc2110d8a426299ecaff0f194cee13386a2a67322b43f9804b01c211521fbc3f706d606d43da51dd815e05921e9c3d323b94cde1fb810906d54cd63b48da59b4a161a999c031005a17a4998c53f0ae94cbe30287850f6a17041f4932d82c20efa448c7e311214cae2378b04a65316a4774c53d1dd14c9e3238dcc895f108c25753259b8a0efa991c2af012d4c86445836ca63f1a844e0531d9a4e244298dc1150b094c6624785a699fb1a94018802f0d7633f261bc243186e279298bc011001e0034358894487ab0044007800d07aa4bea984c3e9260b17fc3e64bbd8e3e2ef2977c71f0c3a1ee20c3c41b030e1052969c3071efa1d3294ac4d11b1136464728417030a35f2472c1891af90f56008800f001a4c44008800f001a23944a492ef12ba365c98289b1252a0c644a98b151b220dac081836912aa320c5ef83d525a6265c4c78031005a00ac010802f0c8a18f40e781ab03ba076c4ce8155262e3d84187841113420e5c49f834103ce440c280860924d2046437a930910454c5e9778953162a256c76992d30632265c4c78031004200bc3a6874f1efa140437a8b03261319d440086f913794a566c892ef12be1fbc186929508294c16984875f006200b4008800f001a3ba42ba85e911f6191431e81dd0c024c126c8cd9125de4b4c1f483ef139a1f3438b9315a2324c4e008800f001a4c462908944a6031804648511992ba365c4ad8ed30e9a103c3224e798e3e183c3d84d919b2239e49804d918bfe4bbc4a98bd11cf227344af87ef162a256c7698955122a4c241ea92d306321d7c4cb898f00424c4437a8707137a44646c887a113620f1c67283ef26161d441b583690f72105c32f865d0e3e069c0f3844b16094466008800f001a23944a493090bfe4bbc4a98bd11cf227349888707137a1bd44ae8d97162a256c769895517be24549698319132e263c0108ce507de4c2c3a8878506d60da43dc865f11f61c7c0f383270bd224fc4d8863f0426069c88c53118bfe4bbc4a98bd11cf22734984879d26221bac1f7930f8e2e1ee273cd309261e1bd498993150f3a39e4988c01100da4c4298ad3130f7a0ebc3765313a6120044036879f0f461ef437593118a0a172c263530fa5de25746cb85ff21964b4c977895b1da64c3c1868d67002200340078944a52b0f2494a530f86324b4c977895b1da6254c58a930b12ba365c2ff863d25de25746cb85ff131e00848cf930d83aa18fa985c3071efa1d1a984c011001e00344a592a1064e24fc9779307a5ae255275cc61d1d710f56008800f001a0f5497d53038c0237aa8e8c735012d3b5e290864487ab1d7c008800f001a0f540898105003e267476b894f0b563ba276bc011001e0034472894923a20f56008800f001a0c641ea92ef12a62c541b59303128a0044007800d11ca25242908ed7136214bc75f4ed787d20044007800d11ca2524977895d1b2e18f42ff87c9139a3b5c3d68e6512954c0e1f492ef12ba365c4ad8ed325a600c401789bd0cea1bd44d685210e8a1c5c3e389cd0f5e18f27c5c0db06850f561ea89b10022003c00688e51292438494a43d586320044007800d11ca25249778953162a48cc1b5895d18ea337498189cd0ebe00c40168ee90aea4c1c4de86bb07aa252c2f488fb0a720c9c49f93090c02007c2d5893303ba3e2a984c011001e00346488585260b26742d5801e87ab0044007800d11ca252435d92ef12ba365c4aa8c19122a257c18c8997131e0084950878b0f261d443a9865f05760c9c49f83d5067e4c1405d863d035e3f82983c75f006200b42ba92ef12ba365c4aa8c190022003c0068997131e008401786730cea1a9437a879512961e4c193893f07a60f54982863d0c7e06a47f0530587d20044007800d11ca25244c780210bfe06dc3e6919f0e2e49a2950c031005e4a82981c7a7260323943e952ff8896155297ec21307920d0297dc32d12994be61fa8f7d0f654bde15786eca5eb3b7c3b452f387de0da2978cbdf11e2195c2aa41d983b21912977c011001e003447292ed8ed22522975c78119cd4ba636182111af54b9e0e581c507814a3e946928f03bd4b96034802d0056434a948c1032517073c0aa4ed78ebe00c40168011001e00342ba85e90c0a23ea4f8c1dd1373105c76b889e91cb4a544f888e5251626742d692050ee226e44d6520580d200b401590a382be056c09281de937327c494889b1001a003c00889b912962394290928b133a16b496987cf139a15e418c8997131e3be43be89bd073a0e5447f89a904220c3c1f790a301b6038c902834107924b94489891d122a2c543f7893906d6106c3a681a70e3e4002972c211132e263c01091e71c862e4a96fc6490c961f62902c3190ebe21ec6418b5318121d445c950a384220c648519204a51700340078011128a4b7c006800f002226e44a589f1252226c4036802f08a24a2a884c21122120d12971c06b0056) (ReplayFast.packedGroup 6 0xb40158155074209c418d876912aa320c864895f0fde25746cb8953162a256c66d8bdf135a068c2bc836b11760da288ac9a9063636c44ce8999024a3ba44d88011001e003480585ad12921da44aa8c832192257c3f7895d1b2e254c58a895b19b62f7c4d681a30af20cdc016802b262e0fa40de836b06d205541d0827121c222ee88a83c911754c5e4d483d5077e0f1c9a583ef262e27329a5cdb1133a26a418d8011001e003480585ad12921da44af87ef12a62c549c4836b039e445298bcdb1133a26640928ee9136226a418d8011001e003480585ad12921da44aa8c830686036c1a090c912be1fbc4a98b1512b62d9c76989ad034618bc3e681cd0e2e1ca40e78911262e14849c4841d1e92498c9699386a01736c44ce8999024a0cdc1ea806b00d200c4016802b0022003c006802f02ae073c94681bd03721694236900b139a1f243e6871727164e241e283bf240a1b941f3895b0e5219d49a58b67122226f456e8caea71726646d8899d024a00ac0168157037a01a4946900b139a1f243e681b9066e227c636920587aa01ac0348011001e00341df83e70e521f3c9028910a7130f5420b9315878e0efa805cdb1133a26640928ee913620034008800f00d200ac0168157251a16842a288fb0a4e068c4d4831b131e00841f787850c0a33944c1898110f2221442388db21920dac1b481ef0b7a486c21780b3201605928a7c5ab229d26666d8899d0022003c00689991dd2253a4ccc999139a0f54008800f001a4c543c28eef11f54c564d48999139a0fbc6d89389001a003c00889a9133227341f7806903be36c44ce831b005a00ac0ab810306d622144c187b50c0a4c529c4c579133a0c6c4cb898f0022003c00685ad12921da4870895317a22c547bd87b318ba400267ec78319cd26661ea8db1133a01a40ef899919fa1d829c1c3bf258f1f3c1f3520595ce252267ec02d005616342cd8156933336c44ce93831dd201a40ef899900da33f41e392c7240a27142d687cf166e1f243d08b811f4617da902c3cb079236c44ce8ee9136215e44d4831b066e00b40158011001e00343b192050ed210444a98b1506d60da40818155074226b41389389262b23ec2a29314a387470c02453898ed225746cb895b19b625545ef90e10c7e181c45d531587aa1d82774c5ab1dd148163b185791b6226744d4831b066e00b4015876912aa256c4a9895d12be2f7c66d8b151b2e1fbc1b583690836040c0ea8155074226b413890e11177265c4c780210232208c41388010ff222ec28d907b089a437c0248d450942092427e848299fb4e0c03481df0022003c006920507d24d2c3e689490e2e47444888cfd26294e1e573895d1b2e256c5b38997131e0084207830d1fc2438c3eb8643270b13f43435315a62a2b9a902cdb1133a26a418d802d00560044007800d240a0dac08181570b5a25243b4895f0fde4452902c011001e0034442888b113e257c20a92ed0022003c00685ad240a0e7495251159352105c0ea84150af236c44ce831b066e263c016802b0022003c010800d0206055c0aa85ad0b560e844a489ad136209c43b490e112aa254c08c8c83162a208c1a0836910960ad40f38279222a085a9c1c06903be15e46d8899d13520c6c19b899700d600440078021001a252c1f383cd258e4e0c2d685ab129226b44d8876912aa254c4af90e117be30646418b150fde339c3c9834121920dac20b8753057a07542aa8119089a200441153839b6226744d4831b005a00ac008800f001a48140ab810327063a3c4a45383879a36c44ce89a906360044007800d073a23fc1b58885113e409a6adc31b12ea25ec43c88850fde0d046ad8366a3a31ccc8e852c787aa0fa41de92c70f994e0676e889ca6ff220c9becc1925d54dee17986eca6f3215c1275377855e1bca9bac2fd08114dce17b8096a6e30abc20083c4a6df0f341f7831b1306262443c88850fde0d041b4936d84e64dae1e68414a6d3055c09c8ef1038e1f229b3c31b07da04541b5512f841a44ba864c3cb21914d5e4c7802106ca079c9ab4279860208dc015802f0d4a09e414b89a0a6cb18742398580a6c7073c0ab52c785ee4b1a9b0c57907aa003409c81c1038e0efa9afc71726bb17fc3e2535b837604e29acc6d50ef94d5e9188d44a6ab112c3ef5353853226829a8c3e7077d4d3e15783c49b63003400780111b6225243b4895d1b2e4d360ee9313a62619126dcc6011b3136c64d4831b0022003c0068db1129638a46dc894e9c530f34070834310fa21e45f689751c52155a6dcc9a91b720fb41f5800d001e00446d8894b079a077499489b5135a4d344838ed6a26f182489b534d821a0c6c4cb898f004221e44428ce1245a0d041b6923103ce35148a48b0308e63f7a6dcc00d001e00446d8894b079a07744d4831b219e105c4a7889f265222145a889b49b6304ec4d4831b133201a4008800f00da00346d8801f265226c49a58db9139a1f3c86783c70f4217dc2a286250f8a1f242018b810262169a6dcc00d0022003c6d8801f135a4d2c99489b101c207744d4831b1b72433c084810507920f2c290864513520c6c4cb898f0042241c481890f1e2221e44428bd10fde0d141b48bbd0836079c1839102a59f1144967534b93520f54034800d07d20fbc4e687cf0f8e1f24312862d0c5e3f7404b82f70789)) (q (ReplayFast.packedGroup 6 0x2ec4e6860b13520fbc6d8899d0636003c11b83691112221444588d71306257c67487b90ed21d4c38b89c50b020e743ba846d0d3609aa0b4c9a9017627341f78db1133a0c6c016802b0022003c006846f0122071c0de815502d208dc1338369073a222c7ce894882d311bc0de8db1133a00ac01681c702ae05540d18093117626d44d480bb139a0fbc305831b132e263c008800f004200344d682790b5e0e744d888ff02d214a438b87b91306261c43c888519c2365c83890c906d24d9483d823f164911be45d80bb1b622674034802d005600340ef813908124dd40ab8155012a0be40b4c169135909e64d689a9017627341f788bb04f105a64d480bb139a0fbc45d8db1133a0044246816913420e7413cc2790b6105a64d480bb139a0fbc45d89b5066e0044007800d04e233fc1d087750d42244423b82430e3239ba05dc8bb136a36c44ce8337005a00ac008800f001a02ec0b4846f110e222476988d7133226c46ed85290802100c04b813902ae05541ce87730eea26b447f826719fe44dc3e285ff0a12349c98f51378e2e3742778c5210e99266605d8db1133a16bc4cc4ddb9bb60cdc05d81691b622674016802b1de2055c89b81549de3376c237888b12be003445d83371de207043e492050f9944de1ea806b00d21dcc3e387c9226e07149a84ddb88de222446b8337001a004400780bb02d222ec4da8db1133a00b4015813902ae05542d78773136226b43e387c90a5247442ff931c88df0cdc0068011001e02ec0b488bb136a36c44ce89a906360f54016802b26ce11bc0ab81550b5e1dcc3ba839d136226b447f9225251e252c1e68ddb0f8e1f241df83bd0a1a07149b94ddb8636265c4c78031004200bc6ed528f80d201b48ad87a107d2100420185f706d2025c31482430f8a1ccc4e05225866e0034008800f017605a40168db1133a00ac237815502ae0e7447f89ad0b5e26c43ba8773135222ec4da93670636265c4c7806b00d200c4010802f078e0f9c8ad8ddb87d21004201836b06d2025c089823f09da2c0c33989bd2222376a8adc7c70f92143494b913787aa01a4036862b038a17dc1e286e50f3911be05d800d117626d419b806b00d204e477881c726c24b1c3e4416987aa01ac03481df037a06e49c1928e81770034008800f117626d46d8899d066e0f540358069005a00ac4a4876912a625744af8b151b2e1fbc237900b07d202ec4a7816902ae073c0ef81b90c7e456c1df416988de0034008800f0176253c9128949117626d43b48953162a257c3f7900b07d20cdc03580691de24d841f387990f9102ee0068011001e25244d488bb136a1da44a98b1512be1fbc237900b226e33744aa8c8317be0c6c4cb898f004214a4864816906da43342c380bb229235f406d8d8926ae11349a4834082d322ec4da800d0022003c4a489a90ed2254c58a895f0fde11bc805913712ba365c6d8899d005a00ac081811306ca055c0b4929ca01726a46d8899d063601a4016802b06d6040c8058156a26f26a46d8899d063600b401583eb1ec248cc20d810326c541c61e4907088df22ec23785b0a22b0f241a090f1856a1052814c81107920a820b4c3e90ed2256c5b3895517be265c4c785ff0afe45246c481691e9e27020b4c98f004205a432784271a8905a67a68690817726a418d88bb136a1da44aa8c83219214a44a98b1526ce257c66e8bdf132e263c010836d219a161c30091490c1231944078169117202ec6c48421160e120205dc0db017511be4d488bb136a0044007800d12921da44a98b1526ce33746d8831b132e263c4d6827907d611bc81480050a6a044c1b685850b0e182423b9379101d40a63b4895d1b2e25546418997131e40a48a490f1160540a62a8881b1dae076c206902888df26a40068011001e09e41f588bb136a25243b48953162a4d9c4ae8d9719ba36c44ce8337132e263c016802b04e20e842379149160611cc89b92910b1111be19b827107420034008800f04f20fa42a888bb136a25243b4895d1b2e36c44ce83d500d601a4016802b10364454081846f02aa077c0dc83bf2196456e1f38601266623ea88ac00d0022003c13c83e9135222ec4da89490ed2254c66e8b150636263c010836d246208ec6a285350b0a17fc30087c911f64ccc3ea446f935222ec4da876912aa320c6d8899d06360f54034802d0056040c089815501ce077c0dc9315068509e64d48011001e00344a4876912be1fbc4a98b151b62267418d833700d200b4015836b020611bc13c827107420554805c1cf03be06f43fcc1b9271111be1e581db137109e645d89b513520c6c3b48953162a0dac08983690aa24d9c4ae8d9719ba265c4c78011001e00840068279079a0f244a5933311f614c4300907b0b022004401847308de2c0c12287de84f322ec4da89a906361da44a98b1506d6044c1b4936712be1fbc4ad8cdb12aa320c6d88997131e0d0c20a82791ec2039c40c881f10161fe4024915a933322ec6d8899d00d200b4015800d26861f3c9479368917726a4008800f001a36c44ce900b0b5a25244cc8ee913621da44aa8bdf135a0cdc0358069006201b40179115038607140dc817711f617dc295855508a226f445d83ef139a1f2498b83e70f2e19d298bd16b0fa922ee008800f001a36c44ce900b0b5a25244cc81251dd226c44d490e1066e) (q (ReplayFast.packedGroup 6 0xac9a689b50a524b2c4ce92e5029a26b40aa845102062d1488752cba69a26d43058c7713620044007800d0c6a4b2a9a6c011001e003431a893f006231dc4d8806d137a0f54899893301c207749a68907121e20bc6ee87ef0286040c1c1838507d208dc20d8ca7061e270491789a0a69b0044006800f22664d34499538d9c521d6c69553139c6a4baa63bc011001e00349898c77139a4e649c68933265226d40ee860b0fa24ccc47d863f0a6200c41ea8907120633845e8858526a64e6e0819392a7330044006800f271a24cc99489b50c6a24fc03689bd0ef226b40ee860b0a42190c4838905273230643a98531161a23ec999894a98ef0044006800f26264e344999329136a18d449f81dd1f3a252c3e793330ef223ec2988601135a31dc9ccc6a500da26f4008800f001a2be46708d27138248bc63088fe9f3b0f344d68f9d272f07749cac27912f14e3e1f98b24a6a71e1430a87b4a6270044006800f12924e3c499931326a54e4e1f48382a6a7003c00680110c6a24fc03689bd00620f541c1838507d24e4c4a583cd1ae6227c636876d1ac61b0c4e0825d13414c4e008800d001e4e3c4998635127e01b44de8031005600bc98983e906fe4e4c4a583cd1ae6227c636876d0d4a1b0c9a9539380da26f40188011001e003499988fb135a1b04648860527254c4e0068011001e4e3c49981dd272a25746cb9312a72b01b44de803107aa1db46b186c313823ca44d0538f80da26f4007800d002218d449f803107aa00b4015938f13824b942d589b50ed2254c66e814d02aa040c9c888fb2666252c1e693951e5223fc1088c0318394e563b4895f0fde254c5e8806d137a00c40158011001e003401783e906fe1054180829511fe0844601899327270ffc4e653918a6218042c2414d80620f54034814d03be06f41c1538f80d200b401590d300da26f46b1895319ba256c5b389551906191c354800f001a004431a893f132e263c016802b004216ac4d689b508ee2f2c343823705ca4e3c0aa810324623c842c386010c1a182429a88fb101e4ccc3ef894b079a4a5a9c7c03100d205340ef81bd070d4e36034802d005616bc8695133806216b4899535780da26f4355864700620f541c183810206049c11b89b50a5211dc93f51d1801e47449ab538b8bfe1f2231ac3d50c6948be018802b005e1b54917528b806200b401583e906fe4a2c20c538980620f541c286a3020611b424589b5270f14a42c342ef84ba3ca41778294a7070d644d24c1d983a1da29bdc5dd26f314343755373812e4da639786290f994b8e0d481ab0f694a3e39486a285df0bbc18951ef84d20bec9bd406da3de01b2805c2f904d13be60ee80e1028501b6007800d0022402c4e292e3127e252c03689cd251e3be495086a50dae1b4447f891126c31c649a8406da696402c03689c4a6af0bec1345351861e0f3479b52e380620f54016802f071e0d62036cef90da24b8c01883d5001a1d84036838107120e543b887c90b363f0a036c011001e01b4134809505f60bcc3e6931d0de54b8e9718030a6970ffc01852e387261b5c9715349882a1e349a1cc1911394cae3b6895b263f3b4c6c5531d8baa131a98bc23707114bfe1348388a58f0cdc3b18031046e0ffc951c03107aa0e041c4929d824e0e9a947c011001e00343c0928ea0170044006800f07aa00b4017900b078e0d6c49f83cd251d4a461719290a52f07b40f38340a5230b6c20a500b80220034007900b251f47bc4a55225864614bc478520588862c6a86ac451254634a2805c76912aa30647ced2a10f25376e3228db18e82107269fc1dd0a42105c623ce8d114526a61e38d72933322146708d3e91770f54016802f0ff30f741ad40bba5fe1f7a018c0bb134a0f54018802d0022003c006802f06b60f1c1ee894b11761e4c3fc86f521a922ee05d89a5001a004400783d5005a00bc1ad83c706b225d44bd8c6d0fde1da44e28399073623fc83589328ff30f1c9a246a18f061e3a237cd971d3909e66cb8ed682d314ac2ab40bb84f236c44ce802b005a26a418d88bb136a02ec4e683ef02d20dac0818157039e182c452900a82d309e40b488bb136a02ec4e6860b13520fbc6d8899d00d200b40158011001e0034444888526fe235c44f8983129633a43c288fb266626c4866810308de055a13cc8bb136a02ec4e6860b13520fbc6d8899d0636265c4c7802d0056008413c86a10ed227142d789b1135a14a43fc8883111222145ef8c8311ae365c44f89831b2243349b2907b222a1ee408181151002055458181cf188d1fe64d4831b1b62267413c80bb139a05a41f78069005a00ac1b5810302aa073c0ef81b90ff226243f793888ff301a413c802d1b62267401589a9063622ec4da80bb139a0fbc1b5810302aa077c0dc81cf02260da49b386a10ed227142d789b10a5226b40b4860b07aa265c4c780210f723df41df9389078e227c43c8ce106824d942c081e726551a860b489a9017627341f78db1133a0c6c034802d0056254c4af8b150fde0dac081815508df073c3fc81de84f309e423788bb136a02ec4e6860b13520fbc6d8899d063600c4008800f001a00bc2d7839d0eea26c44d688ff0a521a841b48243138219cc4de84510d3a1c5c3dc89831e223622350c889110a235c4c18d270b021ee44e0846d0e2e1a82237c8bb136a) (ReplayFast.packedGroup 6 0x9dc4da8011001e003447f806d137a1c0c4e2882d1292358c4aa895b122a336c31a893306ea2512416c277136a0044006800f006200ac1ca89330e060e3c49f80e103ba23fc8e8882d0286041c085852900da26f43568647124223ac5d18211132e263c0108dad12fa15fc225907f0d191c0e13b89b50022003c006802b0062253c3818395126607744d684771992252c99988fb0a6218046db858099930044006800f006200ac1ca8933071e3e7449f4c9392ea4baa381c00d0022003c4a78277136a23fc015806d137a00c44cb80211292358c4aa895312ba257c48a8c19190633746cb87ef192623ec999894b199204ec1c6893f042237dc1e687010e060d1c60183411efe0c7c8124cc98022003c006894911fe00ac018835f07aa265c4c7802d005e24cc1d381dd0c8a0d6c6e484f3078e182c3068d43082e0c0c66483f899270044007800d0a62180459fcd271289271603689bd0d5a00ac0188011001e003442f8c2912b61db44e2838f072a24fc49980e123a12c060858617219918d603689bd0022003c00688ff0d5a191c0158031072a0e344a4893f1ac64ba41088955228e2e4c64186348b2b0c24107827e86eb1ab423b845122f109de7a589cd00620044007800d11fe00ac13b87250e460dd449f8595138a0e5499489331362077407091d1105a33ec4a2459580da26f4008800f001a23fc7a589cd04ee1c943918375127e0844356864700561d8c6b192e9074e25544ad8ee9122a2f7c6418c291362451c2ca8635a3a2135422590ff05de18d21bac02b00da26f40188997131e00440078021001a0e3c1c688bb129224cc4a58d6303ba1e044aa895d1832365c6e486450f164a243c7861109a60f4459242779e962734015806d137a00c4008800f001a09dc2ff8375071e22ec4a4894b1ac61e046f84375967e09dc311814d00da26f4008800f001a23fc3568647005600c449f92e504220e5477489491362358c4d68955122a2e4a13bcf4b139a2cfc2a2803100da26f4008800f001a23fc3568647005609dc1f483750b4e11b43438c93135a2d9c4ad876d138a0e3c1ca9329127e24cc88489b084ef3d2c4e6803100da26f4008800f001a23fc35686470cf200ac1ea8997131e008497f809504d20e24081812712664b940ee838f117625244a58d630f02256c4a9895d12be2d9c5e88c750fde1a243438f590f62051c120923704ee2c0492d9196a5ff19e497f8f4b139a2cfc018806d137a0044007800d11fe1ab4323802b07aa265c4c78021012e0b64992893325ca07741c788bb1292252c6b1878112b6254c4ae895f16ce2f4463a87ef0d121a1c7ac87b1046e48dc1c48b0102061c0c3808147100209dc92d53258a8a00c4008812726314b96007800d002224fc018806d137a23fc356864707aa24cc1d39329136203848e8882d12424b9498b8688a3a301b44de8211122a320c6fb9147068e0d1415f83cb26ad3d2e59f803100da26f4008800f001a23fc356867907aa0ffc31292ff0f921f3438b91d10712049c49993251e960f1c92982f726e54c9603689bd0022003c006889f114231b4769876d1e4e271437b87cf12953d2e008800f001a41ac47f4b3f801a004400788fb00623d2c1f483ff029a27342769325001e0034008893f0f0a00ac0189383072a4ca449989b101c22cfc4c08c0a967f14ac59f5383801e0034008878500da26f44a48d6312a62f4460553258f0a00ac03689bd0062265c4c78011001e0084006838f117625244a58d6312aa254c60c8bd10f6a1ecc30d872510162c0438187010ffe4c561e8878e960301b44de8b011ac53d2e00680690cf24bfc0bd8011001e23ec03689bd11fe1ab40158031262a24fc7a5887d19062fb44aa876d138a0e54994893324ea26c298ac00d0022003c47d802b00da26f401883d5071e22ec4a4894b1ac61e0c4aa8c1926493d2e008800f001a23fc015806d137a00c41ea833704223d2c1ca9329126626c40709315068d4d5e03689bd132e008426a92a388960bbc3ff4f4b8cf20f5400792a31e9609a297fc03107aa003c048812f25fd4d360978388a697338488753398a624ce2945c21121321d645c94c77888a192433042ef931e008418f831d0fb100ae1ea802d005e26b40159382829b00c41fe83fb012d00ae1778011001e00340a6894918ee26c403689bd006200ac01786c108a21db44aa895f122a2f7c3f7859513420a6412e829d12220c043238b93197a038419f899d25164d5a99cc6150b094b960188011001e003408181271df224ca177c3d5005a00bc1779382a2b71d4c60651338b2a251287fc06d137a112c2298211132e263c01080e1267243fc15c82868c6b01b44de8211132e263c010834520e2038487f459580da26f410890ea85df0044007800d029a2524352876d12a633744ad8c2900da26f463b89b100620f5417788ff0db60844187827f046e0e041fe83fb012e1cac9c442ef829a01b436c803107aa01ac015802f05dd0536007800d002218d449f806d137a31dc4d8814d139a16544ce9133136a26b4228915b12960f346c48f11259725d49a2515b8f9e00c41ff915a8b2b05344e6800f001a004431a893f006231dc4d883d5027603840ee934b0706040c0a1882d17be4e344a587cf0ef61f242ca85b2968b0754592414d80da26f463b89b1005a)))) (q (q (ReplayFast.packedGroup 6 0x2d6c3514cc98f6e1d7c4e6856f09ce1194630c7070f6d2fde3c286150f610d361a680fc939b00343db88f721251ede006875f007e010c5fb8949139a1d944ae8d970f6e007c2d385ff18c11ede5fb8949139a1edc3b2895d1b2e17a447d860118c337ac4a24bf7985e2fdc00f4c2f801a1d7c6304bf7928a00343db85e911f618042988041008614846f58907121233847698d2712221a7c35186a50daa1c5c952874c8f6f00343af803f00861e746f888fb17ee1f3c4a38cc9137a30bc3c285a70c0a1edc00f8983130e14c46708d97128a16040068041007e010c01e84770a422444321869f039e07743b7877102ba24ca5fbc00d0f460ebc6f8875f011e25245fb85750de233fe26c84c6859b0b3418949cd801a010402186a50d5e27325fbcbf719fd37c600687a316ea1e743af88f719921f3c3de894913da2444357876512aa320c67f8575001a1d7c1ef83b107c2469a67fc3c7063203441a68343127d3326006875f0116023c3e9863918c316a47e84c2f87de4bea58cc2c70de127d637b8b90937b00344de49cd8d3e24424e2c19302f5270618d8f1b0ecd26d62799234933b1c1c486899d12922bc44af87ef064e1c1c486899d12921bd44e2894d138226d24e2c00d008200fc5f78389070a23fc1f4838d061e474c49949c1801a0c9c4ce89490e0e243447b8b0f0dea0034578895f0fde257463a895517be245438b83e50d7605f40208043006623d444c86a312222e4438d820306b6034407a80fb1266253c0ee8d3b0e3a050c08490e4937b1c5c38c89ed122126d635d931124d1267600688f7161e0f94383870f133a1f3c3d0819d064e26c61ab835b073208ba4cec00d007e01045cc894d11ee2c3c1f287070dea022c046894708120fbc193899d06ae063c622499d921a0e6c1cc893311fe0c3c35f91d3128a4b0c450498f8c3e0fcc3dc43d58c1618f213bc45308962c62036c64700da01ac0a6827685df161c27e858480d72e444b3806a84ef41fc581827f057220020a6c24121d21a2204bc10b0b0a06ac0a1406d841e01ae1038b1a80d314a42ac8211005a112c1a283470eb20c7c472865f0fbe0afc4014031801a010401f8319063623b44a6402d84160c741a2402b821a050a010cc2f0ab100460708bea801f04bc1c1400d80da00c4015802d133a0e441ca8277138200341b9814d0e5627d2006c00d0022003c03689bd006200ac016899d071a24fc1c888ff072a2524361876d12aa320c17789cd1832245413b89c107aa01ac03489b500421bd47d38997012e05dc4c783bf129e4ccc1f349978e5a4bda4c7c031005a2674008800d001e00ac1ca894900da26f41c888ff0d861db44aa8bdf122a0e34899893e804301b44de86c30422265c4c78011001e00840068fbf0cbe19944a587590c961924999907106820d144d883cb08a62c8a4dac00d0022003c03689bd006200ac016899d071a24fc1c888ff04220e544a486c30eda256c61483d500d226d41df817b02460e2411b92a6936b0034008800f11f60bbc4e683c70c0a01b44de8011001e0034018802b005a26741ca8949071a24fc17789cd072223fc10886c30eda255464183410eb24ba437a875b11f61e144a98bd111b626963d887170dd622ee25585bc85df0034008800f00da26f4018802b005a26741c6893f072223fc108839512921b0c3b683ff12a633744ad8c2904ee27041ea830f04fe08dc96387290d460e244da87cd08da040c2ff8588805b0bbc4d288bb005900be187841c805b0bbc4d283d5005a00bc9408011001e00344a5802b00620bbc4d2838f129201b44de838b11fe1b0c3b6895518321e4c008800f001a252c03689bd138a196c6648c61129d332603689bd0022003c006802b00620bbc4d2838f12920e2c47f86c30eda255460c915b0f1d3186008800f001a00ac01882ef134a0e3c4a4806d137a0e2c47f86c30eda255460c83d50ec214fc35088fa938b0044007800d129600ac01882ef134a0e3c4a4806d137a0e2c47f86c30eda255460c89150dee26863c687510cbd0bbe0068011001e09dc4e082ef15f231b4976800d0022003c03689bd245e23fc35f8c6112890bbe0068011001e0bbc4d0894b120e271265ec1c1026527160068011001e253c1ea87610a7a26d49998e9911f5268695089c512ea26824e2c27713824a84008800f001a31b4976806d137a0044007800d245e23fc67f9260935b1afc93049a180d601a419b878907ce00c41ea8011001e00345858fbf0f06273447d83ff18ce494c9b4817726450bbe070806d137a0044007800d05de0f244168c83113a25544e288ff0612350a177c0e100da26f44cb802105de08444d688e311ce2d4c43f8345068e1d641e589a100da26f435f8660935b038417789ad197a15625f5c6c508a22fac94549ad80da26f4108875b068a21ec5a99099135932f603689bd0022003c00692a89343114c95142ef934227144aa895d18ea0bba4e2c011001e0034018802b07264bb2177c0e100da26f44cb802117be320c17790c9197a114c22888010fea013465d42ef81c201b44de899700421d6c2ac845308a2112c17787f30ffe01340eb8148905b0f2410983468e0711dc31ac53104f318042c04277935a0034008800f005600c413b83911266077403689bd072625246b1827912b90dd6081838884ef) (ReplayFast.packedGroup 6 0x51861378294a8bf03441a180f914295176510945b8a7a380aa2cc3cd06360d0aa2bc2e51605515604480670a7e150c2a084c7170a23da4fcc45f13f1514e39b86eca8a3011c6df544f8f6a51360d98584a89714a46065449889a1552a23d36f19c9511605280a300c6057c0ae80bd0201510e0b08c5ea883274404c899522f30c1c8bc543f8dfe0c343a34bfb97f63622a1ec66f0cea0a4436f543b8b7a1e2c2558e04a8731b443bc543787fe1f22a1ac40903f60f12a19cb99081150c62a58760a85f1c841fa8f58a85b0f3c37f8f92a857042c30f8584a24b14048924c4f99ba2f446274b578a9a2d5aa14c54d0a9603fc47b942784460d6aa12c6cb2831508e7888c19276e155266cc44119b150866598168a83f080c141541d8bba131474540cb8a8a177c2ee84c50ec2032ca0dc33311ed50661878fdaa82f0f3c20a541589e614043a2541387de2d42a08c4c50bb9503e3908b02a81b1b4c579540b861e386e70d8414a81310dc3b05407810e021404486d51a1e465c34d8a1907ba08dc2368f6d22a55016351869b051a1b82a01c43d098e153447b54018d92362a9ffcca914214ff65e88b150f6a1d545a84d5587ba35529fdc6c108a22f229fccdb10c854fde6948a1ca7eb0d6405e8cc8a7e710ac2aa53f18e7a10629f7c0c50bbd4fb615c8414a7d71bd439e87a3078e10529f4c389051a0e0a9f3c5e906f54f960bc83c29eef1f647bb87fea7c7300c3c753e18eca28d2921c6f724854eae2ff860127554f7e6ee8686a7bb2d9c4c28b2e9dd714a477553db930633846ee91e514394f663b9876f05394f5e3ce8a38a7ab4d0c20b53d382f2178a9e8c52108a21d1492e865ca483114468e865d0ea649029e7c5311ffe4d4a9e6cf5704cd2d8e0648b62a79703446d34f6b8ece254c58a895519060c6c05380a5014627041a1820301a20a5c7b58156a7930294051808527714f1e05380a304ba0e4414d53c58a8623da11cc30504720a129e1c32104764bca9b2ccdd17a24d9438f93c18ea61ec29dfca2d010e021404480670ea21e143c08a29147214fc2b7844108ca197421a86f50bc61bc41d987a2a257150489553bda76628729ddc4410cdd4ee60af815d017a04e29dbc44119b21e2a9dac70714714ece3058dfaa76311dc38c91e2a75f367c88653ad9a2228a29d5c5dd14514ea607c8570a74f095c14b53a58cc21d641a253a38e121174375850b087d4e861c98778a73f0f7419383bca1fb254c58a875506da044c086836903661d444ad8b6718521a2423b8f7d24f6202c10387f321f94e763f78414a7330e148058382a713006c07f538385621bc2994c35906aa066c9945373864e0d549abc3d907b601d2999c32906b20d5433886730336139c994c2d500e94c9e3f28934a64b182c3d8858109fe1202595c6e305a62cac74c532386660cd44a6531d88021cc43e6531185ba47e297fc6d517b5478e5ca8cdd23c54bee46c8986a5db14f42d4856ea5cb15342a5894ca58f13a40cf8074a12f14dc84b52c3864e4a0a956c18d02f54aa646d87850b7a486c3da84fb035e02bc0c082e7100a20f40b252a5922e21e492a8660a547096c34e52a18e02356294cca19002a004c00b894ca51700a40138664a513489419087de99870da438b8cc2a50f03cc07d817aa50314fc94c8d10a4f3038c8658cd11af93f0e0648fc2a4bf283400a8017002624ca927c31b264d48d618d8368a45f147c1ea52298ebe0e041c281c70265469e11b86d7145a1b545188a1d0d4a469c3b7806500ce1b5c38a86d5010e022459b87c707fe09bc00e81fd03f61bcc98e8760a34f1bd43238717234d47461ac80c31991469e34491a39bba24ec6b45197814e028c14b8775052945e61868b24a26717fc6e4511d8842468a886c087010a0224293853f0b02180451450ff8882021c042808921fe03442ba853f260228a287fc76d12ba31d40ee81430afe3242877c4410a7a15d4068814909322872863c6f50e7a1e8c1e3841ca1331ca434d400d801a49e2849c00d2451308e0068c22a0cf00349434f89801a3e227f1c00d249d2ece0068bb2986700346194fd1801a497a7e3c00d22393e7600690ee9e9700348634f33801a419a78dc00d1fc50236006808c9e3300347e3408b801a022a01fc00d007d023e006808e808300340204efd801a3f42021c00d008527b600689ec9dd3003478c4e99801a3cca664c00d1df92cce0068b329673003459c4075801a01d2596c00d16592c3e0068b0e966300345984c7381c207740168149221a1fd402641378ebe178c09b85e498c310e42368137010a02242ff875f091228743198a250bc60ec41dd8c6114721e843de86f298c34ad45adc6f50de127360cf819307811ede9568d7c869b00340208043069a1a7c4888cc918c224344e6894516b61e843db8949185e16bc3e7801f1266251c23b852103ba182c4a88c730c851ede00689cd0ebe1edc6308df10aea0104021834d0d3e244448689450d561bd4046803d1ac6255448a8b9104063a6403780fb127e37dc47f8313052d3a6600687b711ee2c3a5adc00d0ebe27343db8c611be215d447b8e98869b332463089cd0f6e1d7c5ad85af0ede37c41a687a09d33066c587434d8aea066c1a64df189ce11925adc00d12921a9463087b70dea0104021876512b63b4c4a286d90a42)) (q (ReplayFast.packedGroup 6 0x1ffc15e82b51acd45be28a916ea66f287448a8b9321ae3a4e3ab875925e131de7688a25146a120c463871711d21d944ae8d9712b630a40438085011228747498a0d024e16ac510933718ee0fa43d7832d07060e241c68391046e454c50882110c7e103c13f4c7788a21d944aa8bdf0aba11443b2895317a2255448a848313a202940518099010e02144ca808901a205541c6839122a6284410880db179231dc3a8864b0f6a31743ef8611101d4cde39088c69d2728d450e8483118e1c5c4748e929da34ef451a4e838fea012a6b2d4550ec123a635286c327fd231e4748ccf090623a474188c711d13436352865300ca34346bb8a351da228c43568a110726359499b82329da335dc51a8e839a1e3a0c5084d0d8d4a029c0518ed1146a1b0c3548a1114620e2c6864ed1943a1aac3628a311a1e2842474c4831da20fa419693db146a1d944ad8b6712a62f444748e02a8eb131467a4d5d8c8e1a22474c087010a0224a3b8087010a022430588e90f623bb4081875114520e249f982371e4a35729edced109060cb41f4835f0ca6021c042808927b628843b0947b1306261c6708d97191e182c8878103185a0e0c8a9839528e951ee1968761010e0214044947b28ef2894a39854528ed51ee19687a7010e021403280890c162cbc3d88a390f0a28a49f982b1078a4e7c2ed8b850e6e343c1319479846a0802647ca2521b2077464753db8906516c9ed5477945218143d853db89060cb43b08fab865a021429f85430a82367447b83c503f60e041c4839502653b467d58a311da2289430593db0f7151d66d68a0c9da33b4451a848306be15e486c81dd28ea261c6cb8c8f1c05491e1929246991f021c04280890a8a323c5145473810e02140449472a8eb021c04280890f6651ce3c28df914513b462418087010a02247684fab8906021c04280891f5628446878a351da31d944a98bd11da1444e6778f589f57120c7d589811832444c51c94718dee2bba6cdc76100ca018c1aa822f03ea0ac41c28d9b020614fc2a28a21221e2892a37c65f078e080c1aa546d83ea08ba889c65309063eac4c487ef130a3b4c33c8d7122261e8c37a8f269f57021c04280891da31ecc3dc87850c1628a46fc8a24924b1bec3ff488f87de191c3568243124a1a22241c4831422223c741c6c51439223ea36848314220c3c44788a11da63a0c3a6488f89062844187946d0ca63b44461878914320fbc4e88099030e106c20a81d5078e1e8c37a87471f5624ec49b87510eaa245c4428bd10cbe4bcc5de820f042208fc1eb888f160551b62418a110d7e3b4450c8483142251b44c487ef130a3b4c32988c307de0c3c9f5946aa8db194c76888c31432021c042808919ae28a4a36875119d2339451285ff019551b604280870112286466b8a291da21c5c3d3840928da4e7c19382b127f951b676886531186120c5088087010a02248a9821128da1bb43d182b1075e4ff2a36ca110d7e0c3c37a865f122a24e4a35cd6714393b4651c86f7010a021c0448a1914724fbc514946b0f02120c50883ef0ca648fc6b88fab0e2e3b8c37684c519ea4efc6748ce5144a17fc7684fab9f563c9aa35c65300ca019c38a4f0d9e1a2552a34c3c71e8d519e1218922a7fb1d849f9c54d0a9623da9f7ccd7277f20dc5775337814e028c14e81f505353a1e14e829b03ea08ca67ac2b102f223da66bc60519e931f621c848e8fe315243b0448384e228641f787a70ca6274404c89950fe228d43e98af10d7625544a9895d12be24545e88b151b2e1fbc5de848303ba335c20b841b078e0adc183880b101e2c0c424885718fa1c6439e896306d64bcc082824f2222079c6bd4c7d94320fbc7ac8a3911861e82241ca3515e2254c66e8b1517a2256c66d8955122a1aec1f787a70ca628342418a2118fa39f43dc81030bfe182c8d28a250b56168263eca0d07de2ef413889d101321c5c3908719146235c463e8a250a7a16ac9df8a1d1ef63394290880b0bfe1fcc2cf804922cd31f63058ce90ea61d542c08c7d25e5120e51a8483277a2892241c2710af2120c50e4cd787de18440ea8cd689072bc44a98bd1177a256c66d895517be1aec29084510952127c02487f3116a3a1c2418b4f17a93a1e22893f28fe31e9c329813f1d0e28849fe87f1141a0e742d6944518222f6c3e886a50daa287451887190c8e35549e847f1a7fa194c7438a211432021c042808903ba4cdc2ff860514524fbc48387f0a7df151409d813f010a3c0c50e85210d7a114424f846d0b4e4fbc098533783ba09c41f78099132a519c4c189871312245c4428d970fde432c32184170836147c28c82b70e8251043a18803266e21344b1546787de021c042808919ca1ee43c287170e3228a451885450daa1a743b0869b04ae0cd424488f6a7fb194c7438a2114322894305852927fa283475b8d990eaa5196670898319d14ff63298e8714422894294827114320fbc09d8a1d0d7a11449fe860b17a233743dc8d270b021c5c518846d0daa1a6a9fec5210c16274404c88dd120624dc44d88bf1b22190c91784a9093e075402484730fe6510440593c98e421d32743ca19143a14847438a2527fa28342d7839d27914ff630583ef03ba4ff448186429d0f04fc05380a3010e019403392ed0a7a16a47448465003a10cc2d18e3b1d0e1df411994638daa) (q (ReplayFast.packedGroup 6 0x369a4e4cc211462191c73a8a390dee1a9c32e844113ea080c6a487d5027e27243b08d9f1422465c2b78f76a32f029c05193d89b3f08441938a149393308451886a71cea28e437b89f50c8e19746a487d5232e289409f82030276021c04280892346454c6fb8a11139208dc3238d9f143a1a342288927275e28828d1c75f0276029c05191a314220e6414a8359046e030c6cf868d1992249c9d7c8d728e5468e29381dd02760c3c8d1838f143249f450e51a38ebe0d541ac83c701861074664889f19c24eba8cbc13f08823084518864725da3dde5109241143935266108a311a9228d473a8a390d4e1d944af87ef12ba365c4a98b1512b63b4c4aa8c190dee27d42418a3d13a202644ca81dd1a7639946e493450c8a1d542ff941507a250dc50c930b233e147c3ff81b524b135266108a310c8e39d451c86f70d4e19744fa82030276021c0428089027e468c8a98df70426082c50889c9046e465c3bd8d49143a2894950844508ee1a344908c191906274404c8995079a48b47bb51a3984228c43238e7514721bdc353865d13ea080c0ee91a314224fdc1c78a19048651f450e53f79842194c9d5c6dd0ef1468e2418a3d0d4e191c05380a307320a543bd82371a922874512852108ee1a3449391a31b2e51da73acc2114621a9c2418a3d0ca6230c73a8a350f9e1e7487786f5184228c4323813b090628f404380850112454c6fb8b910cba284410190ff1392465e1c993aa9393194c0318067232e28742288a211a1e272407e53ab943230845188647010e08dc137828d03fa1ddc3b08d490a4e28940868d9f24fd43fe05380a30ef21dec8d38294a1df120c51e865311861f3c863c3dd0f4139ee00c947a9ceb30845188d6312ba31d44ad8b670ca6230c3538647275639d473d86871aaa3084518864721de197273dd3ab184228c46b1895f0fde257463a895319ba256c5b387630ca6230c3538647014e028c0ee90c717221974101844121de1a34a3982370aea03440a482751cf539d66108a311ac6257c3f786531186021c042808922a64fdc73a81dd218d39d60448087010a454c9d58c211462358c4ae8c7512b62d9c32988c30d4e191c6fb8b910cba28441018e750d1a43be0ee90ff21de289273acc210ec6194c05380a3046e39d29fbd3ab0aa230845188d6312ba31d44ad8b671da61a9c32389d1013226546ae8687217a4fdc6fb8b910cba1d143a3945d04261084290851905b6115445688b310a61f644058061049a043c6a353f7984228c43538d6312b63b4c85e8b670c8e1a1c6ae895f0fde25746cb8c7512aa320c32988c313a202644ca86f50df61e8c1e3922d252e07749fc92911ae613f40db9245101e49ec6a3882506ca046a9d5cc211462358c4af87ef12ba365c32988c327561bd43d183c703ba376a9d5cc211462191c9fb8a20892b2894294846d010e02140448a25092a160421d8439275530866108a1ca8f707d466454078a92151c47b4f6f9ede1552715c75506d935c618d836c984338ac32986791ae2120c51e806500ce1af4a3d8a3528fa284436a94070e2a3082a3fc4512485308604480670e521bac34e869b0872095c24688f7098e15140bc8c20a80f51ec51a8e2b0d7a51f450886d50ca619e46b88483147a1f3c3d087770ef21ca43e2869d0d3617fc2c98289280e2892a3ec1dd0a4202644ca8047061e366c142886518522be463a8ba9114224ec0a490c1094e350c8e9874f0e9a062422782bf05ce4912a3dc52103ba1af43b68e8d12b951de9af86429c57287435e8e2aa8eb274404c89950212041458254738a7a4434512545d8c96079c32f53ff93a202649934e2b943a148471589071d354c9e99387269c572874290823727fe1a8c236869d1e0631b42538af1008e38ac51a53ff89061ca451e53db803a12328c6c0d1078e0d5a8bfc7251eb20b8c6ae4d0f8aee15c42a084649a1b0db463d8282991f0c6c5a849c98036150c4e44b45803603f2463cddf0f7121de72887b28907120c46388771a1e21dc2418b45144a361c09f80631422323c29e8e891a1a368407e4d0d8a7a45fa647ca2109060d7c43b8b4521b2343450e8451231a120c1af8877168a336c4848c8f1c052d163058b45141a28749ed8877118e120c687cd0f0e3228c29edcd9b14213b463b983829b371b1402381dd061e1484321890712122be47818ed3050e430432d8d66968b120c4638717065a35945108529168a28e43c08f1514392d1624188c70e2e21dc7688a311a1e0cb41ca8d6514220c3c39086bf0c160d7c3298761143a4f6c5a283dd1b352d16463887709063b4451885211a1e284418787210e3e1afc30589d1013226544778ce11da6241c6b38643219648bc37d8b44a7b72884228852913a202940518087010a265404491531b2a08440aa8beb0206036c86688eb11de2454614866104fe192c888885504a14ef66418346a66f114c606515d810e021404485ff0c0a28a4a3a85de90ef21dc5188ed18e32231a63bc2b9057e1072474c4d30c8921de46387211da2289451a8c770906231c38b88e90eca25746cb895317a2021c0428089266e4ef43da85ff0c0a28a48ae8876a77b51cc24153379da2289451a848328ba0fcc46387af0f56120c38b88e90eca25746cb895b19b63b4c4aa89d1013226548659337143a114483d916f1016) (ReplayFast.packedGroup 6 0x25545ef865311860b7450689d10132019470487a301a203e437a8a210fba3c9c27a85571afa1d6c29790008b2b357c51a814d199e1d944a98b1512aa24542ca823718420da491a83191392285410183dd06a930860a68d5f07d2355450a83dd064e30841aa4d559abe0fb41f58595046e28d40a68ccf0eca254c58a895b1da62554641865311860b7450689d1014a028c04c899506360db4081815501a220b41a183c70796102c7f08f748b2b053451a8ccf0eca255448a8653014e028c043808500ca022414a8203139216541f48c2122a608cc17589c106663d72610c14d1abe021403183dd064e086c6228357017e4ff40bd49c99abe194c4618ccf0eb20c6c32f8d551429165605180a7029a0a541018d5f146a333c3b28953162a25546418bdf122a194c46182dd141a02941b5810302aa03441a28a1507ba03e43d18a210dea435450e414d946a333c2418a3d1abe1d944a98cdd12b62d9c614895519062f7c48a82dd141a274404c8087010a2654044859514320e341c8832d07fe454c5088211061e09fc11b83890206052c0938151144a4e4451491ad1442479c29490cd00d2161c2ff860d01b61f343948a310c8e053411e927a8b2b28d466784831abe1d944af87ef12b630a4769865311860b7450689d10132272450a839707ba28443d1830f0dea1d3c3a38d6709ea147c69a859527fe202c12187f300960a122cacd5f061e257c3f7895b18521e246678099132a0fac11f8415030e1654448c89107ad27261af8a35199e1d944aa8c83066e0c6c1d08271184228848648a1d146a256c66d895517be245466782dd013226542288521095227248e280489843357c1af8337074209c418d8a35199e1d944a98b1512b6336c76989551906194c46182dd141a274404c8c21078e2704a2f8f630b56289450e93670a424b4c6bb865b093e12a42398f3100913d8e05280a3010a15c47b181569843357c1af833707420c6c51a8ccf0eca254c58a895b1da6255448a865311860b7450689d1132a1e8c37a930b1aee308411b828d246a3dac1f683c90796102c8cf874e9aef357c4a98b1512b6336c7698955122a120c32988c3199e0b7450685ab02a6289450e93670a421d1438b94550aea110432e916f0c8e4ffa610cc21090628f46af865311860b745068d770f7e51542b785710ec203b419983b5069a10d43794d778ca6357c46187a31aee1d7c29f8d9d077d35de2418a3d1abe194c37a88c3199e15bc2b884410cba191c51887290ec21a8c7e88c610f99357e3ea8c209a5f0ac43764c21946a35dc51a8c2114723dbc3b686f712aa30642418a3d12a6337458a8d5f14220b745068087010a0224697838d14323eac518878b0ea61d543c18a29232e468a7d5c9551832090c5e58fab0f1543f607c835a9f5711b4121895b16ce357427f8953162a120c51e89d10132021c042899501121d543c190fd06da28a45128103178315145e04d2f8dee255460c8327090628f44a98cdd162a256c5b38d5f1422274404c8087010a2654044878b0ea61d543c18a291f5628648cb91a31462090c6ae8bcb06d21c5c27f83e90f9643f469751a38e521a8c3e2846d0bfe18942c08a24a32f08dc13692cd06d13eae2418a3d07fe0e043e38b47046e1c5c6ae8a309abf1db437b895512b6254c48a8c1916ce2c543c582dd141a0e5c37b80a7014a028c3a887530eaa197c1018295046e357c50c836d0206055406880f91b4e28826afc0a3014e0a5411b8483147a357c1ff8a310f8e1c5c6ae4f6f94721bdc04380850112454c98387649843308450e4f638a8614f409c4d6597be24547b74d5784aa0e02610ca350ca6230c290879d0dea308450887dd178a2bc2610c653118628d43d083c70f3a1bd429082dd141a029c0518087010a02246108a211aae454c578895512b624546418ed30e8a1c5c6b28a310db2191c5c8865d0406110414e83911432515418d945f0ae935962418a3d0ca6230c3d08b47075235926abcc211442120c51e865311861e7437a82dd141a0294051839701f2057c0aa85ab020628946ab82030eca35ec4a987570c8e33742c28a310e524d72610c65311861e7437a8c21218e2852610c4510a422bc44aa895b122a2f7c66d84a91393114416e89d1132a34a485d90d50c96192402480db1ec50b7616e8a390dee27245a989771f5630843c550ef879a454a610c3c705ba28e46108a3113922d4c4ad8d63146a04fc48d8d970ca6021c04280650112019c3c18a2903ba0f3431f8a150bfe0c9ca0e871527e60ac49c185db07853eae16e8a390dee27245a989770f2539d637b926c85bb27245a9895b184228c46b18a3521de39d42418a3d184228c44e48b5312b6358c51a891d0fde077432988c30f3a1e841e3841707d21f242ff841d05ba21fc04380850112454c7d58211232e28427d5c341068e0c6418d80e10ec22864510853d1f55465e4e4891d10fe48b473a891319ba30845188483147a274404c89950406082c87f839314320c6c1f6834301a203845108e89144a49ec7ef4e7593922d4c4ad8c21090628f43298e750f9e2b749f04e7593922d4c4bb8483147a194c043808500ca02240338a390e2a1bdc73a8f77a5aa454a73ac087010a022419387610f161e4c3c18a2927e60ac4a3487bf0dd9367e1e693e29a9311f493849f58ea6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c051821d274d26b605d8a2d0da602242a1853d11ee123457b449b84f6022451e89ad0a4e15042a1853d093623dc2468b83146926b605d8a2d147a1d8413d8d4f0da60cb450c89ad12ea3d8c6368d771c9d26b60448087010a26b27b1c78116bb2d744b74f5d810e021404485ff0c16181446293ac9a9f02ec5168d4f08be2f8a699c2291a653a9e05d8a2d011204fc753857508be23dc798c48d17053a9e05d8a2d00c63a9c2d7856b17c603f2753c0bb145a1b4c031919917b60e7407e4e8d8b5e39261ce877c893728943058a1d0f021e2c4ba897919c231b46cb849a9c130cd43b0427b942209ec3658a1c9aef04fc2ff860b144a3a242d4877d1c762e326afc3ef246935560438085011214fc7228783145109ee13d8a35010e0214044876712aa30643c9878b0f0628a429f8761064e43ba68dc1fd04cd30160fe8760942b08dc60249ad9f7e454a3dbd3211251165e49d87dc860b090c18d8521008e2be44428f03050a0a0c1b690c1094e0c14102842108ea51d213dca1d142209ec50684838a4207743ee82dd9d1a250213dc089010e021472a9153143a053629092d90fb902ee04380850112120c51e82dd141a02ec2cb827b0f9e28e40a68e5522a626b44ba87b7135a25dc7698975122e02ec0a68483147a09ec3e78a39142a165c09f82dd141a0e743be86a50daa287451885210c8e19743a284410e2e51542b749ad8112021c04282dd141a02ec0a68e5522a6120c51e827b0f9e28e42cb92d4829b120c51e80bb04f61f3c51c8a150b2e0b745068a21135a0e6c3be86a5029a284436a8a1d146232d63239240829b0b7450680bb135a0e6c2418a3d04f61f3c51c865300ca019c38a8597029a021c0428089196a2d4c48a897712721e2c9a28f270f060f1c38b876114520d5437681f727e532d605d89ad090628f413d87cf1472285416e8a0d07361df43528597029a32d449c8c190f164d143a8946e996b02ec2418a3d04f60c3c3e78a39142a0b74506839b0efa1a942cb946a935b120c51e80bb04f61f3c51c8a150b2e0b745068087010a022465a91528f6f26b4508427b8112021c042827b22a61edc51c8597017604fc16e8a0d142a346c81787770ef628647b186a5073a0c6c06883cd14224cf4a2f82110ea2345a68dc7b7147202ec50a8089010e021413d91530b2e0b745068cb5a88a0e7450883cd25aa084435f925712e928562cb80bb05ba28342d785ad1442289450e85290d7a114478a85550ea2392213dc59701760b745068e551232304451086a50b5a289450e85291a3a11445188d650aaa1b54460893911c628445a98d670a42435c13d84a88f6f02ec2418a3d027e1e841e3814d0ec2165c16e8a0d010e021404487b722a632d46ca8a150a7e14f43bd8633073a1f245088ccf87d2403265ac089010e02143db91530176120c51e813f0f420f1c2cb8cb51422084435f9257113e24eca054cb5890628f405d813f0f3a05343b082dd141a02940518085073a1dec3bc81550b5a469c064813913430ffc1c047b7829a02ec3b085270b2e0b74506839b1caa246451086a5143a11443db83590406346c86b47b781760b745068483147a28742908e551442114409f89190d4a0e6c0a687610a4e1e743d0859701a20d4c2ac90ff11c6284476987dc8b2f02ec09f86f50b2e1bdc9eb45978176120c51e87cf0dee28e20a6c327029916562d68138829b165405d813f090628f43e787a1078e1e7437a8089010e02148a9832d0632194c0328333075208cc0a68a1112c22d1c518459594721bdc0448087010a454c19683190ca601941e68333046605345088211068221ec43c8b5312ea1afc4d0414d81760b7450680a70146021c1ce9463053902ee2ca8a191c060214043808905ba28340a680a5014632d451a8ccf0eca254c66e81550206165450c8127144a4e44514859722a625545ef89d101322654293853f27e628840f28d5501c6036c3db86f90df602ec40147b78112021c042859722a60b74506814d014a028c2ca8a1902aa049c5128103146a333c3b2895319ba161c177895517be24544e88099132a35947fd87b70cbd355616e8a0d0b2a2864052814d014632d40aa8127144a28d4667876512a633740818085010e02249c88a290a7e28844aa8bdf1af932d651a8089010e02142cb859514320534667876512a6337416e8a0d014a028c19687611b2a285429f853d02ba28a45128c2182064e4250ac5631b29165e2ca8a19029a28d4667876512aa2f7c16e8a0d064a1d842938a1506b2034407c8596942b28542ca8a19064a1d8416e8a0d146a0534667876512a6337405280a3010e0214044835302aa057c0818127144a4e44514853f0b6128562ca8a19064a1d8429382dd141a28d40a68ccf0eca25545ef83572506230e06885978aae28822cac14d1abe194c032859511860fa42cb8a1507ba4e7c1938355139307dc1174597890628f446183e90b2a28441878a3506be0534667876512b630a44aa8c8305ba283405280a3010a0c6c108827f13820d1411b8243078e0344518815502be1ca43518cb50b2e04e2461c595142228d40a68ccf0eca254c58a895519060b7450680a50146021c04280891186454c18d821106d63a9c1a248c39abe28d4667876512be1fbc2ca8a11061e10541e38d35029a254c58a895b1da6) (ReplayFast.packedGroup 6 0x16b40af87dd0dea19d4111834f118508f635280cb146a02ec51686d70da215e446292ed060a3774781888515f220bc7888a2114622844290834b14324364192838f1b0e011c860844d088633b41018223050e0a0c9cc830b047a040c6a5814499db0c9466493f500324e621a5c579118a4bb451080bb145a1b5c508834b0b2b28340238dc2869702ec51686d714221b4451882430d4a0294051839b0b5a057c0ae80d102060db43ac875b0d1a156424c8dc2860b22144178a21146228442bc80a50146021c04280630112454c1a5831b04860c141b68a0d020616b40ab8d950202168c00d848e869728440448087010a454c86c80e11ad9032e3528ced0ec614842bc88c50b2a1bd40658a3d0fa61e7451c86fd0dfe34ca065c5950dea15e446286a5017628b404380850112032c3d18675078e080c1a5875f0a8a501c6ce822303ee454c4e08ea107890d2e10183c7010e021404487610696454c4e08e06819714842ca893b120e1d8c51c87d50dfa37ac2bc88c50d4a021c04280890bfe1f1438b874d0196180c303864503b65102699c579118a021c042808918c217fc30280cb819628a2630c9830f0239e448389d10132265477f86430f622004971940e8b2b24ec29086a5014e1d1451c80bb145a1c5c2bc88c50e0e1bb48b5867503ee0ebc461434992e61bb213dc0bb145a19bc33a82910b6251120fec5ad02bd029e1a4897518da393c1a4897b0fde25e46cb896f114e25d478881fd066e029c13d8a21017628b404380850112165411188c3144a14a42ab876127e628a43c18601219618fc90d81dd03aa02bc072904902c9230ea03876090c31e0467445959a66284451089d1013226542ca83c70ec2149c4308359073628340ee8d430aae1554322863f082e0c0c18480df09a220044da48618a4e230a2cac06306aa0d6c1cd80ff0937030c3b0434983fa029c13d8a2100c602ec5168087010a02243c58f530f261d4c51483c709360d2451a839b28521d821a4c3c7017628b46d380d106920d6a24dc0bb145a0d541a4c22327f907f60fe8089010e02148a98f1104e907f60448087010a454c0fe827592ea4b520fec349146a0224043808522a6029c13d8a2110f2338413a8a251a5a35f46c48a0d01a2110424d8761144a0224043808522a628843c480a50146019403193f30a9a16540fe81550206443c51e83ff07ce3d5c1c04595817628b405280a3010a0e5450c8139079a0c6c0ab83410eea417224dca25017628b405280a3010e02140448a292722040c0aa8157073a1dd483b84958a9e1d8213ac089010e02148a980a704f6288413a8e7f1a5509d62bc888510f22be41a48a350112021c042915304f602ec51680a50146283486c85ad063651141ce8a11079a0d041a1820301a2055c081836d1df6090c13a8a3d1462370c394910486930224043808510c1029e13d8a2100ce018c3c485fd010e0214044875f014e28d4199833511ee1da44aa895317be306466e878b1ea62bbc3a98a29147a155426285dd088210fc3128c610929029e19a8327014e283413d8a210112021c0429153063238a2053c089010e02148a992d512ea3c4443c827b00c604040538dd50112021c042915314220c6451080670f1217f405d8a2d014a028c19681fd079a4b5483890c906820d0c10280db0692055c2d68775144a4764339434992f2365c50c89d1013202144ca810302a204e46ad83eb07da0ccc47b841f1a8a1f6458187ff0a2618f43af8087010a02242ff86030b3e28a421c85dc83fb018c08080a50146021424d40a784f6288403380630f1217f405d8a2d0dae07f447b83490112021c0428d3322a602ec51686d7063209ec51083cd161625d443c80a7073a38a450640a78632029c0518f450539126ea22859502a90d260448087010a34cc8a9875f017628b43c08783147a28a4262832d026e177450c83bb0bfe18943798a250f7a2d2479e839d141909ee05d8a2d010e0214031808904f60d2451a813f1a6638b424d8783145214fc3b08333066a23dc07e845f0ae9126e05d8a2d069228d409f8ea704f63a24512849b1462287423b8ec30aea117c36b876103fa3b7619a88f683fb02ec51680a7014608740fe82969d87022404380851a66454c8868edd11d53a9e1a48a3504f638b4699806301fa150c6d94e2d817628b46c6c6d71d1935de1f78b8b19c934ce05d8a2d0dae029c0518d3290c321848a94d558c1e315a1a4cbf50112021c04283491eed353e07c8991872e0d621a4c349093628c47618d551d150d2624d827b017628b405380a3010e018c00d801d08be15044c88579118a15bc2ba85ab01fa08a43b08da1069251825fcc0f90b69264605d8a2d144a126c5188087010a022450e84930d6a40e43b284ab12aa236c4c88a290f0626b629886010b7921865fa92d4893709ec05d8a2d0f12126c4d6801b08be15045f18d4f146a21846c68a350112021c04280bb145a2f8c8a986d30ce6080c2b785750b6a03449e38bf91431218603188610ade15d42d580fc9a9f04fc9768ea6935b126c13d80bb145a1b4c04489ad091a426257bc3cd1c5926b613d849b15ee23dc4d680bb145a1b4c2bc88c51aee28d46a790989aef36cc7444d4f84f611b42bc88c515ee23dc4d68a1d0ed2256c66d85210d8e127c2208db30ae92bde05d8a2d0da6)) (q (ReplayFast.packedGroup 6 0x4a6c3c54edd80de17f2766c6bd08a23b32761c0630026424a753c78b0f063a8696a8a749cab39545544e8b8c8e1fa272aca79271a293a58ec52d04162c72727cd130bca17740c984e50bf938ee0ee8cf31a5538b612c83809c1f066c1f34e07863614a4323924f0eba23c46e6847d08f621fc47583eb07da4334407808302262db43ef886d041640a41a04dcd8a5237343ae847d08f6222c7554de9880a4a4a61cc62d1871353618d810d01c207745a88d4d028537560318015002e004c4a54dc3838e2e026cec20318a936567148a3e96432acc5908a5e9b0f0bec4614d6d9c52290a461c0631185356e7148a4e8afb1ab42be4d4b8eae400a6a0c5291ff532d63558cb493fb0cc44fe45f980c6063c03a45f58bea01c42fc4cf58eb24a2265ec6bd27a1325e35e947e84ef009c13b4c378d6e30da63ec03b24f5318601c907e896b12d49d14bb7937e423251ec6bf23cd259e3568966947310bc7fe4a358d5a45624dac0a1136928c63c29226945b00ec91b4a2588464942510c32d24a528762818c7c9433031491c4a118a0a1bca506c063002a004c00b891093a33c5454049958e521bb24b5c0c5197923de0318013002e00544f648c580c6325a461c0151e9516565568ad9221e2ae2031c06314390dee1168674827f20d447341378ea21ec205dc3750b0d029e00c82231991028e9be898081330f3471140899f42118a043c3ef048648d2042c3c71381019e6cb8dea80c702ec5168063026e117c2ca837b00ce4f9c3ce87d3010a1b4433880870ec207e476e40878a7a0262042c1370b2a28f42908063088228c43588719010a14f40438a24810b165451e8a310e321ac40448063198e02ec516837b00ce04dc9f3879d0fa6117c2908441010e28942d480851d11021e3058477093e478c45f40858b461d8405e941a80cf28e42ca87d1017628b4031813708be0dec043808900ce028c263896b1dc61cdc4618085146a15845d540a39472029c37f86fd0b2a1f4405d8a2d00c604dc22f8a3d06f6148429f80850e2e1c643768a3119ea3d740518a351c8e31b463040a3817628b404486d1207e423c24640858b2a28f409b8a390fa20dec29088c3146a028c3c08087010a02243d889871b2e190c0ee8a0d1caa38b4817915314224dbc50c40a3827e02ec5168a3d0c16028c89e8a249187165451e85210d8e391c88c9112826f0214043808900c611042908595147a28841bd806708c610d44618a29086e1bc43b083bb026d230e302852b20ca18f22cac37b00c6110404380850112019c4628a35027e265451c85951442118c21b84350ec21bc41dd83270bc6454c51483cd0a563c4c350459586f602ec51680630112019c22f85950a7e150c263938311ed165605d8a2d00c6117c1bd88c5146a265451c88c314621ac40448cc70a42110404380850ec23a2c18c8bb722a628641e6859513a2471c51249d18ec22edc09f808900ce16a474485a31d82030471d862511ee1dec3de8a088b2b02ec516813f11822324641886706820d0c10180d10ce215c436b85af0b2a2842462c37b118628c4290806308821b1c4628a2508ee127c66d895b0ed12316462834f0a7a0ccc4e848c586f62314031806708c610dc21a8c2b8de20ebc3b048c586f6018c03388c5003a118c6158d3386661d82615c01d0112019c29f84c7270523160318067118a10dc9e28462918b1b1c1bd88c3146214840318441010e021404489d114422b9c4aa895b1832336c24f8477118a1e8c3b08a39064e456c673915293a3018c05d8a2d08be3b743b048c380c60224033872915f61bac3768463098e14fc4618760934307546a04995827e1f3c3ce48c383fe3b721a7c53d0ec10506302863c81972f7c6c440a5a6224f22051c087011228f439b86ed22ba1baa04cc0890a86150424688f703ea1a7a032c9730779018e03180bb145a0dec3374063817628b40658a25028228d409f86d1146211dc031837b0cea088c03280990b02149c2948a210aea0d3c3b04099827e413c032c087010a02242ff860114524fcca0e4063828228d40658a25017628b446186a5017628b436b8a110da228c423b89d1013201944ca86691baa25cc11681f51cfe018c5ca8cdd0b02161c304860d02061bb438b86870d1e1934121907f1432041c6f4838480c702ec51686d1146211dc35286d71422022404380851baa39fc3348065045a00644b98521014a028c03188bf094e011c50689a1124e235c2c085870c02040c51487610a7e04040aa877502ad268623b8521117e129c49b86ed0e2e45843a641418196289405d8a2d02821b4c4d0866918564ecc51e4c2b8112019c39486ed0dd625cc0fb832728061d824d0c0bb118628b20a0c0bb145a0504461c67506f702ec4618a2c8283032c51286a5146211dc29080bb145a1d8c36f82290eca256c66d84a705220a2c3348203185628f40a08a1904f70cb44d041418112021c04291530eca25746cb895519061d8c4e0831b078e0d140a083cd1471050605d8a2d22d60dec2f4864504f605045064c2b8c161db49d88952860b16245d08992847b0c94093838d0709032e35280bb145a019429080cb146a1b5c508823d120e24ec182830f0fba1d3437a8717167219d40fb86ec91871bd405393b48697011c6158dee860b28442908e0f017628b405280a30736) (q (ReplayFast.packedGroup 6 0x1f328f9d29523e536962948da50ec951d607a8356a8e709741c24e138c161e045fa878f0ed2254c4ae8bd11b2e384c4c9546f9d124bb40cd84e700e951a6a3485dea8d714fc68894698bba05cc25e8074a0930f34948841506824454139824f2092085aa31c885108e193475554618a961534488545f8dba2462644c41519120d02a2ac5a91d813e1e1ef8f86a88b48a412a8040a8831e7c3ce85f10019419622890651e25398673087b2a85334d48cf541d8e121b4481f869d227a07ec379541b89b21bc2a07c30f23a5502e10d8354a0831a74820869ea80f1bd46b45403844619d29ffc2ad00294f6639a87c69fb3098c12a86de8acf159c1f183e51fb1159e3af835b1fba159c61187a2a7930f0c0e1817a9fbb1d7c07d835a9a1714f46858ab32792254c58a89551832150c2a0801f0a7e2ac43af8fdd27b22ae43c193ff28061bd43c683c7280e1c2403a82b104020ef41e18a21046e0fa40c78a8506b648d4539540780de0a941de83c3080605eaa01c53f0a8614f42a0801f2792255460c8d0b15663f749ec8ab927fe19d423082b10dda4e0c39784c6a7ff2ac41118cfd14e54f6629e8d0b15664f244af87ef12aa320c2a18541003e14fc3af93d927fe080c0fa821d0442088c52f8ee914e60c3c38387a3078e0f8420a8d431c460fa45248a85078a0e24091817aa7ff1c1c9fec67508c215949fcc7a327ef0f849fac3df00e93f6603a8c231fb14fce1f78a84a7db2e143768b3105aa4f9e26e87149a17342c7eed3c912a62f4429e8abb0a7e2ac43c285430a82007c3af8fe718161ec41f487171e35342e29e93e715724f649e4895b16ce150c2a0801f0a7e1d7c35d8fdd0dea1bb49c187170e621cbc7f78d0b002a35743df8237077a0f149cf8201078e07045398203071227045424fdd8a7a1aec9ec875f27ce2ae49e4895b1da614fc2a193ed077a0f141f08fdd0f9a1c5c3a2852115294fb629e86bb27b24f9c55c93c912be1fbc4a98b1512b63b4c4aa88db190624542a18541003e288c4f789b307d20ffc2018401150a005427693ed078e0f841ee83df082e105403a8a73061e0c34264831b06860dac0c281a71fc14fb629e85430a82007c1ff8a8507d21d7c29f8ab10a4e4ecc1e187a102c21efc5c284ab0b8a1d549138b2996520da29f3d3c912aa306429e853f15624f8e37b8f52a7c311042bb53d98a7a150c2a082b1003d38461aa8e1106b54f263b386a50a7a4f2455a93d90d3e1504820869ca7b314f49e48ab50a86150400f825727af297c3668a94a7a30ac410053c98a7a1ad454a53c788ee185454b53c5857e4fb2878c2bb21e14f060bd807503860f7c15283bca76b2c3c3d152c7a58e298c35b8ac6a58f1aa43618a6480c7018c963532980c64ca29b9c06326e54cce0319332801b018c0064c2380c6308a833c06320cd3e260318f889fc7018c7f14bb380c62eca619c06318653f1e0318fc69f3b018c7ce4f3380c63cca78dc0631e35005603180148027018c009401780c6005a7f2c0631fc93ba60318ee89e3b018c78e4e9980c63a62599c06316652e1e0318b86809f018c0274b8180c62e0203ac06300e92cb60318b2c961f018c5874b3180c62cc29d9c3c3077a4ec60e189c4a03714a480d53af8d52084c5c882bf06814eb632386a90cb94e9e03185eb0bce01d29d1c0f9032e0664941875f0ae14dbe1688232a6bb0f149abc19102f54cf61c89072a6430b4c1ad513f80c6005c89f4dfd80c618a43158dfc97c335145f08800a623018c11492650ce6139c9945307972a2c548ac875906d94b4e5f99352a527018c9ab528985aa0b4c1ae527b80c62c3c376526d80c60f841ef83ad00ea2ccc25e85e0a287018c00b91429b87018c1c2869f1b861a72929c5ff1bd5494679a8744a49f49042d0853d0a9203fa920c0bd026148e620083bd05ee1f327c7c1cb1f1d466e8cd858699eb1d5467a48c78e32231c65352378bce178a8eec3ef0f71471e8e2854d0a96252c3c089469d6f1d543a9860b1d6d47168b08ad90f062b128b0c7810f0a2b0a3cdc063218e45bc8e286f50e0e1e6c587870f03260674193916118be0f0c1ad86e505ea0ac4101822f13620e2c1cb82890522471c8ee922715821e1456b52278ea2479e35d8d7aa3bb2b2455e8acd1e2e29328e3c3e90e0e1bd420191cd238e1a7456e51c78ea21f1461c85ff238e197c5648dc9149947360318013002e26728e3cb5312b6244c58a87550ed62a3455b8b5114a147161ee879ea34f0c348e651a39036208a8cbcdd9152d45be03185ed0bde00347c4516180c60f747c487a122bb06741ab515b96ce261449388d70e32182c9e08d26a2b3090c35c868ca27b140c21c84c6a22704b41c4510d843a3f5a882c335066624fa87fc01b026543be39a87cca1b30ee437850d585fa0bd437650938d82114424f508d82e60f0a83fc5190e8941264298848a053090c1248214a01b0f3c801c30d08293ff61e887929ff71474227849e9fc31ffc401880b109a258c9854fab8b8a16f40d891dc9f4311b49474f778a0a1baa095c12b01153dd60e380ce9edf14a478a411d823a022a726c7811c992d763c08b5d15dd3dae31591529ec702e40b24f5d83aa467a7a5cc9714dd3d1616883bc9657018c26284bd02e605e403a8b2b01193c4e300863c9dff191c37b85291dc7) (ReplayFast.packedGroup 6 0x563e7a78fa7168e18ac3de928f0dda0bcc47b558d8e6a096c351558b844a0d52ac4d23f151155f691f8aa8aae30a9c37854a995722b446938a9ea6b711ec2c050d99bbe1eea4ecc15f13b24d6c0ad4fafa392119427285dc8f87084453e44919f5e12443e184e521b219ac36886d721f614fc9d39585080255f2248c4911f5f10d42a586f121aa2bec1dc85e5039652a236dc2a90de112463e19571274e124436d90d90da656126decacd1b7a2b6236dc7c32ae24e9c29f86db0cd61b7c4cb957c9f4b1d8419a83331df91b6eab8849113e214fc36d899708121d8419a8333011527c629f8e0289231f0cab893a70bd215b42f5957909ca0fa4200840303be436433595652b121b4c29287d52b1612447d78fa500263b0c8a98dd5129200f44f8558b8c4a3e8c5c087c4ab1355c486c866b08021f0c9d3853f2af9561e55c8a7d151e323c5294fa58c521cbc7d249f1879a055c4f8557d862a55f43b04fa38c4a3e8aab2c3272ac9561686a82a92b071bb437884c30e6d56060e38ec2aaff2ccc1ef8fc6aafb0ed41d482d6aaf7172c375850d0e6d55e62b48d08aaef4d0c3c75575984a004aab9cfa70da61d8439495451a361a8a4f8c9f124bd55c668487c2aadf512c4a7556d8ec238c4195808aaad72abc53f8e3b14a955a655685291571559e0ce819f06b5551e1c59546aac70bf43e2553584020232a86c38d2a8d52a62868016a1b31f0c27284649f5f0a9c7d780149c031f446454b418eca2aac6c48ab68f870fa4352950d21b24354a0d8e0108be14fca9a87c32952555c047894b128e1e04aad86d10e6e2d023e1c53f29521f0c5a0cb410dd952a629f8d11076e1d82a0dd16b07be0f841d5941b00e93806ab181cb21b24354ab3950d07d21a94aa886eb0a1a52a400b8dd50f023804aad5567aac61f0c37586ed0baa2d02ab1d5512ac55596949835aa1b3559429f91c921b2178aa23c781288d5596a868d132a564f4cab195650dd6143400b8466aacb0bf457d808caac743642f0555b8026556aab0ccdb121237aa5b9c76d16e6409aaafc1c3011615342ef555d95922b5c56a923f159d556e4a385ff1a322522aacc9491a32251aaabc0130a0a4f4e2a693d2a0934a5c8244e178656385aaaac5a70b3e16b450c55538a4a143aaa8c4d9086a118aaa7cec3198e169aaa6c0591335552e293854b0a9a253c6068948aa9352ec2d15547864a0d62aa2c4330919550e1cb8356a6771b5499d5541807e4e62a9fc6290bba54f62a5854d011d54ee2a5854d011954e6788938caa2b0f3453b550daa2a5434a9a90d5002954de2c9848caa6b072c0e18d10aa1b545400e950d0cd654cc00a81770396178425e8462aa670ccc17c953185560802a97c40108060052a96c7b50f661c64a8e552b8396070c2f05529880e101400a53798a0a4de26b0cabb15a635845504c05980a1a8a010c0210ec9549e0ad815d032a0402a8cd5191575549656b8c0d155d502e1cc940aaa470e641aa552195b2182c55c551f8c162acaa8ec60b1569546e5358acd15a629fc73a8a90aa332a845578dd915a5545e55d8d89155d54562619382aa27182c55b55118fa61e72a87c01d08c613649c1550d9a264e0aa85c3e100e954261939170aa0f1bd43c55505960e0da2a81d23f12194236949908caa03071c0e083c4a9ff0be420454fd8382031409c54fb82be3ef402854f98d522ec46ae54118a965042a53c015294d53de37b8d7a963b2e4c59e855d163a15523fcc3270ff145168a28574a9eb17a486854f39b1215542958ab0a9e318b43179298a9df1d84194832b008553b612b94aea9d71a6c35186d304cd53a636994e7843a2e22a72c44117c5538e363830f24cd53867698cdb0e8a336424f54df9a1653762d593a8a9b708941ae54d98b3e168424581251d85470e0ed81dd2385225e44b83f8a877306446d943aa9af03e48a74f5d9eba106a933d2671acd5356369869ca9a70be4133492f80c224bc38254d186620cbc1a654b99f9a294aa50c699292718bc31694930f821ef447b862f0c5a528413294b9065e52ec35154b984ca0e24a5c859d1fa95286198801304ca444aa49c6990c5a18bc39487c7080a23da34cc699292650da34cc01929421a64202840729291a66a5083310f9a1a648895493a9261f34877947f1e4a52ec2d3947d0ebe01041c45493880a101c3df9493292a23dc04794bf299f0dfc35154cd92ee2c2aa65c32f011553263ff8c5902c9531e12c8388a98b15cc50280fca9870e44a5e54c18d821db2a5fc017090a51f2a5ec40702460e1aa5dc489008551fe097947ea9734d341c4911328fe52dea55803ea69b101c9a654b5879a105aa59c48b1e3a0fec1fe88f6a953528ca5454b19b0e1a7aa57c6d30d3d52b645c8802a957122435154a98396143417e94a78026005c4a354a58392526aa51c50d03960bf400a512183ae4482a50c12d0a92169aa4fc38529361a8aa4ec5490a8e251aa4dc72d0e563b0aa4cc84d10054e769ce897aa92f0c941c58f28a92b122424580130085524e13180150e663eb2a48c0170026005400f54898c5a5222a47c6c914c952363ea87c898e31b24638940ea9170a6c14c82cb0625522639787cca90f332407f948580de08baa41cc191ea52e9e0238ba6a903088c1ac547f8e661cd4761547d9fca151c2d3547b87fe)))) (q (q (ReplayFast.packedGroup 6 0x1ec44c18f1118da2d02ac7d5bb15a955e62e483b3163e0aa49d3556f86660a941e245c987661244abc85cb0b92110435295952b1e0cd437889491dfa0aa400f93a72add563e2e48760a63b4c7453e550f8b5e4ea29fac6230c4e005a98eca9f155a29a4565910914a50ece1d984350f494a7e5418d39148d3ebe538821114b93d063d1845b27e93c3e1f78a8c9a2733945444b3f8a52349a3d2c54b22ea4dec233d503002d0ecea8783b31f5e0ecc233950f092256543d283e107be1e7403a87cf0ede13649e98d128f4b1244aca85ff07660f1c233950f08821a943d28f410c4a4c74488801f12963c3c48686470dee19744898b5319ba25dc3c68753167d1e96a87954f23921244aca84672a1e1b449bd94530ec10ece233950f076612447a387a30f4a2d5c2ee85df28d224fc01f808d011600f40478043129605cc15483bd0dda0c6419685a717761f2494f876f0ee24ee407e89330ae238a44a74bbb8e6e1b448e447a58bfe12447a384672a1e1e947a08625263a244400f8f0f1775511e1dd86f09e1f110435286d70ec2380c47f89452646148423b8243093e22fc5ca8cdd2b1e1a323d2d50f0f4a2eee8e485e316e33c3c37847a589223d1c233950f07661b4436b937b1c0639642ec83bf07820cd4157808b288d119e233950f09221a945b88bbb0f4a1104aa784d927ee5654a9a931d2b2d1e962338bbb09222dc4aca950f08821a949bd95d927a6575437587bd0f4a565aaecc467177612445b8959508821a942ec87a3077e0cd4acb5595a706176470e4f4786663d1a5ddcb7108ce543c24884410d4a19ac9bd95952a9e13649fb954f0bb238745dd9535aa9e176470e937b0bfe514c1e282a9055e01d40cd95d92a6a555aaecc9491222251c4a587192bb1514e19a83af011a514aacad16b2b2a57445ddc625263a2eeaae8c5ff2baa1764af683beab2b0ccc1588f570401563e3ab8d26aae70cd41d78949128e252cac786ecaa9f57442f14e1d86663872a9ac1c9019d4c76315833502f24dc4aab4b7188ce543c248844116ae17742ef94692bde130c0bb82a92a9e4c741de8333129202345b8531d855205dc5ab8b7505a254d40bb931d227e2dc6506959516e22b9aaa7c3b32bde543ca3482a90bbe05dc2ee84c316ae119c24886a50cd61bb438b95731f5e0ef416b8333065a441418083112a9e2524488894b128a253400f8ae7079a11dc4ad895312be2d9c66e87ef0d1e3e0c1b28414aae7543ca3482a90dda19acab982d705e20c52ab9d50f1f5f2dd43b0446789223e9c4cb846706660ac400a81770789119eab9950f1f5e3824233834d0ec157bea8794692bd70f7c3d14faf9e8255cca8786a523923ebc9e986eb0bfe25244a3894b2b1f1c5caec4f419f4e1244ac787291e821232ab9d50f1a66543c4cb8e032ae65444a8789971c0655cc35295eb0bfe57baa23c5ff2aae454ca5392991baa511c8a155ef8ec257b619a8949128e252c4de95d8abd7543c4cb8e032ae61a945ab94690086252401f894712960aa43b386ed12a61c5c5e885a7165e007aab9c4910e523d04ab955e98a12143435155e7866654c41308014abc70a94100550f8a7e119c29f950f2bc615342a2875f0922110435286d72aa24e0c3758041128a00fca30801f11fe1c5c1c4847725ca14845dac243176957965698a6b15422aec548927d14a9578e36884668f871f0c534550f8a8a14fc2d8950eabc30fbc54555dd8ebe5772a87c53f0766153423180710202149c22086a52a1e252401e894f127e00fc045802101c2077c0ab8932aa1f14fca8755dfab4a2a121d9c3b32a9714fc6654d139dfa3c621d9cd09064e552c2338eef07661b442d843b3864e1244689954b08ce3bbc9e9846300e219ac2d883b32b85577600a82532a61552eaa58466abb7005412f9530ab2f2524046808f0116565aaa5c4911a264f4c193866b2a961b4487d80712b86575c7d183b3a7a64e0c378894f128a244400f83b30bc217fc6ec554b8922344c19384410d4a4e0caa58760aa6354c400a55d98f0238faaebd383011e575637595030e6d574e2f095d187661bc2689c32709b2344c949866b077a317cab282a90bf146ce046808f011646caae7cad1159629a454795cd8e32223aae5c26507013966a81937b1cb1572629f8da0ab8f14a44be55c5872a0e0aae1c35b06aa0e6c07f55c18faa2d1a7d1cfa31e82142c24755bf95a22ae47678a9eab7b048c76155bb955a512c55c54d1a9a21d82adcc509091d0316062803eaa4b43dca9255b7839256daa89d51315ad56de0e085e0a1ef43dc55755b581ee15c29bdc4c326f556ce192838b06a954d63768d872a6a1cdaad8c04f07460a52ad7cab51b32293aad1c75f0712230cad1804085731d3415c8744ab5b291c8358a5c805f00bc53255ab8ea23282ad4ccdb1d9d2ed65da868e9777007c4a4894512221d94290847717752ebe5d789a2ab4f2f8458155a59502349c54555a38ebe097c1c455a195522a8c6938a92a933526410a559f861e298aacec8f71faa27b2acdc24b2b33044c63e4b6f96de1d9aabecaa72afa2ab2a81c6eb05ee1bc28d9c0132a0536f656691b31b79540e6ea8a0d002a540ca535597978e5652151c731054556560098dd5141a005448686f72759564e55c8aad14fa30c4529559181221cdaa65c3312995) (ReplayFast.packedGroup 6 0x1eca6a8c55d0aaa038c6a856478a7e15bab22c3d9044a590e19383549e1b3c343b25641809212a2b1fc4c512fd3b7e76f8a76ac7b12f49c15323897a067403a4f75866a4c8c7ba8012ac77423425e86f0a2bb457403a508d864e423403a563985522ccab1bc0df028558d62a28179066a4c8c61383c50c4e0abc009563386663c6ab18c33526454e3e1f8938eac5f0ff41fd913eac5b0754320546ba74e51aab15c04b050d58a66e48a52ac4f027404f841aa287004c8a1562589e21a1aa85d6211f0e542ab11c00d0f4558861df83bd02e65852b0fc95d1b2e255448a81dd11d2191426893acac3b040c0a1561b8142027432256198f02183c3088b03262a2002b0bc2410e4a3572b0ac2a900e9584e4aa8c192629584660c870115dd583e01d80390d1958365999468ac171c94a0bc3f10f650c261849416ac131d946ffcc6d19252ed635284411bfe2ed2b03c1db0c81272616289c8a71f4c549c748e591ca1e3ab01c4530e0219722bdc1db0c8912be27c84ae885713f42bd842b08fd42563919094810b47fc04287070cea1c1cb0182d116665442b02cb330f45580e3e98fc6ac03040c7c155ff820e31f2ae8c2291fc619d2addc11f007d560e3348709265155fe07a835caab319343434ae98a7e2ba212fd1ef2ab2097cac1515f8fee457a757c4771d5e3e0aaadc53f01f656ea9f2c1b527c955660fd91eea50b193c9424edf9dbe1d9a8d7c241235d4f960d58146a3ff199c5da40858d4a0214334870920ce1c2caac86f527ca2b3c56b8ad5153a1c648ff555982e60c9c94995670786555c37385ff2ab147fe57789770a4247faaacd3d30bc61d7c2a583c3077e0ac41f491c72ab1555ea3485e10ebe1b9c1e15535a8a61e045688a8f0e324772a29c7b50f621c64af053e58ece255460c93e515b24b5453f53e58ece255460c8aef15a22a7c38c852124d13c3e7878ad69a234e9c6885319aaae2d5a95cca9f08ee2ae225fc3b7097e1792042c3b3010a19d44a492b9166645ac1f08075097a4f4caeb52b985a25614a29916a9b5f55fc3ce45d587fa0fec00a45cb866a4f92110ccb904562cca042c3b30d4a08842ea80851292251c2a6931926f2172c86a81cb294d25262a595fc8bab17549bc85cb21aa072c89f422186664e0c15895f9097a130c376822100ea1cdc0b990d51c3917562ea854b0a9a25222ead5fd26322522042c3b30d4a0214193867504461d842a5854d28c2575c3b284bd0bb61c644a9929317a2317c1f491c70f650216352808526f2575426285cb07d243540e580151baa1e04aad45cba6f2575426285d90baa172c25e8e1d2a6a5742042c3b30d4a36bc4ad808516ce1d443c08ad10e321a2411b92b90a9615348e395d70562130c2ed9600a57357f498c95d7129612f42618333056257fc10040858766254c5e88675010a57f498c92b91296575c56882b1044212f438c946900ea1ecc1f489cc810b152c2a695d70986176c04282b12c03387437690d50e6d02162a5854d2bae176c261875f04061a9449f808d007e244439b87190dda1ecc4b983e927d20efc04292e4a5730ecc33a8955183257f498c95d7257212f426182b12bff0884376946900ea1cdc86a89cca6330cd40bc932316ae1794ac290d5097a130c03a931900254ae61d992b92bfb131421f86eb2bf7142caea55f9a7060ac410084c30dda57de17d8736abeb22343d955bba74e15d225cc54b0bbe17740b984b900e94c8e0bc8b5724de0efc2f293a7033e136c2fe5319838e4c6289fc013227d4c660ce80ce9e8b0cb49914edda1aa3d7a5fccf4504592dc600b8ec3263112462b78bf90ae911a60398edc86970c6c121834a88cf0b441f343b3976a11a41d984e50b9214fc36891c908ce2dc2234cbb508ce12447a78468aaf3152c00b81770bc911a61d98469166617a4add4ed59de22a82234c3b309ca55e4906846709221a94234853f0ad24e9c2cf95f5086a3b52afac46907661b6c9d3446988d255e61d984910d4a55e429f8569274e117c7d28ed585523b52af9c4e508d511a61d984e508d2152c2338e4eabe30f3453d55ef8c122db22e8c75f0ba249baaf6c5211525579687b95e4ab77554436d4bb5976a55e61d984e52aa2119c231854b0bca064c36d8074aadf29741218a82976b119c5da853f23922dc65b885e49f4721e404c4bb588ce55e4248956f0f9a1c5c1d985690a7e110435286d708be1d847d18333065a0cd4991801f128a244447f852108ee2ed2abcc3b309224e9cadd9578abb3191c650556faade0ecc23384910bd25232ab7d56f0db155e6a2993a6aadf0ecc9d3849108be514e36d82a90ba6130cab7926f28a60f02ab9c043007e169276ac5e9274e1bc42e9956f24de0f0419a9573003e182c4a345c98da211aa233d5d908ce188c31285c90766172c272846b0da25752335ca9514be37ac290830f1daa2422233d5790c5618a41d985cb09ca5764335846708d119ae1d984e52af2576431586290b9619ac23390faabb30ecc9d3958f8b961b6aabcc3b309ca563c23583b3274e55e4addc2a9163d55e61d985cd092255e2acbc2a90ddd563e2e483b30b961b447e486eaaaf355bc93783351e31549617b82f30d452d0693089748b9317241d985cb08821a9457d8b1f26f2540c38b93f5002e55e431585ff05522ccca92958f0f02)) (q (ReplayFast.packedGroup 6 0x5c167fb96c310025b460718556ad871bec1098b90a55314ac954569f8eae5b0a84ac6ad212901ae356806a9d5f1ad4757541b8e0e506a9e0c01927814f3e3c293cea4531514914569b80325b4261fd69f187d470e04e91c2974f1b345d356478e1e1b6aa7ac52b2c8d51be031946ea2270cc48894f33a9ea3cca17ac7292d362d1c65287c50c5e231435188f705ea1bcc86a84dd227954161b58115022654127f0d28b1fc101b6356806c80d330f40345701813a5c329c7c781271d01ae945806a92d3349c4b44f9b9f3601d2b59c53f2d653dd60bc8f74a0cb14a48324d4b8076352a995c6bf26554d9630e936492c74a2c4b156d186625c12b67c6a72da15a4635396909777141c5dd51c38046470a933c6c724cd4fb615893ec96571b9c595530784864c1a8bfc6a922fd091e3278246ad77005cb5d569fad9e5c02b0bc6ad2c2d557e0e5955eabb70cbcaed5531866654c2a74c01d29d1302e3c28c0aa9ef1aeca7b56478f0617127fdc6bd1ff554de00e92b6a39b00548e6505b9e66416aa6fc7312d3d502e194940aa8df0b54a3752378af2537a7cec53f246d09961328f9ca90317a4b2344af899a12ba956c5092a6d441619494809f870c9c88241b983724ab22cdc59b1f8533fe21a8cfe80c70b54031575390021ffc58182470fb15d468dd8456ae9f1d34ba6c63b08355d2e15a82bd1a7618ec3a75749813a027c20e574781c643d2b86c1d50c765c32ba2c60d2619091e38e82470d115d0e38e92910d1120fe38d8b028967235c41f85810c1212caba0c3f10e4a1ee2b9fc1dd01c2114464a573d8ebe15342a5973b2db2087401f8384ae77152c5c45739ab5e2a2a3f3caaf159a2aec56990f70fce2a82b7fd6ff15993d467a88aa2ae6f0f341219735861e25b2b99c6b12e631acc52d572f8fa21de25e0c48f17815cb611495b2a667088c99956e78e321ac4b73572b8d663ab61218ead1bd95ca6aa89184ae4f0e743bf572592e62c7ab91cf11110a36242218eaaae43045c3279056ae3f40142d9571d90ce250ab8dc22317115c668cf8644ae2f06840de81e0adbb2b442d696dcae2b29340ee86450a422a62b89c5211535325e64b87571e295996b328aa6a35746ac649570bae1629fab88c2d100e948a6192854d0a9648a4b6c8cc8ae1f02fc0c780fe9c9316b47244b6586321d6c5b28356ae1b31f42c0570b9c522952b84ccb327195c1e29487e6a2df1f3c8b75705825a4e62b81d1e3126e1d32b80cfc72cee0032b7fca7f154229ac8848a54adfb114429080e103ba3252aecca931546456caec56fb9306245c5c85429a8521f72b7cca9b15523dbc56856f781b6390a4b6c96d24695bd623b915b12a15bce009890cade315142ef85dd143a5552b77c71915b15bb638c8accab23024cac856ebad6e294ab74c4e90e29550636b838f064a47fcac18da10cea15342a582232a81029e19480a6adcf37746708aa30c16479212fc6d723fe0e3c1928da12b0615342a5867504be088cb72c03f17315b8e2288aa0adc3247c6f65251a4a21e2ab6fcacb155a5b7655c8529153e1f9e23b85210fcd5ab600996aca8bf2a5455186f7196933b66d0838f28be15342a58ced245207d48d949d981f20e6c2d789d8adb7383449056d983ea01029eed3dd19415b5e00d8130acef1c44b3b5127a24e4562b6acb330b9e1c3cab856d38aae5a3e071968eada30c1c38e8f3aad9f2ccc3ca822b0ce9556e52e8a571df228fa61fd3312ab6308c61f87a2aa8f08a4aa356cd880a1f32b65c51909fa18f2b64ca8314da34ac52156c7ac4612f437556c594ee191c53c497f9666173c4bf4fa98e5e3ea2b61c64d0c9e351463e91490b01430e11390c2ad83191c42256bf898627a2b5ec1bd038e0572b5dc013002a1bdc4864b43897a2d0ab5cc95b15cd5ade5568ab91a5a29f2b5ac403011658c62a69630ad6708ac9d38490a7bf4f7c4ba566d898659b2b58c5350c1a2c1ab57ca2f2c9e286ab56c015002e2432b55c71728f55a8eb518a98ad531a341b18844ad4f2acc54496a114995a965478ab92d42294ab51cac7154e2cfc55955d995522a8caec8a92ad430774015569f880258cc04647a5898a1e92aadc06f2ab55a764a98b1506dd5a6e31287c4931b152c4c65699900633d47555697880654bc00b8013129d5a56090803ead271f041dc85e4ad232d9c769871d1aba0b6c3a351bf8e3a1cec8df8b02ad1f036c13b568d8df23542b45cff908fd5a263ad90c8ad07191cb415687961e17bcb42cb310f415a0e5c882770cb95a068cf863cacff0fb4755567d8552172ab3dc5ed27ee1e7ab3cc2f303f609bab3bc5ed0f3959d630591dcace7191c6bd43119762329a161c70f05860c4493d86f10a0e1cdaa22c54528893e6e0b98f9b211959c619383dd2cdf32e4aa180f5161d45be8b790c6acdb25fca355289a5124e9ab35c20318050cf619e8660a88b152c2a69444810b021436c56698dfa2bbab33c195032e0d5ab32d23f1559598e91f8ab8acc314bc072565f8eaa339ab2ec46d1959596e11781f72c75578e19995e2acb30ccc1e156578cc22f5c711565585ea0efab29c52915054ef69de8954a153245464190a911e1563eac78b32aca3182c54a4d57865e355ab27c0a10136288c23b84a6ac9b11dc7ef564ba5c618fa58ec9171e222c72b24cd5d05c6) (q (ReplayFast.packedGroup 6 0x51128fbc51f0c7a38d496a5169a5aa3f1e37a93711f52480cb7997549c971f3c6decfc72cee4fda4f0c6fd0a3e4b643a242599c062a0a034d78d00d2284c4ef89a314f229cc5388a772d8a29fc35385292246182c7728259120e432c725425988f611f429486a71346284c6708ddd221e329c081823716da29b41969319070a295c4f09617239650acaff4069af1a36f43c495d900d22b3456389bb13ee28ac559951f2dda49e412c8a630d660c3c6b0893b130643943a3898f2e8247743dc86f5233e2a241f482b3065a542c5999431097a58f49e9890c9ac30c3c35992790a523c4443c8ce11bba16048e58d61130a261c4c48ed31b2e1fbc3a68747245e24bc9e28c7720e20fc418f97009ac3263cba08b3d18f90966bbd898323ba1ee454483e9065a0e4c7c3950b1aae50c41c18381166612f448695b704b131ce8bc916880d35764bc680691366288c4f78ab51576191c353871918e6148465e86f90df63584875c90712761d3487286110c1e15ec8bc50e5930624ec48391f70c85358622886a70c8e2c72639c069152920b625e963d10592f861f8841a905b4f4c00f4069abb25e3463989bf13f62b4c30592791ac2299418786bf00d220b4483893b17c248bc6b387210e3e5e5a416c211122e3c44875406994ca1afc187821115a6182c93c8a2f13f626fc2948069113e241c4c1922f17c21c8438f94572f2e197c489891b123a33745f68c7510ce21fc14397990096038404b882d21c95e6651789fb137e1fcc3fa880b100207541e4802eaf2f1bec39d962d176d515e569875128a65de4a308e0297c3260c49d86bf061e182c4c787b90e9a362c1f886fb233d01a635f830f042214a448b8f1115f221e46708a3d00d20a1c2c080db01c2012c3f987f525be2f8421086609ac32b4c305927913f626fc1388a9b0a421af46b089071276260c917864303aa47dc390871f176e0c3437d8d66a3ef1ee4207874c9ac3114429489171e223c0c6708c310ab212a48db80db00921fcc96f87d904162e4a639c6a70c8e5764294978d2dbe515c8fb8d610c161c6493c8db518e65e5648390211c9547de61e8be9107131ce353891715f220e46398e83a3ee283a639cddd194e08dc670910f0206221435386470a52182c38c8ee508f611f4b6f97911d0631cc52c8a3f2f270cb41ca83849d070c3c74157058af62002741c2110c8e14a435396df122e3c4457c8879147a01a4b82828701c23a0aa2bc6472bb214a435396df2f1a5e544838d610c161c6493c8db5204226ac7254d618c8e14a435396df139628ec5508db52f26182430688c1117e24545ef8b952e0a3584a2b8ebcaf2b1a9c3238529122e3c0c6708ddd10725abc5d197931542443c4a88ca7020611ec11b8b6d26322a02bc9c4771d99485677c921521994c661968d8284b3096498c55d9af1a2aa45538aaf0d4e1c64aec579186360fbca82578fa3ba1ee454183e9065a0e4c7c3950b28620e0c6ab8b33097a4f4c01f578d9b7a5a1e3e7967bad0e59ea639cf11105e21e4639578b860e1d1ab6fc03b006e00e493f567bacf61e726decdbd14f229dc53e923f14fe4dc4b4b91a7aeee454a6ded1a71b7a5b7c5685789a5d620dc59751a7a34e5e06b4b93711baa5dde20196f2a34f469cb7cd6972da7517cb7996ad26e35b4c19a817926e15bce0bb8e1d2af1517e200952f0806005cb7951a7a34e517c55a83cd0dee1e4c4ba8f111b12114454d545f8dee517c13a5579812218ac96596b4a8bf517c6708f11122e14a4b688b3d23d65e22965c4c52af1469e55383cd2d2e469c96556d38e620abca6f957d898a1bca8d3caa9234e1d4c35386f70c8e245c6708ddd0fd21104abe56978c524da4261872f170a54f4a9f85e508d25ba4b31c3b90ddd55f655492032afa1f34b1887170e621a1cbaa846d02ee263470e894eaafb17fcad0520388025a5a8d3c6a70dee0f343238aa313d6287c4d78b0d2d9e25d448b8ddd24c2315452e820b2f022a0c1c9827b046e480c6564e4b8c8e14a43538ee508fa241c49d8983245e5d044c7880b234e1ffa6decdbd0f0255f4b318ac72a3e5bb472592eaacc71e04b3196f91569598ebbb96629b7b2b4c5578a07147643dc56683cd0dee1a9c3c98975122e3c446de96d318a95e261e686f70d4e4d14b41897b0fde5d22bc3c3eb2d3d5e1618d929aaf0711a4b7457819bba221418d9367108e14cc29a8c7d0fbe1a1c38d880ea6974d2c483577f866a3e3c9378e0f019d5df6b199431127d566e4428ce126ce48d41b5959b0b015dee67096a2aef31ed43d883e90e2e58cabbbc60b0a521e04673897512de25e47888ce1249a2f446cb8833167a5d0431e97010c7d5dd6b478340a29b1e048a68b0aaee702440bb85df0bca136c7da85fd078606747ba84c50562022abb8caa3155a2a0c55780a310c15dbeb318ab2ab1356245475599822a5662b32d665155d5db636b9264aed71b5c5ed53b797be30649db8d88aed308a49999767853a0a64176826eaecb2f7c60c88f11b8a2d92bb1ce351bd55b8635396e11e4d5d865d08b3eaebf110c218575d8d623282828c7570ea2414456c57558026005cbaa575b8026005c00a8944aeb31d34838919eadcf5b9c5495757873a3cf2baac015129d40ce7118343041640cab86cb3d2d051d2e6b886830b0d13ce28084f30e95) (ReplayFast.packedGroup 6 0x515e41386d7186234b446e8b9528ae59da8f9c4770dae1d8c1ce94cd1c9647cc46e88e3172a33748f18cdb2ab21a3cacd89570c12593c13e8b6ca3e711dc2948c3d2da256fca22892712522ea446b888b2c9e47cc8f58b3f26ce57663048d60a88b11dcaac868f288a2cfc4ab860906ca589c5b655bf8a525b4461e84772b3656de4938ba911ae593c8f991eb167e18243068d618a423582acdc47719421a3c3a8823704f6339c54754cd904e1b5c82e94cd152223745ca9456a99b14a4b68882708ee1b5c82e8a9128ae249c4948ba911ae222c8f98b3f26ce182451d8a07139645e476a54579476272c23b95590d1e511459f95ef12ad5116477852129c141761ce86d72b6d209e30581371dd501667e3806904e20b744c189751276241c02c813b1336209c46e8b9519ba2a8429491eb0c16443c4c785810f624084ba087b908fa1d441f7905c904f01a47e382dd120e24ec4ba898300b2266c1ce8f8b1542182c3d887b90ea20fa441388ef16ce1a2411b8a8128570cb41c0482793362a843059741131e04ec29491eb2856249c5d496af221e160423e8805104e2cf408b542b8a5247ac09d82711f162a84305910f131e16043d890212e8211f43a8905d810620143448859104e093400281169f1759d45504d61a2f21d3266ccad92a4247724cdc6d71c962a7c96a86f526e23ea4338975b043a55e202cc2710a52266c61880e103ba336446e88e7172a337441a887f2ab247ac02c8ef90292041c02687f30fb2193c18e868903ce37ba66ccd2d1863295430587b907de56fa4cdc6531c96266c47588ef11e62f7c5b38835285657649c689d71ac1266e7258529186223744738b95106a21fcaac942b2bb20f3467397450ea21d543448ba31a3e266c5058a431f162c1a618ce4b0dae30c44938c752bb2362466c92d49863392c29491eb0ca65564a158d61271a077461895d9146e2a3c785975110560c6c08688ad162a49626b0d559187a294c52189e11b123d2459e901885bb33847e3852920ba515c16e86b10d66296c7e382dd0d621a9482e8069288a0e74b7385290636358455054459f8e0b7435886b320ba3c44a228d2d2b7d51162948ce123d60c6c6b08a3b2c0229526b0cce1110a182c979867d0b010b766ee95591f8e41746708f031e2201a43298c3d2b3651146b082dd08ee2cfc7c1964f0d1e18243058103046e2db4bc98a9085bb5114a6682dcaab311ecaac56178fe61ffc025820d050d0b766ee8a5b23960c3c2948ce123d63c4461e8af90ca6155459e97012e460b743ec87e100ae07543f988270096045c14282ef18c153362948ce123d63c4461e8ddd0aaa2cf4b80972300ae147c8dd94cd128229ac6cb83d4a88b3c446964d619e22511461e8a55141628fc3058d60ab373f1c7888c3d20ba37746708f032b3611dc59f8ca11f06593c34786090c161934081823716da4c64548559b80d23f1c82e9617073a1b5cadb8fc720ba2a042948f11187a3774781831b1e925abc550860b07de566ab0bcf111a5a585ab3bd42b1521585e7888c3d19c222142948a551416182c2c0847d08f65e44adfd42b148541767e3806920ba56fc3588a6eac0307746708885105e14a40868d990b0e0bbc0a3860d0cfa01341b787f307d6202aadfcf111b1235f44d18a131bba3384b8095bf14ae29bc23b8b3f1f061a3c304860d015a31827e6c4771f990b763ec88ad20325d4428f82dcab7f37747888e4b14fa362422086d714de148465087510cde1bd4928505d80d2392c7e3905d2b7e1ac454f55bf946e271c44295bf14d2585cb008a8f299a090c0898d70ac033774670832d07fe0e541c19601153d56fe51b89c71bba3384781882f0a5257641ce8a9f295256fc23b8f830c125c043478b6d046e09ec54755d994a6038477c96a502060cb41ff8393070541760348fc71e22362422095d90d4a1ac4b999677073a4174b73d5b7150159de78885292cee41761e6905cabb33c4459e852919c247ac6c4938d10665b441e68ddd1e06194cb7389e12e025c84b9184772c9e576434796eb046e0e5413d57238ca640648e58a5aae433774b808879147e282c8e587d920321ffc650875920e15c0623d84270d0d5b9e2208f11167a14a436b96e7073a4174adb96eb8a5233848f58ddd2b4a2a043068ca11f06110cb9056e78dae3c4482e9677a8565b2282ec87920ba388ab0bcf112dd557fe53486b9153d576667085290b0218242c381b51e222cf48f58c3d1bba0c6c58397232f0e1a42a66cddd2396221412193670d1e48d41f58c7ca8af29fc3058d2714dd51169c6978914a94b66315929f88061f228b4c31b108d3f1e0348aa914e23f1c49d897513064a7c38c9169155d4a7e94f8a5d0d660c3caf6874ca53f4b6494f8aaea5b32cbca668aaca53f29c48b4ce4b22d22ab27e3c069155229c44428f0319c2515ca228aa90e322abc7258fc7155a4a7c52e830f15264b646b3529f8dae2aa438c8aaf26e24a7c1ce8a932bda11dc253849f008a1104a45867303ea09bcadbd73d1c054a7e38b8a4728562a0c94f831b26122d4294fca4715060c6c7ef8685253d515e0348aa928ae5b9c55754cd8c165e3aa2bca711c962ab47e3944528ad4b5e96b889ca8af3774a2b8a5d25b2362aa2bc6d7152657b423b8ca129c21d44a6654458d622a4aa15ce030726))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c1938daf1c0646049cc854b007d311e01583270442311c62d4f6b87363532778c709097a540caea8e592af612d42f281792bad36be36b839926213536193929326e60d5c11580f500e9316e3b094310a4e1534a3091c7128e182c75d8944988f0c9c11182b12bf21c2c416c7092119097e1c78da124521f4412f891884431c1c11080698cea0ecc338402b80d200ac4168e4b104f4dc46218403292218a4261872f104e1f12621d37126d25bcca48482d805629cc55a8abb105a1c6455c8aa325d625d4788896f17a21e044f78a2313661ec43d985ff0c22183c1f483ef07e258c45818a85167a2a5470185270a96155400f844303ca3512416c02b00d21c1c4168daf0f32278659982a90db656144cdc5d3078120b6383916b0f4a20b49fb42398d623bc2015c0691f8e00ac53c82391c961ce69b885cf08062834314872f09861f143798b8528c25a4a2e7d37126d25bcc50642398a522b4c2e7823915a21e04673896f17a2313c4c982e71dd508e638b87070dd61bb425e82a90471173e56985cf2f122b422e7cad30e722a2c19687070ec250c48c095d70b9e12f49fc47398c1649e451789fb137e14a4b3a83ef0636260c4c389891e2221e44428ce11b2e1fbc9b3923506d6160491791150226200c39c82450fbe10846c44739937e27ecb40467f863a4062015c0690056310c7e38c5b0e7219fa3f5c8c3002e3b0c94c8f4511d91ce638b86530fd61ce49b888730c523daa439d3710f9a1f1420191530986209a39cc71b0e3a1c5c29483cd06365d1c87a80250e723c444428ce110e6028404e8c472e9121ce29491eb26ce362418d83cd21ea036c0129747101e22c443985ff0f9a0fa491a824922061bfc96b900c90e7376488e845709aa47da39cc3cd0e3a227c48389752e924b54673873d0e761ce437f86fd0ea2105431e88012dbe45223f5c7170fd629b419683ff23025df23f5c5290fd63c44781938d167a21cc050809d25761ce4b5748738fd633848f5871b0e3a1c5c43985850b0e17fc23b947b150121ce1e68b3503aa5d140d98905121e30643f793f125a91fae38d871d0e2e241c4ba974525aa339c39d87390dfe1bf43a886450c7a5b7c04e81db0bfe2c0ca3d89a7100119fe5018a37138e29f43d387170a5216e438e871b1f162a3c18d87eb110a33849b387e510e6518c423867f2d3e044c2c347eb94fa3e2c5478d4d26e2280c51b89c70f4e16e444f890712765d1440787e50fee21cc4cd95ff14d20c3c4f085ff0f9a0fa4201841b1baa18ec3f58fa893c35d146ec92790c7a27848afc3c9233d266e4ba8d4d063614a4138899b22be012423b86b10a4217fc25387cd118222fc1f488f1162a1934a82515f92ea241c138899b0d62148423b8b3f0c8623bc0ea905d99b6457c4074d4d821a353498492149f170cb41ff9181286258cc4a54c5b9f8e01a40158c4318b53bae3c0860b0a524bac6d6897512de25e47888ce117a2365c59e91eb221e3394ba290211669316e38e871b0e321f44b778a7f18b63c4443c938d14aa2cf46c485292da228ec50389cb15423764a2484432eae1834ad38a6a98b70f3451d8a071396241c4ba97451f164b54581831b0dfe1bf4ba3880098871c5c38386eb0dda554415482b11671209e5c282dd8de654f4b494239a7ee5812015c069104e392c01582dd127608e452b86b31b161bd49b88fa9234d08e603488271c9600ac16e89751276241c7e382392e6614a462183cd0f1e5d143a896df1dd632843048921124e2f7c5d48c3d2da25124b278d609887374453449e18a32147c1878d3506365d1c20a83eb1016310c8cf423980d2209c01582dd12ea24ec483889f1f8e5cc462d83cd0f1e5d143a8875514b638a41e689e1287e47ec29496df061e5d1c87a874d083a009406d863b233e20043ff8ee52e861fd423d892900961f64433823898b7392c54f482785ba260c034882714fe182c59787b92cea29f41f48a6d0e0e0cb48c0950b286258f449f482780563f1c16e89831276209c62d4f8b95b22a441e692d5065a1e3c37a8761238e4e0c26185db0baa3872413d7330a42209c3a6830f14d5316e16e8c5b13063e2a04bcad9012e29527c5caa1165e2a7a785c3cd20d5316e01582dd1f8e01a4b988789130624ec483889f18b626ac4f38a5b154229146c5830f0c16263cba081dd0e9a49e463b919e98b747ec29486530276296c5508d8b061e182c4c787b12e8248bc3a692790ea21d5428c96df0106202c496870500b6310e8388c5b2c2d00ae7e382dd130624ec48380690056284c4ef89a314de310c7258a7d0d6214843a286452e8a37ac37e81db2bb1310e5378a7f0d62209a02cc3eb060e106a015c0590d6200aa618c6f525a92f961e686710cde11041018d8917ca388a015c2dd12ea01a44cd802a812f597c714402b80b20b744c18907113e3f1c7c58c310056077407082710a5234b446e88e719ba20d48f58f0b1df2025c0a48103013601343f9880b060e106c1f483f118862a42015c1dd01c214a4086802b242a20ac58a8cdd23e6161a7c5c06905ba260c7c5905ca3e719f42bf8d70a0bb4174540405980d21b5c7e382dd130625d449d889f00b247cc2d994571c963ef41c994cd11ba239c5ca88352a9a5112a66ce4b08ee1b5c2948c3d2da256dca22cca1288a1d645218e29151d) (ReplayFast.packedGroup 6 0x339c53653418736205298fc849042d4b966b98a46a5af1b5c1cc9768a3ef34dc53851c7a386190a8d9c8c32915469eb998a650d962a6a8a4c3931e793ede18d970a9c5b0cb41fd8e2c9de31e8c27593f68cef089c33b4d5b81c24d0258eca6d1df2290a447c66f0f4611749fb45938bde2ccc6118f9684b328642f2421f80561514665802b0a8a087c2c98aa9154e35bc55787191ab63bc452e888f04b11dfe16882348b27087c2c98789005615143bf85ad23651dfe10f91a70dba164c3c487d100561dfc7db91c7163a1bd4bc1914923ee188c31395db24530b4c11a51f78a8a167c50e85dca293546c8a496f09f6f469c10f85930f1200ac7db91f70dea5e0c1ca94112a3645262ff9148a34f164c10f8789005615148d391b3a3ee34cc8d9521585e20a6a8d9c5451c1246ca8fbc7890a8a13147db86f52f0650442f185ff27ea05cc15786f305fa47cc1de8319065a4524b8551f385aa0f9a8e3c545236658d40bc8c27091e167c2d186271d860abc86a85cb16ff0b545bf51a78b261e243e892b3005545263c48aef12de33c65e89534963b0ac42a293830dda130c50e873705fa56542cf4911824e33c2235c4e708d5164e10f802b163a164c5658a7d229224448d3512985a23b72488c32d2252049c1ca90730c4617549cc45939ab659ec2a2876106325bfc2c9833506663d1447f8911121a26f44474d5bacf616b46ad4b1d843e00ac58e8ef1159629f48d3ca5301c207749678a9e9de33bc4b3d516f8f324fdc25e93d29de300ac10f8df90a8a1d8419989e10ede1dcc027976705d608cc037870f0db60b0c93d84c32bee0a6a72cc8c50709365601f804107092c766ca8acb15a229f44e38ad9146e280c32386a72dde2a7c2288521197a1be437d8b1d21d536562d692af1ab73bbc4f0c54506660cd477e8593898a164c587879524e5164e3d2958f1cd1087e01585450ec237e418c89e10fa2087c5548a71155a2abc5418719079a0fbc3c08de30f6655bc5c59757148d087e10f89e10fa200ac2a28761063237e42c98e592e16356c53c8a571de229b26adcd6d1b2a356c778c7810e32090c730c3ef1bc539662a28761066a0ccc2d680510eee3bf48ff84c5087e252472c9067033205cc0ce85e50b3a055a2c9c21f13c21f4401585450ec20c64bab970b0b26356c53c45939bf21e042c9912314da29bc52083ef0a4207743d98c9b0c89164e6fc8d6d07de1c643c08e60843f27843e8802b1bf215143b083350666087c4a58ad115b21314b778e590bfa05cc2f28c270bfe164caea95352eae1bd44c29733263e29a22c9ca7d268e294c07081dd153e148464a84410b2610fa72cce591de2178a4f0c21f0e0e4fdc4f087a29337266c36d4de39bc61eca8aecaff0f1d3f1e56696ed165d2cee59d8d7c84bf130ca9e85e2843f087c12f4ef182e6419a12fc709097a3bc4a9e95d4843f1c24b1e402b8056087c12f8fc726e245bcb4b908d999255e4a484fc7843e097c0158221104d3ea6114952284bf087c55d8ab500563ea412f976e9caf3c44423855506460c849aa425f843e2aec0158fa915721e04193825f1b5e2a1452f83ef156a090ca9687190d66260c4428ddd1cae0da27d4c2211f5208847e34f9ba686350a715c3230fbd33b679a8f26988f1ec43c08c4699bf14a466f4cd983ba2952623ccd9151d087e623802b064e087c9b8943122de5e04b7c9697199255e400996bb2eaa283465a894499934dc400a952f2de51f9e19383dd0fce59f47c38041011a022c01f94328fcf2ccc65c870d1f35087e623802b064e38ac00c82b11f8e1f4410f95f904021f9c676826d05f20bec74c47e79ade1bd4193952307320f1c1ac8cc901a21f9c6084d6facca2aa23f3d08d1ade1e043f3508dadba2b2a10fc02b188e38ac7e387d10562080c10d821f19da596c84686f52dd213745c287171f9217840bb93751e8e0f1c1a887790d4a45243c9897512de245c5e88b2f15a62e445665149ab9e2b627e3c2b100320c9c1ee939f28160f0c0b98b0f2b865614b2d4e2b80560c9c7158fa9229245741aa835b07365c3c1e18c5f05520abc2048fc70126022caaf873701de2d0e5a18074a2bb4a4c1ec84bd1f8e46cc2a6817916fe17949bc95d4a2930c9c8a4822f13920b4c1689585077945261938399044a3f1c8d9854d02f22dfcb1d914926f218e4aea8f8f097a4a4a5bfc7152dd22dfa8a4c1790a9a0c9ca3496310bca0eac25e915c9f8f13142a58fb70e2a5ba4273941122ea3f4c31c4fb78a96131472c95fd2a0655ec7274fa9864e38ac1ee8fa90ff20d541cd970f0ec250c4622854d2a76022c2044fa9864e38ac7d4822f05a656147c34fa987ba0c9c1cc822506ae2cccb388cb92e1e1c347cd8c450a9654ecaaf84089c574604a1880412dc9316e31596b4988f311c0158221064e4dc439c8761286236bc293854d18b609b47c592e52a7a022c47f8e2b0d660c3c12191ff128a49f492f839b1ed6560c25e86751f521baa7c5c32704464f42715c3270ec215342938daf28624b944a588ff129e1acc18782431f8e24cc7c5810d0bfe38ac13f82030ce23edc38590672526559c0b995569c57217c42e93b7162a38aa7e3c3271b5e23fc1878f6b1f2a3edc4a28fa98e2e080c6e8971d04fd316e1c795412666316a7c5c54b0a9a4b946dd893298b7)) (q (ReplayFast.packedGroup 6 0x175c34982ab8cd6005415583c505fa12347ea46938bb215142a6854b1e3201022eccd330bb119ae0e58e1c8bb300ac6658f6f008219ac35286d50da21764447817726f2022c26291752f061bac1d98693131917664cb872d055e1bcc2ec84c516fe5992447d15311ee529c6ea91430e2e1e04b5d93508cd73dbc020802b0fa219ac3b083351f6a189c4474fb58c7252ec6fc466b9ede0104015866b0c7237e4b6f9635297519ae0158ccb008205dc0e593792d6a13148ba97831f6a1bac1df8717065a1f443bb87790c4e17fcb72922908da16cc1ce8d070cd614a42c0967511d633845ef89830aaa311cb7153798392072cbbf5229898a2634af991749f671e3c37b951485e30bc4176869c9eeb0bcc17b869c9edf010401595e91ede0254049875f2a7a175c13194349edf00ac25f802b00821424286869b012a380c99d4f4b957629fc5488c8f14a917465358f2715990eb60388fb28083010401583ad097f130c3958b848973141c2818d78854b0a941e143ad89720104a9e8e090ec212fc04740418056174436886d51eea0ccc00e8019008212e41588f4b0a8a3dbc0bb83c327da1a5410082d1046a0eb4b1d4f4b866600ac66594b1002a579c91489968ba312e47ba8333008200acb6f85d129612e0e8138a6a8ba300acb6f81770baa0ccc1f482b107861744a9580630de117461e3802b0a8a007425e92930ba24fb438b848d0d3e2e0c11b953b2c621ecc4c18981110a30649bc83690eb25bac18d8a711e9629f2b18c781151e29a4b9a8a7c8ba3007400c85d0a963332cbb94f75ac6201047ba854b0a9a151404594b09eeb00ac368804109723dd40bb817907725bc4a089783163d3dd601586d1008212e42f285df09b61314bc185fd21aa06747ba808b2de3546c7b75631808212e401596df02ee569c045854d2c615b7e6fc88c517021a72b18c02b1996177c2f28fb509b613142fe96b5033a0cd49e6d4cd1ee9010625c802b00820ccc9e68760aa7729fc548973514d54f36199926d2daa0ac43d183c302e62c3a020ce092c624f343af854b2a7600fc020808b2cf610243b88384a79b38243b08e03076e177c2f783b5279a49ec04593749c1315347045631ad6a152c3b096310bde4f32b5ac04100861a7ab18c5dd0bbe05dc6fc843900852c262438b08a963152c015804329621b447b744b9805612e4b5a96df2de25e0c7d3802b2d6a5bc425c96df2f0658c42a295b7132e5be600b80152a355bc601596b513365b7e2a28b570bbe1d84701833329765552b5ad6b5097200acb6f8fa713365e0ab6fd6b52dbe00aab75ca7706362a22b73caaf154229fc5358a5500222b32b6fcb570e565044b19808ead6b12e45ba96b52f065b7ab72d77114e15b7eb1884b9005656dc4cb80171edd5ad65ba9631097200acadb94111edd52c6a58959c9edf1234ace872d2eaa5d6ca5394911baa3dbcb564b7596ea266e2f693f7166617bc58782a9133559d65598acd1512574e305967496eb2dd43af950b0e1a12f4ae987a296eb1d84b068b752d4b1c3c3d1569f87263ee2b3acce32ce94fe65538ab3159a547c8c953cd961e39a26fcc69f1b0e1a6a25cc02b097215146fc8d330ec20cd4a8d94bb098a4fe225cc02b0da212e43e8969f012a3ec4b6e802b0da21de45d585b32d6a0e6cbab90051f6a4f32b4fc4b90fa258c4447c02b0da21de45d585b307365d5c80285d1003a41dc22e96a48ba31234b4f8b88897300ac36884b91f625b7404a888f0ba25ad2b6ec5070a061a6a2e8c5ed16664fdc2e88e0327995ad65ab85dd0a965b64b9d4fb18d3a142c34f488fa9d2164ca9e8fb0897300ac36884b90442223ab52c4632a8a54dab4fd6d90d3d223e38390f92e5219ba25cc02b0da253a42c98b572d3e12e4389888ead3f1234020869ead2f100c20083e922a61fac5068dd52e6e450a98cd68726315a4e4b58382a6333b0c98c5687872638b2b40d5db14a559de3598d8aace32b4c5488a7f2e6e29aa043cad115b22a3c53e808714d25bbc18d88870d66090c5b386890ea2378ab32d4cd0b960ccc046565f8d664d427ffc31b1ffd1fa63238be90fd1596e1f7831b2cab090c38c8de2aca70b3414e43ada5260eb403184dd0bc120de3c087b5106e3d9a43bc78110ed593e1698232ac0b007483b56018552419c3785319865a0e4c98c88c5070557fe43a8e22abfb594c54255f980e6137459c55f78f0257d2af7d76f1569576e527923f149957661e68a7eabaf19cc169866e9edf1e047b755899522562454555cf86364572adfcab915a22a7c5298a6924fa2a3aadbd5a702ee58c470e808aab4f024404992ca9c970e747de4ced951e296467687928057087c72596872d2e00aaacdd70f06b500ae015821f0c4a5a1caca854526e22dc2acac0932eed392e015821f0c4a15147258d3326e2563cabc8b70ab1f15143b09369076e309aac2c0932af155ee37b8accaabf29e453f8a7d247e29daaabc07100de1c52aa0c9bb13ee28ac592551b808600fc2d34945929e23fc4a2890d129a24cca2b893e9cb3049c1ca8e5920e55336b2a83c2810f2b4453e8a69010e2a3aa2bc31b22114c765568a53263a29f45658a69153e51163ad8010a86704bc76153f98a8a55542f253f5ae124baa7dbcfb714fd4fc6070814884b315142cf85a1143a09629bcca8f26ab) (q (ReplayFast.packedGroup 6 0x2d9c58a8cdd2d5e524462591e52ab23abc3048eaaae475c24a3595eb13da5c84397977714195c86b84946b2bd6007c6bf55eb8bd21c3caf5571d8c8e1972b84c01f1bfb5c249b88dfcae1714843588477117e336c5ca8cdd23c6242469391b70b121c6c32187570a6a069c0ee868d16da2cd2b84c62b0c5217fc9b897019bf65d6ab7fc38d07055bce6fd8a9a9f0711dc0868d3d24623e0c3ab875b0a6a1c6c3468b512de30fb458356e58d0a127ab36c6af2cd95b6e0ea9178ad770e5c988566d8d8e2a6ab1acacb14fa4ba453455cf8d8e2a62acac6bd1591561635d8acaaaf3362c534554b8cce0eca9f6cdfb153d4b2e3ea87c6a4e30ccc1a651c79ace29ba8a0d1c7094d39d636086c314b5333e12d94d4803f007c4f6c53f0ec21ca46999371066a4b044f686252595310e0ed8416984b0c9cab283d9058a0f0a590c6bd1ad12bfe9f68aca92c30974a454933ab3e350c526459792d60e2200fc597003e1f3c29f835f07fe4dc469993692af11896314862b002d165e00f87cf0b2e14fc9b88d332b0a4b046ea4597803e1f3c2cb8625171a56549b892c11d85209e1e695ce8e730f3496a831b15fd165e29f85971a66007c3e793710ec21ce44139585258209bc18c8335064e1facbad8e75002e23d444c92d908ee0f34358852112661b5c6c6948b24be1dcc0ee810d298a31bc22083ed093e466c45f8535162a337443949338f9e14fc699958526e24b043b08335002e1484358882708ee0c9c96c87eb1cea04e418c9143061e310c49985af18b64ee40ab877101a241dc1a18441228124fe8d387dd14c921ce0869231021a49c45838d708b9f245c62a4597803e1f3c29f88730b5e4dc4699958518b6165c1ce93b9258239d22cbc01f0f9e21cc574853f1a664b641e685af0276469c2cb893f158e173c53286f7199d24fe18d83cd0f9e2c8461286f7127e258452d4c25ada6567c531936904860fa44b6493f8a4211dc29f86470dee309458889db141e24fa96cd58526e2454c960c6290e5e59b273ac013002e00f262dc1df032a06642b84c258c8e0c6c8ac82112db521ce00f87cf0a7e39d41388d332a9621cc53c8a4f156a58d45454873a6e24b044398a45152a29bc0ee810d063631bc1f493692de65d6a439d2c10d6214844398a0b13ae29045248a4d08ee191c37b8e5b127f1c6c38e92bb0dee191c29086b103aa076c40787f70092129c46088bf1e06245458a893b2d864a847f048738a4207744398ab32d7629ca439c1dd021a21cc37b96d314ee5bac96c936890e7077429092bb03ba148435896c514ee396cb3a8717122a1974220893f098a10fc4398509092524fe9b88c5b127e454c0bc8c24a583290c5408a6d25822a22b5dc6f7257555e6abc87eaaceb148448286449ceb007c3e791a72a96165c73a8a4f156a29e4b1ac5cf03ba043418d92d987d231ba73ac01f234e1f3c29f92d91cea28fc52f8a6314b6295c0ee810d0c8e1bdc18d8c6f16220fa47a64e75861e1d8418c9635188629bc73a8a98ac6b290473a8a4c9887090c023828510ba219458a8ba906d23f341f48c428b2f2a045368a8914b2148437b92610b2d4b669b886290c565b4c3f5949124be5d6c8a186472a754a2635f9242a42b46cc6c39214a40f11dc95a4fdf81da15ca574c5af0a7e4ea407c839b251216bc1cd8ae907661df24b8c9711105007eb1a95f325b259ec9b8801f0f921f1c9b485cf0bfe189438b925f2eb60774a4886b10a42481c4838642803f14fc699937125b258d4af983e91fbe1f14a3587170e5e579c3f58a0d0026497cbad801716e2454c00f810d0d62323c443888916ce235c7c14fdf8bfe189431487eb141a497ca48975b03ba11dc2908fdf2c8b39c43215635ac6a0d7c6f492d907fe4da43f55635a5b259ec9b8954b2c6a1a94b2287c90f8e4da42e785ff0c4a1c5c8a18c43061e5d6cb33c4770a425c0ab22d54b2cf659143e2872f2d2d59163149696ac6b1ddc3bc85af073d58c68e486f2abe716bc95755e787325912abac91f1ba131be1b58c6f296954ee3db875b24f947c648a852123e130963148c249cb7396c650552b8f6e11dc3ab8d3c9f9b1acc7e647b788ee090c08687b722b14a8e39692a2a9631cacb5f5487891a37e2a1acb8920ee08b403984629fab09741c98dc31e51172601585c907653ed6a4389d49e331cb437949e180560aac4f0862b08063d3a4f0c2ab0056278431286291faa3c647da53ed94d24de654f8d9b14a53f5600e8015091a1cd47ea4fb585562784015862926e2005c4618043251d3c669b880129613005cb5a49e1855600ac7b78fb51e322784584522992721f72877d66703bd2c2601586d11f6a00ac1558f6f1612393e39488f696130aac01587332a7a023c5848b371c9d3ed601582ab1ede15340bc95749edf10048774f199e32005425f802a9e330aac01596b51ca25b7c87780169ca31ccc243869a9c13221469b4c538f0239443d84b7f8dee4ad24f0c4bf0029223e1f78a8e8cd72a14afe85808bb3357c53e45d78a12143434d42ab808200ac7b785d9003a0ccc3b08eef0bae0aaa2ecce09008217642a585451e3117662ec8e091ede010433581770396022c4cd8c528d272b3435e8aa08cd700ac3b08e0900823ed4b3d86390ede27822e4c4e70b9117667b78041005617643af854b0a8a) (ReplayFast.packedGroup 6 0x25fca5b8ac492ff01445358aaf159a1a4ca2f8aa10a420e6c10f897f03fb24244718aaf0aba155432280d121ee073c0fe497f9f4e3b4c66d8dd11d9a1c5c23696c70dda1bac351897f2a4a1314ab688c2a96f29ac3498aa1159a14ac29085551d9641944718bdf15ae2aec7698cdb120a374476690c11bd61c5c2368a550bfe16b49a0859f0dba527437681fb0d45390e108897d17d6036c0718e4282430484a5b567f873a4d62b3ed66326b200aab31c2ab07320e4c548839d158a2abc2958a7f063629545578a071396077493a956b17ce239c5ef860710fe1fbc48290c900b234ecb8c4f838d623e0a9b9c32706ae4dcc07d82d300e921562bc8fe71b7511e6127885510b2351404185330c1211e42c056399e962954442889f1ae553be37586ed08722874aa886d30cea07dc4b994bb0a9253bab06c1ff14121bb426e86f2ab2f0f34187938108294db61e683ef25d6324c4bd8879110a1fbc1a0936d25e536e62988db8ab1f1ef43df81ccaaeb167c2d1862d0c5e031c01f8ec30e622822a9fc72f0e52123aa85d0f726362aeaa30c1a9034e0daaa2fcaaf2dc62b325e9c76717a647725f7cec311862fba9b8cf4d0d114cd6369926485bb50b4357876912a6337458a895b16ce255460c91e118324c54294880305ba33d43ac847b26690b76294901b0c9a193cbb8807f2cfd007e00f89e105b93e8e7d18974a6d321e4711526d8daa36028fbd5672b8545beaba8dec8c4b2ab47328aa685bb1894ac782dca11b2a6c6e88a6496eb47dc541462596ea0b742a2862526e25ddc6254b758c4a4dc45ba82dc9897004cb7c4b758a8a583438782a907be172c58f8b751e8e546a5bac4032a5e005ca8d4b4397be320cbba855493371c74bb948f783f6099a259c243050911a631d874c85bb4dc4312801f05ba12cc2348c4a8967266c5ba913e85bb4dc4312801f096623dc16e908d08d31cbc2618b852a7a54fc2f2846902e62d0a47bc35f07fe4da4adb87ea85bb12cc31282dd0e5e35fa16ec8f708060fa400f84b30c4a4dc416e92031baa4a640098017002a283444c803311ea1da4b9d895512b6254c4af860917be3b4c5b38b150fde36246c88d7f0e2e1abc806969891ef12cc312948c89674dc431288f7133612cca488b7588062dd24cdc72f13361f1247bc35f07fe0cb49b48f872a161fac59984bd02ee1782259c625096623dc6de87bf16e923de259872f0e2e23dc312878926e20b743d385b915ba1d94bb4895512b6254c5b38cdd22de100ca2f8a0ca2df18943c4937105ba1e9c2dc87c924da517cad381771c3a022c2a6916ea8bf55645ef8c3d0a524a640098017002a5ab4bb7931b11ea191c6ae824b160e2c0c4559224a4db2834ad381771c3a5184045916fac1a45bcb3e44b38c4a12cc3e6870724da1bb4b1c916a89671894bbe88f726e20b7456e876512aa2f7c61e895f0fde254c66e8b1512ba5da429487890f4e16e43e687c507d2565c4cd945f253254bc00980172cc6191c7fb976f11ea1d544388eab11a611ec259499b89862e14a9e899aacc7189493683e9187a3374294878926e2517c94c952f0026005c3238ff72ede4c6c47a88451b220c6c8bc9153082a473444887a305662ccaacbd77d05ba28342618b8528c2266ea9f960d0f2a565a47bd3710c4a007c47b872f24065d54ad381771c3a022c4cd8b5691ef18949b8801f2efa1f343e2975509862e14a9e953f0bca1e54b3142dd9e9e1ca420187c511ee130c25f82dcaee3200c3ff87df2ee2044c9195699aab246ecb4c4f5d830e3d72bc0c3c908295dfe114839706a95dbe23e976ea52b47ec61e87470e8a4a548bc577d88061f32bb9c24b1ab9530e1929772970f503412e977b29862e1abbdc25d29a95dce09196fea70f00ec01b938713dd5dc640587d902260bbabb7c60923255da601d80371b4a27baae7c6c70d92296a90cc45100413b9e773921914cd5656ae7959515395d468148368ad9b29bc7668a76ab9f1aecae75335a66a0d8c346531b8c1a4c6a259c44b096558ae39896cc9bfb11ec23e96f116da1612315c7f7061e58aa314c4390919189600f86290c564dc431288c3002600540218dfd251e00aab9ec6d11bf15cee00f9755141a1da44a98cdd167e5d6ab9bc7c107112fbe8a98bef22855cc638e8d5cae53230c9475723806e2cd2951c6d525455666294895512a623c466e864f23265664866554b8e0e43e4aa58674ae4313fc9344c0198021602b78c5350eb65bc4a8256db8a4211cc6b396db0c855c261019766ada70c6418d838915155ace52395ed1a61531e04880952dbe3d3a741ce8314254f7e37b864727be1e2a990cacb195e2b4272fce5f19594b6620294c6a58329f44e08a8e9993588c006932093db134431e401f93da5c2400f946b26e24b04af58c4baeee44fa5e0ca531d3a2a7a4f6cbc126e25c244f6853f28d60c9c03983d92c42100cb9186af25822dc4b84946b07b201cc193962108064b043f5975b0a4259f400b95eb199222646ea89ed003e1d944aa895b12a6245466d8b67162a3374b57949108ee3e0c24f925f088203e41ad82032d663154b6942db8a420ae411c864729f242f434382db0ffe11d44054bc1ae1251acaf5937113da5c8c35797210e2e1cbc664977725b23b0c00b87eb002600c40198bc12eb61d944ad895319b6)))) (q (q (ReplayFast.packedGroup 6 0xc6c6f28983191208ec48b8879108e0f241e58a3d068a192459157f3954229bc2a88a4505562a5c29586051c755fc67f688b6afdf037c2ab52a98f0a4aa43d840fd864a0ca429194bb01f9428e2d4839b20f203e485157ed87360c947179073037a43babf5c5210d7e366c86088c91e061fbc49d940f0f5e3742a19caa51586471464b52b18daa0c947ea5113a56240fa886d40d091209743698fb12ef6444cb5a832f1e4a4434a1957e989ca0d6cab3856d0bed5f9e6468764afcb342c2b857e387263ef258cc063033e19d42728435163201d2bf0c54108be15d40318674afbf289c00f8a3a800f1e0c00380af29ea486cbeec4f909615f663c197d8afb7182c30097d99522007c54357d78a7a3a242b984610bf55f5629e8ccaa0c72a44be8860520c6261abe9ca8114865f2c52c57d195162a4438c97cf8c0a1e143d857cdaf1a3f32be5c30f0d62148402381dd0c8a241c4848af91e063b4c6df84a70d0a08e29eec7810e321ac49ee860b2f931d5c75d57c780de17eabd9ca4d157a5ecc54457c59b722932be1cad90c0a2b0abe0d13d0dd5032e06588ea9eb73d6c5294df595762a1455c97a10f0237d2bdfc78f081a1ed2bddca5510ab21545624f5baf762a3a05ec9d5017a3ed2430c60b1eb62182bddcad92a423adcbdd57bd8c165eee7ad8ce8af7320d40a34ff997a2335a7adc983110a33847ad4105808e077441788851e06051c9e184a72182424408284211ff13d6e7ad9412af6f3c0c86050a199ae14ac85057b594a62a3c56c8ac32f6707743028e9719ad42868508982a1ef43dc00f8e80af631bd47b357af87860ef40e193749d033a04ab68aa2af5b32c455857ab953e114456557a995063d441b757a787de2a1a740d56d1d015e866d18a48827f04fc0a44e0fa38a2b64b7787b09c13090c23a871b0d1d2f6e9378e0f077d19de67283ef06fb38244c142258c0a2a1a07ec1c90b3d03062d497a70f9e08947248bdb06fa19dc07e85f10bd216a429e87612f42175c31b81c90b461224232857301825312bd0c5a90a7a51545c68489018e1194a624db38c0a37aa07ec677044a39242d4877d07262f6c29e92ed1d123e5c219846500e236cc07e4f978a7a168c2cf81c92f4119de11297a70b5214f433b846108be3e5c74490f9044e087403a80f11df93e5e77487951f2d562e10e90f886fb16a4112877d072639241be86772446562c74497a5af464902ac5cee9044e43e233bc2252f4e4bb477487950ced0df61128e490b522f6c3be83930b525e7cbd29222844b5e9c36b86d5044a16a429e837d1dd24bb474480f701da01d422d8d331df90df63e785a90a7a0df42d1859f024a01bc587958b2b670ecca40558b8c6e1414b23437d80e6287490692ed0f2a1b6a152c3330549089636a97a70f9e16a429e837d25da52043ca8225171a168c7e582c3943a1baa112c37d25da3ba436a85a92f3e5e9c3b887992b160894ad9853d009e38c450287cf0a46024413782c305290df636a97a70ee21b5c91197a506fa0c94bd48ee90f32562abd4d7a70ee20c9474480fb2f520034ac58074af53139c65c437d8daa488c36b97a5025a0df4a2a920d00e217c407e8e8886fb14f42d486d7239245dc36a92232f4a04bcbd387710f9e3f2c31b809506fa15c42f8879515f611921bec12d009e03f4038806f08ca0c4c00e8233052a0df43b05177a35a17a48bb52238b5214f491157a78b5214f4847877b2be61b5c36a839907265e7cbd29223a4462e32bd2c5a90a7a5e84bd1c0930392331ca2a57a1a48204c42b8801b0be21192bcfc53d0ae6531405e801b171a56e42d1579daec63d4a7efc5af0a863f7abcdc79f0f421c3c77456f7a5be249637c8924ad1b517c5668693122e2abc7888a3b140e272cb4690d717261be437d87572da25bdc2ac568d9e22245c51d8a071396082c109968d0cba1d5cb6885591fee5bdab46cf111476281c4e5968caf331f4484757979bba33844428f82af271c0c562578f824e549abc6c8bf19ba1c0a938c33524e15e2610886bf0dee495abc3c47108ea2c12bc1c42108fd09ce5c8874728ba0ad41399498aefb29dc55e97778a5638ea8d5c3cd235551060319440aeeb1b543bc57738daa3f52baad35904ba51cc36a814f29155cee0e48632ae331f9445e8529219a160459a8007090118e63af843e8c6718cc00f8638adf313a42fb4085803e0212b71d56d0aad5b1e3b28ad4aadb14ac2948ab0aa7725d478894f2a9df57bc55d53a3803604e258dc0b103122c6a4a3c5410a86251a42ac53110a949ae7388584a0f303ec1cd85af2746057a61fc7572a752dee1218b7b1bd9087e1118203043e2b4c3528669154214841878c3f155e5a64a4e90790c7a19142ff81dd14aa55b42d6908310ba49ac5485079861e2a84352890712122be47698fdb1ba2295438b85ad29de1bac2cf85a30a0a41e2b4ccabb1fce376261fc66904563ba465c421f987e087aab6d49d0b5a37ac2ff859f210616842368a9102064c1aa92c30f0d961b44339866f04061bd46b3893b12822be46cb8fdb1bd629549a08fe6a96f14ac5624ccd9542148455787a3159a517c34986f90df652dc535897f14aa07748608ccd0c8952de1388399238615742aa80d10a560d7456282251665470e4718bdf19b624142548fa7a38619124bfcaaf28be) (q (ReplayFast.packedGroup 6 0x304c625874ba266497a256c101227e26f4a5387eb07d2007c3a5876912be1fbc4ae8d9712aa320c00b8015002600c444c803321922674206840b095a19124cec9bd294e007c514852b020244fc1f4874b0ed225545ef85550882155c6418017002a004c01888f500660d045a1820321565ab20dcc3e9137a529c00f8017002a004c6eb894b03721d2e8a98017002a004c622899d02f6064c65c41b9937a529c00a80170026007c514857907d2040489f804311ea226446187eb07d60fb40dc8751251e28343b4895b12a62d9c58a8cdd19f618cc31a86011bfa4dc20dcc9bd294e06e44de94a70fd6005c00a80130062040489f801f145214c447a889900661da44aa895311e22c5466e864d0c9e2e7c5818d4502261d2a6ebc9bd294e0fa43f583eb07da040489f89bd294e1da44a98cdd12aa236c60c801f14521e0c2988015002e004c02188f5113200cc461928f141a2e7c4058cfd22a6375c1e383cf07a2317c3ff81610b8a133c3c54dd7820244fc4de94a7003e28a43b4895518321a8257fc3e91bad26f60098015002e26f438b804311861a8c38c8a0c937b2bfc727898318da26f2727cec3002e005446180130f720fa41f7894d1baf3d141c44aff802e005400985ff0c16181457f4cfb820244fc00a80170026010c46186a50d5e1a7c50649c5973e1abc2988d2708ee3aa430b90b2937b04043b4913e928b090c3d98de313061d64a3348df91be1a3a47fd3390c2a414a452c5310f0a185475d41b99c9e2832080d75b020252440dc8a0d0d622294a53860b0e32456c65087512f9122960dc8a0d0a420404a48801f145218046eb8702837300540098017037223fc36a96b48373393ca5381012922182c00a8017002606e44a780432e7a0404a4889bd114a2cbc3d8894b0f0a0d3464288fa914b00540098017121a1af483441b9802a004c00b80432e7a243429081012922154483289e111f5040600a8013002e010cc0081010b5a06e467d89c5114a5cf436a8945064e3ed2452c9c50d4a005400980172eb61484c00894f141a00ac514852b114a23fc36b890d08a234742aa86fb1dfb1be48e149c5820216b492f975b138a283477e97cb22853bf600a8017002633ec01e91b299f7040400a8013002e5d6c29085ad24be60044a787750ee607744e2802b114a28a447f8d810c8a454c584c9071e2249d24e2c013002a2c22452c1010b5a497cbad97cb141906e600a8017002606e41968d94837304042d6925f002a005c0099801129e3b0c4618b9922a60384bad852111ea22641c9914303ba0c3c02386cb19f620c44178ed319b6227c4838d671ba2129c6a1940f0c8623a415f82e707964912080d805037204043f541b9802a005c00980431d861694c028efd0a8a28a4c00894f0bfe1d7c01e877b0f9e37540dc863f039e07740ae925e83731e0c48389051e2230640b486a119ce03441e3835722a5040600a80170026010c76185a5300a3bf42a28a293002253c2ff852702021f3c3b887bd1baa1e0cbad8deb1e2a2414b568f951832131c7028f528203005400b801300863b0c2d28efd3002253c2ff852702024abc1cc925f1c76454a080c35f002a005c00980431d86169477e8545300217fc3af803d22860c3ca64894b138a0e7c0808157039e22940dc4101820206740cd87a08373073c0ef81b90836065c93b49c5802a004c00b830f00863b0c2d28efd0a8a17fc705925f03ba18fc48787ef281e10741f483c7188a27143d054c9802a004c00b830f1dfa1ddc35280431d861694c028545145260044a785ff11ea226401987832eb2454c705925f03ba18fc4838905121e3c4460c88db0fde05a47a991e1262a486c69a80d518ee5322bacc30f0636565c67383cd07d20fb41f5897512ee45743e388791da6038c38b9758b00b0054009801700863b0c2d28efd0a8a18daa32c10d1d6e519488758039306335aa95c6011b75372e2958dcb19ad374e121831b021a54ac6e98d70b00316a4c0051ab863646aac00c53d1df95f561f49234ab6f12c42df515f80de0aa493d4b8b802e005400987b51326302c2ff8affa92223ec2a2951a895b34d402c915f0839041608282ab2f6904167ad8a8f095a5f5433c8a690af2294c56c83ef1406271c3e8940f211e2eac44f86a5153e2bfc290860f020912b625683991c7912b625687d1268d12b62568ad10daa38ca256c4ad0b971f4495744ad9596191c5478a7d15b2294c7ad81dd0a7a600c124824b0b960c6c56c83ef146e280c4e38ac3238a5f0c66b8c0911e219dc5c588db016e425c08483c9079620ec407880302ca12b42e145cb8a7a19e45478a7d06360fbcadb85cb078e105c44f8879110a0d0c69b80d10206488c2b955b79e46189cadb45cb8a7a6004c028dd5055e172ca628131244560162848258b0072a3c5658ad90bb2221c5b38ca6b003167c2d186270c462864761852329995f565478ad907de021cbea8f5aafff15cc2728e889eb73d6c55c50b382262db4347868d0e3a42cabfec32526215feebd591b915855fe65378a452fe6007c3e78a97153e49d43c197f79966339a591cb230b5a0bd4bf94b2397562c8c54c4df98b3a07246fc57f58bae37e40e485a29647154417a89ab1436279c5378aa12fe616b43bb86d514b643cc54082ab152e14ac3c2860504770c3c10883ef19ca) (ReplayFast.packedGroup 6 0xdbc97987550eb20c8c672822d0f661a340da872516063514238975a845b315c39184fd0d1d04f63ad87570d6e37b43d7915680633b0c00f8a29020244fc01e91430d6e005c00a80130ed625540188531292214ac4a780430cf2149c14b4031802e0054009813d121a08b46ea891518aa005c00a8013020244fc09e890d0c8e007c514822d1baa1e0c478803122a60c6448a803d228628d460c8bdf0d6e23d444c80330406081c1a6894f0fd60d7c6e28e10869b1e0c0b496030aaa112c32d8b1b0f2108b66418017002a004c09e890d020244fc01e91430d6e08b48a980310ed608441a0895b12a630a458a87eb048648d4205827e845b473433c822d069a040489f803d0026005c00a83dd064e1fe470880d11b4e253a1a6c03d2286040489f8ec3002a230c192838927320fa41c68c7124bd08b600b8015002604f4486803d2286040489f922b12b63b4c00f86b7139208bc03984c70dde44dcbad413d803e28a401e9143020244fc35b8017002a004c09e894f0a561d944aa895b17be30a41a6894b0fd6090c2ab80d1045a1fe410192a6845b005400b8013027a253c00f8a290a5600f48a18101227e1adc6068441069a252c38384790cea131c039822c88f31c1c8c3434d802a005c009813d129e007c5148101227e00f48a186b70eca255460c86a117be05a40c487830f160afc44c88f50a56303426a87ff1a2a316440188b112b62d9c46d86530fd63eac21184571c1212c209ec13d1baa1fac1af803d0202005c1a683c708f20f3410191531f86384223cc03d2286090c080913f0ed2256c61486b7254d0d3601e9143020244fc00f8a290f061adc60f41b992a62c54121895b16ce1adc344875906da0da40d9864d0d1e472c66e8c291d5e04340898c7d0fb247a48d7413d802e004c00a803d2286040489f86b70eda254c66e975b069a007c514870308f100f600a80170026010c461803d2d5a52bc50689bd294e040489f87690cf204f40dc87ea827b040489f8015002e004c09e894f00863b0ca488d0b052f2dc4609874a8373254c58a8297037248d4124824b1a6e33744de94a7002e0054009801f145223d444c9367022631f431a42979186005400b8013008600f4b5694af141a0a5c94c9153045204f44a78101227e23d444c876912b6254c5b38b1519ba5d6c7e18d4f24be3e0c23ccd0b0ec10a5e1388bee807b26f4a53801f145200f46ea8101227e1da44aa8c191ea600f437b8dd4807b040489f8653002a005c009813d129e06e44de94a7003e28a413888f5007a226401988c3069a33ec3b2895512b6254c48a8ed3162a337425684f9066e00c414b87a10f461bd4b27899d052a33d430093910c6a375c92f8391253248d49859367022651746fe84789baf26f4a53801f145236e43f54cf5802a005c009813d129e26f4a538101227e010c76188c32922342ca8d8c132e6e56c24cec2cf06250a5e4de94a7002e005400984f90062040489f833719f61d944af87ef12a6337458a89551906194c0dc803d11860f1c9b782cd0686105420b8341052e0a540688307041626746b9925e933b073c4de94a7002e00540098031020204f44a781b904e223d401e889900663b0c1c8815725321b642d592351a6e518433c9491022611e227cc101227e0054009801719f61d944af87ef027a253c1a6803d1d86454c27c83c7133a497c1cb80f921de05524cec1b91ae513e68a984ad239a1e8a256c9bd294e005c00a8013003e04f44a785f1098e591c774413d820244fcb8089bd294e1fac080913f0ed2257c3f78953162a255464189bd294e007c514852b1b4e034400a8017002612b44a581b909f2105c20a8185035604f44ce90f11c46454c7e183dd1bad26764de94a7003e28a42958bdf0aaa236c0dc8017002a004c47a88990066393c4ce87ff100631644058fab1ec2108c67a4e4f937a529c00f8603145104f6080913f0ed2257c3f781b9082a0c0420b81ab137a529c00f8a290a56369c0c281cf12a62c544aa8c8317be034400a80170026010c47a803d113200cc76188c30ea21d541b4836b1ec202b409e928f24be28340aa8249072e454c88a83412206080c27e8501052e1a945e644f9820244fc3b4895f0fde254c58a895517be26f4a53801f145214ac6d380d1002a005c00981b9008623d444c80331186062472784f90eaa0da41b581b5015a4a3c506824b0492180c88144f9937a529c00f8a290a56040489f8da703121da44aa8953162a12b40dc8017002a004c47a8899006613e4301899c9c9f0f1c0dc801707920adc8a98fc30836375eaa181dd24bd26762958bdf0aaa236c86f84cd0b8a3eac05781b1107631943ef8b0319ea09141b444f99b4e06243b4895517be15544a98b1511ea226401988910ffe00c491a90e111e207bc21387d8895b26f4a53801f145214ac080913f002e005400988f511321e0c3b4895517be306446d81690aaa4c543c5878f057e13543ff8c591a2a3eac21197dc837326f4a53801f1452040489f8017002a004c47a889900660fa42568dd50f061da44aa8bdf1832236c0dc894f0a561a8498a92f50f1615541e383cf22a61fac26a8c5f0ffe0fac1f681611016486c27c94f48373040489f81b92922005400b801300863b0c4ce44ad83725244080913f002a005c00980431d8612b44a7899d9a16))) (q (ReplayFast.packedGroup 6 0x37e62d18df90b3d461e338866f0456118403a40fd8ec2280407e51538026099caf4514385a608ba7dac6d3262103f607e8fb4a27f1d7c8e851378d762af27a8c4dd227a3d42899c605154143be56686051579436e94589baa0d31cac829c72d0025409634d828b0d453f0ea5d86a3189623127dac75f065255227c1c54d1be7152c0454c4b839637ca046c5311895022e045808c811f56543b2408d811e02340094f518dc61a6a7a2c5770aea14f42da4ec397ea3d4a0b6c16d0bc53abe30a8ac29ccf007c5584e4f9492297c54a8aa300222aca70bcad518a62b5a6ebcab9156229245398a5f0f06339c9a18f0a9bab2af435f8a609b2b2b2c35f8a689a131aec55344e7a39217748ba863326f6139ca584cfbaa12178a67ac38d20e5338e0fa826697434d4c5d09338989718546719352805b082c002802d068206248124befaef6443412e940d1702071c1c2848929952ecea7880338c5e18b40194b8b8ebe117ca624b71806e00e46b889e296371ec417387b495ff14849284a3595222fdc5424a0d8d9630a466d8dbf1f3e1292044c6710cde0a242b484e501112536383879d0cde13945d9440795121a9c54542c98e7a1072162c40700250aae273856e81ff0f7419382c901fe006400d82c50556150c079835713621dcc03987e788ca15ca24dc09508110aae16280ff064e126c15544f988a22912162c0ff05920c9c1ee82c522d61c1c3b0801b01860d5c3b88d090cdd0aae15580ff00320c9c1ee89b100e601bc2fb8cc886c70e3c1ab42c581fe0b2419383dd0a8603cc70b835704561dcc7748570855703fc00d801905921f3c155853f0fcd087e18786bf04fd03fe16487cf043e0c9c1ee82c519721bd427c89e1141a28d41aa835701a203fcb8780710786533462f86e505621b9c4e4894d06c60ff498c8e030a8e10ec4a7c6312aa50d8e1f4820313c210247c781c7129e1dbc3b0854708761a6c1b1494f8406253c57f836396360d8c5588a8515762acc35396fb19ad0d8e58d8fe71d020d8c5488dbb14a90d8e1b18aa515063d443c28b3b8e3223fa1b1c363150e2cec9a94363a8ca293452588c70c8e1e149e7871906c623fa58dca4f16362b4a57fc5470b4128d61648a0d09f227841628cb90dea1f3c10f832707ba0cdc1cc838f0ee228d41ad95c301a25c3c0be83c3299a317c37282b104ce0fa43b0869d129a149c2a395e51a0e2bfc5278b1b956a2aa4a328a8a95ff3f9c1a68983130a245c788882f1e06338476996a72a9a5abcad088c71fee1c641394a35864e0f7416989c9045e4e7c1e197af0e9600740e1807108121bcc04a84c6941b0b143838cb889f30b1465c82c907ba13e4611871101f64dcc3fc87730cda15da27cc2c5197213e465c8b0f0e1a03ec68744f985920f743b984f89297293c6ba8a9a8fd715bc2b884e70bf10b1616487cf043e0c9c1ee879512964ecc162879185523ba2162d1f703ee0b144a687eb033a1e441ab8771137b502433747eb81fe01d41ab89b109ca1dc433742c987ba1e843f582c9003e252e2f482aa8fd70f743d08eb5064e00647c4879180de06744d842c987ba1e7c3d084e91d6a0c9c9d982c91dd201d48fb819d03ee26c210fc32707ba0e6c961835506ae278407a80eb0e960b1403a821f0f3e13a43d0421f864e0f741cd835701d60d5496189e101ea1d2c0fb894d058a01d43e787eb043e252c7f38b0f09761bac38b87910f621ee43c297a68f230c9c1ee839b06ae03d496189e101d61d2c1aa81f70f9e252c7408790929f4d648cc89c8929b023c046808b0201252e193839b06ae03ac96189e10b5a2434047808b0c6e55ca486c32711eb151c3b0421f8f9e0c9c1ee839b06aa4b0c4f0835701ea03ac3a581f7043e52743b0474b864e0f743a5421f8f9e0e6c1ee92c313c22b1455783271576252c3e7832707ba0e6c1ab80eb01ea4b0c4f0835514d62c3c65c93b30bee13944e4866f0da2087a3f5c7cf064e0f741cd835701d603d496189e106aa1fac48681f7058a365403a88f515762abc562894b139229ac611845d154219bca92821e92973ea45668aa111f7148483248f5864e0f741cd835701ea0d5496189e101d62434162807503ee36543e787eb1fce23d447d89c9161e59bc25d86eb0e2e252c62f83e90f71252e9d894c302f5243619383dd273e0f0c1fe817a91f70c9c1ee839b06ae03ac07a92c313c20d546a68fa90446308c6ca8cb908ba136c33786d12732048c0bd8c5f07d24c3c37548f587360f7496189e1064e0d543f58e810f9e1e467f387909133399c55a47eba6825fb414980508f23261c6cb89831e220c9c1ee839b06ae034431e85572bd91d2e9e4939e89f31c349b944ad93920d52238c9051206236c5e8932e845b37ac021ccd1169900f6820843b0d3d00c67ed90db218100569a097ed047a0a3c0284013937a529c00a80170026010c0189729141900c600b801500263b0c4618033129a2bfc00b8013002a040489f803d22861adc01894a70eda254c5e8822d0f0a23ec23894910a8a312c2ff834c88e300f48a18101227e1adc01894a70eda254c5e8860b069b1c643dc429793da1552116c101227e00f48a186b70062529c3b6895317a22e2a019c101227e00f48a186b70062529c3b68953162a2f444ad8b67002a005c00988f5113200cc12183ef2786) (q (ReplayFast.packedGroup 6 0x2544924884709ee10a418f968a91a3278455285f500661f3c55786050f0a483c4818bd119ae1ec45418719065a3aca238c32d265d0b864f085f500661e643e780ff1fce3a04468956b1d8a0b845528aa3148e36ec0ee847115050b867f3937105c236d45fb935307d20fbc71d8cf307263ee438c8a4e9d8b3a045388a4114ea29cca3281dd14da11c631f832d08e123464f085f500661f3c7f380ff073a234453a8a7314fe42e466b8bf726a629b489183e91f712c8e5588b2325922a5264dc3c3077a070c20448d193c23a042fa80330f9e3f9c3cc88d1065a5a1c7628c9b073a5d5264dcfe71e7a427c5588abb152a1e146f58c9b1131427e8cb8dd9154236d482bc71917ed3cf67f38abf156a2a6c56993031b6a241446d932e9d8b4b0c759d773155123464f085f500661f3c7f388d1154a2a0c5578cd7130e365c84d48d193c217d401987cf1d023f9c3ca88d1150e2a145488db52fa228d436a87170dd61a6c703c4db227936d63c29279130626044c38f1119c2236c6cb8d89167a447468fd21b0b7a48bc40b48d193c200cc2fa87cf1d023f9c3ca831b11a226dc5138ab1158a49e41f78d1f17be320c6c484411b6a260c4c38989110a33846cb87ef0b0244746f5922f0c7a44542789791295a12026dac3ef1a3e2f7c674834d157e1b543378a97169e2af268fc905213d23464f080330bea1f3c09d8fe711a224144c08cd722a12c8e66b8aba91a30c6c4f085f500661f3c7408fe711b623444d989ef15761e1433b88f1243616f46f280b3035a046421781ef20ad23464f080330bea1f3c7408bdf1b121104b688b3d187a236c7f387990f2a03fc468878514762c8c1e48c730b7e05848e88d1f02ca20f43f184c91fee17dc566806f1671347ea858e712e8931ce26684230ffe3454258851909ee3b147894b239476281c5ef855719060c6c5a18e23159a080c36b90f891a32f7cb688b3d1b1230f446d831b11e2486c2de8427099a205c483888519c24d9c5b8858102ca4c6423988d0902f5d1431e816509de2342170ce3b149100ce63989e10bea03fc0198b2305c24acc40b839319e72a1c53697771485205e4f085f505c24acc0198c7301fe3cf459a8817152e29bcbbb8a4496a72cd440b97f2966b5df45264817902e08b453a481788a2205c1168a4a902f03840ee8cf30ab90b8617086d52eea1ddc1ce85b285c32c8c0198c7313c20b8455f8ab515362a2c290906522924ec2170c9e11d022c8c0198c730bea03fc68f8a1b13ce26ac54b8a8114de2a54196839322921de454c86a505c2241c48289031e2233845e88d7d2722040c954838307fe2a82170d2791c760cb4ba28f130a3e14648bc82e111ba238c5e88cdd16a63b4c9c896c30206467c1c1871d2e820ffc76a42e19e261464ba2851f22f2191c59e8555089609dc40b96c3122e0b8240bc8012ea6208c493811711ae4e42170c93b2d861bec1e4881712261d1c1708cdd166a4e4268fcd1f15622a146f5890722923c445a68ab29a3f36d485893b0964700cc63989e10bea03fc5918d1f25663a047038a7914de37645394e07a5660e7418d93b31436279c4d58a9b152e2a547038aa124f25d5c3bc8a990d4a3acc441890526ce3c4c9e4863e9d672f7c9a18eb31af94f2628f851922f22274490893926b6266c206919f0df6386a9d9d0b1276211445ee94f2a7632acc6ec8ac69a3f00cc63989e10bea03fc9d88d1f14ea29bc116977d21631b5c4a64d1f8636038471d852b152e077474e8521120e325443c84511a3e42c4bbe53b1949629146f589071e222d3452686d720b5381e18d8cd70f0a381c80e4eb38dea3acc5a1535b910623ac9ad9504a68724545ef970c96471b54bba8777073a2c8c2d9531991b623c490d842702ca20ec45887df2492115a591c9e10bea5dd41ce803318e603fc17a931907de4d0c9b887850f6a261c6cb8deb16454dc653a8e3b14954d0e3a9852b0f6a4b2454b5319958a14acab5530f880610040095203994a4c3a019cc7313c22a9401986d52eea1ddc1c9839d150616cc84d890317a2335c5578ca524064c3e3e493d90b2318bc009403393c231ccaf68a9315521644541803325872a4c5528aa31d024c0c7388d26806727846398aa52136240c5e88cd7155e30e490187c90f8e1cc4019459193c22a941c9877b0c7a241c4818ce117a21c0c551859107d20ffc1a68aae8b230cb41c185911c0531ce4f085ff18e62a943028601155e2a8c3e48c39240531ce2ff8c730f8a1f2417e84030e5e004a94cca411d3a29ba639c9e10bea03fc7f38c73158a29fc9598a5524ea2f7c48292779542433e74e8a5498e727842fa80ff0c0a3f9c53a8a9718e643cc8a48a4b2dfa43ba639c6110c1e089418d97a7152e27cc51389b70a4249dc1ce8a4b01c207748678e9b192a0f2c487844d18e549de54b877b1e7a16b4bd9973f1495497e5378b3f14e503c6078808a9bdf0c6c6f74b57a8222d5c04548f593fa23d40454e0f9c1e2b42922cce11e223a04b7195a0a42b2abc552920fabda050265fc38f266608a49028325273232fc09985911b414816192838f273202440e38269248d47de2a3854929be022c13693d0a3d314ac0b485552892037c06a920497fb152c5fe51d1856259628e6d20f1ea542063269080a36708041de82372fa946bea4580912429) (ReplayFast.packedGroup 6 0x4f22a70c0c10dae3924271958b009e4b5c38390f90cde117421a93c8992b07742908e9d192a241c484882f29c212640a456f9949e2aa4b328a9b2d5a53a296bc6d725ae5ad61cc97fcad5b334474e55f98dae392402792d6ab171b5c3f8958b011553a65278d2b14f1138e06087f109c653a404544e381fe030436b8033003a138a9d9c7cf05e9138e9d9870708ba138cafc84eaad4f0c9419594bb256d529e41781469db311dc76c8d26a7b32a0ca5393d8ad1718145525665957e14ac554565994c214ac52e5653948e14ac5254f978b3e168c7cb81c9248215ca3dbc75b0eae14c454b8a6114962a1c3db8abeac8f2a142988a86ac4b2aec2988ac4ac0b296c52f8d2714c9451e4438b671852220c48a86470486456410891fd0932451aa2bca87157a2a5c5308a751496515c552560394ea14ac5384e4f9c9e29caaf2ca7526a629ca067c0cf01152cd63e381cb0f8904a68778b35154d00fe094803ea96f52dc55755c387320d5aabfcab50c2a2afa90ed21d1579471e1878a6f0d96471a3a5c32707ba1fe41e180bf031e1d2a9cec3c7273a1a82ab9c64f11e207b434644f989f2291aaa5c7072156552ca48556b8fda3a72aa4c3972afd24f6981893d2821551636d915f0a0e33fa9c9c7171659398e3d096f90f3d37a661c8de91cc6004a7f9ca731fe6182c00f8a7e85a34e4c16854f588da53d2a92c6011bb14b861cc8229266a0a7416792e0aa372be47818ed30061542eb198ccca5c308a49705509a5f61702a82c01d2e3526f697d85bc823f047c4de808aa9eb1c5c81f54f184524cd461187972afd532e2a78e30a993072c31954c58dae360282cc79d20b21e7aa58c3290656022aa56d5ed24d1529e4429802a93b03d41c68356a9235fa43d1547581de022aa33d077222650d42439544a8cb153c6995423999a151cb8d54118d963742a04c50d0c654f66541956f25e54f3e6668ccaa1f72c64077816f2e2e317a58cc39b28e90b463838ba50f3a067c03a82d1163243ea9e4c6f112e64fdc019916aa7671b4487c870701fe4fdc33787a32aa200cc8c253b18daa39229c9c70d0f3a2ddc2728478a69f5edc483532facca53340ff8335866a022a98cc5090392004a820c01d20812e0e56c8ac51ea638d4981497199fe141c3764947866e2b344b8920f0a7e251c9278b83217e2b625c1c337241e14fc4a3924f158a1e0c5c1524f856219bc8588cff27052e0e1e686f520ce2c2c4bd87ef17060fa45c5cf47032238724b8c337159a15446c6839314aa2a444b88d330ec20cd4045845f171619bc67c906710aa17ac262927292e32a443af853f0a7a251c55d82b1043a043487c867104022b648e286f5046e0f344b88d70a41f34cc3b09077066a465e22f808aa31b3ec434f90412a8a58128a8c6a70e3658943a2449b8126126a658ccb11df62a1a224cd4508922002675c31b1bee33ac5a550b9864e0f0a858c6ed0a0e1bc27d6c72b1f593b167628327012a0abc1de82fd0ec2427e2a385451feb1bb437984dd098d3b161938ff506aa0d5c4e483bd0786070c76280129feb0c9c1c78ff505623ffe66687609feb0ef41e18c9b03862864009862d0e5e30e43b985a51e7b140c3794ec5817e063cb87817b0a7a16a43118da1249d3a7e7ff8ce4999b15242a3808a92ff08dc6df47138b02161c3008cb08d270fec9a745538b5e0e6c07c815a85e3122c2eb945483fb2a8453f85510a420bc41cd93410d4a1b543688a6b00a2517c0fe8ed30fba1bd44bf42f18a4229fc2a8804f14aa3a7448389051212245c7888af91e063b4c1788acd28be1a4c74f90c11aca15542a98a6b0dea4a8c66682030daa0e64b2942f194fe1b440188a6b266a0e641148713053a0bc41894031861e1b2c3ee86f500613a9601596989b6b191c2258453005237742958785194e1c644a888472c1e1ec40f6898111b6486c2de80b909ee3fd2139c6a72d861bec1394d51920e24147888c1902d2463435047f1866a1fc2679ca7514fa4a642958783120e508c48248f5953e2a6491f8a9a91a332747594471a8662af2170c3e92d3d00ce4f085f501fe00cc3e7879905c229c453a8a7f0a561e1430290b7120a240c46d8bd119ca11c453642e191a227842fa80330f9e1e5407f82e11aa223d46da8a4b26e207743a9863f120e240c4178bd11df233cc3da8103065a0e4c9c94db593c217d407f80330f2a234417087cf1aa223d42958db516a6155436b93ba9b6b2f7c4828deb2ff133ce6728cf29aa32b1452a927517be241474e97f891eb181452580e111ea2afc36a8d510aba1104bfc8e9f0cde2af26a8cbdf120a2e4e74e8a9691eb18144f98a27136e18443078719152e03840ee85211d3a1ac464a89071212113478888791da634acb448d6085c3234417089e10bea00cc3e78271073a16b440a8fbd26b21a9447a90ef1aa218144db8a2713e62a5c55f87190a4211443238cbd0df61be487591c3122e2e4a6a8cac515422b4ca2f852b169a1484323897d1a3a084c77e48f593c223d4550968d1d4923d635288f5136e289c4f98a97157e2af438c852108a2191c65e90e50df61be448b8f11172737746a88b9303ce329a47ac5790f0a36d4759834d28a60fa4bbc832d11e93ace54d822d158d36d629587851302236c2de89871b2e260c6ee8deb13ce26ac54c8a9b0c8e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x154c1cd85af1ca606ec7ef94d7027159fe07c950cacef049c91155fba39257eab2dc3b313f237c2afdc9f91be21baa845c5fb09b613a437595fb1eed1ab618d86470d5a422aaffc2430d5a47f29bfd37f2469568e0938395065a0144a3354bbaf360f7c5988ee90f393a7e3c28e9ea8cf0e0c0ae815b2d7a03dc0ef50558b5e17a48d680f727693f0e18d8211108a57fa59ac729168e3a1459a840122a618cc2828b849cb31b448028cab97565d5c36885af1232519c82a918c97030f3418d816695ef1f3c3bb416782ce0d0257ac01d0912444a4fec78315ee339a2cec395024e16743af8cab199916761ca85ad21062bd45c089fd0b392e062d68af50916420c0e58e5917020cbc1988fc28b3b52ec2ce8f24aa37072cb6f54e781825e62a44c0f921a545361f7914ca7b30fbc53f5363afb62a12910c5af2cfd428619496a6a0c729ac81e8aa09f970e4c9ac4aeb87322baa6f3c4890d3536661ce977496fb190c7388d9896d70c3c12186b30eaa08445be827f0e2e21743e38b1507d22d2a470c93b1da622147b493628b4b34ac29e8545199a1d7c29387cf214223842d28aaf154a29c45548a8306364f62470ca97154229bc52d91331536379c54045a58a8a1f3c293875f199a14f469590a10a4223848d385a50ea22dac3c2906314d62b4c1878fcb0562554479690ab0e2e080c5bd4b6b8eaa1d445628abf14c22a1cbd3871916d516962a287cf0a4e1d7c666853d1a5642842d28a75158a2afc530965b150d16963e78d2b0a4e1d7c66685470a92151429e80110b5a428432994890bfe181485f8fcb143a0ac485884c70b4a3cb4038812526ea4882a44c5271bd6241446d85bd09563f2a9ffc78519394f2617c826ca6c7238c48485570c8a03449b150a18fa242848c2c6d12309428668393c911c22a4c5528a7114ba2a0c5538cd70636084418783ef130a322476983c70562359cbd78f2a91c34f2468388e115022a1c112822d151123864708a99157a43bc9648cd691c34ffc4708a75214229ba9ffca5b21422982470c8e113ce26ac50d8a9722661e1411d48e184220c3c58483cb08a223845f58dcb12fa24ec01280db13e6289cb7b8d66a793341c53f8a6b155e2a844e58a071476517c566968d061e084449d8beb12fa359c07180db2ded47a656c8aa11e2a2b32730c2b10ebe080433490b09a570044666875f072a34ac48880509c6b1c647304d578cf2295c53f912307de2512695c5ad0a7a15241ca978e96a70c6c9b64b0986360fbc6444a198936427a1a6cb0d079a5e244ba41298dae539a008c34b0a7a33340f285450022290453a8a7114de29fc8f4852116a63a74a7089071212546c52b4011869614f42a28ccd0a4e4f245848d2b0252004471a8a472bda2a94b4581dd0c86240c5e88cd7150628641c996f91aae0fa41a64e3596a6114452581dd01c215645ef96749a57149c2a2853d06964f245dd8d2a96132abc5628a5516123a72695ce351a562aba71ad1c51c6a4c7430293ff2f854c7698e976319cd38d6b458aad213638d46734011a7925b9c0948011148e5a2c6cd8a5c80232d4c525801114c12d4e3028b52a84350846734d2b94aa025c6598d2aa7ff4fd4525535783aa05928f4d1c51426277c4d18a4114ea29c45378a7f14fa18146d18907120a3c4460c91e9079e1e3a96dc4f9149934fe2a28549199a166ca518e1d26ae3d1a618c1c71c3928663af97728faf5a0452a458f9da659da2c6c6ff079e4b6a1a5c53d0b1e15142938ccd0696163461c952e8b1b1f3c3df858d120e25d494c8bc1056230c4376458dadf21f3c1f481e507fe16322ccce350d41163678896c9091e284c4ef89a3148229d45388a6f14fa34fc1e791e8891f221443c8f11063634dc5b88b4b091e0f3471183430b1a339c056884712f61f5c3f790f08b1b1e0c5258d2b1549123e5298d2b15590d2ea4485990b1e14f42a285490a8e33343af8527091e16343e487cd0696169450c8e1c95ff1e0c57f434b8e2e1f3c02787730ede1cc41a591af2db207ec14e899d06261bc403984c6869709b48d396f9192a56741a5820327a10d2e1a5878327fd567652b8a412f9629ba9ffc3cd19ce25d478888791c465b22317ca5d148e5f2c549458d8b3233343af858d0c5e004c9ff87c70eee1dec7eb8291073d4ffe31787bd0b354c765298a7d1c762ab22cdcccd27fe427a2ccc5490a8e1664317862d0b36568a2ccc75f0f9a1664901d34d1da31cbc3988012992b294c53e8aad263a2a7c0708c948b331f242c787cd0e5e151c3af848f1b0e04bc76885a48b1f163c901923b1e9e15242a385990c5e1ef4ace458f999a0bd43df858f2b1754a42458d788b1f0bd43df858f0f821524666952f0806122c09885a48b1f1dbc2c7869a8697292c55f8aa5152e29d4543834b14c12fb65f68864a7935fcc5494bbba9c21c1c93886d1177600ac07f82d10f9e1dbc50e8f77199a151c2a48fcb2aa242ac4b990b10dda131c39b807101220bf4910c17b1c393f2e6668707270528763838a1d08f248843754f778b3e168c0e48fcb1eee18da5ddd2710da21c1c2d4853d1e661d843e78bbb01fe5e7a5ddc6d108be488c0638c2f065e07fc09886f10dda02445dd5271a9c24f248c2853d24e21d828c2c7070cde43e4aa880ff23094f26383866f21f2117c22e843501fe) (ReplayFast.packedGroup 6 0x469c0a685ad06961d84b7c862f05fe1dbc18b83351412148ca5f4a0986961d8418b8bb30e0e419c37a8333066a2d84201816b20ee10cc38b86e50882169c64a83c102060f1c3c989751e2220bc6ee85552ab62c743ab8dec862f010438480950e622824a1a9077086a4dda17fc041018e03bc0a685ad2df22d7c385831706961d8461c833304d64a7c200873105fd4a7e5d9929f0201053606380ef00821c1c37a9465029949f652f89b3144627bc54a87832a4d471e38b9308a32f54645684b5f81de07dc5af80c701de010438386f51e3605368d3814d24fa2ae20a6d1a7232e05343d390f70c023d4c4ba897712f63c446708ed30fde5814ad091c7061e53cc1e68e1b08821dbc83b519795a22ab4a7e8ac296bf1c1c02080c701de1bd45af9197072a54a69038ad1155a54665618ab929fb549454f5207a34e481c93ecab114be2a547a9830f24f9481e8d38051240e05365308a75029a2a5a93ecf351acd481e3008f5312ea3384922939101a2040c0ad5197818e2d7c383804101de1bd46eb96f9027234b6ace92d5079a25d44bc897b1e22365c3f795ad1a5a292c9818a449e37153c7134b5f81de07de6958e02831b077452940c7818e419c78d91970a8615042b0808b16be06343b78e72831b022c02087090ce607dc0c651979c06031a78dc0c720ce3c6c3b08e27140a0cc48cb4f1b818e419c3af85430a82022c5af83ff1e3530c64ba8af91b7d30be8e68b639a4e2a5a5afc7310e5e54a408087b782d638720c6c6f3098e1414a3d413995a22b0c5348a9f2f9a294a063c04120ce1c2409c834f0a7a16a4502922308be031c617957503fe44f4a9f86f282731c1c833804101de2d7c3db85af01ee01440c693cd02be1dc4a7e920f0a8615040458c31027106363839067008203bc3db85af01ee06640cb818d0aee15c422f854323a2022a3dbc6f50f6e375a4a5cb6302691ede3db95bf12964d8c3db93d30c02298455f927d1495252e3db93d3208e338448392071295545e58593f3a38e295a9e9ca97148a54ac5404b5fa0ce46bc5af87c90f8e1cbc37286e32812124c0e29039066a0f129e6c0f70b5e055a823d7392b4a1614693810d14892d7e07787072d2e1cbc3e285050a122e14379903901160ed45af40ef864e03ba317c62f155122361118f8b2c6654cc13640ef81de1c2494993cd197e22343b085271b5e411c7a387cd199a28042ff90fb27a62a2c5278dbb15694f4e9e98a492f96297a9e9cd2719c2241c6ec909aa1f72a545228dbb1501411e823870901de149494993cd111a1d846d7804120ce1c1c9e4840308021f047c58013140217d487d808b087610f4287504781de1c1c3849293279a32fc44687610a4e36bc02090670dea1f1c3e293c9080610042ff8f8b03c2004c6668a010a0a17d437995bf077206840689245120e25d484d894b2f421e2c66f8783208d4f36398872f0dca040420183bca653088c1004a0194023f140454cbf8e123daa446c7611b5e1c241c7958326524ccc9cc80c91ed632fa077d0670e120c9c9498f6b111a0e3c6b5958306ae03bc65f51a18c2a4fca6fac6b30fb922363849293279a4f3c7b5804120ce1c1c37a8ccb23420fa47ad8fe7238a22346fa97bb152146867ad8fe70c620c9c8e286f518be0ef40b7816b055e1b9c372808b020210ec287878b0a2246829e6c3270562088c7a39533193546be2d4853d211e199c50251818c0a2afa8adc605149541467f39518914b2b6455c8ad11586229454f4f678e3255fa446c88d2a5937ce0ce8154991b3904568482d95b25bbc4164171a30205c2634c7d1175530067d891ae905b31a43d945d98e32548455c8a9f20a2456cbae41719c4e022a0b6c171011505662948c00808301042ec89e08083007c02085ff20ce1c2437a816d105a2b5c577878112de2f44646832d0bfe05cc3da977907d20564b10819f04bd323600f8ad71e1e1ed2416c16d105a1bd4646801f0dea1da44aa8c1915de5762688ce1d29462e122ecd06702e61c2c2ec416d8e0e01040b68ad48bb314fc9d3854d8bc613141d0c3350ec105b62ff93ec82b305cc196869300263e3c1fe819f078a1b9c0b693d31be50106416906702e6007c38587070dea34445fe8041066a153470e91d105620fa41e3819f0336065c2ef85e10a8a130c2ea85d9155a2ae456a95211b56040c1d085d91eb616c40ac45d98bb22b5c646cc8d0ed117663c088371f26544a1d0c3a1043a080411b828d0ce611042ec876915aa29ec56b937f151917664aa8953162a3d9c54785d915b13d9e60c8bdf1ece545a2a6d06702e62ff419a870b0e0e2d5cb4d808b00c606742a693cc905b419c0b9870b0e124a4c41691d10dce54f42f28bfd0a9a022aa9ed06702e61c2494991d1064e53347c7953d002520b6416963aaa7b0c9ca9e8760ad372d5ca9e84c30bca064c0bc8075096a022ab40c529189d0cd61998334a9db53b4a755571916a12028acc95b12a606e45b38b1519ba4c1c8ac81150eae1d6494291251efa203aa93c52b079a0c6c67394211fbf059c4ba80e301b63c4442394490c9a44ba729c127072a0144b4d97ed2a4d276630a976126a5154e07b85eb0ae10cae2a085f11dd21c3cab882a72162131a0ddc0f9073616bc02890791ca6154c0dd8fdf214604e44ec832b08c24a0cb8883589fbf)) (q (ReplayFast.packedGroup 6 0x30bc6968dd7136e2b0c55f8ab11d4e25d44bb8979152e3c447698d971a5637626ebc783232d34b65568783154930be6178aa9154a2a8c30092c2985f3a046178cf30f1625d44bb89791e223b4c6cb8557004a34b4695d61b0c1a18043048abf13e634ac54b4d2d95622ad451189ef152a181c3018d2b8d6251248bc8d6699e72b0c3008ab8985f30bc3c59196985f465c74089751e22155c2aa89791b2e25bc4538ce113da37ac54a8a9b152e44e488e8c2f102e1702658c82911a9123e09c80c70dae03bc02087071c9232c40fb848e9413282452a4cb194fa2b0c5568a53192b49d45ef8905178131cebe18e0e891f031c36b8e490dea1c1c02080ef02721d8cb7c80110ec20c642478a71148e57b495e448f99e644c45c58f53091e25d4a9c8a44971738a4525448f9ada14ac7a987831dc625d44bc931d0c9e19347888885091e365c3038603167a2dc4b0d87da96bf0fac4074139818e1b5c07780410e1204e45af8e490b525e7cbf1845f2446539c1a792dd2ae92d7e0638d8d16be04e47014b5f81de010438386f517162d7c53a8ac3152e4afc5254b8b957229cc54a92bf14912d7e2988601208e3384483930327a52c765628abf152e4f74558458f8a6254aa09cc0c70dae03bc02090670e0e1bd4293853d0a8615046c6808b043a19cc22085612fc604e42c78ad1151e2a7c5298ab90a4211dc358810d2335163e2938b1d0b1e1e0c55f8a972f5a2ac429084770d62466a58eca7514da29cca958a408b1f1d7c2c747b78d6247922c7c7b705621cbc74c820107d208dc585897512f222146cb923515020d2e74e8a428273031c36b85430a82022c10e86730ac23ef4bf18d8d0a7a149c07780410e0e1bd432991c5114a04e44a38a7e827304e45398a8507de0d2a09cc1390c2a32c453a4139a8a6260c6709046818f1c1c83380c7010e0c5c3338041238a03bc37a87d1205e46bc09c8fe7065a380c7e2854301165de44c0898518323b4ca8b43178cce021c3838041018e471483386f5062e2b445618a692dde1acc7019579126e2f445fb87b315720fa45c58ccc862f199c07786f5062e29e48918a5715de163c4bb489987e645e218bc6670e0e010406391c50dea469c18b8aa926c2297218bd1a70cce021c3838041018e1bd48e2878b12ea25dc7888ed3113203840b48316913347143c589791b2e22645044317862e2afa504ca4522b637aa44cd1c511321f44816489992f2365c4b78bd10b5a54b47f387b105ce226461d8eea8ccf021c3838041018e471407786f515b22b4c53f8ac50cce2abc504878b12ea3c440b480e114aa16b48284a09958a2b645508a7f15a647143c5897512f23c446cb96991bd649d469585ff21062952333caa10e0e010483386f51412199c58e8a051a562aec37a870700822e0a58ec551163928262a88aa10e0e010437a8a090efa2c765c18cf894132a8453583952f962952317ca612caa2afa18bd191152d04e609c8ab8810f1c1c02080c7238a03bc37a91a7062e021c49f888f0c5e2c2c4bb8ed320c518be38380c70dea010407791a7062e021c447893f238a18ba043d1c5010e59c45048a6d14b24d845454a098696355c53c434b9f7e3bec1e6896f020620dc5e885ff0f662e347b34317a38a0d2c0438a09062e29fa504c087238a2824536959714b1282650491230e320c6c9b68a6494134714afa434b8696223e4478ad8869724fc8e2834b0c5f18bcaf0493fa7b229b2317c71907de597c52c434b940e272c51d8ad314fe29ac54894b7155e1acc18d882707da4d441f58ee301b61c6c85a4317ab2e29aa0a6c1bd0341031e0a68b5f0e0e010406380ef20ce05f437a83170d4a19a450485791a5a0c641a596652c0624fcbe996530c5e03842958739158524fe09d893f0a5631cc556493f98e62b0a1a5c5790d4a0d2c58e86a5192a24fa696d1f70ec124fe53c904b25aa3cd449f4c95827631ce753897512ee25e44bd8f1110f222147818ed31b2e1fbc8118c95175e31cc9858a6f14b641c4187942898e7586c2908d691ace37d431e86450e36103c52b8a6114ba181c8b24b1d80a229f4568903d15590d2e1a593472df21d8418c8b1d14d22a7cbe58a52963b5be431797f90a42567496a8e2912ee3b4c7e74a09862e05345af80c70f4e03bc020906702fa1c1c37a90f714121dc458e95292b7e34b4b7c4b1d9572481c6eb4a098d4a4d1c5048ab915622ad45428a7324fa2a8a504c0511412298453a8aa5157e2a1c7f88a9694131804504802918e62b445178a7914ca3f943c18b1d239931ce01486012586465c92f8dd90f0647345378a5b14362c761068c729413282458e53f3a9e62a8a9bbcab50d66297a4fecbed04fd1ede00c801d29be0404a9787b6862f0c5c3b0852701de2d7c0a6877d073e1c1c02080c70dea469c5d9801d1712080c4fe925f1f4729d45618a871f464b5292fc0511fca29f4568903d951e29a454f8ff18636090c187852111c2359a7f2cf5312ea25dc43c8ed3192a02649f94c9594b240f454049fd955a29c45528a83063627f25d9d435086e41da18bc0ef029a1c1c02080c70dea1d7c199833520ee10cc220831705fe2c745048ff1232e53cc78889751d4d2c765688a79155254ec96a4a09a586465ca7988dd1e2233744ba92d524bd0bfe7f2859e829b2d7c02080c701de) (q (ReplayFast.packedGroup 6 0x1f1c2008590ac770fa47a7562d846e4a3ab15ca6d14ae2904537804703ba1b2c94c8907121e20bc57c87ef028e36fc1b2940e9aaf29e452b87a70d66355ab08cad9159a0d3453547e7a4825b5c3f34a19999633341588a192c65580e0c7953cab03066c1e04d5794f2355c536483f8e3a20faa42d35114bd4e2617e9580a27f1d844ea913f018652149c442d19d6a0b42afac43320ed576652580e1154956fe36a8ca8ab4b0cb4701899702f64e0c15884b90baa004ca808f249cbb39745fb4b419532296c5a08a6e8c2f14c430b810b0b093de61f98f7882b70324061815aab3b1a341728686ab070e3494153d5a7aa1e3a2c8c62d0b2155d62988afcaac3189c3118012aab7038409f544f8c3e513aaa4d01f2d4554fe4ba896f18da2f443b487b50c0a2b02a9ed53d03820062a9ec0c50382006a4d0c63d0c7e134c4d0553b8e361cecb8291beaa73315c3919384810b1b4c04243f786360fdaa95c61b07e61ed2a94c46d0c692fbe1c98beea9931414a6455279d3a28344844c0184ba5dec1c9804f18015466ab090c0aa2f242474e54fda9be05ec6d054df871e0c941318381173204ce0e38132a93b16bc5a25477a4e24632a20c6cb0fb94cfe9518960a0bf1844b164c4d8d7a3374290860b26ca464c87286432db61c840ea880b124928360238c29141a417ca12461d8c3a3132729c5ad1ca52d961019424832f155c068839b29f6434c0ad81cf032e040c3228b65267d159e2b38760a85333844839302986b1c643598c34a8331c5c49e4e719ce21c0a4d4c3e913525e6aa0bc6011b6f36dc38153d3af365104863536d88825e7a9b0c3931c793ade75b97bca6bb181429586a720ae260c7888db50aa94d1e228852b2d5a155299bc9051d394ca62d7877ca63b2ba401546838eb21a0c1b64de3808217a429f87a51f9d30d618d83ef04862d2c6f188870ea230d2986ca050bf613a496ec4db0dd52d065a08b0aa587082c8549248a57f1d4c99b52bd99ba2f4498d87531ef54a1628082df101549f635e84510df60c346b289391acd497e35e86fb041e435a765c52b1d9501fe29587830b8216f4003816500fe12c22b3c567044605ea903c0df1b4d47de06880cea3cb1da44aa8c1917f61354577517fac2245fc59251b38df60f24109925516253c7e1f98f1ea35f1c84a0b4c1b95e2306c586519b8542204a8cbc6112c9546460fd86eca2ef0c7c06d8344a1531d4c3ab875b21514596888865f0cba082c22451518d7e0c3c69a81871eba202c49287dca28f1aec5444497892e155285ac7cf0f8d42ce131905182f61d8209fc13f0aad0b6e35482daa097583cba95047822a42ca139c05f04e5394e2ce8e528a6714ccb7845d98bb22b6281ec01f2ae931be18d8c6e988f1e9c623502d8eb24a126a0cc3d1a812ece0bd8bb2a02715e48234ff18c8e4542182c60b06092c463588b109cb71ac472d4fe58c8e5b824a4c01f12913f3e079876093171b148a3408f8ec6023a42ac86110a9151e323898a85ff151c17f4129803a04a267dc75f19f53efe00f967c9eaf14fc8bb4911865e2442753c6a72d85154e19493288a8714fc2a9432b8a860caa575c32915d539a6192949c93371a9c4cd4d7f9cd20cd2349c32d0d2533d61928cf4974f1ca43754543adaa3e0a198c01f202505ee2a0833081e70cbc0bd408b81e6022a0b7c16f011505d60ba808a825b04b404540e981d2022a076c0ed011503ae075808a82f305e404540cd819a022a061c0c301150cc62a1808a817f02fc045417b8662022a064c0c9011502ae055808a8037006c0bd4135803604d200cc01902f504ce00c8132946315246d049d394d22e9c54f489994d2506454f45498ebe15241ff83828fe304c48584549999a15243af801f025e0ffc13d81fb26ba3d5a098c707185e2b545688fbf00822b0c556852b0d5e1bd43b2895b12ba3b4c6cb81311d4e30343a287172dde35fc2ff89ec89df5bbc38b92ca82631c1c6178ad515a21abc7df8aad0eca254c5e8895b1da60104833817d0dea1fc427787470e2e04c4446c3e9259504c63838c2f15aa2b44357895b1da61bd43a3871b0e3a257c3f78953162a419c7078a371406271c0be841b082a2264547813114fa0f244e98d3682630f1c38b8e0f20ce332c6669633111a088caa4813091331c1c3ea8de889df1c1c833817d00822b545618a371406271c277871b22f2181c44c48b18c0e4c32277c707146e280c4e3906702fa194c37a8ad500822b0c186880309de45e43038707146e280c4e3906702fa194c37a8ad500822b0c186880309de45e444cc6af0eca25746cb930c89df1abc3b2895b1da61d14458895511b614ac28b941509de13c45e687510c9e19342e384570fbe02bc01047f18d5e2b0c51b8a03138e471456c96ef105a28c444c87468e1714ac2268c0c82630f1c4a98b150e0e1c2c38483ff16c210043f88a8f026252fc0458335043a474415885f923660d6c53e4fbf8e0e30bc56a8e0f15a21abc02086f51f7e16ac0c687d5153e14843b6895b12a625747698bd11b2e35a4a3b8c729f7f383c29e9067140a3d9e22f83a09df739746b44ea78a5613446064e0f985e1c1c0208cf315862ae42988ad515a21abc3b2895319ba52a26ebc095012218ccb154d2b8c2e04548664c2f8dea1c1c833817d008203bc09c848f1d02) (ReplayFast.packedGroup 6 0x4ca4352902f1542042c55d8a6b0fa21484187878917022b4c36e8e0f08ee378c5628fe70e065c0c477871719b61bb424f8973088242aa5c0c0510b5e0e540858e030ebe05ec2a094670246526c6bc848d09722e12171c0f91865042e02882e30b5a2e04557853d021628762ce96771c5e420c502928c82172a4402882e317022abc8518a7f0a7a16b45508a6b02162b64365830f1a022b4ca5d86ad159a42fc93895b314391ab612182110d5a4402680c53d0b5a52ec7d28d330912515460992b703921dc462d915302be265c24cc0f7161d042e085805105c62e0455790a314fe16b424c86531a7112663c48d171521042e02882e317022abc8518a7f14d62a4429e85ad15422b4c35c810b159a0844323849882171e2402882e317022abc8518a6b15a6090c53f853d0216471409c83a12e4a01a2085c31b104e339c0688975229e22140854b8185c62a845358a3b1396281c2a88d0115b2394c54889e1296e47145c08ad31aa629fc3e88e0a9aa7209c67383cd06363f7a5c0cd010aa227848e282e31ca62a446a98ad90da22bd49a08b8914fe080c5c04d538aa234044f094b7238a47a2680c2e30aa216b468082d124e21b4401580ff143b49c43688707143a16947bb4d018aa2517c680855513c252da680c2e315422b3493e855128be29ac36585ad1476272c50388e317be3b4c66d89051ba2418c7668deb0df211b42ff953b0b3e2b4c2938e4303f9199ea22910885c7199c5358a5503ba2abc55080471476272c50386cb0a4232ec5dd8acd28be366c86088c111923c0c48a8bdf106a219c3f7893b24be4484843814927ca36fca12940f1ba202b417182070a02440a65dc30f0d962b64be5956b15a61bdc5668cb78da2549a333ca6b1542295402385a90a7a199c2d19455020617fc0ee8cb7210d199e3338cbb086614f47e74cbb8cce14f465d84891f9d32ee2d486672f3e31e629e8da08ccf29545508a6b152232ec680846d1e0a2b4c1218d5314d62b4c35c80470a42199c25386751192080c63c4f05997616a45d58bbb0fa1354e680846d14d611045508a55008e1b2c2528cdb12125a6a680c53d0b522a8452a8a6b28aa168c2ff81c9248215cc22086cb0a42546265dc53d0b52354c65d94550b46072492097fe9977354c5358d01159a2954550804708da32ec97685f10bce2b6456285211e0a4f8a65dc46d1542295422084e5094a3a2446480d1106a32ea6a9cd530fcf14f42d494550b4607243f34d5394d6340452a853d0b522a84023846d0a42129c45f88c919b62e5441a89091aa61224232857301a2051408192530b4112661e686ad2cae217c49095ff0932354a69cca7f159a1b444a39198987f2a4455d8c3f15762a440868477048634f493f88f30eb2222c69c513f871e0c94a6f913eae2f070c00c5711864e2804b86c2b1165a4742b08c32d2d2d345e56c8a6b159a584410886f70d7e1d4468b8098ae0b1bb43788507098d5c061968e031f8a05ec9c182b12162131c1d696e6adfb3f5c39b56fb8c2a314ab7bc7172f821a6a72ece5d0e995bc61de97af19360be434e56e7877a0ff41fd80129ed327848e2410b9ed2488a083c10b020e2c12b70c46f12815b662aa96d788822d92b6ac8af08ad26666708998ad87025404886331edd032e0659192ad4f2cdca8d90b4a8532a5455c8aa31e2a2aca984d429158526662c29309133135d654b8d751495508e365869b0d3a11b411b9422a6530e549945531957658947f38b7ca913142459b4d39957634e45485423894e4d3e5d68dbea3bf0c9ca118760a2f7040c0b080cea2b7182c1ea863f0e76476c4ba8aeea2671b2c18586ff1acd42466dc8a80a0f30e6c2d7907929112e4eb778ad095eb1b4457a4b658da219ba22cc45921222d944838b92a12311644bc8d9717252d9622c8a9714c21b2c29085ad1496011c78184a908822be43c485a908e247143c586f5115b2d9433a44598f1247142d485ad2266116452a915b148e37ac48389051e2230640b4878f01a20f1c1b181f688b316a42d6913322f61e248e2857908b222b44838e9c915b29ac2d48aaf1e222be493a816914fe0344192838f16ca0d6222cc5210c0a0504483890512063c447818c1911b62f443c7878b27c60afc37e91df0a6e596429587b10d96116438c871f115a22d484851df878e00a42e085bd0306108c9a78a1f23bd4d3e290927502d203441b18a1314ae018402386cb11aa129c27b84b0a2671e248e29133152629146d18907120a3c4460c927502d21e3c537921581a254c28bdd17b148e57b452e92150d964d3a8bdc52b0aaa238c5ef8cdb120a28246d9917b14d52e4e2d68b9314115a6e74e8aa0ad331f4493645c99dde52c485084c50912172431c5531878e0d8aa3ad475019d2d665ac94cd0bbe178c282801296b305dc5ac4253812a094ca9850578b521b44bcf4c338ada08ac619857306ae117ca58456d86b215b41ae4ddfa0ae377c6535697990a2782829ce1d2c6612fc0bb9052acfb1e1438f86191c7d508e368853d28450d8e19283628adb5f84a5843e39dd20f8c2f98ee9184608ac2b6835b2962597e22f86748adb3ba411585f3184615b433a5491a92219d22b3c3270acd40d630090352721595637d8b128a27180c289863c8e232964a088a8086f701cc388837aaca717fc7a7564b8f8a)))) (q (q (ReplayFast.packedGroup 6 0x402c83942b38eca25545ef8b3d181a5b449554275803e0224566810b0b262a444f0853f0bd22b6437b82b315d216bc9108a7f15a609d448b8e8b088215cc068873884eb007c0448acd13c20acc5748a7f0bd22b6437b82748567007c04489e10bd24e9c2f385930b725f7c4288acd15a61a9c52a8ad90aa22a4408582b319f22aec3f38e3d241a0e64bcf42b383ba1bdc159810b04e2281c08695e714fe4b5439c92bb18de25d44bb80dd0a32147c1f68917110a3b4c7f04851803e29540448acd13c217a456c86f702161b543e881dd1b0229fc55085212575164e196801f0216164c36a8c850055022e7e2808a8b27278400f810b072617a4b9740898112164c6e8802b10a24e9a6e8c01f0109214611388508b27007c08580848113007c042801f02161b5c2c987d118d250e4020808899b3265c0094bc586763c022e8c5190c0618f227fc75f284e33320d5c765178a1d3a042caa10ba22b5c363876512aa257460c8d9709fe2b3404286f519b229fc0d580690cea2b1485f84411bf65a6c1e38ecb1fce29545579237064e5fa20d5cad90dfe1bf4363876512ba365c4ad8c291da6148451d89cb140e080c1148a6b061e374413f82e51bf61914a9d81ab0a024c9a66ccad70eca255460c8ad919b2080c6cf4cd995ae1d944aa8c1915b20f3403490be810b13fc5668ad70ba21b1c3b2895518322b647a98ac5010a29fc1e68b0b1806080c428c04100d1021627f8acd15ae1744363876512b63b4c831895518322b647a98ac5010a0c9cb5d8ad70d8e1d944ae8d9724ed13fe56b85d10d8e1d944ae8d9712b63b4c4aa8c190a422b6432986f71ace35a483194e3060e0c3427f945f10a21d44a7b8cd91b7b1bdc96a4cd9840629fc1938d4f24ed214656b85d11cca2b6227fc6f70d8e1d944ad8cdb12aa306448a849f0cba3a2c33284ff0ea2192c3938b0b042a214449a4b1388fe13dc27e85bc8ba32b5c6de8acd0d761f4c51d8a072cf652ec55794b7181a1d944aa8bdf0aae17443aa879b14fe2d0cb4783c71c3e489a2e8c7d32cf652eca5b8aaf15ae36f456686bb0eca25545ef855719b203444a98b1512b63b4c46d8ac51476281c58980b101b60354057884525e229fc52a85c10c8e0c9c1ee8357071a0e5c303860315221744985932699b352ec557817d01c63e241ee8a7e962759eca5d94b7159a1aec5578c0d158a440451d89cb140e1d9c4aa895f122a2f7c64188db0fde3fdc6d380d116260f1c3cf8e630326474466c91b3258643ba66cc3c70f1228ec4e58a7f11220c9c3fc8c45056e450c1f4841b2a863362589d4b7155e369c06886bb0ece257c3f78955122a303451d89cb140e3b5453f83dd0ff21e7c73182030dea064c5898c450c960fa480192aa9dab320c5ef891523662d0c3ad831d255615526dec7d315ae28ec4e58a0721a236f43838f33174a253475a8ac5155e52dc1e393f70d4a29fc3b484c916ee139460690e11b4e25544ad86eb2156038c64188db1da61c5c1018ed518060d04186831d21dd40ee81d93f6a2035a143ce50ef8fc6200c41e87df08463eaa315c62b100542fe8e2878f15b140ee25e870d0bda553a7efd5cb2b7a0e0a7e6c0ed0ae53e6600e9704987f1ec461f87b29bc753bc90e957f0c2a48fc5614d1795de47344b788a70b821bdc577896f17a225d478887b10f6a2c6c38f81af1606233468b84cd089612c268bd2890ab602bc8884cbba1de1814be1923f157d30fe8d097a692e33e6455146ada1f21c1c4b9866f12e21bc233fc9871b2e260c6708f111b1230f4917911d167a19fc80e45cf9f061d8209fd3e30b9e25d2085c6ad14aa2a845358cbb021603fc53f410b94d62a843568a55008e042c61f8aaf21ee03840ee813e987f29ac3568a551542011c68b8c3f15b21c1c7e681dd119220d443387ef0292509419f906a987f345c53586ad14aa0cdc550804702162aec6f186f51f9a22fc4648cdd10ce1b2c7ef8ad30e0630fc4f88ac49fbf1b448c68671046e507a7e6c6ad14aa2a840858abb14d61b2c2908fcd1fbe43026f1c7891a2e29ac55086ad14aa042c55d8de317521b2c2908b831f9a43040208fdfadae2b4a6f1c7891a2e0cdc0858abb154229ac4a086cb170635a40208717069201a268bca6b0d5a29545508acd042250945c0c46f10c91ab65c08a911bc606ec53f8a6b0b5e042c5508abb1476272c50386cb0a420c3c68b8ad3048611dc3568acd2076021c56c8fdf2ce219d403483eb08823f9cb85849ea0772b3485f8fdf21564ff47b34fdf94d60c3c365820312e609fc3768af90e2e24ec6e846ad84861ab43238527234a3b6268bcb811522378c0dd8a7f14d616bc0858abb154234e432982111a2e3a945628fdf1e820cd43b0817b05624404b18903b24f544063658a910e2e5ebc6e883c726d224ea7efcee9127a3dde38b915e9e8315042b8856f01ee3c165878f409d4b16bc2f4853f0a864154b4b9481161e553c21a83349bc72abc0858b8115422aec2908e2f1c8646146f14e43954238bc87b8aaf0fa23da465591e89c5f38bc5574d5395a600acbc94b8197022abc0858aa11aa638be7528ad29aa72e041ca8a6b1aa62b648c28b811542042c55d8521155e378e566906513c22b126a9caa10a421b2c55787890fa250e4566945f0dee35949144c33a0ea46325c0c05120f2) (ReplayFast.packedGroup 6 0x24ec3a687170e3228ec32085ff0abe1f321b2d21f26da5aba142d3f1143d0a061e69748844f01dc03c805500f6014c02b80d3176e027c04d84b28443080c14041f99b2e586a078c1f90461034e06980f114660884515809f01421b2414289e50406256c3388ed31e5d08860788227146503c611080f1146e027c03d807900ee015c02980a100aa0d9427395410dee1d3c49c8c1927c6289c27fc3272d2d139e07880d304e2286c02884e7143e41e4a938a0a89cf034c1108a3701e2286ca93961b141624149a0891914461f449db87a707c71e0cbef40f19426088451b809f013a0f3420e80f106cb1b2c50d42858d9227945dc90ec84430a1451580d30e0e19bc220827102e228cc1b2832704420f7465c83e309ca287c2fb8bfb033a288c209c4ff0ec10d9613880d3050a28ac0b8894d0d5a007c3e9417181fe1c1c87c86ad12e61bb458f872d28ee07d46718f8302e10a161138a3301fe0a12078c0d3013e026c44f88a115f23b4c078428581a61afc3298271013e02847418c2915f2228449d97490e9e47ec1e386f50e2e457c3d1869b0dd62ccc70342278d7e034c04f809b15e2256c7698c2901e347ec50a828481a7089c5198a1b00aa015c03b807900f6014c06995410d4a09c404f809d01e23a0c4328c2915f22ea46cb88a11276487c2288a1f082628dc1b294ba81e3089c5198a1b00aa015c03b807900f6014c06995410d4a027c04d80a101e208dc142886518522be45d48d97114224ec90f8451143e139c9098a3689cf027c04e93d306cb1f3c20d91fb20421ebc03440f194361a9404d80a101e2219457c8ba91276129c23686a30e2e47ea078c2271466015402b807700f201ec02980d32a821a94138809f01360a148768365064e080c078835a8827027c050921286cb0f1c19386a51436080c2738a17013e026c04e80f106b20e6c3ba87711416156446488350fde051c1b284128ab3286c04f809b0142487c253844108a211b450f86a3251e15cc9e987170a7e28dc8e28f3a81e3286c10184e7013e026c04e80a101a203c490f84a708a2196c2368a1f0d4606ec38b8a0b0e922f0c0a440f181a2026c04e88c111922f7c41a8149141603e450f845101e1139e04f809b013a02841928d6b248e0e3c5cc83c707d2071ca4f846d094e23243f78412844f034c3b182710dc107f635191671435042e24486a30b3e52942d140f19cfe1562069c6d114361a94519809f013602843b5895b1da630a466d90ed0952080c2208f2f0ce9025eafa953680d3042c03480d3012e488436a8fcb25fe34e43bb8a5529ce2a4432987d103ba2a842909531290247247ab409781a601a40858ad3012e2aec0fe8acd0dae04e4338866f15420874113844108be1184358817b00ea3b3c0788cdb0ae22424044887283fb025c56980d300d2042c13886530c8e1a9c0fe8aa109ce09d429f9481239217742f18fc902e62e14782817889cf2aec23b8521140e28ec56296251fce35243818ee503aa0774477871d0e3641720fec09715762b6437b81fd17062a820fecad90dee2b4c3538647012e2aec069806904ea14fc2b784410cba246c5d48ecf1541025e56980d300d2042ca73853d01821a9436b8ad9159a2a8437b8647012e09d42b7965b176a1c5c8f840978216034ca738aa10dae2b340608ad90dee01a48e28e6d120a3a7404b40d380d2042c1388aaf1f7e2b1406994b703fa2b4c7258acd0d4e2a84a2f8521169a347493e8efc83fb042c069839d00d24d62069ca5501a601a408596630ef9034e069810b0dae2a84b4689072d35034e5578069021629fc97f976b0056517ca5b855517be2414b4d40978b962952034c1fd14fe025c2d78a5503ba034c55085a9021614844b0877307262a44a9882750a7e1d84a5d8ad900d2139c99883a1098a33ea4b0c0d302164a8c04b8aa10a4216bc52a81fd14fe077436a804f0aa233e42d4977512c2522c3e88a91046e0434a988d71111257aca358d97198107f608580d324da03fc3e840d395a6025c55085af14aa154467c85a903ba07f453f80d313e235265628fe71b6d07f604b85af14aa07745698aa10aa233e408589cb1476505c56282750a7e57245489797120e579c6609468812f2abc085809714fe402c1cc89071e2235242d981fd15b20c9c4f08d51158907f608594e128be2abc0fe8555005652da6a4c0972016241c6708f11021629fc1cc8aa1155e16b47178abb13c2354c72194f31b3253c4a2f4097812e16b47db8907157635245504fb795762a84557810b1e223384b468d531f6e2b644f087072dae53ca04bcaa1155e042c2d99277120e2414b468c1929c2025a717c325021616b4bb98e2ea0172a8493b85ad157635264f0887281a72b4c52a8a91139628ec2a88cf91542034c48190ce928f131419a4873a6062b12069c477021a2c5466e8d711a7a48c4b268d492d6101a67db85af14aa2a4418d855119f216a45508789066e1b5c32989cb14760f34b1c885507da1f444a3804100d25dd41018ad3068211dc43a887d162a337463a887301a65a827dbc78920163edc72185b29f6f2a4455783370dae39247db500b8f123b563e891489d971bdc5534e1f8c8e2aca582c9ff13862c126e8d3db04cd2ba62eb951a8ac3117c2b08fce90a3007c4f94425884a439a39cc45720da12022c9c325047a)) (q (ReplayFast.packedGroup 6 0x2863d390f7003e1ca434d846d02920284394869b08da007c1408aa515262a9c3008b7e85031e9c87b87290d3a095c34d846d003e07f42ff901f1e9e100c00996dd1ca21bcc19a83a10756030caa182811b12238c7888cdb12ea36f4b66428188a2180454b41fd8b0223ac6708c19120e37ac54b93e31531052655c8cf3155a5eac06540a195621e0ca14409f93a22a2204dc6d50e52027495195bf0d3a095c03d801f013e026c55c8ac30b1e2a3a04dc09f0daa1ca4adf869b08da1a7411b92a304ae01ec04e801f0136028455897ad150e07f453a8ccb0292149c4cc897483fb07747b68c6f03f317fcb1d4149864e36bc3c586f71579028604f86d50e5256fc34d846d0d3a08dc951825700f6027400f809b0142591c9b181dd0c7e241460c88db0b7a12ac7a980d38dea2e9a050c09f0daa1ca4adf869b08da1a7411b92a304ae01ec04e801f0136163c0508e9d152902862c786d5120a30646738a7307320c9c98893e31565027e36a87292b7e1a6c34e92a304ae01ec00f8a49149614c4300846d0e2633844838deb1489026e04d8a4b0f06294a04dc09b157233cc547810d1f81027634d94892d4d026e3aa87530f062ac4bd68a871f761c4a03dc7290d3601e65b0949480ef1644a6c4057865a5dca02ac053004600d4592405383f228cc04d8281144e00ac0fe8a372fbe14fc029809f144621847018a1680a7282c050809f144601dc03c805500f6014c02b809b176e027406994171435034e04d81f91466034c5078a27263a284c00f97df0b5e07f40a49361142d05260a481fd83f228cc0508281144e17a4a5d81fd1416089e82a85af27ee1e5c8d68f412c7a03b20fec09f14460a0411397df00ee01e402a807b00a6015c04d8bb71d6e408450b890903fa1ac450d4281813e288c03b807900aa01ec029805701362edc50d8e7106c902860fc8a33013600ac5138a1f00ee01e402a807b00a6015c5db809f1446549450d409f813607e451980d3141e027c1cc839d1426282c0508a37018200ac2738a268143034c50781f91466027c1cc8a13079a0a0444e8c190f1e4bac1f1409f83f228cc0698a0f013e01ec03c807700ae014c02a80a1182e03042d486a50dae28dc71e8a1b2a821e9c37b97df1ace3cd47a940a1813607e451980d3141e287c0158a2714360284b0d8a2b120e2414a708f11183228dc0b486a10f06339c06883c714260c9cae140a188a201dc03c805500f6014c02b809b176e1aac06980a123862d3204dc5cb0f4e034c50781f914661b5404d828514261f446c042858b96026c51b93132c35052651b809d07de52d49be889c813707e4519809b01fe284a04dc2850292026c50f41498b961e9c0698a0f03f228cc36a922129ce282c511804f1d6e4cfc50b409b81a6283c0fc8a330daa172c04e80a10136288c11385290c86241c4878ce10fde1604b13846d07de2bcc50b409b81a6283c0fc8a33013601ec03c807700ae0274029805529c24ec4aa08a1b1416114435e80e1243e429c0a442858b96034c50781f91466027c04d809d07320e741c98a131416285c1f7831b0836227c41788852826288c06082848b97034c50781f914661b5404e80a114765f7c2e58a370f9e36646c087791416284c1c984e7142e423c51182270a622df22e5d7df0f06172c0fc8a3301a6283c1cc8a1327020a022e5ca1b2fbe07e45198a3b0f061ca43a48a1f01a6283c36a809d0142325c515864529aa241460c93b70f16339c51186f51426172c665474983f228ccbef80d3141e1b549108c171416288c2c795bf142d172e66681f50ce112ce77487a282df05bc03a43658c0240820fcc1f90ed1089e300860b2fbd07f67698cdb23f61c5c0698a0f0136028438c8a2f04ba07f2110cd4f043605ea069c221146601dc03c805500f6014c02b80d3176e1adc3b381f983f22572110c07700f2015403d805300ae034c5db82710d66286c1108a1f0056289ca9297cb2c36288c50589071ca62be41138a168443088451b8365144e5f7c29f85e9096628ac81d916a86cb286c03b807900aa01ec029805701a62edc13883650ab25f2c505455980a241e21b2ca130ab20d922afc53d0b5e28722acca1b00ee01e402a807b00a6015c0698bb70d661564511978d2d5d15662d78a1b00ee01e402a807b00a6015c0698bb7044228dc359809b014214f42ac921f094e1104236914f0b4638540a58a170ef630d43e78a3a8ab3027405088c919b6219c48482270c86285c2ff908486cb286c03b807900aa01ec029805701a62edc359809b013a282cbe68a230b525e7c1b292231192040cbdc44e78136027450f852b2ab512ce03b807900aa01ec029805701a62edc1108a370e321acc8fd893b15f209c432980ff1d0508861108a2300ee01e402a807b00a6015c0698bb7013a286c9ee94172fbd08862598f0300ee01e402a807b00a6015c0698bb70d66026c050822114761e0438c91fb126e25045e88d9714361ec40a084a70bfe289c23694550055088603b807900aa01ec029805701a62edc359809f0142586c4848ed30e9a1e9cbef84b31e062be403b807900aa01ec029805701a62edc359809f01360284b0d89051212306476993e30e9e28ac37a8a1b243e129c2208685044219d2259c07700f2015403d805300ae034c5db86b3013e0274050889f120e) (q (ReplayFast.packedGroup 6 0x27dc4f386bd006a00dc4eb81dd20465ee446446ab93ce1aac3e78a07050627dc09b89fb007200d435e8a0313ae16749d889e313b6335c5bc8dbe94071aac3e78a070c0a0a0c4fb8d9b045a276c06089ea8d571aac4ed88c113e6279c5018783026e27ec36a828313ee325c4f5807b2f31230600f87d08d570a0c4fb86bf14061bdc01c80350fa2007c4f98c311ea50a0e141813713f616744eb8bef13b61b444f38035006e421c5068830850704dc4fd86d1007200d450d8a0309c6276c57a86ab211e279c5c486cb0406408c5d682828d57286c50188c113e6278c01b87cf140e1e1435586050cee277a50dc8c113e6286c4ef8b711106306467e4a1b826e477c4fd46ab8d560e644ed830f0736275c01c803707de0dbc442889f23a52306355813713f61b44460839921425a5a460c13713f61b4400f8a0713be5a5c4f083350666287404b46ab826e27ec3688c170d5627844f946ab826e27ec368881513ae305c4f589e7006a00dc35588c111c6239c66d88351426485c4ef4a13826e27ec01a803b0d9614844ed94e509412306295813713f649d42aa89df08822f8c36589da8d5704dc4fd86d1182e27ac295881513ae00e401a9023118223245ef886724ea15544ef844117c619cca0f89da826f284c355813713de28ac50d8a130d4a423c4f58039006a00dc3bb89e70b5a1ae44eb89db229253144f189df0636356a509c13713de28ac50d8679007200ec509864713ee123c517868f0e2e28cc38c8a0694671f1c3e290d50b21284e01c80352c1e24a44338a2f13ee28cc5098a332c1e28bc4fb89291116249c5d48a2b147628dc4f34a3b87262dc251bc13713de28ac50d8035007628da519d60f145e27dc4938ba9026e27bc5158a1b006a00ec4ef8a330732279c51bcc15222e27aa519d60f1252276c4338039006a36fa517c92910ce28ac50d8039006a28cc4ef94c5145d28ce494888b124e31d451989eb16e228ac50d813713de00d401b90f3242e275a519c8671456286c09b89ef007200d484786d7145f36fc4ed4a2b945627fa513ca271c8d28ae4f386b5145524461c889109437286c4ff86af143627fc515c767144f256c66d90229447117c0794a1b826e27bc01c80350076286c4fb8a23140e289c91f86a7194e280c49389291752219c8fe89db018227ac76689e6944f277c5118a07143627dc91f80ff1405288e50d89f7007200ec00f87cf13e6280c3538e5f27c5287e1588b2c943700e401a8a1b13b6288c4ef8a1f140e007c3e789f314061e0c3598c3119cd287e50d89db007200d401d8a1e9447286c4ed8a2313ae5f2c4f34a239436276c359813713de00dc01d89e700a25fb44f19307117e408a50fc7190d661a3c49488671b7d286e09b89ef0cf21b5c50d89df2d6a57e250dc13713de286c5038a1d13d6538450186d71c924fd44eb4a1da9c2280c3c080370b525f8c78489e2943704dc4f786d71c92275ca708a030cf200d401b801f13e61e0c0ee8a1b13be339ca538974943757e41cc8a30826f00dc01d813713e614c4300858b19c2241c6f589e68d5727dc35589e6942f421c4eb4137803e281c3058a1711de33845b38983007200ec38c81370d21285e00f8a070c1600dc01d8588942b15e49c34a13a3fa276a507c3211c55282e2118fec93d3160455849d1a6e22a920b6cf8302da033a4ccc32504ba525c1c58dc292c31d443c18687157d1f6e5598a4d1a7a2a2227cc403077a0aa41df816b00ea13247a38175083e21cc0e081611f1e3d3c00f81a3161e1bac3cf87170f9e25844cc8ee909ca1d8448c8527199a1d944aa895312ba236c66e8d9709f22afc55a93030ba2180431a84812fe216fa27cc05312323d1c3b08ccd0eca254c66e8b1512b62d9c4aa88db0a4e0efc0b084f9135e2a9455186010c6a32442e08a470ea21d243448dfd150513e648c8f470ec233343b2895319ba25545ef8527077a0aa41df81610aaa155c06887db0ff20d5c4e884f907120e2c8f744f9874a08a4aa4845109f22a5c8488a9493a303441ab9543287a08ba3edc76512aa2f7c2aa80290aae25746cb895319ba2c544ad8b6711b6274409d874900a65da450589e914e62a1459e831b1e92174458387db06d127a6bb789e90c024e442df9139022e32c42584a0b80a62a1c53a8ab11e922cf418d976f0fbe2d7c75549d18eca25545ef855712ba365c4e849e980a61804bb7921b22722c1c3a8868893a34a6469295d914925494522499982d64ed24b0c403077e0ef47a3816b161e3e3c3cf87cf05523d3c00f8ac10f462b3c7748aab0ec2333455b952515392466352866f15b921ce15882a902ea05ac430c4bb00e91dd604880932dce326a3a4c38907060e448f7471399c218d2335d13d13d1172e7578ab889cf1a6cb5f862913d10f8e0fe942886cb2354258409f813e2a3a142d3630cd505267d98aee8143278461f409b85d6593c376407b81361b54394839d254656fc34e825700f61e9c91090f7013a007c34d846d01423e546a6913d174e1bd413c8203050205247d14281957233cc54f93090b0109e633984331711052636a801f0e5256fc951869d04ae01ec04d9221013a0e740508f951a9a1a6c89e8ba70dea05243d390f708da1e0c3c5897519c209e20a4ca8515622a8c53987831ea60c6c1e6897502ce3c44101910729e5) (ReplayFast.packedGroup 6 0x521a7d1c7952b6a2c3a16bc7a305ae3ba27b6ca89148629649b18d9b15013d9655e97c515113d7615896f09eaf3bf4a684f3b8b5601da4ebca6d13ae29ca797c7cf1e653c2631980132ac61f22110c75f0441277635f89dc9e0b23344f5458f9d6e163c034801f15793bf60bd853d04c600f22b6c0f9072e08a42b64eef9d9e05ea773ca4f157e163c5454de199ae37849794ecf84ae41021bbc0f306ee033a757c22925fe0e645f1856b0ad910167be8cb0858b10141624eaba80605ea1bdc6d306f53a0e49d89070d8e31047388d669ceb03dc0d04e7183aa2c925b9c76314c63b9c5b94e6fa73e29d2642cc850a7e569c2629175274e0aa436d82d525cd39b69638e44990b0cd46424a0f870a0e0c11b8a0e9cbf1c74bc54e579f0640ea728cf8302f2178a721cab72a26180400f8ac084a3094442b880e9c5f5a542d04e2b8a7e2d6270fcf49142e32ba6a0c95319ba256c5b38b23ad52161a256c4ad0dd90d9646d8c190f161e3c2e085bd0dfe1bf40c1842909ee01841b249e78ec601a47f39453130633847408b230b0a09f442389871b2e56842c08b632606174453789831e2235044f34b6396c62afa591cfe7164523be4778a949c0f2c94bc04dfd885e1f863f0883c9ba70f2c6214dcd94e614c453a4db7a0b61b5c1684daf9eca2aa26b0ce1f1569283e1f48a0e9ab71f643ff49d990161ffa4a2c71913b22ac452f8785128927664ec8719048639bc9e391dd130622146ee972a93b3298452d89d914b9222e5638a63186a29da3aec31b0eba29145268a3f08ee191c893475d863604346ad86470eba23c444588eb06da59341218a5a9ab7298c6e98a988cfb19f481486609247260c3ac8922960b2ad455f8a4f021a23fa507d0d91ab900d601a8a0e80a7014c58242b3806a014c1594d53806a014c877462b80a618aa33fc0350cfd041e01a8053020d352602980352a75268601a8053134120fe01a8053107d3136029803518993516029803522c934f60298035250934e6029803522a13496029803522fd345e01a805322b109ce0298272924b014c4924d0d806a014c9a1444980a600d4224402d80a600b267dc05326b533e60298035225d337e01a80532f0d06e601a80530371271602980351389330601a8053255132c60298035264d32460298035208d31f601a80532e3131ee01a8053255508ee0298035047531be029979685b7014c01a82da98c3014cacc4c3180a65262299c0530a652f0e0298dfc977300d402997709687014c01a8b42976b00d47ae4bad80a600d4b6d4ba9806a4a5216ec053006a0b725ccc0532e452e0e01a80531ac12dfe01a903296f3014c8254b71806a40625b6c053006a43aa497c053125d2d7e01a979496a7014cb0b4b33806a395a592c03500a645e2583c03500a646fa581c053006a5a0a579c03500a63aaa569c03500a64e3a52ac053006a586251dc03525bd28de01a805328c528be02980351b9928b602980351fc122460298890945700d484b4277806a014c13b406d80a600d403649b5806a26d2035c053006a01aa513c03520592876029803524b1286e0298a2c942f014c63e4a15806a442a509c0352139281e01a91109407014c01a909493ff00d402990e293f700d4029910293ef00d48cf49f3806a014c800400b806a002a3f0c0350fc127be01a8d448fbf00d43ef47d9806a1f624f5c03500a62c0a407c03500a6203a405c053006a202a3f2c03500a61f92402c03500a62012041c03500a6020a3f1c0530fc5201e029880680c3014c030480380a6200a400c05310011ffe02987fe93cf00d480e49e380a631824efc05316d9276e0298b0693af3adc52048f39192260a477ceb7148923266ee8ce12c9a3af4526485188ee337a41aca7314be2ae45a98a84905739d48448a628d574e0c26d8f9882670e1409983808b131bcc2828ff48b07542c6654283aa7a168a140c6011549051645e8480826f1e04bec403b8a56369a01cc053006a14ac3c086f71a2d00de3638d68806b279c01a89ff0d8e289a01ac9e7050627bc01a8a07028a04dc4fd8037007600e44eb922113b61b2c305919d204500e601a8a07050627bc305828313de00dc01d858911de336c01c89df20461af450989f6807300ec14189ef00723db44f1803b050627bc01b858911de336c09b89fb20461b2c02b89da806b051414189ef006a00dc01d801f13e614c4300858311de23cc66d883520461af436589f713b6363450b414593d605144fb8451050627bc29480370076362446e8cdd0b06443c30086aa828b04dc4fd814513ae0a0c72c89ef13d600d401d8521105612842208b6505021c1c3e84281826e27ec01d828313de27ac2908035028a275c72c882b094211045b286f50a52007c3e789f30502180495a482b806e22fc66d8cdd1212443c78986ab90a2281a252c6d1064e5aea0a2c13b009e0a0c4f789eb0a5204dc4fd84a513ee1b440a289df25c2276c50688ef23d505162948035006e03840a2882b19ba47aa252c28313de27ac01a803b08a21af425288bf19ba2852141c8c9026e27ec35589e7050627dc01c8035006e16742d68e0b13c6277c18d8a1b1406276a50dc6d52e4d280e36282111a191aae14189f7026e27ec01c8035006e1aac4f98eef0632279c35e88c90b3a4ec44f189db1b7e31ec1b648c98506))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c00e911290eb21ec43a887d1da62c546cb9411167e0daa4fdc37d09c601a418787cf1586021c3aa80c7154a2e2c3a983cd0ede1dc454b852109e6073ca7d80d1247913ce8e08644818f0df42718069066e251417084f30ede031a4a2c6d700f604e4338866f043a117c339c33520a113ce525837d09c601a43e78ac314c23c2c44f88a1152e2be47818ed30063148401840c7810e0df427180690f9e1d543a88ac3079a0cdc6c68a61061e0b8435286d10ee22afc09c80c7152e0144543916f04861c5c4b686ed07d213cc15887cd037e05ec62d44f3a9f605740688103181e5162170d20f02f6150492782b102723d447dd87291fe9021e1be84e300d21f3c56183cd05c22a1c4a28a4b010e2ac42d68e4b14c20c3c2798ce712ea25ec43c87ef28b2107406881cf0ce513ce1be84e300d225145258087156216b47258a61061e0b84543831b0f9e2b0c1e689b7154a339c0b388272b2e25d44bb897912f6080c102820d01a2038c06d83eb07da3c447698d970fde27ec4fb841d0c7a073c27994fb0dea1dc433846738b5a392c29e914f2fae34cc028845f2d2a4f32043c37d09c601a43e78ac3079a0b845438af512ea21e471182031e222e1c5528d89088219cc33a86d70da2021a5c3c37d09c601a43e78ac315ea25e46cb89771da625145258d8d14c22a5cacb9411167f471c6f54b1d8e2e4c1257ac37d09c601a43e78ce715852516271806906fa1f3c56188bf079a25e43c742e189c601a41be87cf15860b84558855f1496251455297f72719251627180690abe292c1be87cf158616a4bf18a611e16228c45fc46f152d157e2d697e300a2157c72942e1917e2a94170845f128a1b4477e8fce85c322fc552837d09c601a43e78ac3128a1b445b293290dea292c58581dd12f61fbc78594b505c229824a2c8bf154a0cdc1be84e300d21f3c09c9700917f15e41be84e300d21f3c5618337136e55b4673897512ee25e47888ed31b2e4e346c496e32da25d14525844101a20e5454b8521289237ac3228609039e2c94a7d876f117e2afc35882391ace1bfc6a448bf970e30ca317cabf0e3229843598a872f4e090c31789230f651ede4b98bf8818f031cb8042ed84521b5c1cc8299053a0bb497082cd1ad65d9a271c4e30f4e1f441be44e381fe0df453a84e329c229842d287b7157e30d47018a868f6f138ca70837d0b4a1d847018af50669138e2718abf0da21edc38b8f950e0e5bda3dbc4e3157e1e9c7f38ab114ea1edc45f92211d02251454397a706364774ae9898308da221463194ae928b1b441968fd4917f1b445258eb718022a1a3dbd0a309c71e9c7f38ab10e32138c8488a6089c71c6455887a71fce138c3db89071ae91ede54b8ddd19c21eda271c71915621e9c7f38d8d152e2a943588521167e3384872437d8ec622fc0348b1d06be0fbc4a284e3157e2f648318bbb0e325384a6287b32f5a0df453a4bd9917e01a456191c509c62afc58e894514960fbc38c87b3130622146ee972b14c253145ec8a7489c725145258b1d117e01a42718eb71561138e3688ebb09c605c275dc8bf0da2423c5528a9728722514525806915864fd453a83992a4e29824a2c945212a2afa4a2ca972eae298445f8069163a0fbc1af86b904862eec561937f14ea382c0dd8944977719e4530835f0ec6418c61a80ff1aad2c7645f80690ec62a1c58e8ac320c62a5c5dd8ab1213a40bc72c8fe71d023aec55f509d950e452458e8ac3213a428e55f86d102e12eee5438b1d158643cc5dd509d94962a1c8a48a971b7f5f2c5304b1d950e452445f8b1d21e6116464580111c052c7654388bf1b7e0e3ca1c8b1c9dd703241d04dbf950e452445f8a9700d2298453a92eb0f022ac44b78bd11e3e46bc4ba8ddd10f22be453a83cd0d960c3c54389b726ca020c42c8eeb205e292c023922d1b7e41bc4f187192ab13bae3c08ab112de2f448d793651dd62a9284bc1dd1c6d42565d585ad1cb122fe8448abf185e22fc8a48de914c22ac4a1b85ff20da1c5c848c6b3061e599c54b48bfa11230bc55f88bf146630e4398929ea1131b44574cae91d0922fe45f8f098f8a1f2439784031e1122fe6178abf156217fc8368717152e1ac423b85212cce478c187830d120622fc83d9140a0db1f1ca6486ea95d32ba45a35063958236dc55e879b14ea1d4c3a8910129762a940198a611baa3cfc54b505dac8a349a6dbcf331b6d415653083e9238a2b0c201840107fe004c543872f20aa2b0436b807b185e1bb493283b5056229d43b09051199a34b45f28ab0a0ab29848e2801320aa1d8c3ea505b813229d282ac72f150e26dc3aa87532c961f1455885ff0a0a142437594ed185e2afc5608ae712a62c5466e836917861602825c6390669411e04a80910c650f960ce83e506ad40ee407885704992c8e3ad8755172a337459150338bfe17847f34899af4a488a197c89914a504ce1978132a05b5e8c911502389ca48343f350219d124bb4068961d2445407619382b120a13b661218ed885c716bc1cd82e29e0b3c1425850198e2e1c6485a8068a0174b9c31b4fbf81f23ba43cc8fbea00305ec2ba4fed8a7a46c27f0c0732f8d3f2e19295829f7f0e5ca6d459787fe165c63342e381f23efc1714fc981f236841c68fbfa20a05ea07ed0a30a7a16a407e4fbb8e561bca7dbc0950122) (ReplayFast.packedGroup 6 0x3fcad290510e1e098c158947888e30c3c5c08fda81df0cb40348015154a055c04385af26520e54ad18ab100a21b74a3390b30206048ca15949f07d203ba078c15700d20d7c530862f010e0fbc1878015154a11c4774870f094a503c20a8a4b078e06ec8af82a9132e5ebc18a80f105ad12961f7889b17a23ddc3d9447180d20fbc00a8aa508e2226c5e88ce90f6a2ac42ff91a525da3a24a2a84331fa111c60ab8a61010e0c3c00a8aa5281e105452583c70b5e1e8c9da870d01ee343a11dc08702ae37545438a61157a26dc3a8875501fe29d4bd38211061e2c241e383c90f461bd432f8913123a24545e88b150fde24e45de930b1a7100560348471010e055c6ea8015150e2af453089b704761d443a9875501fe29d41088be71e7e0c3c1088b0907960f244be84530c56217c42e8bdf162a2cf49e18c7a847711c407f806908e2021c0ab8dd5002a2a1c55e8a61136e29d4bd384e309e608ec2528fe70b4a34ca279ca8702ae298453a8087157a084418d85510a4e3a048548c090b5a515a271ca7508e2021c55e8069002a2a1c0ab8a6104220c3c18d97a719120f241e38dd50aa226dc8808e630f3e064c37a91d1094a42a4441889d12724c2c5da87dc894b0054543815714c229d40348087157a18bc108831b136e08ec5f385ff1fce292c66685ad1db60e82238cac30aa23da40438abd08b3325c54b437da42a1e3a18bc4591c01005618b806906fa0054525815714c2021c55e8a9707eb1144bf5437d862e29d454b855102ae29840438abd0cce394c5254317810e2af42a8806902ae29844db8ab11d023f9c54b805108a21b1418b852101fe29d41088667065a1d84525854f24f22fac06880db07ea1bd4492837d14761c5c330891721c90fd63ee925d21750df61ca832d0ec21bb4375843d2b7605541c181bd0756077c0cc87a2862f021c2a88470860b57ec97642938fee203a13cd2ed11323a220abc157154a0c14af98a4b152e0c5c36a8abf0526021c55e8e9d03ba241c417837d15625bd413c806886fb1b54af985a9182a5e7c8108393204509e674e890f0fde241c6ee8087157a3af413c8717158626a485a431782ae2a941828a972be6292c1498a75136e423c3bc8ab107262a1c75b8e9d00d2241c4428c6f191e4b3455f430582ae2a940438abd060a2b0c06087cf156201a418b8a4b24422a5cb7a8abe862f021c55e8eb7150e2a5cb7a8057157d0c161828abf0f120df2182c087157a1bdc1498a7502ae2a9496a897512ee306448b8ddd1da63a9c7458441152e021c55e86a70dee1e244db8d69060a1c5c55892ed06023f84b7492dc860b1a9c323967525423af40ea81db100220fa180c53d0b524bb450285fa8527055c5528087157a0e6454b8301018214f42d48c1715864d6455f83051d3a292c83c94d701f2543c14984e50bf6067c1ae4305920e241448b8c1918aa4d1410183c72c850c0655883050f120c0455f831706fb01ec3e8430182ae2a9454b8521062e0e640438abd136e191c23b96f500d21f3c56186f7256a396c306883f06021df41be8a4b20f203e4149832713210df637b86bd03ba55acb3a830d122a3064950934507a22002180c087157a0c5c0ab8aa5152e5bd403487cf15861bdc35e83990b5e1dbc525804f03ba55acb3a8301122a367414e431782ae2a9454b8399182a5dd45588abf04f24f4c5614279810e2af4b7a806908ee191c37b92b526be2c420abc1571586021c55e86f704f22afc65a8a9684f32a5c0ab8551010e2af403d943282af055c5258087157a09c454b845104f21f3c0348317157e4ec4a798fe717b90c5e0438abd24fa148435e8451136e191cb838719156232f42d686f923862db42aa8f030ea6149c7668c9d08da3d0a13cc15714962a5c0438abd1b324acc55f97071561055e0ab8a7504f20c1607f8ac284f309e454b42ed99c239dc6164279810e2af422886bd0dee359499b415781c2021c55e92d1152d04a61fa91f881fb14f43688ccb074244ac22f908b033a453c82b40ef88da0c12043ca97010e29d407782e3009e03f496b80fd157e021c53a80ef05c636fc52540fd89c601a40438a7501de0b8c525804f06fa148436892e114c2011c506942310621efc84380fd020630b4bd640ef810e29d40638a6101de292cbe58cb7157d03be1be84e300d21f3c0438a75018e29841878ac30d9601445528521073603bc368876f157e0c5c09495510cea080c11191ef04f62a1c12189fd048609fc0cb885f10ba21943a9875b18322c546cb878f06d21034322412986fa138c034808714ea031c53086cb01de1b4418b8abf0ede014455285212a061bac38b87bf0e5e5044009893b29863c44543824322de1d5c0cb40ef89c601a40438a75018e29843658aa526822ac465f866f088255446c48ba711c656a455f40c782520bb402784a501de5db2043c37d09c601a43e78ac3010e1d540638aa51716055c13886d7073a04a403d90551c922a5c55f8c2f156237643378be526c6380c196843701920e0a0abca9714c227ec1be84e300d21f3c56180870eaa031c5528b8b066e055c2d68ab128ca2ecca1a8e03150e025c18b8be482af0df427180690f9e2b0c1e680870ea61d540638aa514c248f4068830f0a4213cc0e7805113f62e2c3be8395150e055c08188751c46080c3388b8904f2)) (q (ReplayFast.packedGroup 6 0x11a402c44e79062021c30084e691431b4439494c7207e3a8c7ca913d0dd65074a3d826689cf0ad427f88311fce0c3c043878311421c5c394937709ce3fcc1e68ce712ee25ec76987ef0e9a21f631d841c89cf139c4188fe7056a228439493771fde1c5c04386030c0e21f43298ddd15f213fc1878783066e228c1e7868b26c6090c7a483eb04fe086442589ea91472a54a088f350f1d139e4188fe711421cc4397801309ce0ad439493771fde1efc38b8ddd110a13fc04387832b2e3ab47f9936329861a2c524957720d52286418887d1fce377444282b509fe021c3c185ff0f9a0fa4acb8ff311460f1c34588a126c60c9c91c84032e56004c3d086d11d465b745c294d2914720c47f382b509fe021c3c185ff0f9a0fa41879577082922864188fe7056a13fc04387830bfe1f341f495971fe621f4788830f078e0c9c45081dd14920e6c171835715460344b7148a1883622744518c191b2e3d4c44dc73b0c8921f64188fe7056a13fc18780870f0617fc80f86f70d7e1e2c4bb897b1da61fbc79387dd0e2e1f341f4974c856b20c40438601056915860c8953c856b21f441882b5203e1b5c0438783113630bc932866f1fe6110467389751e2221e404c93632fc615849f9489b90620ad480f86d710fa22661018c2f0ce10ad643e87a104e220c404387830c8e0ad47f986f70d4e2c341e6897512ee25bcb6789171bba3b4c7458c55107250541058607101e27ac515889922d21e8481d868c91331e0c21089ef063e2112345c3c708330d8c1ff8c672c0630b215ac831010e180419b887d0f42191c32982711062021c3c18fe70f1217fc303860305961bdc353813f12ea25dc4b789171bba3b4c4538e5f101e213445c82b526c6106410a800928ba51ec38b8aff0d1610ac5894419ad5650fa15ac831010e180c3038fe70dee21f43d086a70ca61e2416589771da6397c407884d12f61fbc4ba8ddd110a245c09f864704e217fc44c87170f9a0fa444d83cf056a1d3c31d84189137258cba848998d1250fc814487d906201ec7f3487581b6038c6ad483189ce1e2446047a190ca2ad227fc86514bd139e3d084ff0f1217fc418801f13c201a429f87772ca251ac699807316ae15a4aeb951f0d7a48fc577951d12ee139c76987171ad120c62ff88308f431bd43d048658c161804034801f010d1e862ff87a110633c247f347a19062278227fc5ff0f423f9c03484ff0dea1bdca8f86d1005620c629f8d7f0ec113fe034860b1fce1e244f084ff156a53bc38c883089ff278429f86d509fe380c41a483180d21e0430586a50dae2a54362948512823fcc23782e314911e862ff8f0883731adc0dc876a8503149c6b1895319ba191c4ad8b671746255448a883912be1fbc66d8ed308ee349c7548ebd195a56742ff8fe7036a1c5c3e687c507d21f543d0828102f607941958521093e1114648903b27d637d23d0d0930e7634a2362cd8b1ad2296a361c53f0bd24ed40b99273128e38aa333c7192301198615486db2e0a44f4260900b1d8112162428f388c5f4ef43b3462b81a24f822acc5f11dd217a49fb93c1054912962f88ee90bd20a9c7cc42cb95722acca7793e31ccd0a6e361821117e10a6614c82cb0535116630285ff1fd22a945259085150d055e1e78c771f25022e41f9262810f03bc0458ac30f9e52ec0458ac30ab2022c56180ef0f9e11643d08e63032605f43cf86f5154a055c530830f094a021c55e89b7042218bc1e48c67150e198448b8af910f228f486b8def0c5519860458ac301de1f3c22c87a11cc6064c0438abd094a055c530830f0f3e1bd4108862f18ce2a1c1e4817d136e227c49d8d351b161f744fb87170e3a592c59a8abe88b3055c530830f01de022c56187cf094a021c55e83c708b21bd4386800d14ea0844317d257113e24ec70d445981162b0c22c855981fe29d222cc087157a03bc0458ac30f9e41645bb8ba7157e191c1e384a502ae298419b821108b22a1ca1b85591bd217fc74089d08ab31b748024459861e0c6c5bd8c8907d24062045c15714c2021c1878459149615647858d4323a629d41e383e9064e0efc1de8f4713920d6c045970e8ab3055c530830f094a021c55e86f711423b4c3334459894a055c5308087157a1bdc22c893b061e199a22cc55908b21d440438abd0dee12940ab8a61122e498432f8a7504060c9c1cd8ae48ab3055c530830f010e2af42528aa5152e1bdc6b384511aca24e2271cda30cc2496c8e983cf10020b9c4da4459810e2af427184591549138e0ab8a61010e2af41a68a750ab2055c5308087157a0d3453a830f0dee129452584e30e2e18bc333cd67152d19867cd878c8c5f0c3c4a187ef23a60fa419384f3ac662802271c30f1b163cdc4a183c7064e1fbc7e291d307d20efc1de8f47017e0aa44d844a5810e055c6ea43158dee0c3c9a4423b878e0f6c9c98f3684630c9c1ab8355139242e43ba970f031e006400d80ea81df01a40ab8a61010e2af400a8aa501de471407f8dd514ea08441188abf2b9a2a1c27186dd265108c607f94bb02ae021c252823b1dd21e543cc82a9132e1aac18a823105ad03be00a8aa502ae29840438abd01de2b0c1a68a75152e014483c832714961d848d28d9a81e31c7c4f540ef810e055c6ea8a61157a03c454380ff14ea084407784e3949611c454b44a5865a) (q (ReplayFast.packedGroup 6 0x3d4c8e6896f09f6229c2e081af13d631942ab89a9815e06040b249a580d2181429587890aa23da446e8f11114e25d457786f51349262e5408b4d1511249e4c089871832365c493497d8aa225f400ac9e1002925f64be80690f1215447b486051a26262c5a68bdf1e2224144ba97bf0c7d262e66b8a8092fb262c4be8086931715444f0497d80d2260460c89871b2e1814493d3e311ef37ac54c42f385e609a2452d421010d21962958bdf1832236ca2485550f1e110c0c488030ffe1f7c68a800683c706540f1430591d633845ef89831982155a082c175077d03be2298d8880cf260446d89831e22155c0c085c08087019c082830515962a7c07780428bb354ac58d89ea88e309549e843b3969a2ab2077c10513c1010e0778aad0086219212cc4c30025041603382590bb2041436a9798820b17642d483b300ce04141828d9514d216a41d98a531596019c54f87d108e2322c3e145d984b2176453486d50766019c3e893a11eb51766033952107660c149bc8aca84b3176412c830500ce229436e97988bb309641d98067114a16a49b0810484b30c140338ad911ea2b4418280670bb216a412c88f70dba38ca47bc5a926c109660338ad10bb216a41d98521060a2b2c56c82790bce1f9c2368951124e365c31e85ff04b10ece1d980670fa257ca1d9c3b311ee40ba1d9c3b3037629a45478ad10486019c56c8305159629f46af898b153d0ece0338ad9151e29a41828acb037629f43e183b30ebe14fc0bd8541061e2c2415883c72f5e3d1c2e5c49b1fe90ece54781bb14fa0c6c534897d060a2b2c3e1806715b216bc4e3888f061e2c241d083c907960ecc42f889d1272260410f8237047e042c55c92ef1a710ece35283051596019c56c89c7122a320c46d8e0d068a1d443ab80d10ae611044fc90bb0d2a1bd4492810b076628ec07785cb12ff02bc2e0497d8b5e1ddc47bc0670fa10c164be88f700ce0c14b088f5a92fb23dc0c6830515722a7c033952115b203bca0b863f11c22b424a4c7d12009251e38b892997a22fda47bc30500ce23dc56887d11cb123de03383050bb12386483890319c22f447b994f517ed219e0568b98860b0c144f08a9f060a238436888671c922fbc03397b491c3019c7b48ad915a200acbe18c9c90cf019c43385ad18d1219e54f8a690d961484529804710ce3b4c66d94b9095211b4220903f16ca1c5ca034867860a019c54f890913c22196be18dea81fb14f43b0833508be1b442d480fd00822522182c53d0b522a7c03387d10eee2eac36b8b9314d2504449b8bd118e60e8402083b312910bc617988f68527249c49488d710ce1fbc4b48d3505250a9e0fa8268832f0ffcb194067832e2a7c0338521003e021c0c682f1157214c415342f1803e019c1788865032e19e454f8acb0d7a294c290866b06025b843a243018a7a16a4180872f0e62004c8168ccb2f3d0c0637a801f060a4b741804865955a2f0466897fa8cd71c5c00f83051fc25ba496e8717003e0c06afd8300854f33cc82e8ab8832f2b4403382f114a62a7c0cb89091781065e03d8a69008e2b2c35e85211852336c253846d12fe4a3a033ca9f003e021c4e3806715a20a9c556852b0cd6065c56597fb1a3a123e93e8bdf0df224146a441978cd61c5c0338ad1153e007c04382a7155a549455c85ad0a561ac429088650abe123c5348051151e1bb4375830f0486554433a820312e609fc5f681968cd7019c5688a9f003e021c1538aad2a4a2ae42d6852b0a42251c432855f0cd629a40288a8f0eb2504412188e0928f2a7c3588acb2ff65eac68e927d11c61be47699411238519ae54f86b110ca157c534916f151d0a9e03382a70cd6228e45195fb205a3b42451c01f06024bb403984db2dd21baca81872f0b22004c0928b8c8cd70a9c2d78067003e0b8c247834f066a0ccc22f912b1fc22ce2153ca9f00ce2b4400f80871d8e2ae2033ca9f0a42007c04388a32442019c2d78a6900a22b2c68290790f861ca4afd89470fba1bd45d386ed0cd64bb4153466b8e52007c26d85fb0cd6281435181fb02f50a9e2b7857702f6150407b81fb054e01d435184b70919251e49d8af919c2087c11b86a308da250c6798f711571250e29e94ab1f49228e451807b14d1228e54f8aad003e148404382710d96228c981863d157217fc2ce89432ff65eac4718ed319b61f74a08849f0dea1c5c236928f1e9e4644a694943953e148400f8aad114618f42ff82711141228e54f86cb010e14ac48389091e223b4c2aa97fb0fba110437a8b6485e321945348a9f14a632dc54f97cb15a1019e4328a69153e1b2c29088a30da20bc48c6823720ea11040338a53008e4d3c86040678da20bc443288a3231a41d422f8fb7153e007c6798a690d964ca4671830f0ce21bd46b3806712810bc636885a90a7a0bc46fc891d89123e92451c6d110ca29a454f801f010e549c529839b26821df455c893d0e2e40fc4508cbf255a2bec5b24865928a21940638a7c90cb1b5c4328e4914a6007c0438945192a2ab2432c01f010e2514556852b153e33cc03d904f295120c602c880a89ff007424394ea89cf411c3e643298652509a15ac4e712ea24ec44f82b509fe20c47f3830f010e1e0c2ff8ce71fe62194303860327c626cc80f878b0f1e1bfc37e83d10d1622843ff880126c61e849bb880b107e) (ReplayFast.packedGroup 6 0x22843e0815c83fb01ec00a41df802a01ec24a8015017a034c33c801f010e1e9c39481df0ee21b443c485510f0614ac683809f095a25d44bb897912f63c447698d970fde15540fe85d1116232c402c81dd25b5077e00a8729017a15441f18de70d364ab40ef8f4e892b0bd400a43e387c612242458015017a034c00f877d073e42843948ff50ec21a740fd8ccc87c7426400a415d803e139c34e82671a361252069c0d3017a005400f80870f0614ac3c483e30b321a9436886d50ee21dbc02887291e9e12b42ff896f12f2229c6cb85bd1bd612ac5d38e052aae2d0494685832c665b0c0ae93192675166600a80d3017a007c03d87291e9e1a6c34e85d70b32379c2c88f750b1116662738dd087c7034c5a3801481a7005403d80d282b715443c483e281a7056c00a80d30f821efc05e855103bf007ca63869b0d3a534c68d87610a9e07ec245909e82b7005406987c10f7e02f43c486d10daa1dc43b780512d7a01de00f8f6f0026056caab81df2772057403b8ccd2a7a5c320adcba70dda1304158815b074112b63c186a10f160df41e386f5064e12b20fec6c50dee2a64a088a6281a7005474281cb0bfe02f400a801f010e1e0c29585510f12100417a801319561414a1481fd01a6152600a801f010e1e0c295878b239a25d44b7897908523c444538d970aae15542e090cb015e06be2668816817b00541ff8015017a06bc2a485992b7e02f40d7859d002a17242a48599056a0e5400f80870f0614ac028832d1fbe1424282869b1c0a1dbc3c5897512f23c446cb85570c7e03440e7815e8b9300545a380bc8b3316741ca87bd2812401434a94bc8a9302f400a872928f600520d7c0bd002a06bca498015017a1a640d744fbab16122c66694cf0b4d106639487611e9e562c66641af802a007c04384fb0d420f1c20c8015017a13ec00f80870f061e2c37a86a1078e06bc9f18393144254544b991d489f725e46cb82b52f4218f431f89750a42476c5224363a77615520d7c6a1078e0cb41ff969318cd02f60d783630aa216cc05e4363802a0d8c27d801f0d160f3453744fb835e0d8c54a8a9b02760ad41af8015003e021c3c1852b0aa21a8471b897512de3c446709245114e1554866976f227216f426681a7022e282c4114363835e0ad400a801f010e0d8c271c5991bd50d8e0d782b5002a007c04387830a560f1c6f584e3120906163c1852b0d4225d44b789791e22229c6cb85550b7a17444f68deb0846405a05ec0bd035e0f1c00a82b5003e021c3c1852b09f624140c288dd114e0d8a27dc3c7003e021c3c184e391b60d8e2e0816118cd06161e382b51bd60f3454a8d7d01a20d8c53740bd802a06bc15a801f010e1e0c29585510d4225d44b789791e2233844538d970b8237ac05e8185108a02e42718a6f071e491471b80d11b46073ca7d8a4489c7194c15a831d152a30f46c4911d13da2dc20d2d193187a352c7894185802a007c0438783035e0ad429586a112de229c2de842f12f2365c6f585c112ea3c442a89245152a38dc2aa89ed015e061440b40bd802a007c04381af056a06943c1852b0d4225bc45385bd12f2365c4ba8f110aaa17444f68423017a232c40c41a5802a007c0438783035e0ad429586a112de229c2e085bd12f2365c4ba8ce11e220cdc6f584fb108a0c641ff84e3034913ee6b09193187a3c4c8968a391a9506961c181030f0614ac3508e3712ea25bc4bc89171e2233846ee88a71b2e20cc2aa8b3d2da24e442de85c10ba227b42118d61156a2acc68181a51d4e2de2271c3950726005400f80870f0614ac1be897512ee25e44bd8f111da6365c3f794e909c60f349c689332f1228fa271ca4114ae268c53b81dd0d660c3c37b8ff70c8a138c3a3437d8f063ecc7a941af83ee00541c78a3082930e4c2a48e02817b14ac4ba896f12f23c444538d970aae17046d190cb015e039200ac0150f1215447b481af056a052401580871d020df405e89811832236c196878f0b820f1c99640bd835e0ad405e81490aa201a43c48f690f62448c67389791b2e37ac38c8a9a86fb01a43c485511ed206bc15a80bd02920fa4a968981183251c44c38d971bd62a5433f8a6e82930df403486d1035e0ad42a880150f1202f44f08087124e3a0433c835f1ed20524a1487b1163625d44b78979189e33846cb944f1bd6456c63e437d8aa200540d787890fa25c7c3bb40bd8f120df4b4c81af002a1e242a88f69017a260c4c08f1118321e3c1e3836301a22784b7140bd835e15443c4837d002a0e3c19282b500d23da405e87b50f620fa438b8c2d248e3f7c13185cf2b76021c31884c1090e143c2888d51028102f61c783250f6a537c2d983e9233202f4616437d802a06bc15a80690f1215447b484fb0aa200ac15a80150f123da44c18981248a30641be44fbaa5a1ec41f48719185a2a6c55a8103269637aa0d7c01500d21e242a88f69035e13ec01580870c0a172406388d111e917260158789062d13ee00a81af0f124ac418b80150aa24ac42e441af83ee00562a8801500d206bc4c08c1915de1e242a88f690c0a14ac46d85bd099e1e3c15f85c10306261c6cb897d0ca613ec014842300c222cc6f5845689f706bc4c18f11237106be03486050f1206bca9a8068835f25f44d2852b035e1bd4b6c41af80d218143c485511ed22c6c3d887b50a56)))) (q (q (ReplayFast.packedGroup 6 0x1e863b48ad48e2731944d4469994c2007c535467f973628aa314c24b07d60da22ebc95f0fde254c58a83ed28c2105a2e7cae712be1fbc4ad8b6712aa320c35789c10682495418e9743049a1a222bfc73d107e06a620a81a9083904f64a98bd107de3174672895b16ce1adcb0585cf22ae04f4407875906462094b54857f0231173e35b82432d3a1d9a2e4ca7119ea2a8a011c023004e0a1a2cec31b12aa320c1a1895f0fde254c58a91151a6e35cc40180ad231100c6018801f157e2aa42ce87a11d651676554801515a21f3c01892b30b5a1b7457b45998e621642018c01f00622aa400a8ad10f9e36da018c599149e3cbc0184599803e2afc3d382e31b1a29e45328f2f15a21e0c6739597153625dc4bc85211da6365c31e94110ba2181c1738cb080632b440188e9d153500c600f8abf0f06241c482890915f23c0c60c8ed319ce29e4617976d153600c4532458f863648ca2c6c95d1b2e254c5e891968a931aa49e290f12ce509e63c085d910364bac4bc8d9712ea21e41e68279000a0c741a18da301cd09e6975896f114e1e043da83f316360f342ec880f18ca28ac2e089a922ba0c7c0b240a380d21e043c483cd066e00549b08549014617fc15a8ec12f3e09e421984e508ca1b5cbcc40a380d2028c1e680690f02339484b8a428a9300ac5238a832d1635da12cc2590ddd139e1588f47075a3e62256caed074112561f7937e86c70fbc541426dadba18a2135c30d0b1906169df935282bb02b41b540d3a7364ce2063c09b0dd6267414e40bd94e62acc1a68a5e813f09ac13693c905f658ca017d5f9018d005604f8015003e021c0c2802f0f0614ac9e7940b15d60f1c0688d230f1d00be04f8015030a034c05e801f010e1e0c06386dd268205740ee8ec5078e1e3c017897b0fde24ca063cc2f279e0ac47c586ed05f609b2017c7830f1e25dc769852b12ea3c4424a83630dee25ec3f78789083a00bc39f80c719d9125601480250ab50d8e37b89dd0fba0d8a1f1c4b11f550d96be58a8086c729640638a64834f12ac9c1415b9e8e0ac4b8b83c2818f191c0d3409f830a005419382b501a602f400f80870aa2027c55a8a9b1dce37ac271839b120e0f1c1ab80d12489027e069809f234e154400a82b5003e021c3c1852b018e138c6f59525079e241c48289b31bba49141b2957310c9031e069809f234e061400a80bd056a007c04387830a562a5454089ab14b643ec187839b018e3dac264815b0dfe1e2c2a4871312e9056e3c1852b02b62f7c60c88db2eca155c98a85c10c9a193c3ff80af0fb1056e42f88eb120a25a486587f71005031e54a8015056a007c04387830a56056c54c86f70a91027e2a88789030a005419380bd01a60ad400f80870f0614ac1cc80c71aa23acc6f585d1116250a40ad809f13562a6423d93e30dee3bfc01a89772d22203a152c06f07b25c5c152418581a6125453c80bd14da0f8c0c28015003e021c29583630b5a392c52b8243061e1acc5378c2f095a19d4101897304fe1bb457c8717127608e2256c551088255442aa86eb11c61c5c769823886c712541f180d3017a005400f80870a5630bc94c962b120e1b5c7888362892b139c1f1818501a602f400a801f010e1e0c295858f027616b472591a7095a269c24a935514b22a0418f831d12ea25dc4b78f111da6229cb6888a50aaa51248998d52895b15e43c18ce706361e0c295897515f221e44428847175e1934327831b0f060f3441380db13de1fd425684e314b6012c6e0458f89ce0f8c05e8015003e021c3c1852b0aa21d8c2c7831b226233f44ba8f1110f2211c2cc92750aaa5b4459e80990c9a1b5c522844d19f228fa2ccc0d310f2226404c458fa6aa32ccb6444e787c6061406980bd002a007c04387830f4e2a2c18d8ce7079a38a44bb897912f6293c7698d970fde16b47258a65005e565c0ea83eb234e42342e88cb0892b02f44d383e3030a005400f80870f0614ac6b693550b5a25d44bb8979079a392c78888791da6365c52c83410d660c3c1068a810e2251246a48d6687c7005400f8087017a034c0c2857907c6139c3c18495192e2a6a24ac015003e021c05e80d3030a15e41f1849509cf1e0c2958ac713762a24b75837d104e38a44ba896f12f6036c4428847114e1fbc326864f13de1f7c41d84ad0b8226a4a3083ed296912b641186030c0e27ac08c9232892b1e0c323849512ea4f8a24ac52b1e22211c18d898a87c7034c05e8015003e021c5368a7913465b1453b81a78f0614ac9f186f70d4e04fc4ba89771dc6490c0f48ddd1da65a44191844b08a6002c4f78ff111aa27ac30384b12399061606980bd002a007c04387830a561e2415a818507c6069c5368a7913465b1453b93e30dee3bfc353897512ee25bc8e68ce116665a4459184f72636203a0d3c7830a5633f44ba896f12f23c4467088a71b2e20cc2ab8d89167a4e442de85c11bd618fc88e8495034e211c4d4831d0fc112568c98b3d147206921f1ca8514e60b2c6b09784830b061453982b5002a007c04383cd09c62a520c2c653056a005400f808707c60f340c243e381a6005400f808714f207f6a928a6e83bf3d94559415d948a325c52640d382ba07f4069855103be0ad405e8015003e021c3c1852b0f123db487d9429192e163c526415d83fa077c05e8015003e154436887292112) (q (ReplayFast.packedGroup 6 0x1d4c26a8ec888271e2420991c523c1104e0438ac10ed225545ef84831b4e03442094483864e39fa209c7a709924a4c1938ff708260d92203cdc90bfe52321a3c6bb100e28b44278963068d0fd64a98cdd12b63b4c89294151e0e49a21ccc09f1f1628021b2cabd003e2b321a3c11506d606dc6d54301ab6e1e1a171c76912a61e0462791e513b10b8619993d085a325d44b7888517a21ed47a542c98de21bb4ac885071b0d089e64287a5066a05e41e29281055e004a112c083112d06ee540801f150e06ec4839303150906ee00f9647150a2a04543802b151a338463686352bbe5304236872915125634a764171869e1f341da86ec820f1d94a41895481fb27dc32140a3a36627da015c0a3151600ac52c80fd06ca290a051c02b14b203f45218107150206ec3688a8901462a0c00a8171151d028e0dd86d1020e03f42d4853d01462a3c48e8f96837703f45218a812a2e2a0429080fd148600ac52c830f0d96011c7698c2919b628346b394250952196c5444107820e00ac07e8f6c82e30fd49d98a90820f1b4401580a302e22a3a051c02b01fa296452180a30da2549c540402b950203f4521802b03ba06ec9b185210c86241c78881072bfa16cc97f96c8820f06ec9b180fd14862a14290802b044a2a3c0ee86430daa3b3c08382270f9e2a4447080871cae1b0a113c02b044a2a3c08386d51299041e1128a8f151252ec01586d503763bbc9b180fd14862a142908225151e0774321890317a2241c6708905134e1f3c5489365236e03fc1d08a6d044e2a1cb2393530f0a4e4492483f1020d089e2f486c30f2e1e92112c0a3002a2a0c0158eaf01fa06ec9b18a6d026e38e452141bb805606ec03d8a9083771e9c01586d529ce2a0c00a8a8f037603fc53641bb81fa290c0ee802b0daa539c5418015151e538454480e1259e2a02015ca81059208940158a8f2bf2028e2418a88805703f452181dd00564d8c0dd8a8480570894547802b01fa089c15a85a905a2028c71e839914d90b461128a8f0056089c15a8a810bfe5154236813715160b24afc8a89080e19ac9ef42c9844a2a3c09b80fd14864e5c9aa4227844e2a1401585a901fa290c0ee8225151e04dc71b863f079a24145368c19073257e43c583011c79089e07e8a4303ba08942bc96470c7e007c4818cf11521089601580fd148603049b182250ea6591c00f8a91223e514a112c0fd148600ac0608a8526c607740ddc63f120e3384809402b95022a0c0158a87002a06ec547852b01fa290c1a38e9d0f9e241c6c08f112d9106ee07e8a430dae2a04b56898a81fb03f41648a6c81fb08940dd822505c62a2407c80fd044e1dc435285af26b22bac545817b0c8e4ea42b98fbf08822a3c09b9242859303f41138771044a16bc16486d726b22a245408a8b09062a3c3e780c115225bd454242c981fa089c3b882250b5e0b448cc8a8b05921f3c54887190e2224dc5e897d1010e47fca4042c99502148452c89a7151e04dc1e68ce712ee25ec76987ef0e2244cc6fa82c90afe1bf40ed880085a329641138a8905c20b445474227844a16bc113877c85c3296407e8a89061e1f3c35f8a91044a16bc54080510dba14847528d01150e2a1472e871722be3ba47a0833520a20ac42e5963281fb03f454042d1826e0d3207ec22501fa52ec54740fd844a16bc6088a6d2be61ddc3c482d115160b8431587a727ba03f4542462b826e29645488ce72b2e25dc1f48ed31c321c42170c2d1044a16bc3bb95f30db90b4609b82250b5e304453695f314b21ddc368834d1511089617082d1151208943bd85ad15022a0c2908a8520ca278404342259506005454787cf15220b44540852113c22a1c112863d19a2262a168c2e1150600545478a8105a21f3c54883470da2205454289e1150e2384981434795222a2c0158a87044a4ffa168ca83002a2a3cbab82d085c32a0c00a8a8f073a0b843e7834705a22a221a3c6531506005454782e10f9e2784543839d1502148440d90650dba4ecc54242e19506278400a8a8f073a2a4411288331501089e2d78777044e23041ce8a59073629b41138a8f026e0d3454485af0eee0b843e842278b5e1ddc1138865068d089e2f48226868f0e742d7877715ee2a4411287bd068e1c5c38c8a8b0d3a0bc437643478b5e1ddc1cd8a6d073a296457b8a91151208943de8a870d7e084433083c70f321af451a898310f24a9431583468d7b16bc3bb8799078e0e7452c86bf073629b41088af715223fb497680d108820d1c952887b130630a435e466191321e8c2f88ee90b5e2bdc3304899950e0e7452c8a85127a2a023dec7970b5e2bdc7d1875f0a7a05ec7ae87bc90cb0e741cd86ac90672a442a88deb120e24247888ed30e221c6454589e1230a262c543481b8a421ddc2d785ad15062a144f08a8720ca253454447bd950a2a2c3be8af7073a2a4452c8719061e1accb338a808d7b0c3c54387a72fa209c43c286bf043e0a1c11b80451a021a7438b8c3e8907194c540801515061e242418a8b2b12007c54393e312ea25e46708d970e063a7454288a31485120e54086bd0dee04dc3c487bd010e007c3e8881b148607742418a5924da29b49ca8b0a903700545418137244206ec52c834d14d91ef629086f7002a2a0c3c493e312ee25e47698d9728823a749818a59148644d41ce807b1c79) (ReplayFast.packedGroup 6 0xb9c9314705810e2b043b4895d1b2e076c76b42db810e2b043b4895f0fde256c769895519061ad44db852105b64f1418682bd057206a4711871d0e36089216dc5210ed2257c3f7895d1b2e256c5b38ed3100e2004496857f0e0a0b6c8de8dfa911b021c5608769079a1e2456289b7157e0dc43948a87111a167249bc31f0fbd24ce04392f51581249e7a38335077e0ef40ba82af1451122e395848b1f5a1a6c11b86a522a91e1e38d8b068e97147c8d441ff83fe05ea2accccd056242c2252ca2128f60abc2c842818be615620ffc087158234cc3b4874b12a6249c49b87890f0e07fc55f8527050229d4158952f07fe1fc45438abd06365b02140c937010e2b04685853d03fe2afc49984a5157a0a0454b474b926e34cc195896914ea12943a58abc8f2f2c3c3cb8fdc8e97021c56082b119721d2c37a8203244d25a649b8d33010e2b0468587550ea6257c3f7895319ba256c76989551906249c3c487a70f0e0fa40ff8abf136e374c88a88ab11521ffc158952f07fe1fc45438abd226e4c6c41f90bc926f249c3c381ff157e021c5608769126e254c58a895519062b0c0438ac107d21d541ff8a8722ae0da4530823705c2080c10d905a926f2b0c4aa8c19124e1e1c158952f0e5e541c37649278f0e0fa40ff8abf010e2b045628927238a2f523dbc087158231445584787810e2b0449b8abd03fe2afc354878715861d9c4ad8b6712aa245427987b70f9a1c5c6ae823718aa080c17047878f0e07fcb198f471c3a56441f080188f0f1e1c53a82b1273d1e1e0ff8abf0f4e1e2449b8abd0c8e021c56086a903ca26dc573895b12a6257c19996331e8e2d9c3f7834f0e2e3b441e38caf1562068c3b0974308fa285c2938805063e1e1c42244a58e0e129249bc7b703fe2afc00e808715820cccb1982b11e8e38743988ed1078e0644a80906710661abc355846106a619d453a8203043a0a9c4e08389150d129625282232c461184855493383fe2afc04386af158113ce7a38e1d038a064400c42ad8a1a564431b41ff803a24cc39481ff1e9e16240fd82ad251e57a42c8848c83ff24cc39481ff0a7a0fa42798935970a007490444f392660dc45438729010e2b04947869b046e07d40fd86a50dda1bcc26e876d12a62c541b4831b14ea13ccab241ff8e521d8460281ff1e7a5832499c01d010e2b0456287b707d224cc8e2876912a62f443da91a5074124ce3db83e9010e2b04562801d0ed2254c5e88b1519ba24cc54383a10a4e342c8d2858113261ee42368755198524ce00e94d10a4e342c8d285810f7211b438b8d788f6f2b143db8ac3124f021c44bc7d329751ede0438ac10f021da44aa8c191b8a3d1a279c729003a021c5609633170a0ac41f4952f0a0616243768ca3251e095c3ea8a6118e22c3c07b8a4a86e3021c1b88ac31582225ca498ab10bfe0d7c4db84f314ea37241e6876912ba365c4a98cdd12aa320c60c8ce70c7e18f496a8d9f2e8a1d4c3aa81db09a60af42c283430ffe44e489d44f387fe0cb40438ac1112e524c3b4895319ba2ac42ff84f3154a43346e481032dfe292a279c3ff065a1ca42794371912e524c82383ff06e20cb41c49319251d0dc64938371071a292c0ee88970bfe371c2414371924e0dc412e8a6104c608dc1ff80871582225ca498ab114ea1da44aa895b17be30a43db9051154a1b24187827f04222af438391d90ce9249e1ff80871582225ca498ab10bfe1da44a98cdd065a0e0c0818e7f0b0924763b3895519064324071875b1b4d238e1ee83251996333413182b11f5a5b9a470c5170e361d12468c1d10212050a465c1b3036e4332452c71912a62f444ad8b672b562292460c18f0ff11c463888974867b0cf40104353a526118433a822306a64002452c7190c3a11dc650868f0c9e40ea44cd31729f1225e394947a90f72a5c0438ac1236e26dc55f8b631e421ad423b8c570eae14d4081868d046e278c1c3838b14c121ce1c68c452e1e1fe2432cf4101d9158619696e70ac20f1242dc3cd26fe0c6c82448538a6a23c2419d6152e09206e17e81cb0a1a004a40ac31b25f105be15782a910e6004c25b84c102dd1ef66a0876a8e2331b424146c38226285a205c3ed13d502060438ac10d761d9c4aa8c190dee20543a88ea1010e2b0435d86f7157e1d9c4ad8ed301021d1c2058711060e50fc3de8953162a255448a87890cbe205440d91c48817021c560876712a62c544aa89150f12517419086d725e60fa4ae08ac48103021c56086bb0ece254c58a895b1da6255460c89150dee1b0c27a874f01021b5c20593448103021c56086bb0ece256c76986f70d8613d43a7830d0e3e2b1404087bd157e254c58a8955183224543c48711102a1d4432f8ea110370cdc10a884910a6093c1b483e92b8120560438e6515811ef60438ac10d761d9c4ad8ed30dee3c9c3ee84f50d851c460438ac10eaa3992361c08715821aec3b3895518321bdc57786c28daf517419083688d871aec3b3895f0fde254c58a895b1da6255448a86f71cca1d549858727196224d4a3083ed10b6106c1b4830f0d7f517412742f7865a0bdc17d8693077a15841c446bd810e2a5c36c9653188119ae3a68747057a134c40046618a422a5a32dc9f70c8918ae18382248bd3193c3ef4483810e403a209c08715822fd40438ac1082629d497a92d50ed2))) (q (ReplayFast.packedGroup 6 0x29d41ee8567154a2a1c3b4895f0fde0c9c3c489b7027607742598425056e106c1f48c5f2e1e1fe473583568967077409d808715821da44af87ef064e105c83583e914c2317c114959a884b1da44af87ef03ba01644ae8d9718ea25545ef86451d3a146428f88910312157478088d1084a5b544f542c1810e2b041608a4b0ed222fc4ae43318eae196401042c1810e2b0419881f314ea12cc280852d0eca5f9c4aa895b12be2b0c76987ef064e0f7429a839714c226dc1878d8b0fba409c20e81a905ce0fa40ed8e6f13ee0a7c10782c08a6b021c5608aa50eca25545ef835706aa03441018d7b0eae155a299c327071a0ffc7348c672a7a0e0a296c0870d762b02280c08715821aec37c808715820cc4552876512aa3a4c5628331154a12cc0438ac10eca25746cb895f0fde140474085330a5a14a4297875b12a62c5409d81f314ea26dc29a8417278a0754401882502320dac54383ff19e914d64a98b150276021c56089b707d233d454385d70df6200c41287df02320db40f393fb152d14ce0ed8dda8a030cc40438ac1154a1d944af87ef12ba365c4a98cdd12b62d9c4aa8bdf096607cc53a8ac5136e23c418c84fd150e4894190853307d61bec28081db21963034322844b13de26d2299c417278a076c280cc7b181913f60438ac11fee26dc1b8838d157e13f4558823d19ea08dc1f482c529f2105c20a93c509da07540ed82df13b113f61b88abf010e2b047fb89b7174613f428083e907060e040818237219a2c74a7c4501882a4f146c887ff10164a4416f94f889fb0754465841689670cc4552808715821da44aa8bdf122a13f42598ff70eae2a5c37c8d2889fb25545ef8aa503124292259c331154a021c560876912aa07cc09d89b71dee2f7c48a85550aba1d5c29780e5103e1f8c15d82bf0cc5115609d808715822a944db8769079e0f444aa8bdf18321e2c3808803103a3bdc2aa96610ab90cc60ff833086f703e4aa1433183e6332c53a42db93da11520f9cac5010e2b044db8933158607cc55f8371150e0c6c16d8653226e0dec5788aa512a60cc427e88448663021c5608af112aa320c48a91b312ba365c63a8953162a256c7698653158a2afc1b88a8706360cc48af81ff07423ba42598761261614042199631152e4a3c34d83b524ce08dc35e840f246914060ff8ac5157e0dc4543831b010e2b044db8575228a03441e383cb276a03dc52581dd11a227dc93486430a0232c227ec08715820dc4543831b136e194c89b837b154a149c3ab84b3010e2b045788955122a1974220895b1da60dc4543831b12a62c549858c83236625746cb8c75136e1ca48af8ee90aea451406883c707964ed407b8a4b03ba234432d44b38dea1ca43b0915f0dda0ebc259437b8ed2255448a8c83219246cc27e92c306f6284c49244fd8ed2255464190c9122a1aec8d992c306f61d5c2978c7b0cb90dee96182b285b724cc56182db0e0e2af216dcac5066e24cc56181f3157e0dc416d8abc86070dc416dc729174e265c37682b129d6140c89e8cff06f63e520f9c08715822b144db82db0d5e2b9c4aa895b12a6257c6418ed3162a1fbc72f81f307d2100420183ff1ba628a454384ed063634dc91a911502060924181833911e2149c2998ab1297e0e8219cc64d0d021f643a2851f0ffd0c0e57389530d5e02dc087884513ee1a0493441f3958a021c560893315861abc16d8ae712b63b4c72f895d1b2e2d9c4aa8915136e07cc7a3870506060f241e584fd0e0e1c343878abd0c8e197432f8ff108820ce447884250a4e183429a852f01562ac4552848516c21e445148575055e17e41e0460d8c8e197c105865d1a8a2c0c3ec800b13d621043ff860d13d90c0e382808715821abc573895b1da6397c4af87ef12a633744db83030eb60c7418f831b150e51ec25285ff156216042c28a1703aa06cc20b43038e0a021c5608ae712aa320c48a86af16de24044938aa501b62c0c55e87070605249e0438ac103fe1e448b59145157a1104b8e4791a9761e543c8490182fa43245878aa50ffb1e8c3c8c7910dd91c160438ac10d5e2b9c4ad8ed31cbe2d9c4db87170e5e3b443a28747124e068c27c851f0a322c9420f89eb06320cb41e58b6f150e035c7a489ee83e72b140438ac112662b0c35782db15ce256c7698e5f12be1fbc5b38955190624544db83c727ee13240f987171da2362c01b87450e8e068c28c830d164a27ac4078dd3109622bc42b82250b9e0c6c7a482172192191c32e842508a907ce1f093f716622b140438ac12c6613241e386af15ce256c7698e5f12a633745b3895519062f7c4db8b2d0dd60a7c15783af096e12ec00980ab03462d8455887cd0ec217fc29381ff07ea16045528a1708f65b4418e864f252e07cc1048b7885b724cc16d8a9686070c0c376451b8d06161a27ec3c7010e2b043d18ae712aa2f7c37682a91dd22a945e283038dd6021c56082af1e8e2b9c4a98b15136e05bc63387cd150e17fc2c8862918c22ac216dc08715822b144db86b50ed2256c4a9895d1da6336c58a8d9705b60f2429086450606103420883ff04722a1c6a4923509aa5b92181c5210c7a19142ff84111e9a08e216dc08715821da44af87ef12ba365c4ad8cdb1da61ad438282db0a3613544748e9b0c7a12a424f81d508ee13f431089010ffa1f940248303082a) (q (ReplayFast.packedGroup 6 0x4bdc54b813d05ca28a41bb85ff28f62a1c2eb83f9157e3d3c5d383e90a0658b491a43f98d6a18a440288fd0c42328437e8d4886ef021c5608dfb152d0b960908087158202dc3b48955152e25746cb895319ba2f7c3c491c50f021d4c5b08ab105ca17fc83d90cb0c7a1604693849711190b9605b8789238a100c04387d50f9504f60438ac1016e1da44ae8d970f1247142768515002618f45b08609156104861e680b7010e2b04601876912aa306496a82bd12be1fbc4ae8d9712b62d9c6418789238a1e043a889b70e2e1ca47688abf03461bdc35786fd2e86258434492972d96202c40288490ffe225410b8dd304860fe208dc80b208503d631e858109e2268205bc0871582048453a80b725ea2b0a05bc0f50906256c5b3811b157e04f405b8ca685bf285c18f8852816f021c560811b157e03d472080871582046c55f813d0d5203d40908a750906254c5e88f792c1635544f589550c1602dc002800924924b0c29d40b781ea182c3d38fe7010e2b0408d8abf027a1aa4323812114ea120c4a98bd11ef2582c6aa880f10ae27ac405895f0fde2c544ad8b6712aa320c48a89b705be0b946e987b30ffe1a14501824d2c3e0c6c69b96a9016e27ca172c2370242120c4a98bd1010e03d408d8abf2c1635547bc83e92f4e0fbc196903b07120e04138929c85bf1aa432393af0a92084c18f87af179227bc2108cae827b03d4241895317a2046c3d38abd027a3f9c16f87b307d25e9c19687070ec233342ac963305ee1cda16fc0f5027a046c333413d82362afc0438ac11c8203d208dc0f50f4e046c7f38ab1027a0fbc1f880871582048453a848312a62f447bc895517be0b7c6d59681101e35f441280db01c2045a08dc0f5027a5e9c19683e90236292c0938f251ffd046e2bc80f5027a0fbc1f880871582048453a848312a62f447bc895d1b2e31d40ee8c87101e209416f8ef921c2046a16fc0f5027a5e9c22c8aa4827b03d40908a750906254c5e88f7912be1fbc4ae8d97136e374c4c987b50f662ac42ff8717027a2a1c16f8a4b03ba35cc20d83c91a7a0b943ff42df824e054c6668f25296635e20a9c127065a420c2d38489296641cc1c48f2502a60ddc0ba826483cb374c09d81dd1df235cc20d810307920b7c8b189ff03ca333209ec0f5024229d4241895317a231744af87ef1ba63de44ae8d97162a255464189b70636205488a880b0ffe04f452581dd05cb473c54b413d81ea021c560812114ea120c4a98b151abe08dc4af87ef12aa320c18d911517a220544c98ab10f661c5c62e8dd31ef226dc09d89f3000a27fc55285ab128504860438ac117fe048452581dd010e2b0407a89b717a204f41f882e515861da44aa895d12be30646cb87ef02ae0b06160863e85cb2f4409e83e9188a0cdc73783dd01ea5e9c09083270f4e021c172838b0a021fe420389c88a035c3c22cc1ff1c050b961ab83832e1e0704943413d81ea0484525813d0f650b0652a81f391d22bba09ec1dd010e2b043b4895d12be365c3f78ef482430c9c19b80f50f4e021c560813b03e62a1cbd382c107ba0b940ff856706f6384455e89c914c248ac73797af0eea254c24d94ff17a2402c7bc8ce5027a3f9c55f85ab1c6204842d042e5810e2b0407a8aa50ed2254c4af8bd1162a1fbc7bc8ce90f6631742098da702bb0b9440c80b101ca062462140b181620572172c821101646d4172836e88271d6c20944559b4e3c04209c52f13e50b060438ac103e62a1c07a97a7136e2b0c3db82ef154a1da4a9f841312a61e3c5e883cf08b233920f9c08715821154561838d0582353426481f314c203d44db8e130ed22ac44aa895312be33d460c8bd10fde0fa418487b508b346bc52a44558582021c07a87a7080f1f4c75a42c183e60e3419380f50f4e0b041ee958304610b060f98a61010e2b0455e922b12a62f444aa8c19071a0d7c09d8327066e03d4203855101f21164bbc89d483e70e341af813b064e0cdc07a808715820b041148abd03e61da44aa895b12a630645b38bd119ba3de4203855108b21ed41f48cf51e5221ec5584407880e2b0a0f9c2c104522af41c6832707ba0d5cac180d1154a07cc4aa8bdf214907ce04381f315810b061c68711064e0b041aa440788aa1e3a160c3c707ba1e3c56141f38eca358c3528999157d03d607a8ac50582021c56083ff03e6101c52541f385822b140f98a7501ea2b0c24189551832371429942c183e629d416082ef83fe332a160ca8701ea2b0c0438ac103e629d41608abd136e2a943b4895512a62f7c60c8b1519ba4c543c7878b078e0f3c193850101a20ca41ab835b04520e9409d8e7f0aaa13543ff8803103a039405880ab015a243450e82ef156114060438ac11cfe369a212d695182503d60f98a7505822af4562808715820c9c1ee856701ea0dc41ff8c670a662afcb8786af15ce551c19487f912b629841018c29254e031611b83890b2e243406240f5958a07cc53a82c1157a021c1ee832715822a1c3b4895b12a630a466e842514965dfc530830f0d9203d41018223050e09fc11b8243157e1d847ff852709673e844f440f587ba0c9c1ad80f518465242143c08715821da44af87ef061e34d4364895b18523b4c101822304fe0a1c11f82431ffe2ac4304880b0fe6012c6589410850f1b241434425810e2b041608abd03e6) (ReplayFast.packedGroup 6 0x527ca4d837f0dd63f7c386955286e3040c3c28e4f12d643fc47f81c70e2e0efc59886ea829f047c02b86dc829342c459883c2823f07dc07f805713c20cb4a328db70d5a1d8438387710da247bc1c280c9087a10dc23c405787265a1c0a480ff00664404227876f00ae5384724804f023e4ed43d1806f133a3a1a08fc3df059a3a1a02bc1490f1200cc02b812113c23f9c880844f0ede0dc403480ff2d0e0e4c19685b3023e0e0c1fc8e0f283619ba08fc789065a053ca45825506fe3e1c1898e871c1e047a227c1490066015c090837113c201a41c9832d1f7a07dc7f383f9020601147598785193a1c6447f8a9487f301143c283931b060e0c11b83e92a5a260c67096a3118e3aca0fbc0ff03ed0dc602b8aa9029200cc1c989e1008a0cb403487852d161c6488087b1130626144c48ddd1da61fbc1b88fbd0efa2a9c3528a930a8e283c6b48ebd046e1bd4551942b0f46049c1f483c725c90dc6b458aa90e3201143c287b1130e365c3b783711c925aca1b8d68b15521c6402287850f62260c6708e812b4109e63c183cd19ce314c71b896f0e46076c5e882788293010c00a8149154e1bdc4f080450f060e4c3c5897519c237741b887d12eea35ba1b8c043002a052455383ff2d3e2aa432386a707260cb41ff838302065a7c554827b046e5a1c4f080450d121c5ca3d859127222a8a0a4c043002a2784022878307260cb43b183710f1e25d467083f9010e0ffc0a4838318422a8a1fcc7a71da90dc600a83c7079a3ea4538430393761a9c41c42ef83aa0fcc20b42e58ade52742ba41218f9e440205bcb25083a01641e489d8810f01a456b408190ca5f92022c0b7018a0204561804514ea120c4aa8c83010e1d540908abd0e0e1f4ca888ba5078e4fdc1a084e5215906d676e86f10dda326c28396e68243048454b413d9ba61eb48654121816e03140408ac3090625545ef8087169e225c55240c5818a2af40438ac10d761e9c040804514ea120c4af87ef12ba365c4ad8b67016e1d444db88a91156048455f813d124a0f2c6e981db2e8610742bf87410d0e286c320413d82422afc0438ac1016e020424180c5157a1e9c455895d1b2e256c7699691027a27ac0d181d51da206d431f428787960d0a0dac04514ea120c4a98b150bfe06d40db947b1a6e2a1a090c087158202dc3a88081090625540628abd0f4e21c446986bb122a25746cb8661024212ac5d3863d0dea12bc32e41a984224ba414d834103122492090c7a7010e2b040228a75010202dc45480c5157a120c4aa8915190646cc4af87ef12ba365c4db8661152e18f42ff8f4f07d2374c3ff8925089e135a062c7a7008a020456180b70e0e22ac0628303157d0316330808715821abc241895d1b2e256c5b380b70ea2031431e8645060e07544f5883f270903160438ac10d5e120c4ae8d9712b63b4c3a787870e99022e18786af2e8610740d481db13ee022a022c081158602dc3a9808715820b9409087a7008a29843b4895b12a630a466e830f018a1b2454383f9064e1fe41ab8203074a09fc09d823704862afc1778761050e0ca466684b285df0314543804514c20c3c0438ac10d921da44ad8c2901022b0c17287f9040609fc1218abf024202dc3a88abd139235ec3948f2a818b0114530830f010e2b043b4895b18520484172808115860dc455f86b705de2af419283dd0ff214cc1ff8c670652080c062827e85df0bbc5258653010e2b040228a610ed2257c3f7812105ca0204561906b078e1fe44e48a2085df021c560804514c204841b88abf0d6e0c941778aa50ed2257c3f7895319ba256c5b3895517be0b9405b87530ea20e34a86835704060f1c27e9672808b0b940408ac3008a0c941c583dd06ad01160438ac105de2a9405b8753150e1da44aa8bdf08b201142aa445982420204561833707d20fac1f68e6f064e0f743d38081158602dc27c82af115628a427689ea808b021c56082ef154a2a1c3b4895f0fde254c58a895b19b60b940408ac3016e1d544db836b020611641e3800d0bae105c20a84c9039e07740ed8a4b072e055454b8045061a2c9422885210d8e129c497972088b3021c56082ef154a1da44af87ef12aa2f7c172808115860cdc05b8753136e0c9c3fc95430452292c55e81dd1fee105c20d82b7112206246d34121810e02045618121016d101e3a993ca85cb034417243f981020f745614377864a0e1473d939885cb021c56082ef154a27d405b41218fa61e6a07ad0e9196102060408abf016e048453a83270f1247143a98751010e2b044db82e50e2e3b443ea84030d5e2b9c3e4895512b6254c4ae895f0bfe16647c78c191da62d9c66e8d970fde2ac41e38793287e5d0c07a42e581022afc05b8789238a1d540438ac1136e1f54573964b0f8e1f144a9895d12be2ac41f483ff0bfe2c546cb87ef2e8a18fc31e900d150e076c31489f6810302dc3c491c5010e1ca404082bd8faa592a040c2e5010e02dc3c491c506e22a1c15e8679024229d4b6194cb0faa02047428ae9157a1b4c8a942e5810e2b0405b8789238a0af4552876912ba365c4a98cdd12aa2f7c394875316c2100ca4685ff0c7a27a424b8a96857b04841778a74827b1abc38d907e8243021c56080b70ed225746cb8953162a256c5b3895518320f346018789238a1e043aa8751136e4b5437a82bd0242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2404e83e923e606f4a97872f0b120b46aab8c2f128a22820dec043056a20dc034414f8562018c3554149813a015c3398fc5076a0524791817f0de610e4260945505ee18da0a4c6731f8a0ed41d4831902f60b2404e804507d2015c01582d1297604847f3806909361e143da8981130a262446d8ed30fde06f40a487951dd2435437686f12a8a004c38b8737095610e40d18b650b7a170c29885391b9a26cc5598de11ba608dc0b2869f18b21a9436a89250d890526090806900ae1e143da89871b2e260446d898310f23f1418c93b5034239d406889d706860d1415d81490de61c5c0a797a0829312ac0a485bc837b06f462d85af03c10b463398fc5076a0274022805700861e0c16886f30de21c5c0bf86f5080601a461f948313010b4602186731f8a0ed40bd82c9013a01141f48057005610d426082f700d20b442b980d1095601143c1830514e6373430a89bd26a50c163c1882685a3015c03480430f0616bc15a87b505a2261c7a98d970dea1bb44eb87172f420f4c0a742f78806100408042ed8b525ffa164c09d008a03fc021878307d2015c665852702f614f48e883c707b65c4438b817f080601a43d989811832236c140938309560ad42de4281af62010a0bfced126e9027629f8c85003e015c9ba854d0a7e4e9cb1f83a080af015c4f8809c82431f3ca5d409d80ae07dc090809d07fe015c196828102fd09e60cf83e682ff3d1c1588b8e824302741ff832d024205fc0cb8f471c3a0ac476881912a0230b411dd1f309cd05fe0fb8056829f1814298878517ee261c46c85bd0b82365c4c1882f11fe553431f863d02fe40242658c590ffd052629897a0813b0cb402b809d20a1030652f94111529027604e804300ae0074060814905621fc40a78f2c82931b447ab40c18476015c196809d00860114034878504f203041c98fe707025de42ea898111b6389c15885271c42052213cc23b00ae0cb404e8043050203fc11ac2e10efe5a9411a423b813a010c02280690f0a015c196826303f61d8429391a52ef20b244c08b3111b638848e8423193ba2b1c3598a62827314f41968fc51a6604b204ec09d0f120114034878500ae04e465d87d1205e576c0ee82312bde18fc48389051206338460c8bd12672339ca96810319a6557a118c057013a04e43c487d10b52423c9b086dc82b74a4c9b94139813a1e2402b813902b65c0204ec057065a02743688efd0ec107de0bd8e02813b02743c48057071e1f448178c1529f9056e02b832d0272407482882c90aa5053e17b8736813b1e2402b832d2b4a1d84aab817b23e6056a02bc9e1013a010c00a814f00d207dc11d805704f229c202bc23b046227840fb8f1b00ae0e3c902837721fe3baa13cc043002a2aa44b889af04f2011211dc231029e02744f081f71e36015c022832d0ec2010c3c1823b071e0c5a11dc0430f065cbc368913f062d08c60a78069013a010c4f081f71e36005455189711d02015c52e80450f060cb41ca83050ec22a4c18786cb062e25243688aa704621bdc1e3823b0f1a0eac1768974862f005452e8a71069a2a9c3688bb2860b0e540a7809d008627840fb8f1b002a2a8c02b8045065a4e640818043002a2aa40348783167507de04e8043029e01a402b801513c201143c181f714e24bac4bd87ef060907de04e814f00ae278418b8042829f0274021801513c201143c1805707fe07dc4bd87ef029e15e41828a710b921a2cad64305802a29741a683cd154e157cad6414f93c20274021814f03ef0054022878319ce1e3c3458a70829f027402180151546278402289791b2e047e9818a92813b27840fb811f013a3c6c0a780ff00ae2784022832d06e20fa41ff830500d23f9c1ba8ba102060dfc9cc437181fe278419690b500d23f9c1b8838506fe50aa1c2c05713c20cb41348095055e15841c1837f872a1c64b7c4371808a0dd43c288ff0f62040c4c18383071233841ca82372d46377cb7c414f93c207dc78d809d029e047c02b832d0e2e0bdc1348305071250ac1ca85b30ec22bdc064959121fd0c1602b8d0713c23a0402283e907fe01a47f387b906ea260c4c28ce11da65a8cad0935d21190bde1fd82f6813b053c08f81f706e202741828068813b1ca404e430593c23a0407f8045065a1e9c7f3837506fe426c3d380450c7a148453783051c764ce450481032b890dfe3c28907120633845e88f731eaa1ec21bacab3154608b454a437193c207dc19687610a9e053c08f8057008a0fa41fe83ff2dbe01a47f3872b1f625b74683869b06e61bac379846d08761de437a8b0f16621e541dc80c30342073c0468a5f152a0c3c2908964829f047c4f081f71d0203fc02b8045065a053c3b0854f00a20dfc8808375072a0e141fe83fb07fe004c03486310e560dc41fc8e63033237ca1c2d101065a0e04227869507f10dd60fb811f029e0cb43b0837f2202278474080ff00ae01142d98e4f0ef60e145a380690f0a113c1fc87170d2a0dd447f444f9f22398a1fcd3f716622ddc375438593c23a0402283e907fa0fec1ff8373002601a47f3872b26a63a54351437f80ae01444f0854f1d0203fc022832d0f9e1dc43b780691fce18c43c28371070a0e0c34a869707d20ff4462915f232a393c9a9898111b60dfc5878f8500e90dfe03885251176143a1b8c32d019210ec21e83710246) (ReplayFast.packedGroup 6 0x12eca81904b0a16124c39480690332073c64f414b9a66027404b83a1037a01140638fc5064e0c6420f80bf0e2e015c01580d1168a16bc0a58043056a06543c181bf05521ba403a84c908b6412c59c846d03861ca44138a7714f21a9c9ef41c388da1c5c034802b0a62010c3c18763188e260c4c08e4d18a6338442388db057e54542c585c10c9609f408981831ab506fe1e086f1171e10d42b741bd846a2c7a0cac0bf1f8a0c9c539809d0b5e052c021805700560c14022414ba9763d0409ac7991dd20aa41e040c7813a025c1d08fc5064e34cc05f8057018e066c0ce80f7032a0f0411387a312960abc37481350882117c2b5814b0333010c15a80450f061c5c01580690c620734080872b0f622c14a7788f311e904d604e809707423f1405f904b0a16124c009872906ed031e04e80970742031c21a86e9139a15d2063c06f013a025c1d08fc5064e34cc05f805700561bc4a818235075e011409a85af009e06640908ba71da21cbc02184930f060ad481c863905d615a40d081bf0f920c4c3b9876f053a031a0ccc0bf00ae027404b83a1026a16bc4a58d330de208d47e283af2a061c5c03486311fce06643d181a1039e3a5c62341998ad2066482581cd0a16040209acd33013a025c1d086f1046a0114a81806f1f8a0c9c05f8717140a15c425684411dd2066402182b50f0604d40a580690c620734080872b0f624b2447a414b8086011438b8ba71da2563c3bb86a506fa06f44ba41359f8a0c9c0218045017e025c38b805702064e8c09a809302962e9c1be8975037a1a947468d06837b245c1be897712f23b4c6cb815f24221bdc745971282bf2acc9818a9882971c5c0a5877d02be014436a95d4829701a40218783073a23fc41a40bf812e015c29e814b017e0e8429e85a9140a01c422f843508661f9ca8185a30b3e150c17f81250a1a18da05fc53d074214f4699814b037a01d417680bf012e3f1422d84bb064e412c24295031f3a2d142448013024a2e342cc82ac817f02fc7e284bb288d06f60a5853d1a6616a404e82a9037a15bc74481c305070cd421a86da837b027429e85a90296078c1ef82a900e606f49378335163e17ea0dec09d0a7a16a40a581e307be0aa40398d33076206f42fd41e385520ef41e083350db62c7c21c8282829714f469985a9012e027402b802b052a1b94371946f20a2332c1d083c1029201d458790670086052c0f1904b0ae612240689171114601a48d5955e83c716a429e84330b3e17347f0414b8b5214f42b78e89086645c42d1859f0296166471e414980de27343f54097813a015cb19817b02920aa41648335012e16a40f1829500ea281422f84330fce03dc7f68ee92bf50a5627482aa83c71bac57d84bb140a01d204bc14905920eec1d78335064e0274b198235055e0aa40bd8057012e1bac57d8b39097610e4260809b00ea040450285af12961ff402182b503c618c40e68199032a15d20f1c04500861e0c027805700561f1c3b9876f06260a7434d80c7817a58ac298875d1dcd025e0a482c907760cd404e9633046a0abc0bd8057052a04040638433012e42d43c88b0f0c6215d418b81951296073204bc2c9066a031c2198149055e0a5408083bb064e0274b198235055205ec02b82d10aea15bc2d7849312962d140f181cd00e218c43e3807b012e1c52168c2c9066a031c2198149055e0a5408083bb064e0274b198235055205ec02b84e905a201d42d781990926252c0e686310f8e01ecb7480978ede025a063c1490dce0b2419a90390c72031cafd43778c620732063c2c9066a05243739039055218e422d807508820abc14a81010dea0eec193809d2c6608d4022817b00ae00ac85a94bb0f2240cc03486310f0a0c5c4a5804f039a06542b887730ede031ca9b888b0462514c4c1891719c2197474587572b5d0c5e2d78f40852b0a5437a82c9066a0524154809d2c6605ec02b802b062e10cc28485750f9a3ba40348043056a2d7218bc1490dce0b2419a809d2c6608d481c863908b60c5c3c495fa862f010c85a894e852b052437382c907760cd4193809d2c6608d402282af055205ec02b80d106ee42d4a5d87910e0e2c3c3868313206618c4034809b01ee554c3c2802b08da10cc243804f0ade59e4a29877313060a5467082311ee60c5a1bbc1490dce1bd41648335064e0274b19823502f6015c015804313f23f4c82587cd090e01a46178de3229a557a18bca73156a2acc52f8d61172d0b46986856e85930274b199050846b0abc1548c8528d64e9c0098505250239441dd943082930274b198149037a55f419a41bd9f8a05e41e24149813a58cc0a481bd03873f1405f83c4837b06f40a4809d2c6605ec19383350de610d42b785af168a45c4ac041bd813a27340e186ed161e17ea0a4c1bd0292070e27484db0ddd052604e81bd139a05220dec09d2c6605ec2ba8f672c61052604e963302f60e8493d89f90bf615d204ec09d02920edc8284149813a0ee4699853f076e3f14b8b80712e0a070c02b817f1fea162424d812105a102761f480570056027402282c9029234cc15891d10a7a053c0de8f99270634bc86a90b109b21c5ca9783ad00d21e147f387370f762d944c18985110a3b4c18b8235046e357c1b8ca6f2822295a18bcd330a7a007479841bd8292474459886f5078e34cc29e82b1003a)) (q (ReplayFast.packedGroup 6 0x15c015809701fe02f4880801116622c3c0498761199a1c1c019819313c2113ca66852707861b9404e8b35166e17fc018823105ee13b41f4817d0dea0114055806b026a052e5538ab32a4a2a6209ac755026a29c44d18a7314ae090c1878fe5169633ec7e0871d110e24545ef8d65022a0a4c6148ff7089601b209acceb133e297452f8b03122a33ea035c06b020100c65548ab514f200c45a48a4e80d7191c0358917108e436c7458b9106360c847d78a5712ce31ea035c647113e23e4483893b0b8216f4035831b14e2268c5398a571cbe34e410795c7084606ba035c647108a48044898423099a2e440358faf04ee295a080caa72dd626ec5598a77158e298c5a58a37145e33ec444890717be235c0d2409d93c2015c09a4093961e02f488081930e0e2cc402b875f02021b941e082fd0292052c0a680930a1a142c04e414d8dc60cd404b818f0e6d052e04b89e1008a040458780bd2202064c59886e50782052403483e90dc60cd43838fe7029e0dd4236808c82931cbc17b4101863202f404b80ff13c2015c080814902421f1c59b83b514220bda0a4c101066a015c0088b31012e02f48808033161e064c0a4870701fe278435184390de60abc1da90b50269040619a805700222cc404b80bd220200cc5878193029252ac080414985e2534c1e04101812e02f488080330e0e03fc02b93ab0dba1ddc2d6839e817b004438380ff012e278402b87cf02021d7c19a8149017a025409a846b09090526080833506321d7c04b89e1008a1f3c034878500ae00ac587817d0e0e2cc437a80ff0e2e1b8c372814d201605ac0c795910296027430d846d0f62260c4c089851312377446d8ed30fde05248f68aa6831f12240a7416b80ae025c4f087cf02020cd43718717008a01a43c287071fce02844c18ce1029e11b47b98374829f11ac31c414d86321d7c049850d0a161cac04e812082031f3c598805702021b94bd7410180221d8466687cf0e0e03fc04b89e100ae02f404a8134817b1e54587817d0e0e2cc437a8011012e02f41578101034605ac0a7833507420efc061814c829f1f3c07f89e100ae04d466687610632052c24480be829701140348605008a1e140159453130626044c28989122e221446d8ed30fde05244d78a71154e2aa431486a71d4e1c644fb8744829321e448b80450f0a14ac42396c51d6601143c2864f06060fbc33b8de50b824454059867b067104d6034804500563f9c09a812106365bac5388a7326ba29e209ac02b017e11b41ba83ef0119048602280690f0a279c01540bd812e278402287cf00d21e1402b802b1662004407f8ff520161bcc255843d08721d8405e83c102c255547408fe70b8e031e46d898119c902f618c89e1008a01a43c28057005602f40488c4b13ce02fe99d869a817b0c6402280690f0a00ac46286a313ce02762cf85a70b5a148a008c09713c2015c00e82b100222cc45878f4723a2064c0b591010f9e05fc2e54011812e278415880450d561e743e780690c0a025c4f0804505621aac3ce87cf00d21e149c184ab1a6642c4697854f0a4e03fcbbc898111b6171c0b08e1d21aa1cdc00893b10b49025e02b809d012e1c5c05f80bd0a4e14fc0ff817b1e8e38740c88161018e04845878069234a4e0c3c28c3f095645f44c040c7813a02f40bd853f018e02fc02182b5017a14fc0ff8783013a05ec70e8f4702c20f1c2798527012e1c5c02b81350f9201a462389811832236c14081a70b8d04d604e80bd02f63d1c05f8043056a14fc0ff87831c3a05841e38527026a1bd43c6896f114e170209ac09d017a05ec7a383d9017e010c15a853f03fe1e0c70e81910032024c0b0814f0a821d7c293805727060d4c25585c711f2236c6708905026a16bc2b187730ede1234575835928da1a7c80997a0826b027405e817b1c3a058429f81ff0f06149c05f82b5270612ac2e388d912f223e46708f47032200640498cff029e0d4c02b857701f24f8c0ef40c79c3a3d1c0c8823a817b0e84063809d1f8a0eec05e86f1086a04d44e6916c826b031c7e283bb017a1bc421a84bb095634cc0de832702c20b9402280bf012e1c5c2fd812100d23f9c3c285c325f61ec205ec09d018e3f141dd80bd139a2c3c27486f5017e025c38b8043056a17ec7268274817b3f1419380c7017a15d42b7818f293902f637a80c71f8a0c9c699845b08be10ccb278135161e01d416780bd0ae203440a48327018e058405f80570056010c15a87d1003e03143c18f5312de229c2e088271b9905267e28327168a010c05f80970e2e027402b8777255e1b74395872d0202321415a8148817b3f141938043018e34cc05f80970e2e027402b85af056a02f40a48c8528122d5a0a4c043008a006c0e28f530f9225bc0348bd1188d02f6027804300561dcc3b7829d0fa258ac6839537003e03143c180bd26a23d4c5a08a65119225d209ac0970dc61bd406383bb017e1c5c04e8057005649cc0a4816b008a16bc76880691fce1e143d88983130a338476981df164223ba063c097013a0e847e28327018e1b941e082d500c62cc409a845b08be1c5209ac5750ade066ca4e40c7813a0e847e28d33018e052c0cc85730aea04d42d78194826b04d4a5d419988b60a0c03a4195837a01140218783017e0ad402b894b1f8a0c9c04b8717013a15a42fd8fe11672) (q (ReplayFast.packedGroup 6 0x1a40bc85d3170901a6000801f00ae0cd456a806900e2067c0ce94cd2c4247440b680130936309cadd95212c5101a6b86800100ae0cd43a98ad51f0601a42618c270bca2ae42ff8dc914a601dc06781031b5101de076804280d3015c00982af165a4cba02bc0570002007c56a952127d9015e262805717fa189cab082af0d26540c379806302fe0f0202bc17300ae019e0bb81730a96131402096012a0601d425a801280af000400f84c515b21d4456a8acb2b0a1d944aa895b122a2d9c02b898d0882139432e80750dea1b6a02bc46d09122544568404380022ab42038ad4806b535c272929306f500c60008084805f41c44fb402b803e031200ac1db1ce1004618d8b7e800300040218015012e2784008803100ce00ac5548ccb0e52160c6668d2f170a0a948ef93e6805700ac1e38067064e025c0008043002a00c44f0804500ae19e40178aa7027e080c1aa952307363b12015c0010086005404b806700ae00c403b802f154e2aa401589e1008a1e0c3c789771da625d46ee86f71fe2245c745813f0d4e266c4d7806906420c8c03d83ed06c2203c6568421006901ee3c7897b0fde4f5487881d503b611244f54077812e2784022800100861e0c00a878f12f61fbc03380110062015c17a807b0e5256b45b0858300a216b41cd87c123be01da034c09713c2011400080430f0600543c789791b2e25dc76989751bba221403380310af226bc02b802b0cf218a40178069154e191c37b86a7108e3fc429b8539101e276c41288b9195a0db423f8e9d0231019e04b80010086005400880310af226bc4f080450f06015c0158a710636339c1e6882712ea25dc4b7897912f6059c4428ddd1da6229c6cb87ef00ce2aa4314806900d60fa404685ff0c061f3440789eb0e2e213445c8c651352024c04e87570a6e19fc4ed8f490d221ac4215409d908e17140f5842f0fbd024e442831b0f06001429c80ad108e35c4323867b048650fc10b408d811a14e44bf408d8126023469881dd0a3e146405b408d811a039a049c1db0302190420e85c10a321cfc3a187570a6e276c344408d90321744405406b94e22dd46e980b11ae6039c8d1811880d351841f693d480cf080c03d87291f5e463c55340318002010c00a8097135e2784022878300ae00ac74082b5154600c4538831b19ce0f34413897512de059c4428847114e4d9c0f585c10b7a02bc6fe89a88063025c4f080450002010c3c18031078e1e3c4bc8d97002a00ce08f8aa28063025c0008043002a278474082b500ae00ac5518dbb148e0e6ca658327002201143c18b1906ae03440758ccb087610dc21e803112ea25bc45385c102c20efca668149017e4912018c0110002010c04b89e10bea01147a986f50db61bac03a872f015213aa008c0010086005404b89af13c201143c18057005601a4b4593ef19ca260c4c08ce11832236c3c78ce7078e0f3c1e88a71064e004474094cb154617042de885502c2133c52383bf299a1ffc1cd840918b234541ab81a301d6059420f8113096213dc2c540118002010c00a809713c201143c18057005601a4b458ce5130230644c38d97008600543c18ce714e21f447058a471d3a2a4a000c09713c20114018809300d21e1402b8011199a0004035809d01661e8c01980a113060e84046899700cd02364f080ff110a0114034878500ae00ac3b18d57008a02346af852b2ade5992059c0310022333400083a127ee12ec61540a1999a514c3d889970e2e0e8413394aa813b01ac04b89e1008a00c404980690f0a000407f91010f3e00cc1e3809d0f621c5c1fc409d93c2015c015876313121fbc02283ef082a0c3c52b96590119024e3e7964b029216643e4406b8ec617fc0358093010d01ae04b89e10c0a0112033c2670912042c3b792b6806302f404b89e11d02000407f804500ae00c401991010f9e01a43c2806b01421c5c03386ea80d72784740804500ae00ac3b189871b2e023485b40678f0a00ac25580c70b7900c605e800101fe025c4f08057005601ac03387cf006241845d3406780ce02f404b89e11d02011402b802b0ec601a4046c7850636339433b8e9f1bca260c4c0827d03de21e446d85c10b7a02cc0d6842f0fbe20ec4d4828702c9019e05e809713c23a0400080ff008a015c0158a7114e6295c04e87cf00d24f643c295e5011a2e846e58981130e019c089842111b6365c68f409d81fe025c4f080450f3e0fe4a0c8a6e80d702f404b89e1000203fc022805700d629c40fe8a7280d700ac18d809d0f9e1e7c82c83c7099201aa05ec09713c217fc7f38093966e1f3c0a487c880d700ac18d8e81013a1f3c6db806b154e024c52e409d8cf20482035c02b063619e474080451b6e08c4090802b063601ac4dd8ab314c6567c12190f512da036c1f483ed07d6386446f847d142e0a4c8e5406b8056191c035831b0126297cba390f51686220c44e88eb127218a49b38b9f10162c944928e1a8127191c5b58fc280d700a401396568003025c05e910100661c1c07f801116622c3c02b819313c2024c22794cd0ec2149c66683c30dca027459a823105ee13b459b85ff07d205f437a8045005600c40a6841f0002040403586470646211c421920111f25a442e085bd02c6133478240018eaa052c09a8001029e29cc52b811304863f020a7cceb14ba297c6868cfa829b) (ReplayFast.packedGroup 6 0x1dc00b91c500821ca4022878315a22b543578ed108061c5c3a88089979a523400b80450f064714020872915a2166455c847b011102860008017238a010476884030392523203bc017008a1e0c547832d00ed02760008017238a010402287830e522b4456a86af0ca61c5c236932116ce256c04bc0012d8d024e1a08a7c811b266c70f40898002005c022878315724714020872915a22b543578717138e1d4c3a885ff1ac63b94a7c895308fa277c6c94077802e01143c191c500821ca45688ed108062a3c03b8001002e47140228783151e0f1c020872915a22b543578ed103461c5c4e391610ea61d44091812f14a62ae404494f912aa256c4a9895f122a2d9c66e87ef17465d0c4058083044a21644dc9027049a075c492945c80af005c8e280411da2100c39883bf038251f400b80450f064714020872915a24ae402b407780021c5c44c8ad480af000400b80450f06194c8e280410e522b4456a86af0e2e2ec499040418002010400b91c500ae1bb415785910faa41b2034c6ed02de1baa020c017238a1f34000801700ae1bac37682af238a100c00984b7098220cc022878328f62a3c56a850309da0ed41f4804102de12ac0348acb138e1d543a9875100ee2ae4044895512a62c541b4836b16a208dc081811514a64a3c0748ad1019e18a457982490d8605ec218844b1a59022600080450f061e8203bc755199a169c0818e8e80d3000402b8041002e01143c18ad5238a1bb437582af00ee51ec5478069199a2d843e68ccb00260fa453e85030112169a034c001002e010402b86eb008a1e0c55c8069086a0cd42208ad50ec205ec5fd8d2c80d3000400b80570dd61bb415791c500d2100c009850309da0ed41f480450f062ae403b947b151e01042558ad5138e1d543a987510cde1a943b094eb02f62b44696876512aa254c58a8af3153e4ae4baf408581d2033a034c01700d101de00b80570dda0abc37591c50a0a1644319840300cd015e0008017238a01143c18077057a015a03dd49529d501de0008ad50d8e2a7a02bc017008a1e0c55c91c500ae04c403b80412d860004022878315aa1d9c4a98cdd2a5253aa02bc017238a015c03bc3ff00cd015e00b80450f061bd4547805700d34714033c0012595018e00095c080af000400b80450f062b54ac28acb238a45843aa875107d21004201801309da1d9c8f3804312b6254c0f38ed3162a4c2c1b580631572045402b808319622164995824e80c7000415e91c480af000456a89c7153e1aa43aa876b12aa254c48a8b15275a111457940438eaa4552020c2b11a5e01048e88b2d2aae005c00e82b11fea2e148e296330082474402287831a5e13749498a7d078e140c20083e9032e2a3c09894ed251e29a411b97348083000400b80450f0647140cb8a8f15aa58cc5c2801d05623fd4281840107d234bc3aa8041026253b49478a69046e2c5c4f24041802e555cb8b4017803e010c0bb8017066a05e415880410de63a646978b2b0986175420440418002007c03d8043002e05e419a817702e601dc02b80412706176c0344057808601dc00f817700ce005c0bc833502e616e402b958500c601a437a86e30bba528c28690532dfa2b44101967280d358f49bd8075002644a47eb4063803e010c033801702f20ac42ed8b5b00c5019e00080870f022b52031c5b900ae010c0bb801702f20cd43a886bb00c61e043b2895b1af62d9c10182e11fae08dc4618ca7097e2b42031c5b900ae007c02181770d76151429f8717002e05e419a875113962b645578abb0eca4caca7b895512b6254c34c8203122a30647698b152bba11c495f8ffd287e13b425f83472b11005e000801f010a00042dc804300ce015c2a584c5003a05dc3a8878115aa01dc5ab87a50dea5614031895512b624545b3865d088210fc7e9846d002e25441578f1915a1018e000804300ce2b54ac2876480af2b2c3c083648087000400f804300f6015a021c3350086018c1df83c323a20aa47c18b590126023403440939f06072c0e385e52646033a046c001003e01ea031c001003e018c03dc7810109018e0008ad500860cd43a9806325260f6c25e8f9d143e39445568f830bca01a46d381c923ed018e021833500c61a4c03d8f83011a033c0cd8bdb23e60eac1fe8258811b010c03d8693007e004c034825e80f72e1470e84c30ba9018e0008a7d15aa0f1c021801f066a223c547807b011a287c0cf966b003e3874158953318d6018c2ef408d80022b5419a8f83019e02260818e9080f7066c5ed91f31b1d010e19a87550ea6010c25e84c30dd21b8c1e283c321aa0fa49c4881b078e4a4c0098c8507fa018c2ef819f04f2119c03d80cf01a202243c08a7d247a2ab2044c01f010e022453f8acd0d762dba03dc01f2bc601ec00082370eaa2b5456c8a8f180e4bca031c001003e1d547c1807b15aa29f40318a8e80f71d543c08137010e29fc031c76912a6300c58a8b288087010c2f285e11f060ac4378806323a1010e000801f066a01ec38b87530bfe14346888f831ca24e9c40d83c5077e0abc1e395611c2e5cec06780d100861e046d38aae80f70aa41e182d50de1015e262854b00ae178a03bc07700ae05e203bc0010ba6007c0bb817315b22b5419982b10de213a4031804100ea5884565958505a6578c11b88c5097e0c44568406980ae)))) (q (q (ReplayFast.packedGroup 6 0x101c17544198a4204944d1874d081217fc7608a710e16005432244098a42190c83d801485d70fe40158a6f14f208c4092876d12a633743818a7312ba365c38b82eb0cea087466692530b3d0fe60158a6f14f208c4092876d12a633743818a7312b6336c769852114ae0fe41b894e308821c5c37a849f08da0bae57d86eb2aa2136468582eb0ec1101e37a8f5302610fe652b812504621f7493186f50e2e1bb451989732156052a1f3c9530c9a33745ca89c487bf08dc0f243c38a564a6c35043c18e8e134c3a643bb8d82486217cc23d05f233d21dbc37d07390c4649d8c4c815f1d5c05741a58c02069202ec60b0621016e02e805a805b005c0164003863a000a073c75b01cd0ec623b8d16875f1b1c48e407380e63322169c01705a501a66978068856b1ccc15a4295999e0a52037c06f2c010e9e2dc85fa874b16e42fb40198b72006200dc5b900350e8e2dc854e873f16e426340458bc601121cec5dd00890e6e2ef804482f305e402243958bce01121c9c5eb00890e3e2f7804482e705cc022417782ee01121c2c5ed00890dfe313804486fb130c02243778c4601121bac4c500890db625e804486cb3e0c02243618a8a01121acc53f00890d1e3c480171efd0ce63c480170f1d0cce3c480171cc90cae3c4801719cd02be3ac80ae862f1a9c6da43118e322d7a139c6470cf9016e02d82728047008c5a9402d905a0532001c0030059039e3aa80e6817b02f40a643058f0a1762181c0270cd50bf69458d4485ef1ae48b742eda95a04aa175c75f20790b96196859685ab274c0a642d38c4a04aa168d63502990216666808481d303a40b5401f803e14ca167c6cd21890b3635888e08593524c20c42bd8d5259ca15ac09509fd0ab60128874855705ec7e642a5871a164a14ec7852a550a56bbd94ec85271acc70442918f0a23fa145c02918f50a1e0138c30850701cc612428180522dc213ec33308e109e619696e684a7024412941ff872207fa0b7c2b102dd09d667b816a84db4f5c09b425f865605ea12cd147029d08ee684812a847356140a6423595be04aa118cae10249089e3cd801683ff049c4888ccd04ba51cc1c380f3091252ac40d85a683fb179402241eb823e08e40a441e58d5e1a220efc017191a0532042d6950109000600081e483af000472141cd80023d120e5c00122c5014e00080528393000448c41c3800213ba0e0c0012b2906fe000948c837b0004b1741b180023c3a0d7c0012be106b60008490834f0004aae419b800238420ccc0011fb106560009404831f00042d8417f80020e920bac001074d05b60008a6682d700044e1416780021f4a0b1c0010745053e0008a8c829b000456a414b80021f520a4c001153904fe00085b4826f000455b4135800216da095c001155504960008a7a82470004528412180021b7a08fc001159d047600086d882170004564410580021b82080c00115b903fe294878f1c6e25d44b781dd03aa3c446708bd1189e155c2c2913919ca2c6c5cc40e9805226ec4df89af13661aa4a2540e78b7a17140d88f62818f0f440ed8e36818b3fac29880b5225a21bc46c85c0817f09b434d40bd95722a7c31a88d712ba530456540b38b221f047af4035806a48da057c6490c962ee2050c4770f7901065b08d2f055e004c66685910081024e000801f018a2adc2988e43002e16f2020c4c10a065a542d3403f886e19d200bc0010ea2005c02291c50f062b5402087171da21ca42018ad10d5e00fc19680a1071208dc3448b672d710226091874880ef0a2c148827a80af0cb400e8403121a3684a6184370cea08a48f7827b06a2165a01fc001002e01143c1803f238a0104394805715962b4456a86af0ea601dc220845f181a34b203bc00100ee022400b80450f062b5401f91c500821ca456886af0126027676884030e621c5c3a8876712b62d9c343846d087e51f437481c10781024e0008017008a1e0c56a8041238a1ca456886af0ed6000400b80450f062b548e280410e522b4435787170ea2256c5b392b90d0d0226000803f003a005c0228783238a01043948ad115aa1abc38b8751199a022203bc001002e01143c18a8f007e00748e280410e52015c565813115a22b543578717138e1d541e38077199a10dc33a8ab904061dac0dc895514d2320c114809280ef01dc0008017008a1e0c53e83c7238a0104398803f003a1ca41378a8f15a22b543578ed10e2e1d441668c3713822f34534820308da4ae4ad8812528f9022695c8bcc80ef000401f8017008a1e0c02091c500ae2b2c3948ad115aa1abc38b87512526117425d918b179900fe00b80450f06471402087291da2100c02b8acb02621cc419a80771c3a00fc04e8a8f011233346658bdb019d027619a8389070609a414682890ce102260008017008a1e0c55c91c500823b4420180771c3a02ac3948ad115aa1abc0d18717138e2ec43a886890d0e3d241258a16807f005c8e280411da2100c03b8e1d023a04ac01f894a80ef005c19a91c500823b440e081750002005c8e280410e5e01143c187291da2100c02b8acb02624e0c67f8f47078e2b4456a86af0cea080c0fa822307124b0202bc001002e01143c191c500821ca45688ad50d5e3b4420187170ea201dc02b832d01122a3a02bc017238a010476884031e8e02bc04e8056815f0cd408240778002) (ReplayFast.packedGroup 6 0x3ec12a803d027e31e404a403d84aa00ac8b587a303821bd49e980bf246e1db44a98cdd00e606b4293817b1a161e5c11081f50406041401e815b0c020af4b0294e3153501ce8b587a30dea070405f8255246e1db44aa891512a63374015844100e6056c9d68a9b156a18046fd415b95322acc3818ac680e745ac039413f827e056a05fc3dd017d024619282c901220fe205fc0bf1f960c942b38fc5039a097c3b041cd8f464ed46f880fb0399056e0e68571086e37c205fd3d30ace059c0ad81e11dd217c43ca8fbf02da00ac0a48105054604dc763893d023e1c5c05f8ba68547535c2d591c908ca10cc15182fe83c30f740f0422f974e1ca405f41e181f23fb40eb814f0382052401580f91fda04dc298810b064e01cc1bd811f02da191c76c415b82b6068612f8cca82b74f4c0b3809587ba0c9c65c84f9276a1c3c386815b03c203ec0bf81a12aca086c0bd87eb069e04fa039c4fb01f20c9c04a837b00e651b40829041045d13f6ac6810489f714f4a6e425582ce4f4a099c3250ec214f40bd822104aa04ca279c6470e362efa0dbc1b7289913c6131813289df19bc33a86a5040618ba274c60713d5102e1f5840a89cf257c3f78dd30b39137666e8b150c022f0a26dd7f50b3d135e24d814c89a704ac5538daf1af5010637680410dd5132e1b695d4898f0abc39886ec898b3d24261864d0fbd130e7a486890d0e092c66f421d843a095c17044bf800a0592078c72101e104a60948f7b01e21ec2248c72b092112f607686ea857711b4b6640ed86da01d2067c0ed019d0a1e32e86650c960aec14344b3822a044c02944b1826e075c935864281af05ac405805301ae1ffa257c14d0292075cbce44ad8c8e1c64822449b8a563482249c735199d12461be86ea891b05cc1cd448386da0e72240c017029a3204568447f82f20e6a23ccccd026d0e9e1c68d4c810b535c22f94b10a7a16aca6b93a909ca0e9cab38193044602121adc35706b608a40bf44759c2a56e484242a5871a4ccc1524471a1a21e7c1c293f688d7117c33744678a7a41f21e6c3c7079a1e8c0a6445986b2380a227ca551b4511260bc80ce888b05e4022443d86c21d8221dc75b0eaa1814a8487b088630f749cf8c452e1e0d5c1ad838b13910dfe0e581031df10dde1bf8377002504be09781ca880f076c0ea89d8812b0f7419390fc8123024404a83250e62166c3b043f998f237a419283f91da21efc9a6812f07060e2c153887287f31644a3d42c5858a1ccca4984fa85ab0b5452943d7826a1bd43948e7307fe01a4622814a826b04d453741e989e214c424088b7117a23344148117225a40c42df4135824a005433c89a300561e9c36385210eda25544ae895f17be365c3f7813502961e240f485ff0c0e180c7f98f4f07d200dc37a93c507ae29c45a6870b0c8a076c49743d7802a435429e8f3b253100de363876d12b63b4c9338037077b0c1c65841e99bf6049209ac1250d8e1db44ae8d97002a0bd47f98dea802b10ec203875b06321d5409a8a77024a2bc44af87ef12b63b4c4aa88db17be24541fc878914f21aa4b6289a3005600540f491e72d2219743a784410a221344139841b083a34ec1f483c711223e1c1de83bf02fa062403a816f161e3c0427585f114e109ce26881d50c7627ac50585bc83d3005409a8a77024a2bc44af87ef12b62d9c1fc878914f21aa4b6289a30df21bec0f481db1002201c44981d503b627ac1eb974283d304d453b86fb0df21bd42038319024a2bc44af87ef12aa2f7c1fc87891346106c20e83e9078e22447c381890f463c047748a70802b101c09a8a77024a2bc44ad8b6712aa245453c86a92d8a268c015830d060e0c3c0f486f90e7a1d0400a94f9195e07b4218880f2076213419189db084209ca218c13514ee0494578895d1b2e00ac303864283d30c3c183830d024a2bc44ae8d9723ce07a410a88491162202a20cc187083110262908c410812581c0ea8430880f04d453b812515e225746cb895319ba2c544ad8cdb1da625545ef8a790d52268c0158a6f05d62d3438185210e2e1c6c5388a73080e040c09c843d14da17fc50e84092c0e1062203c13514ee0494578895319ba00ac53c8a6f0e0629cc4aa8bdf169a29c468589a30d52256c66d8ed312ba365c175871d0e361484203846d1ff6129c22285ff0b4216ac94c44458a423104204960703aa359c37d805485b720fc45782db1c4a4eb221ec125026a29dc5788953162a1f34a3d83e906d629b206ccaf112ba365c4ad8b670d5200ec606844b116211fc21a88bd116a03643f289252d2110ee09a8a77024a2bc44ae8d970ba200aa21ac47f116e22f44f782470fc910c64058419924a359a203c5a7182617fc82643f9826a29dc53e833302490b0e6668559261e3d1a0b8c52b287504d6092823114f2268c0158a6f0eda25544ad895312ba30647698cdb19ba365c3818a7305860bac38b840724a61bb43758171008204d2175c52124c61d3418382eb08ea1024303880f0fee191400a81dd23765902175c5210572498c25382eb093d0b0e118812514de1db44ae8d9712b6336c769852107f209c420c84a7093e0b0c15c82eba3763e9a161c02b024a08c43b689551832101c38b82c305d510660158a6f14f208c4092876d12a633743818a7312ba365c4ad8ed312aa306423684750832)) (q (ReplayFast.packedGroup 6 0x1ea137c32707ba238c6658a19199a0ac4bd7425ba962500c7ff42559042202c1f58116846709c4090422f9016078e59289250e8d07864058925175107662958ff6836f2b1c8b986a304ba04120c5cb0f097902a61fd8e9880f73ffc88682631e4a0e040938174807b0d9423f4011836e0044232803d0e0e01ec0ec853d0742117c2358485024202a40c58ef122d612ec9fb41d9823e052401581cf9d8e04da03dc4c70e5203cc5b08d2f0a7a01cc03d40f38e521bb45d3822f24161b4c947897305e2597c07990b2836f0044799803d08ca04d40158707036e1ca476887bf039e149c3af817b1a164ff427c82b10de238743b4860104060f1c255816112aa300c8be41b78e0e34bc8af817b1dd206da0e7c135036e062c090920e836f1c1c3d183c727ee11842ba80d109dd062e383802b1dd217c4154806f218642c422f839e82c73ac41a44155863a24da08ec1231d3a052208ac2fd13d5022e4f787d901164c7a040c64705d61c7429082d709e606ea02cc52103ba01640f0808080e70b24a4982c501e61f34244947f0b4d0046008817b0a7a11940158115026e0524763811f0e5224d40394115802205ec29e846503821d7c293802b1a161d9c4a98cdd0c6a11b4039815b0ece254c66e802b2722218c08186350c022c542a88dfb153603dca7c8237178623b45404073a51e1ca412b804f820a1a6a008c465002252ec6998115009e16ac7d18073023a331c219862d1c5d04762d584250b3e166457d40dd93362da431440738b5652ec7d18d3308ce0aac5028ee90f32121498781e2809f11940088115023a01cc6998149038200f409a804f0246380c0b180dd08de246a06ec14f0216047c06e86f51d3a241c57c815502da090ca284155aece4dbc119829904de0bec3fe40dd823e191c6fb865f2e1205b2040c1d90c862004274407380e611940e0876712ba365c00880812e2901ce008846500e602062d58579297634cc7d180811dd217cc3cc82a903c609549878485055501ce7018465038200f43b38955122a055466a895f0fde25746cb895b16ce320c0088579026a00ac0db8a81148a2a6c8d981dd2c3e191c4cd80fd0c0e180c05b8073079603742dd818a836f07043b38955122a33544ae8d97069614843b38955190624548d9895d1b2e256c5b381b70c8e13cc4cd82d70377101c32241b78ece25746cb8e9d149d05562328011022b528400884650ec21ca419a8b610912379ca55810504b6164417f85ab12b1044e6d1812281fb18fc31e85d10a3e101a07bc76912a633742c0847b12be1fbc4ae8d9712aa245416d81b703aa326204dc95f0fde25746cb89250df235246e981db079636c488c40738d761da44ad8b6712aa0c6c8408afd0a7210d4039408d87962492008c465007a04d401587a70aa207040088149021604dc0eb85210a623b1c08f96c3011a1d443b08e03066a053c20f809b0c8612c45be89071212243c0898115122e21e46708ed30fde0b5c2c0805908e6014c65882b90005026e394915f1dd2380c0a78761066a34cc09b81cf03ba048c7a0809b241610cc37584990ae9026e394928f032a1a6c11b8267051e3f0408181550ad603dc430843e811b075c701802b026e14c4085816b029e0c6c04689071212243c4428ce1108e493476987ef26ce3fac2c091b7022611cc50387d900a6102c7b08418811b4c0c01540118136140c04d803d08ca07043b38955190606ec3aa8baf026a141c3b3895519064bf44ae8d9712a6337458a895b16ce245401585510c6a4e44285846d020637ec0088a9b08f60234540832d07fe0e246eb83831c4e08dc134854707220b6c30b8a44811b4d9c08982db011900460158e03251e0e845408237083e36e49b38113246a00441f5840d01f9026e01e846503821d9c4aa8c8303761d545d7802b0ea225746cb895b19b63b4c48a81350bfe1804303860302be2a5497e85210c8a076c04d8ab505d620fc40082d78df2356204dc03d0f4e19e4b6187610e523d3c01b8d3322be026c1d483b50dea0c4c16b41bb8a0206ec281cdfb153106ee01e846503821d9c4aa8501122a04d40dd8cd51c061d9c4ae8d9712a62c544ad8b6712aa320c48a8503152a2a1455a907b188246cc18d84f30c52101a281c76712a6337401585312bbe0c6c57e86472de506ee70184652d8600f40e08501026a141c28182750ece25746cb895319ba2c544aa8c83005614c431a9391036e4924236850b0ec20e84699928f0632107c13392fd11e206ec08983eb015e27bc28989ea8a17076c63f45038ece254c66e8b150a06141e6fd8a948a0700ac31a846d251e34cc11b8267246a06ea280c03d08ca07043b3895d1b2e256c66d8ed312aa320c48a895f026a00ac2ff86010c0e180c4d98a95156646cc2808d61156a0bac38b883f0e3a51ec435880f26c60a8418d908111e214e451589db04162042280c5ff0382380c9b1963b0ece254c58a9235046e3d3c1d0928f090e4c3a27fc4290b7913ee0b983be897312ec375446582ce52ea1fcc4d927ed0a8e30a87852ef205ea12fc5752392011212ad1c90de104ce1c5813283c314543018642807b0f7401e4095864e02520e6cbc70cc9068625c8fba827f276c1b440bf8a621e14605861507d2510c2e0409589f23b448af403d834200f2039c9db179500f69da916b0f46) (q (ReplayFast.packedGroup 6 0x255448a8cd512a62f440b3914b22461c6456382db0f0a02a6880838f070a4fdc7c440a3800204040b3803100220034051914b1dd9028e113876512a625745e88d971876043a000c167006200440008eb5129a1a94369802f0e2e017e77682d6805f1c1c37686eb12e655448554027a2be062c1c7910080032fcc0188011025e0004017802704de07043b4895d18ea29dc776836100be0cb40518377055e1cb405440a382a60dfc526405f8ed2256c76989bb15120fbc8ee87b300be1d4c8dd8c0c804f00bc000812f02ce00c400886bb0eca3bb44aa895b12ba31b4006891519063b4c6cb90bd0146009c06a80df8f72439486583f307e2146411740d58c22183c2ff86bb0eca256c76990bd12be1fbc4ae8c7512aa2f7c48a8eed06c207841f887ad13d60b6c0a98a412236072c0818143028e035406f8055140e5d2cb2a41e18c22183c3d9875303c2184430785ff02a6290488d81cb0836040cb1b8b2481471aec3b2895d1b2e2554641891518da093c13a91dd0f7243948658a6d07e60fc405142758d761d944ad8ed3217a255402f87ad05b624fa02fc6110c1e17fc3b2895f0fde254c58a895b19b63b4c4aa8bdf1dda0d843d9875300be0786b6881e080bf29b473e81030576169a017c031000204bc0b3805f036e26ec559951f17ee263c3d887b9065a00343aa83e907e229dc3b48dab24f22554636810319060e2412e8d0714c600bc87241b782ce00c435d87651dda31b400681b70d761d944ad8ed3217a25545ef828512ba365c13a87b921960fcc1f8822e84eb1aec3b2895b1da642f44aa8bdf050a257c3f7895d1b2e18447f9813d85b604f43d681e1964a5d3a02fc0310ed225544ad895d12be31b45ef8ed31b2e1fbc02f8a892a3e477202fc16700621aec776800d00be06de30780bf8a32439202fd0bd050a017c8ee87b921962a141f983f103c1017e30893631fe60fbc1fd4001825e059c01880110e2e1c7c05f83490eca25744af8c751b2e1fbc08781b700be29dc47b89bb0e3e17fc30286110f5e0d8400081531499017e3b2895d1b2e255464189150e421c7c02f86fb0df21cec0dd80278052009401393a51345017e3b2895d1b2e255448a8c6d0e421c7c945828f219609d41f987ab10160b6c17f805f1d0629ba147c76512aa245494587a905b640446b241b78e3e1c5c1a4810f0eca254c66e8679051e4fe423681b6851f1d944aa8bdf050a25746cb87210e3e0bb414786fb06950a3e3b2895d1b2e25545ef828505da432c4a98cdd122a31b4390871f04ea0fcc3d5880b0fca0b6c17f88bd14e6017c294919306220c4c99242758eca257c3f7895d1b2e1c8438f87b5257e489c8788274821f1d944aa88db044e00347bc86050936486c3898304817f00c4390871f0e2e04bc0b3876912aa256c4a9895d12be02fc6418ed319b62c546cb87ef021e2a241f78cd7001a29dcb758d5f222a374c11b86a303822a642368521093e129c82f844d00a9043e641891500621c8438f871702ce1aec08789a7143229b416d91b30f521eac95f8275880e3262087c7210e3e0fbc66b800d021e1bec37c873d0836101c127c2751345043e1f786bb122a1c8438f867925161b5c127828f19ca432c3a88755257e489c32e836b21e20a2c203810f016e29ba147c7a905b629ba05fc0310e421c7c097816712aa254c4ae895f17be320c6cb87ef017e2a2455983ef19ae33a495e922f1b2200343aa9541222a29da05fc95517be0a144ae8d9700621c8438f80bf0df61be439d81ba850b30f44d940bf8d7625746cb895319ba255446d8c83122a31b4018871f0cf2059c008928b07522a141429363245e432c18880bf14da0a3c8d9875105fe197445a9006817f00341ee80be8753255448a86bb2516257c3f7895d1b2e254c58a87210e3e0fbc66b86d7001a0bb467290cb0ea21d54913865d06d643c414582ff021e202a176c7a905b63fca006d0c7071e0e140068f88825f059c0188011154e08ec1d48425150610b4776836105da1bd44cb849106ee004c0a9812e885b26bc55187650c16263c4aa895b12ba257c63687b10f7224546418ed31b2e1fbc872822707e242f428c8a7113d646cc09e8800884b26bc1f78bd30ece1ecc5de861112b6257c1138ed30fde29c485e83fb9ba602dc59284688753004411d8aa700620ea41fd8a83011e1c8438f89af12ba365c54995ed084a1bec37c81ba884b25746cb94e314ba07fc74e8a4687f7004401887210e3e26bc33c83ef0ece25544ad895312ba257c48a8ed3162a365c3f78a932bda417c40584190e7a1b5c127c7210e3e1484a718d6720be0c340788083109621644b1824f25e50ea6551876512ba365c7798a9286971be439d84070c850d263528ca91a0d0c4e2168b5485ff432c8c187fe85f7050416b42db8d76245464191b317be46bc7bc8e79258627ac4ff8a152da10b5e8688471071e308a0acc52b2da1051629587850ed21854720895512a6056446d8bd12d023c7c8d7814485931e1430c84f70b790b164f5880b100224942298e8a85570fc41839743030e0f04448429989aa3622126c36d09d506a60f6824c811b2bc44aa8c83122a202c0d4903b28ba023494b41458fca13fc0a2421f94ba3ebc10f428f8d761d944aa8915190646cc4a98bd117be3c7c0788d7d01c6036c17e407b865a) (ReplayFast.packedGroup 6 0xe9410d84b901d501a600f811f072e042c000802b002204ac29583dd064e550c1aa810101a2080c2ab8be9172100ce00f810b0292007c000802b002204ac47d8136803f00040158011006601a419287070ec202441d180e7021e47bc1ee801f05c9043eaa38229007e030a073c091064a1ca45d3947b07ba14147c7863281bf0e2c51840d992ba365c4a98cdd12aa236c5ef8ab5116203562aa85570c0218d49c88f13206a447424b81e8812b0c941c58fb480d30004019870701b2000401580d50a560044019870701660cdc1ee8327098e025427c954b1da2004c3b482230452369c3758069098212dc4aa895312ba02ac06884ab188a01d446d8b151b2e0d6c1f4817d0276039440c8c5901ce037c31f93570b7d037e3009363156a2d2c52f40d5800200cc38380d501b30f741618cca81ab004400080330e0e02cc5548ae712a6337401587a721ee2a8c30095a081671ca45d393350dda0bc494784392aa2096c90540338172000419b802b00220f7419384f91da200cc4dd8aa715121da4295895512b6254c4ae895f00762f7c5b38b151b2e1fbc2aa88b10ba2057c2bc964b016602fc3e68101158e0fa405880d901aa108421a8e9d02ba130a06cc759084e04fa06ac0b1179a1a340ae89db03ba5fbc2238b25083500ce0198001005614ac75f83dd064e13e476880d50af2592c05980bf24721f34080801307d21d9460684ed12aa256c4a9895d12be00a4229844b17be2d9c58a8d970fde155c06887f9040622c406f8a8b01b2191c15e8549022d037e19384ed2c9602cc0588a9b0c8e0af44ed86f50d1a0dbc161888081ab00cc000802b0a563afc19383dd0f4e1da44aa895b12a6257448a8bdf1da62d9c66e8d9703b22e742aa85571162112c06887f906ae080c06a810101be4d8c5428a8b0ba2432c89c86472caa2de206fc1010a5615542258b9d03b2337458a8ebf01be195c08781110ba21bec06c81179a922f32088ccdd0c6a3c4c26e873b29f1043e2958ebf156a174437d86010c6a55c417f40df820222c432f82bd0eb23584985850b0ba232c45d440d580020f7419384f91da200ac54a9529032900ce0008011150600cc008800104761d944ae8d97005617444af87ef12a62c544ad8b671da6255448a89af07ba0c9c27c8ed1066e592c05987cd07d202fc554899b0a9203f469c86071016212406a86f9124a06ec3a0818681ab134c36b8214817f0f7419384f91da2592c059923900261d8405f8b0f058500ce11d876512ba365c019802a817f0c9c1ee87611f5a33340fa88c123a102e6192800100220f741ff801f086102a65ef8b3d17be14ac2aa844b24921f8402dc52b17be016a051ccd7150501767f98ce514d9016e46d85571352486a022cbf31a25009e887901b016a045a006c23d024e08dcb2e85a6800300c40b38001004e047c00682d70f0a181464e8148801b0004013811f008a0044095816b0062042c080800d01521e1429587b1095a260c4c08985087602e448b8f111bba0c5c46d8ed3194e25442ad85bd217a016c0f682c9030210a44e7400d801a00c42ff860506c20174051838f0919028e9fb81671f1101761c28482801b0004013811f0216191c0808045002204ac0b58167006204dc0eb852926ba3b94006847b08fa049493c805d122e3a9c05189871312365c3f780bf07e60fc416240bf80ba338488785291e223fdc48b8ea71bba191c05f81d520be044420d8741160502fe59e8b788147263cba082c4804f011400081670062009c4a686d3029205b429094111282365c17d4027804e260c788800101aa042a022c1670e2e028c05f4027800202fc0b3803101be1ee41f481b1065a1ec43c280270e5a1cac00981771c3a0efc1e2836527ee1ba41c2804481bf00c430280a8817f000408580bf13063c4400080d5802204ac02f80a8817f00c40b38717004e02fc06a40278f0a009a06ac00100621c5c008812b19ca053c06a83e9065a037c116814881bf457c0c583e109f503563da80308153059c05440bf8c0a02a202fcb4d029100060b3800101461c5c4a686a500be00c2051c7070f3a2e940cf86ed0dd60b1c5bb8074800300040808167006200443c480a30ece25544ad895318da24545ef8c831da62f4466a80d5017e037c5638a77027a043c71f87b921ca5d043aa83f3025e14644f5808313ee41c4592830310b20f242e7410f8ece25545ef8c83027a257c3f7895b1da6183c30881430ea61d543d69115021e0c1c72f83c1125d043e08791bb0aa9050e308860f12aa2f7c641813d12be1fbc4a98bd112b63b4c3d9960b025e043a09ed6892da104be28f9118821f550459282b9079221f206fc789002200c400080a302ce040406a80bf0ece255448a8cd512ba365c4a98bd112b63b4c63690bd036e15e406f876712b63b4c85e8955122a33544af87ef12ba365c4a98bd10c1e184409e86110c1e1d9c4ad8ed3217a255448a8cd512be1fbc4ae8d9716ce29e4b6294f912a2016c15587e5037622f429097830856303205fceed0ece255448a8cd512be1fbc4ae8c7512a62f444ad8b671da6320c6368aa7155236bc538842d084a42f48d994f912a20d84541846d021e38fcba087b90eaa0fcc05f808c821f17fc30786110b4e040c0938a4703ba351c0a38b2517c2015206ac0110062000405181010ece))))) (q (q (q (ReplayFast.packedGroup 6 0x236c55986011892447414b88170b790166039801f0086000409a802b0ed225545ef81d902b22e74295895d1b2e256c5b38c83020200ec4588b4d21c21554225809125fa01643a885d116f22a6a048cbdf0a56155422581d902b22e7446d875502aa02a441d88cf0c060f8a039c011003e010c3b4895f0fde25746cb8c7512b62d9c66d8ed312aa320c48a800306be000409a802b0f4e26bc5538daf15521aa4039875b25fa020404d80911ba60f2c2e897430449026e458802a81230044000801f026a1e9c87b8c830eb64bf43548011000226bc00f80ad1002026a039c011154e010c55486a91b5e007c3b4895f0fde25746cb895b16ce000c1af8001026a00ac3d3807303b6374c1e5863f0ba25d0c303822480e70044000801f026a000c021876912aa256c7698b6712a633744ae8d97154e00ac48a8cdb135e2aa43548c83236602040398aa318ea024419680ad1002026c0d18ed128f6065c2528591078e2cc49fb8c0309723ebc09692d8815b132485e93f70e2e129204dc3ff065a1fd441f8d5d046e09ec1c48103024e291c0ba81dd028e09c4026409192aa25746cb8aa7005624544d78aa90d52320c8d98daf11e20c7c4588955249225746cb895b1da6245404886f90a26397c08a409192b62d9c4aa88db0ffe200462c87d9107e059465784290b8901ce5538aa90d5200ac300939101ee040c6ae82371215010e001835f000200ac008867900e6010c048876912aa254c4ae8bdf11b633746cb88b101aa52845594091808600440008003003e1e240398729069204d4015876912aa2f7c0ac81d9173a25746cb88db190624543d391b30ffe1f8c62c8d1500b200ec45885550ba226a422583010bfe51ea02cc76912aa2f7c0ac891500b2492457e831f05160cf2021c0110006010c55340738f4e149c03990f68087004400f80010ed2254c66e895b185200ac021928f08da18d4a508aa2808708dc12e821e8007007c0008011000500de4fb895d1b2e256c7698801012220fc32080370e99000e09a802b0ed2093c4aa895b12a625744af8bdf11b63b4c5b38b151b2e1fbc0018101013614ac0ac80432dd62a24563803b1162174431490e10aaa203c40289eb107a02b43a889a9015e55044ff80fd21be1c2c1248601086a1a32057c3c918060824ba589ef084616fa056d0810bd223c2021c09b0ed225545ef81d902b214ac080895d1b2e256c5b38c83015e1d443aa92fd116243842aa82b3089617445bc8bb715160fac1228042813704043b4895d1b2e256c5b38cdb1da62554641891515062a9c6d78aa90066020404d876912a62c5418d862912be1fbc4ae8d9712aa24540ed850b1ba60f2c322841d0ba20fb439f8741101e2f349d688b92f05026e3b48953162a0c6c3148955190600cc4ae8d97122a174407e86070122202c4fb809b0c8a06ac17e840f082202c41a14037881e104427340038ed2257c3f7895d1b2e256c7698955190624544a9824f026a00ac3d386790e5200dc2958a83154e08ec00181db1ba607e431f40038a6e14e4295875b0eae2c542e880030a3e42f431e86070809000e0198b150ffe20043ec8a1d0816000c1058109017e1b5a01bc13500561e9c01b80b90ed225545ef802b0aaa04d40ac87290cf225746cb895319ba093c45880e7151217440888ab303821e9c3b48953162a19e43aa840512be1fbc4ad8ed3237602b459280b7081610341818c02822317442aa86010c6a4c0c88e82970e71039e3b4895d1b2e22c44aa8bdf0aaa438401d87550ea205646418953049e07645a7844b04ee4bf43ff82ad1502479c05fc6f50dda174414f880b048a202205cc6790ed225545ef815912be1fbc4ae8d9712a62c5446d895b049e02bcb758a89116223c487085550ba210140e084271da646ec5928b83016e1d34140827303de07c41f582e8815f1da44aa8c83122a492402c88f1063609648d982b280b31d643b4895519062f7c0ec92fd2492192415683450caa0cc201bc7290ed225746cb895319ba256c769824f026a2a0c553823b063600dc02c8aa316c202b41f48f4f2476164469f83a11bce122427e40ad8e522d84021848b046e166c034d4ab0741016601586010c6a11b4947823700860fac5498473081100de09a831b0ed22554478802b026a1da44ae8d970e521e9caf6857b152657b43b48953162a33744ae8d9712aa320c18d92fd00d22a8c4af87ef12b6336c01b80590c0e41ea01bc76912a62c5466e895d1b2e2554641831b25fa01a4551867912be1fbc4ad8cdb2bda2a4c02c86f90a2600da02cc31b25fa1ffc401805914761fdc05780b1015a0fa46b89633046e52ac05540af86360a6c66280490cb212a2034c60126ce142c8c180ae8067084c1e48e22803f007c000803307ba0c9c38382c30ec1007e05c80bf0002007c085811f029e00ac008812b02d601a40b681490c8e14ac5a68d1d091e0bda034c001017e007c085802b002204ac0348123268e052205fc001017e00ca048c60309d100ce008801f02560004015813701ce000419b811107ae007c008812b026e075c0158033022e05b418781490d96024208bd547012a03440a48851023d044600f8137000200ac008812b00661c1c05980e7823e54940a440918fda4c0a034c397000200ac00883dd064e01a427c966f2a860d5437a8ed107ca) (ReplayFast.packedGroup 6 0xc3420a83e9006e00bc2c887cd0e2e07aa01bc0730055006e00580010056004409585d11162007c09a852b0636017c0b580030ca61e2402c8579005e024408f88010c52132440793f7104a014c08c82491ae10026000802b0022002c095852b0006007c09a8bdf190615548578e22800b002c0a780411106227447589051272002c000802b002204ac2e888b1003e04d41e4852b0636017c0b580030ca61e2400d8005001201642bc802f006e047c28f89db0c8a103491a401b801600040158011025617444588003003e04d438383cd07920f1c295831b00be05ac3298053167a239c43f91770406006c85590f90992147c35283a50c8a064c20891d10e9a02c405540538016000401580110256174445880030e0e007c09a852b0636017c329878900b200bc161811f074218a420f805280b31744458852b02d604dc0eb8dbb27224c0c78982ff01fa095428f8f611efa18a41b48801125e1d1c11f892b0d9d01060018001003e04d40058707079200ac008812b0a56053c18d805f02d6194c3c48bdf167a15542ab8441067e01640e4811f029211342218801100e24bc40182ad10da193c1248813054201f441f8d69123e131201bc0050636200405b8823081627ac0ee8119048a0d9a00dc801100e102c4f5884f06d208fc10b400b803e000409a876912aa320c5ef80030056022c00d852b0aaa11040058707215619bc1018341078e0cb41ff807700c9002e00f8001026a1da44aa8bdf0056006c2958555088200ec06d895d1b2e22c493a8c83027a022c5d7895319ba2c544ad8b671da600bc00186530f4e1c1c85581c904060d041e383c90ba200dc00588f100d6026c5218a8505860e8404e804080d717441e4803b01b622c431489f713fe3c4c3228f49081a27ca01bc76912ba365c2e8895517be14ac2aa803b01b649d44a98cdd162a256c7698a8b0222101404891bb1001006e00f8001026a1da44aa8c83011600bc01b801b0682080c01fc00321f242ac3838001065a0ffc3b0803f00d63d1c1fc938280d703241c493e923dd006e001800100560f1c8b5832d07fe319c3b084f91e8e03340c9801a806f00bc00882351552007c00081350ed22554641808b175e257c3f7895d1b2e254c66e8b1512b6336c769800300562a0c3148707006e2dbc2eb80ad098e01aa056c50b015901ae541802b154601ac2c883e90f9a1c5c05740b18e2e2bea057c2eb152502b63008b9f1b7244e408d403780220004015801f026a00bc3b4895512b63b4c4ae8d970116320c5d78953162a2aa4314823519b60f2c1e485d101fa181c4fb8037101e19143fb81dd082210341e081ab22ae0da426a80490d0a1284549408b803e000409a876912be1fbc4ae8d9712a633744ad8b6712aa320c5ef802f000600ac3d383190eb21d6c18d831d015a04f401d9275173a22c419d8555088202bc2e8808b05b20c1c948841507d20b9c0f28a4f01b242ac093933d054e5b4a057c8b11516174404586af2e8502b6000801f026a0c6c3ac8319000600ac0088aa915060ffc3838761098e02b455183a32722040c3a48389070605d4144828d21f102b66668559032e004c38b83df269902a618e8759173e0b7c40782250d1a215c81381a88123208c4f581190b1d022e4ff822520050166001801f00021c1c39481632155010e3b48953162a256c769895517be0fd42028ba880670a6449783c91f0100be001801f000200443838729174e5544758802e80070044000802b003e04d4001810b00860404019835f02561e9c02c885f113a23ac4828921127222c42e8808b0122076c6e983cb0c561072048c02b0ba222c408f80ad02d6024459280a9100220fc0f540ad8df2114c3f481d881533a9c10983c91b9d024601585d106be05ac3d3809128f617fc2c8863d05b2147c1128e0701f9024618c87171aba08dc901408b80561744458816b026e075c6d6927927223c4c09181030a3e0cb41ff838307122c941c8823702da084413f405980020044015801f026a000c0858043020200cc08f812b0a5605ac48a8bdf19063a9c0ac81d9167a15544018d0d04ee112c0aa86f506820f1c1968c67144213e40b78ed10dd500ce08f812b0a5605ac0a7831b01ba017c02c89051162174440580330ffe0b145f481d880673a9c5eb803280b304ac295831b00be0374323816b122a2f7c6868ea7167a1554492828b04ee21a4124919a808700040018011003e04d4015812b0086220c482893900b25284039c1372606052202cc02b025614ac0a7831b00be070402c405f81c60f2c91e4059829e00ac2e888b1063619e4085816b0f4e101485e8b830291010e015810b17be017a001c001003e010c0398003026a0164015876912aa2f7c93a8a4d0a561554870895d1b2e22c401d8ac702b22e744af87ef12a633744ad8b6718523b4c641835f0202174400580910eaa0cb41ff809b1566049c99e838914c6567c11b90710d1a09fc2108205067e022a04dc5d10a56155430093911a4e447414b8b99048e0a02048c95b1da600ac4aa8bdf173a0564563895d1b2e22c4870852b0aaa04042e8800b12be1fbc5b3809b0121002e326864f13de002c41f88b323762e0c22b409b80562f7c93a8a4d0a560d7c3d388f106322f14ba183ff044a4cf45b9409192aa2f7c295855502b225746cb895319ba)) (q (ReplayFast.packedGroup 6 0x245c37b8e8b1fe204740eb80931bd6133421190151449047661c964b261e16640df40bf807a042c0c0803b0382021c05b81af024a36f44bc8d9712de2f44109816d053e075c07180bf029e0fa47dc839102390a7e05b80870dee36f44ba896f17a208944bd87ef05de25dc7698917042648fc29e81491ad21c7c40788570d7e1254701814e81530d1c4004017802e02a202dc01700b5017600b805c808b005c0224027802e009a000c00109010a6e00b8c48852f0004257428f8002135a042c001010909ce00b82728517005c1e14171802e05c20efc00103bd0a2600b8d18818f005c06340c5802e031205ec0010179028600b80a08127000404940678002019a031c00100c50a0600b858c84f700041d94277802e187213ac0012aad055e00b815684df0004197425b802e39b212ac0170629093e00082ca8493005c7224245802e239211fc01707ed08ee00b8d548473005c7bc4235802e55d2117c017192d08b60008b92844f005c78f4225802e46ba10fc0012bf5085600b8e348427005c1a6421180021f5a0e1c001038500b6000802c831b00040c6420b80023d6a104c001111d081600088f483f3005c60f41f1802e2c6a0f7c0012f5507b6000956883d30004a7741e5802e47820f0c00105a5076600b82dc837f00040df41d580020eb20e5c0012af106ee00b8826836f000411c41b3800256220d5c0011add06a600b9778834f005c928419f80025ada0cac0172c25064e00b945283170004a9040978002025a0c0c001034d05f600b952c82eb0004ac9416f802e3eaa0b3c0171cf1058e000859482ab005c98a4153802e50b20a6c017189d052e00b8c1c828f005c9124143802e4b8a09fc01707a504b600b8afc8253005c75c411b802e486a08cc0171875045e00b857c822b005c4234109802e211207fc01711e103f600b8f7a81ef005c78a40e7802e264a071c01719c9038600b8ce881bb005c5ea40db8002271a06cc0170f61035600b87b2819f005c2e040cd802e16f205fc0170f6902e60008a8e816f00040a640b1800229f2057c001029502b60008a528157000455640a580022b4204ec00115b1026e0008a9e8123000455c408d800217f2040c001159501de00b878a809f005c3c6403f800229a201ec001002e00fc000804f007a0ccc568403d800200f409a802b009e1aa43b3895512b6257448a8ed319b62d9c6cb8cd500ee3a9c0408a9e80ef00f401586a90ece255460c93e2807b0004027955f007a01dc568403d802e000402781010ece255448a8cd512be1fbc4a98bd112b62d9c769955f006200ec3239539007a3de4405880f10ae0244b778e3f217a1ecc0f281e30bfe548444783ef011a0f2c84281a920d61f5a048c0171832492c1a38d2480ab0ddc1be81fc809f07040008017009e3b7c565404f802e015409a8c1b0002015409a804f01220004578895319ba2c540158ab90c6a11b4041409182960bd2027c0010d762bc44aa891512b6336c02a8135005600ec53487c30e52026c16890bb0eb2110414d80d1009e04148a78090809f00044a98cdd157218d4236804e81371ca401586f5174e1bb4255809b29420bc4082869c8137000400b88db135a2ae2045c00108da1ca44a98cdd162a00ac55c920b0a621bcc7b885870bfe040c7a783e928f64c3c1da8b850772561c243817b019d020e000928f046e097403197d5151d0156000801700b2015456c8c1b1599015602c808b00aa020c0e080170ece25544ad895318323b4c5e883d3068e39e454c8521013a026c585409d802e029204dc6f50dfa55040d180648107005c02c8c1b00ab000400b803b01160d6402c8679138e2b2c11c8af112aa256c4a9895f122a3b4c5e88b150fde39e402a8271153e46bc7bc8083101621647018a8f111e0c6c97984190f661cf435f40558002005c5658af112a62f4473c808b12aa24544af87ef12ba365c4ad8cdb1da6320c11c89c700760d6402c8a690f862a7c0828521206e0f5455c80910b56136c2368ffb094e0c3c8d98f79080e10741e580548123000454f8a6905aa3e7ca5c408b80b2022c03b86050a05022e0008acb04722bc4776967d12b625743908ed31b2e000430289c708122a7a03ec0170dfa391203bc017183501962488cd880bf0fbc42d40598002017c53b403b8002005c01d810b029a04ac64b814880a70f1c029403b802e000402c8001002e00fc01d806500e71da44aa806b98320caa01dc017000208e404b895d1b2e254c5e88955138e019401d802b05b600c201dc0172586236c5ef852b007605640ec85d121c2303422587df1076233c1f140658002017e00b8e6514f901665388aa718362ab2029ce0306ca3d1c15881a10ba901060008017010e05340eb80ff026d00fe56592f514ed00f600b87252c9100de00b861f1a3206cc790402f802e1da44a98cdd17a2513c171401f9bfe1da200dc39d06ea00f200bc001002d002e1b08377001500464a98bd112aa18143c28f7b0252319402d400b876e0e6c0bb8012801329c42948a72800b14ac7c6400389b20e7a000c00b000a00bc08f80030e0e0004008812b00560cb43b080090cde55440a493832a4a11e2004c001005e00fc03b8120800b000c3838001003e04d40158011001604ac295814f0636131c002923d01c2036c0048883113a23ac48289390036) (q (ReplayFast.packedGroup 6 0xab201ec027026a29fc3b3895317a208944aa8c190162268c0aa8015053a1a841e782aa8067009c09a8a7f0ece254c5e8895b1da6255460c8059006629cc02e8027026a29fc13b80b113460004bbd87171eb2013c0f28ad280670004013813500b21b4c53f876712a62f44112895f0fde255460c80b1134600b449f8f59032a403438b8ccf052a3b84a4a81a3055900b60168000804f01cc045807300f202443b4895317a2009c05c80e100e601a4055807901221da44aa8c83004e02e418d90c912a62c549b38bdf03da036c01e8653000219e40198042804f01cc03480ab00f202443b4895d1b2e254c66e895517be07b401e8653000219e4013809d022200aa013c35f00e601a4055807901221da44a98cdd17a2256c6148ed312aa2f7c0f680db007a000433c822704ee089440789eb104a215c041803f061e41bc02583af008e009c40082990a3a1f72013c76912a62f441138cdd12aa320c1e4820d24aa009a025c07300d201e4048876912a62f44112822704ee203c3fb895517be067c0254083865a5dec12e940d1e3a11b405d407980e6022c03980690156026404e802b011202e418d803d0ca61d9c4aa895b12a6320c7698b152192026c385807920e2036c400893104e2000433c892f2616072c3ee84f50e4d01e60398099013a1d9c4a98b15007a00fc00084930e52020c10e8078813301cc0458073011202e41f7831b000201a405580db0ece25544ad895312be320c66d8bd1162a1fbc8649115047e03546af871701e208dc40086a323ea026a044c0730002022c04494a10139022e363809a81131d9c00a807312ba365c6d9809a80d301cc0348091007a000404d86c70ece254c5e88b150112026404e802b0a6202e49b3831b12b63b4c33c80f301161bd404183f5080a072a04cc0b90f4e062c071406980e601a4026809c80d314f40008073011202e404d86c70ece254c58a8bd107de357c06a82370e2e01a2044c0730002026c363876712a62f44a2d809101120274394808b0d46018c1bc90b2811311645fb93530e2e0fa4b1981f680df0ffc031404983aa0e7a016d77b281a3c748864017844a0aaa00ac3611c050006037811f00021ac40a440018002005400b806f029e0c6c08f816b016e00ac04481370a6200b4084897512ee21e44428f031bba0454769809928b218a49b3864d0c9e052423b8c6f00920b3440784b3109a289c6b882170d0250fa024c1490406042c08f80b70dea1bf437f8675025e035c220884f0526145c3fd8049094504be1018217046619c2084c06f000200ac05b8cfd002900b6323802d1b7901be00b8001002a00ac03780db014a02e418d8089012208d404d408980020136057811c805b04244b74017800200ac00b804d026e047c7638148802f000400a802b007a194c016806f01b6029405586af15ce25544ad895317be3b4c66e8131009a02445cf8159002e0f1c1e483ff065a019c7a387171da202240d18175027e2ea200bc06f000200540528ae712aa2f7c015802d015601340ac809112a633745cf86af007a257c3f7895b16ce3b4c64180db0ca60d7c3d383ff00ce1c5c76881a3175200cc3ac9743002d01be0008073002900b6000802d0079013600080af1bd100b619683ff00563f14701817b032e3d1c70e872f03aa06441cf806e803f08944c7827713d500060188001016e06bc08f8719003e06c443b401f8062000408f8719016e06bc092801f025601049fa8123065621dc196897707d23b4c99e81eb061e05b200fc11f28b61c6405b81af03ae314a000c0310002007c03982090541007e53c893f01b9000601882bb000200c4a2d876912aa256c4a9895d12be2f7c6418ed317a231d43f7954d005a007c058818d045a02ac11c822524c6500409e8c7713ed007e3b4895512a62f444ae8c752a9a365c60c8bdf1caa1adc00f911b03e608ec1358ad301b900b63b4895d18ea55344a98bd112b63b4c4aa8c8317be00c411880b1014a063411680ab015a08e4112823b005a4fc4357813d101604bc3f98b83009908c63b4895512a62f444ae8c752a9a365c4ad8ed31832007c11891231482013c3a58225089d000601880010575008e14f803080030ae409d8031056e0af406d80b1014a08b4055803f0ed21abc06e800112aa256c09783f107e6183c5ef8c831da630a44f5880b027a504401142bdacda1d9c4ad8ed3057a448c1b842bdacda582215bc03d210a38542848475198e007415b42b980620ae415dc29f0ed2254c5e8807322462cbc53942b9806259b43b3895512a630645e8832d267a0fa406a822d25d6448a15bc12120ed0ace29586791c9a036437e86ff1306260440387e3022a236c0b8883d02360334834842f034612fc328402380460c2c400407fafba01fa157c3e905110ab60b389eb2cd22002155d67d00fa276211ac6af046a0f9c3b5413f89aa24ba027c6ff0e8e0adc02740a9827e079405442a785364e448048c7e80df01bc03a42a181ba0292067c07712de229c067429f8316077a050c6b5014108d635a82348427024410492d2837f3bf47138761144641da007c3fd001d02fe38b896f0dd6229c25580cc80830104095409387260e5403a403b807a042c05f803b0aa202bc05b86f70056024c08f82f5052d024e01580b727c625e46cb896f114e25dc76989751bba) (ReplayFast.packedGroup 6 0x5f9c37a867508ba02a407540258062002470981e8801b0024012800d0ed2254c013803302421da44a98cdd12aa236c60c80f902b23d4c19c86f5078e11ac13d817b00e64e448bd829a80e71da44aa8c191ea60ce415f95cf12ba365c4ad8ed313662ad4060807d1a9100ce0048025001a1da44a98033004d00ee1278f5305360a9c19c86010a62060c41e82bf019a133c3f1402797a200ac018817d032603fcaf0965127ba07a2006c0f90012056413e808903ee088411581250dea06ec01d807306da0e54006824c804b09ac1e38025004e09ac09f83c72b9e048411d86f52fcd009e08081f8804b09ac1e3823f025e02c40fc400d88b61112004c0af001204740184009801a00243b489531ff2031a006c07b001a0484151400981fa0d84701802b006201ec012857901e603c4013876912aa254c4af828117be2f4458a87ef177a002207ec3611c0600ac01880250af21d9c4aa895312be2f7c5e88b150fde064c063810301fa183c004410395520d8c06e40c792a62f444aa8c19134e0a040a9822502aa0ab203dc025001a01e60ac8109051604bc13783c7041a59b4bf386f50cea554422e938301d50096006827d01f202147f691a702420e4c12486f5047500360578103001a047408080310356181424d87650512031c1408107004a0fc437f82aa801b040c080857902b200ac01881ab0eca07e4140895512a625744af83c717be30645e88b151b2e1fbc03b81190dea00240d981d50522003413481fb0369002609d83ef01aa002422a400d821209c4080802b020606ac3b2895317a2256c5b3803103f20f441b0815920e60a4403c83e906ee01ec06a800d2dd9040e057815901f200d47f6914f0206139437a81bb03e604744e481b48003043c000400d801a000206fc0df0001025604a8000856f500c00042a59d560002151c2a500010a86b968000853f0d6c0004293874e0002042c08500010a4617c800080af015c000415da1fa0002004c00902b90a2ebbf8000850f0d4c000428595c60002141cfb5000109f62b6800084f70ca400042779f920002137cd4d00010886110800084d73f2c0004251ae22000211fd67f000103ae0758000847b33d4000423ba30e000211ad505000108ce85c800084634cd4000422b9a9e0002114d5470001089ea6180008447332c000421b8506000210ccf8b0001085eae88000841b264400041f7aa8600020f9d5650001066e0cd800083e32c9c00041eba9ae00020f3d4970001029e053800083ab08f400041bf801222420ddd293000106be9418000835b3f8c00041a5a4ca00020cfc9d50001065e62f8000832b2f8c00040fb81f6000207cc0f9000106461aa800082eb002410c416386ba00020adc35700010566193800081cb0024072414387b2000209fc3db000104f61a88000826b08ac000413384460002097c2290001049610d8000822b0e2c0004111871a0002084c39700010226000832706f62b6c044410380020c9c01a825a81ff00041938398804f009c52c40f387de578435b8a5881e3297435b8aa881cf2a0c6c28aa281af0024055809b162a2f4404e813b04f608e406b82090172039c5de80d502ba104c1dd40d7813a2f4411c80ab0136337409d835f002a07b4048818b02c60eec0a681f110cd02ee000882b00d23f2a059c001072e0c9c94183c7029502c60008397064e1a9456d8fb904ba370a054c001043609f204cc52b1d7d02261e397e681071abca47407b8012023c4aa8c19122a040456381e508a21bdc14397e680f3081455040738002138426f81ac80d751d40004069878e07e201ac0350001011e04d8531224a00fc18786c7015a09bc30b8047059e079c8eb825080bf0fa4605402f8a5200ba02ec0b3000101660998000809f2f3c86d404b8dea01263b48955183201da01ec001064a04c401e404388f6285c4f1973080831dac4aa895301fe2c5466e851a807b3aac3b0403bacda1d9c4a9803399ba255460c93e302b500b614289ae804f1adc545401f87a207e2004c3370003002405b81af003e021c015802d02561a844bc8d9712ea3384788803b0ca60494013814f0636000409b81a50515000600480af016e007c043802b035e00046528149261e4e2c271402d801200ec0a4801f010e009c0a7802b024a02dc290832b037625e40688d971d364c0c09181370a7a16ac8a7845f1f49009e004801f010e01bc000401f803e00ec32980090f4e049405b80010cf2053c0d88c9310f200b442d401f80761e9c0138009016e06bc00f8041065a000422c81bf0ec23f14859817b05c20ac4730866904f20124378401f8002002409b812502d602dc3698ca90e2e00cc0958529010623ac6708c19130602a400f4033801200043698ca90e2e0cb412e940d1e3a0e24081813705221162013c009024a02dc0008679004e053c01d8c930ca621e402f802d80d62272013c03b001202dc092802d02da0c3c013889d26d60fa403d8000804f0024092806b016d002601380090d8e29ba004c027026a29fc3b3895317a200cc5398009007a24fc0734009804e00cc539813514fe1d9c4a98bd1044a255460c80b1134629c4004815502a600ba01ec32d004e04d453f845905461d82019c0270066295c187813514fe1d9c4a98bd1044a257c3f78955183202c44d1803d127e0654806841b0286)))) (q (q (ReplayFast.packedGroup 6 0x1bd40108035004a008c0428767008a01740044035800a008c0ac802b087a024404b895317a201c2010c025000a0564084812f04fa09bc33a820d01561104aa8845d09ca0344075802104a6149c29581ed06ee0e72012c005004602e4040876712aa256c4a9895f17be3b4c6148bd119ba1fbc012803f0092072c3ee871709ea014404880710f4e00ac021805f00e602ac0778d2b006a083c07a4073800a009401f80230ece257c3f780b90102254c4aa88db12b63b4c02481cb0fba13d45e8830f0e2e01440488071005614c4021805f204e0f1c20d8c2902b2057410181cd21d209ca02fc7a707d60fb46584043800a008c3b38955122a254c5e8895f0fde009401f804912b63b4c3ee81cb0e2e13d40288091162a2d9c04080b901b6090c5c8805f022e32b410383ed0646010a038c0b901c20272028c005061e014401bc037015e592a02fc9671d16134401a4051817200ac04e82092e9a038a024c005004a00fc011876712be1fbc4ad8b67010202e437c86fb006a0fa41048063014a191c0e18dec806b001418780db204e061c0df4025800a1d9c4aa8bdf0102009401a80ab169a026a01ac005006a0244024802502121d9c4ae8d9712b63b4c06d8159035e06ec05e809b099218042858bac80930094084800500461d9c4aa8bdf0dea011401a8049014a00cc3948ba70156018c0b486ed241603441d5902502c501260128005012214c401180810172191c050809a806b00140128159006a02ac2958078808b254c5e88005006f02e466b809c804b0014011876712a62f4405c802b013a038c0c580050ece25544a9802b12be1fbc5ef808102b200d406b4023800a008c0128293006e1d9c4ad8ed30396009c1168073009100de0028023004a01140558083004600140128095014a026c723895b1da6397c138835f0056005404e8091006e2292022c00504fa00fca71809a804b0444002815900f6009c04e80250122185403880ab05120fa48158daa804b001403d8027013a04440ac81d520e60fa4012804501ba014405240258222056407c823f004a07d40cf4023822200140ac8023004e027402f8091012e18544a9828919ba034a02fc0050046009c04e811102b241cc3b3895317a2017a041c22901a20a3a011c0890222056400a8083000a00ac0114089800a036c0408071015601ec013852b013a011401f87672cfa0c3c4a9895f17a21fbc112829d101624940c38ebf07d2051411e8090808b0014013809d015602240488615008a077a044c005004e027404081ff0132081203dc00500e202ac00a81ed00f307bc6064071822200140ac80f9047e09ac0a1813f08b2009c04e8025033e51b43b38a1f03aa254c38b89290121012603890670075011615781e68077265c8348f85002500ce0ac87291a5e4142013c3ff044e3b44033401788c206ea008c3ef01b9002604f822304323332003c29d002d001601d8ec3006600ec02280050022009c00486f50ed225544a98bdf1832236c5e8802d06721bf437f800701ce0174018404580763b0c057800905ea00c400886f50462573c013876712a62f444aa88db18322f7c019803b03f20afc051852b173a07940034011806600ec0f08027001202bc02286a504b22ba43b480110061011601d80450eca25741998d9702bd0116057811d006200ec30280270666011201dc03b009101d608482828077056421e802b006200cc0138769018e052c4aa8953057e2f7c60c8bd1005a50bc14083d1055900ce05980332b9e03e40ac81f9078e09ec8284033806602cc683876712aa30647a98009004e02cc68381590dea265c0fc83c702ba27244ca8c9a806703e41ac803300ea15d401d84610cda07ca03ac395072607cc09a807480770d6407c81590ae215d4143845f035e09ec0a88448806702ccae7876712aa3064015803101f20024019817700f100ce10d809306b2097a013c009015e00ec02880330062009c709826c804f009c03d8009015e00ec0288033006204440ac876503f225544a9895d078e2f7c5e88d9702b6302cbe780d10f5e05a484d407b801204440ac807b0107380c1b2813304c6064410083ab070101ee00480730076014405780330062341c3b28955183201e657780658dea0192039c3fd044d0146088815903aa41cc093800f04c609941f483ff199a169c01895cf0bfe0a2201dc0090222056414181e703e238b412e808f07d20ffc1fe89530062004c5e880d50e2e1a8c24380a92b75009e13b80bb004b0884701400d82b20d643b04009801200340128027000a00ec3b48ec312aa25745ef8c1911b6365c01683390dfa1bfc0288073000f04ec6d3818900c2200c46a881d000e0392039caa315522a0c6a481b880a3297452c8a6503b2297a01dc03b001a01e201dc00d004e0024080876501d225544a9895d1832236c66e8d970075009e0128009005600c43b48953018e2f441f7817c804b002405780330062009401380830eca254c4ae8bd11b2e3c3402897cf0e760502028c0af001200cc0128027010600c47868009001a04440578033004a0a4c01380510dea01cc0e48cee80a301c422e8051031e0484869823501d501ce00480af006600c40be83e9004a009c14986f5056e0d9408891ef09960e1c25a95ba80670ffca1b8e73044e5022013c2a104520a4c09783c72cda) (q (ReplayFast.packedGroup 6 0x5c44c0400b8002075c0894007800205aa002c0b70003000404580052b9e0002002c005000e012c118400783820002002d66d0003002c010800702b200043b0802b000a00541d1806307fe4c3c02e82b50e12030c0dd829e801700840038001001305643b0817b026600cc384800b20cd000600880a5000a02b40078ae712a6337458a895b16ce2554010802b015614ac06d8007026200240488b01173e000405c810d1b4a1a0c020847b028e0c844ed89ef107e1a22000c02b1c060e8c0004009800e0044098800f000a004c0048037034a029c1468218801f001400880ad004200ac0038159069e02443b6895319ba003c01e8017005d004601480210056001c0028159006a1d9c4aa895312ba257c5ef8b1518ea1fbc034829f01a25c3c8e8819707d24c3c2768037005a05a45548a4715065ea400f801100fa403412589d8806f33341114035805200840158007000a380c00983a30063000438481bb05420b941798a208003380c1ff8159000247bc03383891da2015c064402f82b20ffc7a39050805300840ac834f00560014057876512aa254c4ae88db19ba31d46cb80232a9a054c03e801f0fc620f40149301004200ac3b2895511b6254c66e895d1b2e001403e801f02a631d4aa687e3107a00a43ff895f0fde001c542801103ba17444184029800a0a9c524402382b20ffca1b8e7320a23b440e28e1c8043001c0028021004600a400a820a8053008c010809d000e1dac4ad895318522f4466e8005012a0d7c33c8015003602440238bf68047008404e80a50046082406e4023804208b404e800700261db44a98bd103160362010c0310ece00144ae8c752a9a365c4a98bd112aa3064112815304720b040ed82ac803b0d94111401b9c060d941318218802b00140ac8fff069e004c10e817f014d004e002815928b6000c3b08709199a06ec053821906e63d1a008c00502b207441f688d1082e0f1c068829e801703ec0f94003802a380c6668559003a0adc0019382800f001400380ad002202ac3b2895d1b2e254c66e800b0056013414790350121002e003809d002202ac00280ad0ed2254c5e8822512be1fbc4ae8d9712b62d9c769895517be02040c68f170472059c40587e5117a004c00d8209001600fc029906a80373bd406a4013813a036c05281df045a254485e81e32fde3a74215401180260044003809d00260564011834f04120244969800c8027001c0408013005602943238005015a2bc44ae8d9712a633744ad8b671852255448a80db2c3e013400d8091007e14c431a850b2722185c5cf847b025a02d4036401b80560014056804d012201640074013814a2bc44a98bd112b62d9c04e822d01ba329c06c83e9041208dc0c5815902720e22007cdb90171002e1f481e70411001e0058007001e00aa005c00700160046015815900661ca482882752c6609442018018800f0084007876512aa306403b8007000a00440bf800b02b21bd4032899702ee07e41e38c9b1f1e474415483650036056c0fe819d01d90046005801100a65f9a008c00b00ca05dc1fe8069032d001e010876512aa2454027895317a200a400880132fce007c1e78007155d00a63b28955183201dc005802506ca00840ac806502ee07e41e38f8f077e006c0fe81c706da0dd4035808c804b0564092825727a1003e009800e804305641a7800d00420922011c159069e001482882b104c613c40d082e1027a09e2010c0052af61d944a9895f17a233743f786fd0dee1bfc5268ab32cfa2fdc30b87210e7a496caa0401180263b2a005c00b04b6002c002876512aa245466a895f0fde254c66e895b16ce30a4008802b009a1bdc5268a63158e2accacf815300fa185c5cf925b2a82200c1238241109a05d495340118eca25544a9895d12be245460c8bd11b2e1fbc66a8005042200c40ee8157044a0b02005c00b00560044009c52b0eca07e4606895507a20f3c0148bdf1832236c0b4807709aa01843f188d5107a05bc211807e80230044007c333154d002e008800b03d206ac3b2895518322f7c1228529122a33544a98bd100ee07e4abd8299057e0534569802f0e423d62005c00b0ece25544ae8d9712a62f4460c807703660014108957b07de3d640ee889a801700143b38955122a33544a98bd118322f7c10880110356056408a800f1c5a004c276800b0a561a8403b91b9240e0afcabd84d5053a1ffc112880a801704547168159001e004c0548ccd0042002c0b98179090a1394046402186c2056408a800f0d26015400940118492001437e86ff0dee29344dd8ac700222acc3b2895b12a6257c5b38bd1162a33743f78021005614c430b8b9f00b22a243ed810d0d0611ec020832106462de450b830724b5008637b8fc7158d004637b8ac728b601340d980112af500160ac8005004206dcb3686c900ea00fa010c00502b20094021805112b63b4c01080a500ea00fc3ee85210135008601a8051000a024401180b901b60084024803e806b00d40218025000a008c0ac876712b6254c7698bd1008a01d40e58717006d01160128023001200860128159021206b40104043804a001401181590dea01140288043014a1d8402e80f902f60a942b2828704f5014600280968087001402180910dea008401f80230172036c024c3b1013501160028043006a008c109809c8087) (ReplayFast.packedGroup 5 0x4002800b02da0c3c0ac800d087a3ffc10c82b104c6098464d81b127390036001800b001a00449878015020a3ec200ac00500060004085800d001605b400883e907fe09541e3840308021ca401582f104ce1bb41198275003100460018063001b0044006401380063bf4111400d800200140a4810b045e0034095401180020014003808702161bdc005816d0c0a520c4c08011007204aa008c001010e18140ac81a920a1002e00180130e52002c36981951f2a0a5477084330ce6118a005c0050002042c009802b001604ac29580168017000c00080050016004c394821f03820524085802b0f4e004414b93e30a422bfc0f5897712f2048c7698d970c8a359c2e881d30779004e0028001010e004c008801527de053a00ac003000a000400881e704ba00541f48fad030a04da00bc0f7029100560018001037a079a009c003004a0072008c0050006000437a86f70462042a005c67900070014000811f0006053c008812b02921ac400a8013001600ac0b6807712ea25dc7888af91da637046fa849d2371002e0008005001604bc00a80110256004c015852b00ee25d47888159002e0424106880d042d005e00280070002004c0158159002a0044095807712ea3c44005812f0292000c0a7811f024631bc8dc8137088200dc10b8285051a0b82009c013002b000408f81490d620044095800b0006053c37a801702da0054090830f048600ac338866f0406110413f885f17be46e200bc001000e002c37a811f02921ac4008812b0006053c09786750882554400b802b0dd61c5c9c18037026e11dc8dc80cb11ba184c5ca8cdd12ae55644ef868e802f00040038005002204ac08f80870e3205243588003029e06c406a89831bba3d2437f86fd130230640aa87ff14263c4400586f5025e437200ac001023e000c0a7816d04865ccc04381b10e32085449180d4802700140008003023e021c0d887192bed004600880010292004c015804d052d004e000811f0d62000c04381b10e323bec06a40118016000c07f800100161bd4097965f066a052413e8123023e0044015834f039d004600085210006047c04381b10e32035496289868017002c0028001030200ac08586f7052d002e000804d0301000e00580031c06009c00a8011002600c200ac003015e008a009c0030016037c666812104690046099823503320b82001c0050002047c043871902921ac4005852127ba069c09b86f50005002e0028001030200ac08f810b0c8e1bdc080835f27c625d44bb897919c237747698d971cbe004409b81d700163fc49c89745018a04ec5cc4011800202bc6f48180801f0004002812b01c6))) (q (ReplayFast.packedGroup 3 0x2c0b6830f002204dc00a814f1b0a26243f78415078e0564006819b02664142009c001000a004409b80150a62021c30a800d00261bd43848185019e06ec1f48161032d004e00080050006001c009801b002a04ac00881370a62021c30a81490252005c1e783d10032132401d88010fc6068c182883d00b6260200cc0010292004c0068e03001605b41498019115a048a00dc001000a04ac0438011026e005430a885f10ba251c0b84019886e118a00bc001000a005400881370a62021c30a86a1017e5bea009c159001a004c8288199043100560018001001a006c0a78011010e0524000813703ae4b2407040118006) (q (ReplayFast.packedGroup 2 0xc000800b02da00340038009001e017437a807712ee3b4c18781490d96359a007c00300de001e00080050006001c0068653001605b4043830f002204dc00a86150026053c0d88d851302262460c88db0fde061c18480170256003c0f2871720d2046c3f182b3034620f41918164802f000404380130362) (ReplayFast.packedGroup 0 0xa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471394 : (runProg 6 (evenMask 217) (s2471394,get4 s2471394 0) p2471394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h48 h56 h58 h59 h64 h93 h100 h113 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471394 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z840 u113 113),Z3974,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u93 Z1575 93),(R u48 Z2383 48)⟩,⟨⟨(R u7 Z297 7),Z3572,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z974,(R Z4065 u100 100),Z974,Z974⟩,Z1769,Z2607⟩,⟨⟨Z472,Z3757,Z472,Z472⟩,Z1163,(R u7 Z1978 7),Z2770⟩,⟨⟨(R u6 Z638 6),Z3882,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1370 u123 123),(R (R Z2191 u44 44) u59 59),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z35,Z3422,Z35,Z35⟩,⟨Z878,Z3994,Z878,Z878⟩,(R u1 Z1644 1),Z2408⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3617,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R (R Z1028 u5 5) u29 29) u53 53),(R Z4112 u100 100),(R (R (R Z1028 u5 5) u29 29) u53 53),(R (R (R Z1028 u5 5) u29 29) u53 53)⟩,(R Z1821 u44 44),(R Z2645 u123 123)⟩,⟨⟨Z504,Z3786,Z504,Z504⟩,(R u57 Z1231 57),(R u56 (R u48 Z2028 48) 56),(R u56 Z2815 56)⟩,⟨⟨Z682,Z3906,Z682,Z682⟩,(R Z1423 u96 96),(R Z2219 u123 123),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3477,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z4016,Z905,Z905⟩,Z1693,(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z402 65),Z3653,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1079,Z4137,Z1079,Z1079⟩,(R u117 Z1890 117),Z2661⟩,⟨⟨Z538,Z3831,Z538,Z538⟩,(R (R Z1291 u28 28) u58 58),(R u121 Z2098 121),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u93 Z1478 93) u125 125),(R Z2299 u46 46),Z3247⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3510,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z4039,Z937,Z937⟩,Z1736,(R Z2565 u58 58)⟩,⟨⟨Z437,Z3710,Z437,Z437⟩,(R u7 Z1126 7),(R u70 Z1946 70),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z580,Z3865,Z580,Z580⟩,Z1333,Z2145,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3948,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u93 Z1517 93),(R Z2326 u125 125),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z850,Z3978,Z850,Z850⟩,(R Z1585 u96 96),(R u48 Z2387 48)⟩,⟨⟨(R u71 Z303 71),Z3578,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z979,Z4070,Z979,Z979⟩,Z1786,(R Z2616 u59 59)⟩,⟨⟨Z480,Z3761,Z480,Z480⟩,(R u32 Z1174 32),(R u71 Z2002 71),(R u117 Z2785 117)⟩,⟨⟨(R u6 Z650 6),Z3886,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1374 u123 123),(R (R Z2195 u44 44) u59 59),Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3430,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3998,Z886,Z886⟩,(R u1 Z1653 1),Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3623,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 (R u93 Z1039 93) 117),Z4117,(R u117 (R u93 Z1039 93) 117),(R u117 (R u93 Z1039 93) 117)⟩,(R Z1825 u44 44),Z2649⟩,⟨⟨Z512,Z3792,Z512,Z512⟩,(R u121 Z1251 121),(R u57 Z2067 57),(R u117 Z2843 117)⟩,⟨⟨(R u7 Z694 7),Z3910,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u93 Z1455 93),Z2252,Z3225⟩⟩,⟨⟨⟨Z162,Z3488,Z162,Z162⟩,⟨Z913,Z4022,Z913,Z913⟩,Z1699,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z409 65),Z3660,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1093 70),Z4150,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1905,(R u56 Z2665 56)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3837,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1298,(R u121 Z2106 121),(R u56 Z2882 56)⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1492 32),Z2303,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3517,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z947,Z4046,Z947,Z947⟩,Z1744,Z2580⟩,⟨⟨Z448,Z3716,Z448,Z448⟩,Z1132,(R u70 Z1951 70),(R u117 Z2742 117)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3870,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R (R Z1344 u28 28) u59 59),Z2154,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z800 1),(R Z3956 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1534,Z2361,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3982,Z860,Z860⟩,(R u32 Z1601 32),(R u48 Z2392 48)⟩,⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z4076,Z992,Z992⟩,(R Z1796 u100 100),(R Z2620 u59 59)⟩,⟨⟨Z487,Z3773,Z487,Z487⟩,Z1190,Z2011,Z2796⟩,⟨⟨(R u70 Z667 70),Z3898,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,Z2200,(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3436,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z4004,Z895,Z895⟩,Z1661,(R Z2429 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3635,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u117 (R u93 Z1048 93) 117),Z4123,(R u117 (R u93 Z1048 93) 117),(R u117 (R u93 Z1048 93) 117)⟩,(R (R Z1875 u5 5) u53 53),(R u56 Z2653 56)⟩,⟨⟨Z521,Z3820,Z521,Z521⟩,(R u121 Z1258 121),(R u57 Z2076 57),(R u117 Z2847 117)⟩,⟨⟨(R u7 Z701 7),Z3918,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u93 Z1460 93),(R (R Z2270 u100 100) u112 112),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3496,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z924,Z4029,Z924,Z924⟩,Z1707,(R Z2511 u53 53)⟩,⟨⟨Z421,Z3666,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4156,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1918 6),Z2675⟩,⟨⟨Z563,Z3854,Z563,Z563⟩,Z1306,Z2117,(R u57 Z2923 57)⟩,⟨⟨(R u32 Z745 32),Z3940,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1497 32),Z2309,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3530,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z4052,Z951,Z951⟩,Z1749,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z454,Z3722,Z454,Z454⟩,(R u71 Z1146 71),(R u7 Z1965 7),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z613,Z3874,Z613,Z613⟩,Z1350,(R Z2166 u122 122),Z3096⟩,⟨⟨(R u1 Z811 1),Z3960,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1543 32),Z2372,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,Z3986,Z870,Z870⟩,(R (R u32 Z1611 32) u64 64),Z2396⟩,⟨⟨Z315,Z3613,Z315,Z315⟩,⟨Z1001,(R Z4106 u100 100),Z1001,Z1001⟩,Z1803,Z2639⟩,⟨⟨Z496,Z3780,Z496,Z496⟩,Z1216,(R u56 (R u48 Z2019 48) 56),(R u56 Z2811 56)⟩,⟨⟨(R u70 Z674 70),Z3902,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1416,Z2207,Z3200⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z4012,Z899,Z899⟩,(R u65 Z1679 65),(R Z2433 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3645,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z4130,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1883,Z2657⟩,⟨⟨Z526,Z3827,Z526,Z526⟩,Z1274,(R u57 Z2083 57),(R u56 Z2860 56)⟩,⟨⟨(R u71 Z714 71),Z3922,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u93 Z1468 93),Z2276,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3505,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z929,Z4033,Z929,Z929⟩,Z1718,Z2551⟩,⟨⟨Z428,Z3699,Z428,Z428⟩,⟨Z1110,Z4167,Z1110,Z1110⟩,(R u70 Z1938 70),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z576,Z3861,Z576,Z576⟩,(R Z1319 u122 122),(R (R Z2141 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u48 Z752 48),Z3944,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u93 Z1512 93),Z2317,Z3318⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3566,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z958,Z4057,Z958,Z958⟩,Z1757,Z2594⟩,⟨⟨Z463,Z3737,Z463,Z463⟩,(R u71 Z1153 71),(R u7 Z1973 7),(R u56 Z2765 56)⟩,⟨⟨(R u93 Z625 93),Z3878,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1359,Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z826 65),Z3966,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1560 u29 29),(R Z2378 u112 112),Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3975,Z845,Z845⟩,(R u93 Z1576 93),(R u48 Z2384 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3574,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z975 u28 28),Z4066,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1772,Z2610⟩,⟨⟨Z474,Z3758,Z474,Z474⟩,(R u32 Z1168 32),(R u71 Z1997 71),Z2771⟩,⟨⟨(R u6 Z641 6),Z3883,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1371 u123 123),(R Z2192 u44 44),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3424,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3995,Z880,Z880⟩,(R u1 Z1647 1),Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3618,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1034 117),Z4113,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1822,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z506,Z3787,Z506,Z506⟩,(R u57 Z1232 57),(R (R (R Z2062 u100 100) u112 112) u120 120),Z2823⟩,⟨⟨Z686,Z3907,Z686,Z686⟩,(R Z1424 u96 96),(R Z2220 u123 123),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3479,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z4017,Z907,Z907⟩,Z1695,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z403 65),Z3654,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),Z4138,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u117 Z1892 117),Z2662⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3832,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1292 u28 28) u58 58),(R u121 Z2100 121),(R u56 Z2878 56)⟩,⟨⟨(R u71 Z726 71),Z3933,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u93 Z1479 93) u125 125),(R Z2300 u46 46),Z3257⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3512,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z939,Z4041,Z939,Z939⟩,(R Z1741 u100 100),(R Z2566 u58 58)⟩,⟨⟨Z440,Z3712,Z440,Z440⟩,(R u7 Z1127 7),(R u70 Z1947 70),(R u117 Z2729 117)⟩,⟨⟨Z593,Z3866,Z593,Z593⟩,Z1336,Z2147,Z3052⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3949,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1525,(R Z2327 u125 125),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3979,Z854,Z854⟩,(R u32 Z1589 32),(R u48 Z2388 48)⟩,⟨⟨(R u71 Z308 71),Z3579,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z981,Z4071,Z981,Z981⟩,Z1789,Z2617⟩,⟨⟨Z481,Z3762,Z481,Z481⟩,(R u56 Z1176 56),(R u71 Z2003 71),(R u117 Z2786 117)⟩,⟨⟨(R Z656 u46 46),Z3895,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1403,(R Z2196 u59 59),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3432,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z4001,Z889,Z889⟩,(R u1 Z1655 1),Z2424⟩,⟨⟨Z368,Z3629,Z368,Z368⟩,⟨(R u93 Z1041 93),Z4120,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1852,Z2650⟩,⟨⟨Z513,Z3794,Z513,Z513⟩,(R u121 Z1252 121),(R u57 Z2070 57),(R u117 Z2844 117)⟩,⟨⟨(R u7 Z695 7),(R Z3915 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u93 Z1456 93),Z2253,Z3226⟩⟩,⟨⟨⟨Z163,Z3489,Z163,Z163⟩,⟨Z916,Z4023,Z916,Z916⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z411 65),Z3661,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z4151,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1909 6),(R u56 Z2666 56)⟩,⟨⟨Z556,Z3839,Z556,Z556⟩,Z1300,(R u121 Z2107 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1493 32),Z2304,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3519,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z948,Z4047,Z948,Z948⟩,(R Z1745 u100 100),Z2583⟩,⟨⟨Z450,Z3718,Z450,Z450⟩,(R u71 Z1139 71),Z1952,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u93 Z609 93),Z3871,(R u93 Z609 93),(R u93 Z609 93)⟩,(R (R Z1345 u28 28) u59 59),Z2158,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u1 Z802 1),Z3957,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1539 32),Z2362,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3983,Z863,Z863⟩,(R u32 (R Z1608 u28 28) 32),Z2393⟩,⟨⟨(R u71 Z312 71),Z3603,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,(R Z4102 u100 100),Z993,Z993⟩,(R Z1797 u100 100),Z2626⟩,⟨⟨Z490,Z3775,Z490,Z490⟩,(R (R Z1213 u96 96) u120 120),(R u48 Z2013 48),Z2797⟩,⟨⟨(R u70 Z668 70),Z3899,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1410,Z2201,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3437,Z88,Z88⟩,⟨Z896,Z4009,Z896,Z896⟩,(R u65 Z1670 65),(R Z2430 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3641,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4125,Z1057,Z1057⟩,(R (R Z1876 u5 5) u53 53),(R u56 Z2654 56)⟩,⟨⟨Z522,Z3823,Z522,Z522⟩,(R u121 (R u93 Z1260 93) 121),(R u57 Z2078 57),Z2849⟩,⟨⟨(R u7 Z703 7),Z3919,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u93 Z1462 93),(R (R Z2271 u100 100) u112 112),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3498,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z4030,Z925,Z925⟩,Z1710,Z2541⟩,⟨⟨Z424,Z3668,Z424,Z424⟩,⟨(R u70 Z1102 70),Z4157,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1921 6),Z2677⟩,⟨⟨Z569,Z3858,Z569,Z569⟩,Z1312,Z2126,(R u57 Z2924 57)⟩,⟨⟨(R u48 Z746 48),Z3941,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1499,Z2311,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3540,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z4053,Z952,Z952⟩,Z1751,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z457,Z3724,Z457,Z457⟩,(R u71 Z1148 71),(R u7 Z1967 7),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u93 Z616 93),Z3875,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1353,(R Z2167 u122 122),Z3097⟩,⟨⟨Z814,Z3961,Z814,Z814⟩,(R u32 Z1544 32),Z2374,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,(R Z3991 u100 100),Z873,Z873⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2398⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,(R Z4107 u100 100),Z1002,Z1002⟩,Z1805,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z500,Z3782,Z500,Z500⟩,(R u57 Z1220 57),(R u48 Z2022 48),(R u56 Z2812 56)⟩,⟨⟨(R u70 Z676 70),Z3903,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1417,Z2209,Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3445,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z4013,Z900,Z900⟩,(R u65 Z1681 65),(R u48 Z2444 48)⟩,⟨⟨Z391,Z3647,Z391,Z391⟩,⟨(R u6 Z1074 6),Z4131,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u117 Z1884 117),(R u56 Z2658 56)⟩,⟨⟨Z527,Z3828,Z527,Z527⟩,Z1275,Z2086,(R u56 Z2862 56)⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u93 Z1471 93),Z2292,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3506,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z931,(R Z4036 u100 100),Z931,Z931⟩,Z1724,Z2560⟩,⟨⟨Z431,Z3706,Z431,Z431⟩,(R u7 Z1116 7),(R u70 Z1940 70),(R Z2695 u120 120)⟩,⟨⟨Z577,Z3862,Z577,Z577⟩,(R Z1320 u122 122),(R (R Z2142 u46 46) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3945,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u93 Z1513 93),Z2320,Z3319⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3568,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z963,Z4060,Z963,Z963⟩,Z1760,Z2598⟩,⟨⟨Z466,Z3739,Z466,Z466⟩,(R u71 Z1155 71),(R u7 Z1974 7),(R u56 Z2766 56)⟩,⟨⟨(R Z628 u69 69),Z3879,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1360,Z2181,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z3967,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u93 Z1571 93),(R Z2379 u112 112),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3976,Z847,Z847⟩,Z1578,(R u48 Z2385 48)⟩,⟨⟨(R u71 Z301 71),Z3575,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z976 u28 28),Z4067,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1783,Z2613⟩,⟨⟨Z477,Z3759,Z477,Z477⟩,(R u56 Z1170 56),(R u71 Z1999 71),(R Z2778 u53 53)⟩,⟨⟨(R u6 Z644 6),Z3884,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1372 u123 123),(R (R Z2193 u44 44) u59 59),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3425,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3996,Z882,Z882⟩,(R u1 Z1649 1),Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3619,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u93 Z1035 93),Z4114,(R u93 Z1035 93),(R u93 Z1035 93)⟩,(R Z1823 u44 44),Z2647⟩,⟨⟨Z507,Z3789,Z507,Z507⟩,(R u121 Z1246 121),(R (R (R Z2063 u100 100) u112 112) u120 120),Z2824⟩,⟨⟨(R u7 Z688 7),Z3908,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1426 u96 96),(R Z2221 u123 123),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z141,Z3483,Z141,Z141⟩,⟨Z909,(R Z4020 u100 100),Z909,Z909⟩,Z1696,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3656,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4139,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u117 Z1895 117),Z2663⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3833,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1293 u28 28) u58 58),(R u121 Z2102 121),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3934,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u93 Z1480 93) u125 125),(R Z2301 u46 46),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3514,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z942,Z4042,Z942,Z942⟩,(R Z1742 u100 100),(R Z2567 u58 58)⟩,⟨⟨Z442,Z3713,Z442,Z442⟩,(R u7 Z1129 7),(R u70 Z1949 70),(R u117 Z2730 117)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3867,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1339,Z2148,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z792,Z3950,Z792,Z792⟩,Z1526,(R Z2328 u125 125),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3980,Z856,Z856⟩,(R u32 Z1590 32),(R u48 Z2389 48)⟩,⟨⟨(R u71 Z309 71),Z3598,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z4074,Z986,Z986⟩,(R Z1794 u100 100),(R Z2618 u59 59)⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,(R u56 (R u32 Z1178 32) 56),(R u71 Z2004 71),(R u117 Z2787 117)⟩,⟨⟨(R u70 Z661 70),Z3896,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1404,Z2197,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3433,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z4002,Z892,Z892⟩,(R u1 Z1656 1),Z2425⟩,⟨⟨(R u1 Z370 1),Z3632,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1043 117),Z4121,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1854,Z2651⟩,⟨⟨Z516,Z3816,Z516,Z516⟩,(R u121 (R u93 Z1255 93) 121),(R u57 Z2072 57),(R u117 Z2845 117)⟩,⟨⟨(R u7 Z697 7),(R Z3916 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u93 Z1457 93),Z2259,Z3227⟩⟩,⟨⟨⟨Z164,Z3491,Z164,Z164⟩,⟨Z919,Z4025,Z919,Z919⟩,Z1704,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z412 65),Z3663,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z4152,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1912 6),Z2667⟩,⟨⟨Z560,Z3840,Z560,Z560⟩,Z1301,(R u121 Z2109 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,(R u32 Z1494 32),Z2306,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3524,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z949,Z4048,Z949,Z949⟩,Z1746,Z2586⟩,⟨⟨Z451,Z3719,Z451,Z451⟩,(R u71 Z1142 71),Z1958,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z610,Z3872,Z610,Z610⟩,(R (R Z1346 u28 28) u59 59),Z2161,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3958,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1540 32),Z2363,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3984,Z866,Z866⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2394⟩,⟨⟨(R u71 Z313 71),Z3610,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,(R Z4103 u100 100),Z998,Z998⟩,Z1798,Z2627⟩,⟨⟨Z493,Z3776,Z493,Z493⟩,(R (R Z1214 u96 96) u120 120),(R u48 Z2016 48),(R Z2805 u120 120)⟩,⟨⟨(R u70 Z670 70),Z3900,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1411,Z2203,Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3439,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z4010,Z897,Z897⟩,(R u65 Z1673 65),(R Z2431 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3642,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z4126,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1879,Z2655⟩,⟨⟨Z524,Z3825,Z524,Z524⟩,(R u121 (R u93 Z1261 93) 121),(R u57 Z2080 57),Z2850⟩,⟨⟨(R u7 Z704 7),Z3920,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u93 Z1465 93),(R (R Z2274 u100 100) u112 112),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3500,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z926,Z4031,Z926,Z926⟩,Z1715,Z2545⟩,⟨⟨Z425,Z3670,Z425,Z425⟩,⟨(R u70 Z1103 70),Z4165,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1924 6),Z2682⟩,⟨⟨Z574,Z3859,Z574,Z574⟩,(R Z1317 u122 122),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3942,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1500,Z2313,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3563,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z954,Z4054,Z954,Z954⟩,Z1752,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z459,Z3733,Z459,Z459⟩,(R u71 Z1150 71),(R u7 Z1968 7),Z2753⟩,⟨⟨(R u93 Z618 93),Z3876,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1354,(R Z2168 u122 122),Z3098⟩,⟨⟨(R u65 Z821 65),Z3962,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1552,(R Z2376 u112 112),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,(R Z3992 u100 100),Z875,Z875⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2399⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,(R Z4110 u100 100),Z1003,Z1003⟩,Z1812,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z501,Z3783,Z501,Z501⟩,(R u57 Z1225 57),(R u56 Z2023 56),(R u56 Z2813 56)⟩,⟨⟨(R u70 Z677 70),Z3904,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,Z2214,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z4014,Z902,Z902⟩,(R u65 Z1684 65),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4133,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u117 Z1886 117),(R u56 Z2659 56)⟩,⟨⟨Z528,Z3829,Z528,Z528⟩,Z1277,(R u121 Z2093 121),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R u93 Z1476 93) u125 125),(R Z2297 u46 46),Z3245⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3508,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z933,Z4037,Z933,Z933⟩,Z1725,(R Z2562 u58 58)⟩,⟨⟨Z433,Z3707,Z433,Z433⟩,(R u7 Z1118 7),(R u70 Z1941 70),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z578,Z3863,Z578,Z578⟩,(R Z1321 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3946,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u93 Z1514 93),(R Z2323 u125 125),Z3320⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3569,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z972 u28 28),Z4061,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1763,Z2604⟩,⟨⟨Z468,Z3754,Z468,Z468⟩,(R u71 Z1156 71),(R u7 Z1976 7),(R u56 Z2767 56)⟩,⟨⟨Z633,Z3880,Z633,Z633⟩,Z1362,Z2185,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z832 65),Z3968,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u93 Z1572 93),(R Z2381 u112 112),Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3977,Z849,Z849⟩,Z1579,(R u48 Z2386 48)⟩,⟨⟨(R u71 Z302 71),Z3577,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z977 u28 28),Z4068,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1784,(R Z2615 u59 59)⟩,⟨⟨Z478,Z3760,Z478,Z478⟩,(R u56 (R u32 Z1172 32) 56),(R u71 Z2000 71),(R u117 Z2784 117)⟩,⟨⟨(R u6 Z647 6),Z3885,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),(R (R Z2194 u44 44) u59 59),(R (R Z3129 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3427,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3997,Z884,Z884⟩,(R u1 Z1650 1),Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3620,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1037 117),Z4116,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1824 u44 44),(R u56 Z2648 56)⟩,⟨⟨Z510,Z3791,Z510,Z510⟩,(R u121 (R u93 Z1249 93) 121),Z2064,(R Z2832 u53 53)⟩,⟨⟨(R u7 Z691 7),Z3909,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1427 u96 96),(R Z2222 u123 123),Z3211⟩⟩,⟨⟨⟨Z161,Z3486,Z161,Z161⟩,⟨Z911,Z4021,Z911,Z911⟩,Z1698,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z408 65),Z3658,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4147,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1900 u69 69),(R u56 Z2664 56)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3835,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1295 u28 28) u58 58),(R u121 Z2104 121),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2302,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3515,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z945,Z4045,Z945,Z945⟩,(R Z1743 u100 100),Z2579⟩,⟨⟨Z443,Z3715,Z443,Z443⟩,(R u7 Z1130 7),(R u70 Z1950 70),(R u117 Z2736 117)⟩,⟨⟨(R Z602 u5 5),Z3868,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1343 u28 28),Z2150,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z795 1),(R Z3955 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1533 u96 96),Z2360,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3981,Z858,Z858⟩,(R u32 Z1595 32),(R u48 Z2390 48)⟩,⟨⟨(R u71 Z310 71),Z3599,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z987,Z4075,Z987,Z987⟩,(R Z1795 u100 100),(R Z2619 u59 59)⟩,⟨⟨Z486,Z3764,Z486,Z486⟩,(R u56 (R u32 Z1181 32) 56),Z2005,(R u117 Z2788 117)⟩,⟨⟨(R u70 Z664 70),Z3897,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1405,Z2198,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3434,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z4003,Z894,Z894⟩,(R u1 Z1659 1),Z2427⟩,⟨⟨(R u1 Z373 1),Z3633,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 (R u93 Z1045 93) 117),Z4122,(R u117 (R u93 Z1045 93) 117),(R u117 (R u93 Z1045 93) 117)⟩,(R Z1874 u5 5),(R u56 Z2652 56)⟩,⟨⟨Z519,Z3817,Z519,Z519⟩,(R u121 Z1257 121),(R u57 Z2074 57),(R u117 Z2846 117)⟩,⟨⟨(R u7 Z700 7),Z3917,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u93 Z1459 93),Z2265,Z3231⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3495,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z921,Z4026,Z921,Z921⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨Z417,Z3665,Z417,Z417⟩,⟨(R u70 Z1099 70),Z4155,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1915 6),Z2671⟩,⟨⟨Z562,Z3841,Z562,Z562⟩,Z1303,Z2112,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z739,Z3939,Z739,Z739⟩,(R u32 Z1496 32),Z2307,Z3291⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3528,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z950,(R Z4051 u100 100),Z950,Z950⟩,Z1748,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z453,Z3721,Z453,Z453⟩,(R u71 Z1144 71),(R u7 Z1962 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u93 Z612 93),Z3873,(R u93 Z612 93),(R u93 Z612 93)⟩,(R (R Z1347 u28 28) u59 59),(R Z2164 u122 122),Z3095⟩,⟨⟨(R u1 Z808 1),Z3959,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1541 32),Z2365,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3410,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3985,Z868,Z868⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2395⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3611,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,(R Z4104 u100 100),Z1000,Z1000⟩,Z1800,Z2630⟩,⟨⟨Z495,Z3778,Z495,Z495⟩,(R (R Z1215 u96 96) u120 120),(R u56 Z2017 56),Z2806⟩,⟨⟨(R u70 Z673 70),Z3901,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,Z2205,Z3199⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z4011,Z898,Z898⟩,(R u65 Z1675 65),(R Z2432 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3644,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4129,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u117 Z1881 117),Z2656⟩,⟨⟨Z525,Z3826,Z525,Z525⟩,Z1269,(R u57 Z2081 57),(R Z2857 u120 120)⟩,⟨⟨(R u7 Z706 7),Z3921,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u93 Z1466 93),(R (R Z2275 u100 100) u112 112),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3501,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z4032,Z928,Z928⟩,Z1716,Z2547⟩,⟨⟨Z427,Z3672,Z427,Z427⟩,⟨Z1105,Z4166,Z1105,Z1105⟩,(R Z1926 u46 46),Z2688⟩,⟨⟨Z575,Z3860,Z575,Z575⟩,(R Z1318 u122 122),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u32 Z751 32),Z3943,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1506 u29 29),Z2315,Z3317⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3564,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z957,Z4056,Z957,Z957⟩,Z1754,(R Z2593 u122 122)⟩,⟨⟨Z460,Z3735,Z460,Z460⟩,(R u71 Z1152 71),(R u7 Z1971 7),(R u56 Z2764 56)⟩,⟨⟨(R u93 Z622 93),Z3877,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1356,(R Z2169 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3965,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1553,(R Z2377 u112 112),Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3417,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3993,Z876,Z876⟩,Z1640,Z2401⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,(R Z4111 u100 100),Z1004,Z1004⟩,(R Z1820 u44 44),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z503,Z3784,Z503,Z503⟩,(R u57 Z1226 57),(R u56 (R u48 Z2025 48) 56),(R u56 Z2814 56)⟩,⟨⟨(R u70 Z679 70),Z3905,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1422 u96 96),(R Z2217 u123 123),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3456,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z4015,Z903,Z903⟩,(R Z1687 u113 113),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3652,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4134,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1889,(R u56 Z2660 56)⟩,⟨⟨Z532,Z3830,Z532,Z532⟩,Z1286,(R u121 Z2096 121),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u93 Z1477 93) u125 125),(R Z2298 u46 46),Z3246⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3509,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z4038,Z935,Z935⟩,Z1727,(R Z2563 u58 58)⟩,⟨⟨Z434,Z3708,Z434,Z434⟩,(R u7 Z1120 7),(R u70 Z1944 70),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z579,Z3864,Z579,Z579⟩,Z1322,Z2144,(R u121 Z2944 121)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3947,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u93 Z1516 93),(R Z2325 u125 125),Z3321⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3570,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z973 u28 28),Z4062,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1768,Z2606⟩,⟨⟨Z469,Z3756,Z469,Z469⟩,Z1158,(R u7 Z1977 7),(R u56 Z2768 56)⟩,⟨⟨(R u6 Z635 6),Z3881,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,Z2188,(R Z3104 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3973,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u93 Z1573 93),Z2382,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471394 ok2471394)
