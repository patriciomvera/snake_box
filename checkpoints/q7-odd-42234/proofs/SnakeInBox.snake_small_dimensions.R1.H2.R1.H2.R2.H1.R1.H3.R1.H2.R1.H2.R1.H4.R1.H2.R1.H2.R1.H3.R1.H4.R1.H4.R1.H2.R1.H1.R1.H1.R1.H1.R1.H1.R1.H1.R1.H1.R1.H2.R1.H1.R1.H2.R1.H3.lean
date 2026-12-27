import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2470824 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129789599792) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 15435874311) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665325) (lf 119311441764505)) (node (node (lf 385055) (lf 140754603065534) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 12080185396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 3615931174303144902723) (lf 69825364451359)) (node (node (lf 6641530511650192507012) (lf 3178789) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 139654889193596) (lf 62125695672361) (lf 62125695672361)) (lf 1486237360290627659) (lf 59380406698052)) (node (node (lf 6241361947) (lf 3285391) (lf 6241361947) (lf 6241361947)) (lf 104465551376534) (lf 1080978823360118928) (lf 129757540335786))) (node (node (node (lf 873787397950718084) (lf 9445818464107210014928) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 1432179320012783646) (lf 414381199000682522)) (node (node (lf 270353) (lf 2105597) (lf 270353) (lf 270353)) (node (lf 12550791339) (lf 131953878499386) (lf 12550791339) (lf 12550791339)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 118208171532435) (lf 3178809) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 8117414157133615939732) (lf 11274616837) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622825) (lf 14430134467) (lf 16175177933))) (node (node (node (lf 1237127) (lf 141303956185273) (lf 1237127) (lf 1237127)) (node (lf 10846892702916925472774) (lf 16643981329) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17114325167) (lf 51133398294605)) (node (node (lf 5570256915) (lf 3227913) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 126458065109076) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 14832836769)) (node (node (lf 101715094462613) (lf 3342661) (lf 101715094462613) (lf 101715094462613)) (lf 33538930286629) (lf 15906480325) (lf 8781695141208057757862)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 279256166205636650) (lf 121510330785989) (lf 69826572574823))) (node (node (node (lf 9887797121271134814212) (lf 140754468831420) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339370061861) (lf 136349643374616) (lf 31339370061861) (lf 31339370061861)) (lf 12416589985) (lf 121510733455517)) (node (node (lf 46731190542357) (lf 3195157) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 138553095848026) (lf 7449600047) (lf 7449600047)) (lf 1035941177349128326) (lf 6913024035)) (node (node (lf 10404368998033204142098) (lf 3293533) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6936804533563976614036) (lf 16040730831) (lf 1117020816129425576)) (node (node (lf 2617548835) (lf 11274616839) (lf 2617548835) (lf 2617548835)) (lf 846779546229620890) (lf 51682885648406) (lf 140203907735759)))) (node (node (node (node (lf 548883) (lf 132507192107185) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 16643981319) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 16711885013)) (node (node (lf 1302673) (lf 17249067261) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235326147) (lf 12913288357382577569822)) (node (node (lf 7822230220957885309060) (lf 3211559) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702701) (lf 13893214411) (lf 130307766132963)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 5704933443) (lf 62129722662989))) (node (node (node (lf 303109) (lf 9445818464106941382832) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 122610379350171)) (node (node (lf 1319057) (lf 2105585) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 14227767368) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 3309881) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 6241755205) (lf 61029808136231)) (node (node (lf 6375612447) (lf 12482723845) (lf 6375612447) (lf 6375612447)) (lf 16711622837) (lf 8043744303020015894674) (lf 15906676909))) (node (node (node (lf 40134926082057) (lf 140754200363192) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 17046683665) (lf 127004935774371) (lf 127004935774371)) (lf 12819341473) (lf 68725718605853)) (node (node (lf 14161191059) (lf 3195149) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 139652204838996) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 14564335777)) (node (node (lf 6789122479188201341064) (lf 3162443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524986900) (lf 5436465223) (lf 132506789404901)) (node (node (lf 8191210140627843104918) (lf 16643981317) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279255615845777434) (lf 121510330671253) (lf 69826572574767))) (node (node (node (lf 1286277) (lf 1153060608667254972) (lf 1286277) (lf 1286277)) (node (lf 252224121671548936) (lf 102265856147496) (lf 252224121671548936) (lf 252224121671548936)) (lf 1153025970829459632) (lf 16980353237)) (node (node (lf 83418980732527781374738436) (lf 3211543) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 136354743648356) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 15369789635)) (node (node (lf 102814874558611) (lf 3277151) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 14966972615) (lf 16040960203)) (node (node (lf 3422871587) (lf 12482723847) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 122610110881991) (lf 16040911023)))) (node (node (node (node (lf 1335429) (lf 132507191877809) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 17046683655) (lf 55528894341157) (lf 55528894341157)) (lf 16980091053) (lf 1117012018962530456)) (node (node (lf 1433735) (lf 17249067257) (lf 1433735) (lf 1433735)) (node (lf 1342104577746755618) (lf 138550545711156) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 14161633475) (lf 14967070879)) (node (node (lf 10256524826167014998022) (lf 3162411) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11879686313) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 10537361557) (lf 1089543) (lf 10537361557) (lf 10537361557)) (lf 1515701) (lf 5839151123) (lf 68726792429645))) (node (node (node (lf 1351813) (lf 679987) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 14630469649) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 2089151) (lf 122610245001371)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 15435874376) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 14967087265)) (node (node (lf 2066179465188917542920) (lf 3211583) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 1466531) (lf 14027432139) (lf 60480052314150)) (node (node (lf 4228112407) (lf 14227767301) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 46734814781461) (lf 132507057823949))) (node (node (node (lf 684626317392527492) (lf 2072701) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419427) (lf 102264782405656) (lf 11745419427) (lf 11745419427)) (lf 17248542905) (lf 12839492372788973043740)) (node (node (lf 12013756563) (lf 3326221) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 131955757547606) (lf 3288719403) (lf 3288719403)) (lf 98530627489893313900199942) (lf 1153043565163184288)) (node (node (lf 7969822190145161576584) (lf 3178833) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447603) (lf 6375989323) (lf 132506789404841)) (node (node (lf 10805829785) (lf 17046683653) (lf 10805829785) (lf 10805829785)) (lf 103916399583387) (lf 972894631594852500) (lf 13503584177088541343790))) (node (node (node (lf 1679517) (lf 8523726910) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 1153024871049330848) (lf 139103053717709)) (node (node (lf 117108257235091) (lf 3195163) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (lf 360328107062231048) (lf 15504007331)) (node (node (lf 120407194820755) (lf 3228003) (lf 120407194820755) (lf 120407194820755)) (lf 12416508055) (lf 1712209) (lf 15906463915)) (node (node (lf 11208532131) (lf 14227767303) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 999917878962176198) (lf 140203773452463)))) (node (node (node (node (lf 1597575) (lf 141303419347153) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 11274616849) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 52232909905947)) (node (node (lf 1695919) (lf 17249050873) (lf 1695919) (lf 1695919)) (node (lf 11611234467) (lf 117660227125306) (lf 11611234467) (lf 11611234467)) (lf 55530236715075) (lf 17114587343)) (node (node (lf 10671562903) (lf 3309867) (lf 10671562903) (lf 10671562903)) (lf 8855234388183685070992) (lf 981897982156300482) (lf 1062977070778040516)) (node (node (lf 12684894365) (lf 1089553) (lf 12684894365) (lf 12684894365)) (lf 1515689) (lf 14698586323) (lf 13429788193594314162220))) (node (node (node (lf 188423) (lf 1728691) (lf 188423) (lf 188423)) (node (lf 25841275035683) (lf 15435874321) (lf 25841275035683) (lf 25841275035683)) (lf 12819325087) (lf 999920078253801626)) (node (node (lf 1812127763) (lf 3326211) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 17046683720) (lf 11879686315) (lf 11879686315)) (lf 1026932878448541828) (lf 14966988961)) (node (node (lf 252219172996694024) (lf 3178821) (lf 252219172996694024) (lf 252219172996694024)) (lf 1482805) (lf 14027432133) (lf 131407143526599)) (node (node (lf 10805829783) (lf 14630469637) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 46734747664404) (lf 139104127590605))) (node (node (node (lf 630801) (lf 8389361724) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 119856968712216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17248526521) (lf 16980353243)) (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 125358956118106) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 6913040483)) (node (node (lf 50029859659795) (lf 3178845) (lf 50029859659795) (lf 50029859659795)) (lf 103916265447589) (lf 7449862223) (lf 136904835899561)) (node (node (lf 10805813401) (lf 1105937) (lf 10805813401) (lf 10805813401)) (lf 102816351084699) (lf 52232641470535) (lf 16175194287))) (node (node (node (lf 385041) (lf 141304358887615) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 136350717116456) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 52232909938767)) (node (node (lf 99516339658901) (lf 3211553) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 138554572243056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 43985364615176) (lf 59930162520133)) (node (node (lf 981871590655615122) (lf 3244397) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954128038) (lf 12396716465226540187664) (lf 15235375275)) (node (node (lf 12013854883) (lf 14630469639) (lf 12013854883) (lf 12013854883)) (lf 12685107381) (lf 999917878962077846) (lf 62129856946225))))) (node (node (node (node (node (lf 286725) (lf 62129655382064) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 16711885015)) (node (node (lf 647199) (lf 140754602934462) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 116560312827956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 7822122132367603810436) (lf 3195173) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11215841098488869093392) (lf 1486237360290619458) (lf 59380406698020)) (node (node (lf 2214830101) (lf 3309935) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 1728595) (lf 130857051963562))) (node (node (node (lf 1089541) (lf 9445818464107210014896) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 1432213954964701214) (lf 423388398255423514)) (node (node (lf 401425) (lf 17249018097) (lf 401425) (lf 401425)) (node (lf 12550758563) (lf 136351925076026) (lf 12550758563) (lf 12550758563)) (lf 55531042054213) (lf 140202699612319)) (node (node (lf 14429642899) (lf 3211577) (lf 14429642899) (lf 14429642899)) (lf 3959840803) (lf 5436448837) (lf 1892455)) (node (node (lf 1302559) (lf 11275378728) (lf 1302559) (lf 1302559)) (lf 16711622809) (lf 14430134419) (lf 16175177901))) (node (node (node (lf 1368199) (lf 141303956054201) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 16644186232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17114325151) (lf 68725718605909)) (node (node (lf 10134659219) (lf 3293449) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 14832771233)) (node (node (lf 119307817394327) (lf 3162439) (lf 119307817394327) (lf 119307817394327)) (lf 31339638464533) (lf 15906611405) (lf 1044962122311188646)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 279256166205636634) (lf 121510330785941) (lf 62129856897103))) (node (node (node (lf 1286289) (lf 140754468700348) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (lf 17248493745) (lf 139103053766861)) (node (node (lf 46732801155093) (lf 3227925) (lf 46732801155093) (lf 46732801155093)) (node (lf 4058562945784431853606) (lf 139652607492186) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1035945575395639430) (lf 13060754226330580041762)) (node (node (lf 87421711769747) (lf 3342685) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571364) (lf 13893198023) (lf 1117024664621465768)) (node (node (lf 2885984291) (lf 11275395112) (lf 2885984291) (lf 2885984291)) (lf 855786745484361882) (lf 47834259308566) (lf 140203907735727)))) (node (node (node (node (lf 548899) (lf 141303419363561) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 16644104312) (lf 29140078370853) (lf 29140078370853)) (lf 12685058221) (lf 14564368537)) (node (node (lf 1433745) (lf 17249067261) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 14967070935)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 120410282221763) (lf 128108474425541)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 5704933395) (lf 62129722662957))) (node (node (node (lf 565253) (lf 9445818463007429755056) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 121510733439131)) (node (node (lf 1450129) (lf 3162371) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 14362001480) (lf 7315234859) (lf 7315234859)) (lf 97926681115941660810297348) (lf 14967087321)) (node (node (lf 13745439023113) (lf 3277117) (lf 13745439023113) (lf 13745439023113)) (lf 12148170915) (lf 7315497029) (lf 60480052543558)) (node (node (lf 2080595991) (lf 12483338298) (lf 2080595991) (lf 2080595991)) (lf 101716973658265) (lf 1744981) (lf 16980484301))) (node (node (node (lf 79790579942186610048679940) (lf 140754200232120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745435815) (lf 17046839422) (lf 11745435815) (lf 11745435815)) (lf 17248542909) (lf 68725718556749)) (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 119861129461846) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 1153043565163249872)) (node (node (lf 7969714099905612644488) (lf 3195211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 252230719546621972) (lf 6376005711) (lf 136904835916005)) (node (node (lf 1318945) (lf 16644087928) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 990910679573217476) (lf 69826438291535))) (node (node (node (lf 1417349) (lf 2089087) (lf 1417349) (lf 1417349)) (node (lf 252227970163589128) (lf 11274879016) (lf 252227970163589128) (lf 252227970163589128)) (lf 1153025970829459616) (lf 14832803997)) (node (node (lf 83418980840616371454885892) (lf 3227927) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040468655) (lf 138553766936676) (lf 16040468655) (lf 16040468655)) (lf 44535120453641) (lf 15369789603)) (node (node (lf 120407060603027) (lf 3318163) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 16040714439) (lf 16040960171)) (node (node (lf 6644097059) (lf 12483354682) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 122609976631447) (lf 17114718415)))) (node (node (node (node (lf 1597573) (lf 141303419347177) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091037) (lf 1794139)) (node (node (lf 1695879) (lf 17249067249) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 139650057355316) (lf 102816082665643) (lf 102816082665643)) (lf 8338874188302428700867) (lf 14967038159)) (node (node (lf 10256777031044682629126) (lf 3195179) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 132503030833321) (lf 13893198019) (lf 130307766132901)) (node (node (lf 12684861595) (lf 1106053) (lf 12684861595) (lf 12684861595)) (lf 12416622761) (lf 6107586627) (lf 68726792429613))) (node (node (node (lf 1613957) (lf 6577340466) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 14630920282) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325167) (lf 120410684874907)) (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 16107044936) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 14967054545)) (node (node (lf 144128933447761928) (lf 3277119) (lf 144128933447761928) (lf 144128933447761928)) (lf 1466515) (lf 13758980293) (lf 128108608643271)) (node (node (lf 6375596055) (lf 14228168788) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 51132995510293) (lf 132507057823917))) (node (node (node (lf 756683911430455428) (lf 68726792364093) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338427555) (lf 10201137176) (lf 127005338427555) (lf 127005338427555)) (lf 12819243169) (lf 12839492372788570325020)) (node (node (lf 14161240211) (lf 3162383) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (lf 98531217785703672605851654) (lf 1153043564894748832)) (node (node (lf 7969822190145161560200) (lf 3211601) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973740197) (lf 7449731147) (lf 136904835915945)) (node (node (lf 10805829785) (lf 17046741118) (lf 10805829785) (lf 10805829785)) (lf 105015911276715) (lf 990909030104334484) (lf 16175194343))) (node (node (node (lf 1679533) (lf 8523595838) (lf 1679533) (lf 1679533)) (node (lf 128104984289447) (lf 125355600674856) (lf 128104984289447) (lf 128104984289447)) (lf 1597507) (lf 139103053717661)) (node (node (lf 99516339626131) (lf 3244315) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 360328107062231048) (lf 1859779)) (node (node (lf 120409073901723) (lf 3309923) (lf 120409073901723) (lf 120409073901723)) (lf 12819259559) (lf 62127843418185) (lf 16040878283)) (node (node (lf 11476967587) (lf 14228185172) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 8191327264458147414166) (lf 9372026984762097385646)))) (node (node (node (node (lf 1335443) (lf 132507057660081) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 11275477032) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 423388948615282762)) (node (node (lf 927837191354318982) (lf 17249050873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550774955) (lf 119859250413626) (lf 12550774955) (lf 12550774955)) (lf 46734412128323) (lf 17114587295)) (node (node (lf 118208171548823) (lf 3178801) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 1679437) (lf 1062977070778040484)) (node (node (lf 12684861589) (lf 1187973) (lf 12684861589) (lf 12684861589)) (lf 1515673) (lf 14295916739) (lf 13429788191944442740780))) (node (node (node (lf 319495) (lf 15168323762) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 15436226662) (lf 56627600613411) (lf 56627600613411)) (lf 17114325179) (lf 990912328639266970)) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 117661971955796) (lf 11611234469) (lf 11611234469)) (lf 1026937276495052932) (lf 17248805025)) (node (node (lf 252219172996677640) (lf 3195205) (lf 252219172996677640) (lf 252219172996677640)) (lf 33538661834789) (lf 14832771277) (lf 131407143297191)) (node (node (lf 12819112095) (lf 14630821978) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 50583239688212) (lf 139104127590573))) (node (node (node (lf 237573) (lf 68726725247036) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 12685025441) (lf 14832853149)) (node (node (lf 46730922074131) (lf 3293455) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 126458467762266) (lf 7449468971) (lf 7449468971)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 50031738740763) (lf 3195229) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447573) (lf 4058707078566841499718) (lf 136905372803241)) (node (node (lf 1319069) (lf 1187975) (lf 1319069) (lf 1319069)) (lf 855787295844221098) (lf 47834326425623) (lf 140203907735783))) (node (node (node (lf 647185) (lf 141304358756543) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 138549740404776) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 69825364451415)) (node (node (lf 117108525703317) (lf 3244321) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 59930162520101)) (node (node (lf 981886983952629915) (lf 3309933) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954128022) (lf 14027448525) (lf 130857723248842)) (node (node (lf 15235080355) (lf 14630838362) (lf 15235080355) (lf 15235080355)) (lf 12685107373) (lf 999917328870719638) (lf 62129789829200))))) (node (node (node (node (node (lf 286727) (lf 141303419363565) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 16107044871) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 14564384921)) (node (node (lf 647215) (lf 1153061708313116862) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 117659824472116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 7822230218758660702340) (lf 3227941) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11216124826914795126800) (lf 113813212455107) (lf 55531914428452)) (node (node (lf 4093911069) (lf 3342703) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 5839167571) (lf 1941613))) (node (node (node (lf 73733) (lf 8892402629997261095088) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 589841) (lf 99517413531813) (lf 99517413531813)) (lf 1564859) (lf 122610379350227)) (node (node (lf 663569) (lf 17249018097) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 138550948364346) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 140202699579599)) (node (node (lf 14429708439) (lf 3227961) (lf 14429708439) (lf 14429708439)) (lf 3959840787) (lf 6241787981) (lf 61029808365607)) (node (node (lf 2214846487) (lf 12080021509) (lf 2214846487) (lf 2214846487)) (lf 12416622761) (lf 14698569923) (lf 16980484325))) (node (node (node (lf 1630343) (lf 136904835801273) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 16912449553) (lf 96218610196643) (lf 96218610196643)) (lf 12819341497) (lf 51133398294557)) (node (node (lf 10403094675) (lf 3326217) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 136353669906516) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 17248788641)) (node (node (lf 119309428007063) (lf 3227975) (lf 119309428007063) (lf 119309428007063)) (lf 33538661720085) (lf 8707854109071898132676) (lf 1071984270166769830)) (node (node (lf 14966579351) (lf 16107044869) (lf 14966579351) (lf 14966579351)) (lf 279256166205571098) (lf 121510599237829) (lf 62129856897071))) (node (node (node (lf 1417361) (lf 1153060608667254972) (lf 1417361) (lf 1417361)) (node (lf 2066251531580122365960) (lf 139648178307096) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17248493729) (lf 139103053766813)) (node (node (lf 46732801187861) (lf 3277077) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 126459138850916) (lf 11879702699) (lf 11879702699)) (lf 1035945575865442438) (lf 15504023779)) (node (node (lf 102815008792731) (lf 3162463) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 14966972619) (lf 1117024664621449384)) (node (node (lf 3422855203) (lf 12080021511) (lf 3422855203) (lf 3422855203)) (lf 1548349) (lf 51682885550102) (lf 17114718439)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192074449) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 16912449543) (lf 55528357437477) (lf 55528357437477)) (lf 12685058205) (lf 136903762026649)) (node (node (lf 1695889) (lf 141304358969585) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 131953475846196) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14161600707) (lf 14967070927)) (node (node (lf 47830433718291) (lf 3309863) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849705) (lf 13758980291) (lf 128108474425509)) (node (node (lf 6241624093) (lf 57349) (lf 6241624093) (lf 6241624093)) (lf 1405154423310975000) (lf 6107619411) (lf 68727060930637))) (node (node (node (lf 1122437) (lf 811091) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 14362001425) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564847) (lf 121510733373595)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 14630469704) (lf 3288703013) (lf 3288703013)) (lf 97926681115943859833552900) (lf 14967087313)) (node (node (lf 31337759301653) (lf 3309885) (lf 31337759301653) (lf 31337759301653)) (lf 12148170899) (lf 7315628109) (lf 60480052543526)) (node (node (lf 4228112411) (lf 589829) (lf 4228112411) (lf 4228112411)) (lf 136901614280873) (lf 51132995625029) (lf 16980484269))) (node (node (node (lf 79791760533807327459983364) (lf 136904768684216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 92369177608216) (lf 127005338443943) (lf 127005338443943)) (lf 12819308721) (lf 68725718556701)) (node (node (lf 12013723795) (lf 3260685) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 125358687682646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687883331) (lf 999920078052524192)) (node (node (lf 7969822190145161576596) (lf 3244363) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270245118056103956) (lf 7449747535) (lf 128108608659625)) (node (node (lf 1297054836638056464) (lf 16912449541) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 103916399648939) (lf 8117540287063797563540) (lf 69826438291503))) (node (node (node (lf 1679493) (lf 69826438225983) (lf 1679493) (lf 1679493)) (node (lf 252227970163572744) (lf 116559507521576) (lf 252227970163572744) (lf 252227970163572744)) (lf 1153025970829394080) (lf 16980353229)) (node (node (lf 86321931657363) (lf 3277079) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 139653278580836) (lf 11745452199) (lf 11745452199)) (lf 44535120437257) (lf 1892579)) (node (node (lf 120409073885339) (lf 3342687) (lf 120409073885339) (lf 120409073885339)) (lf 12819308711) (lf 16040845519) (lf 15906660555)) (node (node (lf 6644129827) (lf 589831) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 118211661586583) (lf 17114718383)))) (node (node (node (node (lf 1204359) (lf 132507057856721) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 10200743953) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 52233044189211)) (node (node (lf 1433759) (lf 17249067249) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 12482838586) (lf 11745468587) (lf 11745468587)) (lf 1613893) (lf 17114587351)) (node (node (lf 10268893331) (lf 3244331) (lf 10268893331) (lf 10268893331)) (lf 16174686381) (lf 14698537163) (lf 128108474179749)) (node (node (lf 14832345243) (lf 139269) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 6107586579) (lf 13429788193594314358828))) (node (node (node (lf 1105927) (lf 1859795) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 15301640209) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325151) (lf 999920078253867210)) (node (node (lf 3422724115) (lf 3260675) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 16643981384) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 17248805081)) (node (node (lf 252219172996694036) (lf 3309887) (lf 252219172996694036) (lf 252219172996694036)) (lf 12550824099) (lf 14832738507) (lf 128108608643239)) (node (node (lf 6375858207) (lf 14362001413) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 50583239802948) (lf 139104396091597))) (node (node (node (lf 237585) (lf 8389492828) (lf 237585) (lf 237585)) (node (lf 15503515811) (lf 116558433779736) (lf 15503515811) (lf 15503515811)) (lf 17248542897) (lf 14832853205)) (node (node (lf 7748434236364146507923) (lf 3211535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 98531217821735768159698950) (lf 1153042465383121056)) (node (node (lf 1269787) (lf 3293521) (lf 1269787) (lf 1269787)) (lf 103915996995749) (lf 6375989319) (lf 136905372803301)) (node (node (lf 1319071) (lf 139271) (lf 1319071) (lf 1319071)) (lf 105015911276699) (lf 990910679573102740) (lf 17114734831))) (node (node (node (lf 918828892453732484) (lf 69826371108926) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 126455112319016) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 117108525670547) (lf 3277083) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 40136872591368) (lf 1859747)) (node (node (lf 120409073868947) (lf 3178861) (lf 120409073868947) (lf 120409073868947)) (lf 12819259543) (lf 12396576851988690042896) (lf 16040878251)) (node (node (lf 15235063971) (lf 14362001415) (lf 15235063971) (lf 15235063971)) (lf 11658617006051033448476) (lf 999917878962176150) (lf 1974385)))) (node (node (node (node (lf 1597587) (lf 141303419314385) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 12080021521) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 423388948615282714)) (node (node (lf 1187857) (lf 17249050865) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 125356808634426) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 14429659287) (lf 3211569) (lf 14429659287) (lf 14429659287)) (lf 3959857203) (lf 5167996997) (lf 1044961022799544484)) (node (node (lf 14832345237) (lf 10200743941) (lf 14832345237) (lf 14832345237)) (lf 2039993) (lf 14295916691) (lf 16175177957))) (node (node (node (lf 581639) (lf 2039929) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 16107044881) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 999919527894007962)) (node (node (lf 5570224147) (lf 3178761) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 14832836817)) (node (node (lf 88520954929301) (lf 3227973) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834773) (lf 15906513101) (lf 1071984270166999238)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 34638710399003) (lf 119311307530437) (lf 9298240007367613317292))) (node (node (node (lf 630813) (lf 141304224653533) (lf 630813) (lf 630813)) (node (lf 22542605918217) (lf 126454038577176) (lf 22542605918217) (lf 22542605918217)) (lf 17248526513) (lf 121510733455565)) (node (node (lf 46732801122323) (lf 3326223) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 131956025983066) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 50031738707987) (lf 3244381) (lf 50031738707987) (lf 50031738707987)) (lf 101716973625493) (lf 14027448519) (lf 1117024664621465828)) (node (node (lf 1319065) (lf 10200743943) (lf 1319065) (lf 1319065)) (lf 855787295844221082) (lf 52232641372183) (lf 132507192058063))) (node (node (node (lf 253959) (lf 140203773386943) (lf 253959) (lf 253959)) (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 117110136316053) (lf 3277089) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688749) (lf 138555109113976) (lf 62125695688749) (lf 62125695688749)) (lf 50033081278531) (lf 55531981545509)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (lf 101167016493206) (lf 16174948559) (lf 130857723248810)) (node (node (lf 12013887651) (lf 15301640199) (lf 12013887651) (lf 12013887651)) (lf 12685107357) (lf 14564384981) (lf 62129789829168))))) (node (node (node (node (node (lf 286739) (lf 132507192107217) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 16107233392) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 136903762043033)) (node (node (lf 9961593105864873607174) (lf 140203706269886) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 119858847760436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161584323) (lf 12913148743045081579550)) (node (node (lf 7822230220957683957892) (lf 3309861) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11216124826914660876304) (lf 120410416455883) (lf 59380406452260)) (node (node (lf 6241394717) (lf 3252619) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 6107603027) (lf 68727060930661))) (node (node (node (lf 172037) (lf 9445818464107209818288) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 1187912) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 122610379350219)) (node (node (lf 1187977) (lf 2105593) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 140202699579551)) (node (node (lf 7895918115861830975622) (lf 3277113) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482931) (lf 7315529805) (lf 56631493189671)) (node (node (lf 4228128799) (lf 12080685108) (lf 4228128799) (lf 4228128799)) (lf 12416622745) (lf 14698569875) (lf 15906676941))) (node (node (node (lf 1122313) (lf 140754200363224) (lf 1122313) (lf 1122313)) (node (lf 11342766243) (lf 16912621692) (lf 11342766243) (lf 11342766243)) (lf 12819341489) (lf 68725718605901)) (node (node (lf 12013707411) (lf 3178765) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 138552693194836) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 17248755921)) (node (node (lf 101715631349909) (lf 3342663) (lf 101715631349909) (lf 101715631349909)) (lf 270246767524986916) (lf 1695823) (lf 1071983720075411622)) (node (node (lf 14966841503) (lf 16107217008) (lf 14966841503) (lf 14966841503)) (lf 270248416591036442) (lf 119311307415701) (lf 69826572574799))) (node (node (node (lf 1679505) (lf 139104060407996) (lf 1679505) (lf 1679505)) (node (lf 252227970163589156) (lf 98967321215016) (lf 252227970163589156) (lf 252227970163589156)) (lf 855787295642878112) (lf 14832804045)) (node (node (lf 83417800140907063963435012) (lf 3162391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 131956697071716) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 1876195)) (node (node (lf 120407194837147) (lf 3211615) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 16040714443) (lf 16040960227)) (node (node (lf 6644080675) (lf 12080701492) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 423386199232135190) (lf 16040911055)))) (node (node (node (node (lf 1204357) (lf 132507192074417) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 16912539772) (lf 55528894308389) (lf 55528894308389)) (lf 16980091061) (lf 16711884953)) (node (node (lf 1302663) (lf 17249067257) (lf 1302663) (lf 1302663)) (node (lf 1342104577880981547) (lf 136351522422836) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15235342531) (lf 17114587355)) (node (node (lf 47830836387863) (lf 3326247) (lf 47830836387863) (lf 47830836387863)) (lf 16174686383) (lf 14698520779) (lf 130307497681093)) (node (node (lf 10805813403) (lf 1105925) (lf 10805813403) (lf 10805813403)) (lf 1405189058262794264) (lf 5839151171) (lf 68727060930605))) (node (node (node (lf 1220741) (lf 811059) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 14362484822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564831) (lf 122610245066955)) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 15301640264) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 17248805085)) (node (node (lf 31337759301641) (lf 3162431) (lf 31337759301641) (lf 31337759301641)) (lf 1532083) (lf 3984911095072614334532) (lf 56631426072614)) (node (node (lf 6375596059) (lf 1089608) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 51132995624981) (lf 139104396091621))) (node (node (node (lf 79791760605864921497911300) (lf 1153058409375531192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503532199) (lf 98966247473176) (lf 15503532199) (lf 15503532199)) (lf 12819308705) (lf 12839352759550854397980)) (node (node (lf 14161207443) (lf 3293453) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 1153043565163249824)) (node (node (lf 7969822186296669536392) (lf 3342667) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524872212) (lf 5302214727) (lf 136905372803303)) (node (node (lf 10805829789) (lf 16912523388) (lf 10805829789) (lf 10805829789)) (lf 103916399648923) (lf 990910679573217428) (lf 13503521126143398363182))) (node (node (node (lf 1417373) (lf 8523726942) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 117659019165736) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970560958624) (lf 16980353181)) (node (node (lf 99516071190675) (lf 3162395) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 131956831289446) (lf 12819226795) (lf 12819226795)) (lf 43985364631620) (lf 15504007363)) (node (node (lf 102815008776339) (lf 3195235) (lf 102815008776339) (lf 102815008776339)) (lf 12819308695) (lf 8781650092566125297862) (lf 15906660523)) (node (node (lf 3615787041520735256611) (lf 1105992) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860061) (lf 122609976533143) (lf 140203773452495)))) (node (node (node (node (lf 1335431) (lf 132507057856689) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 10201735192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100905971869) (lf 51133398278171)) (node (node (lf 1695903) (lf 2105599) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (lf 46734143692867) (lf 14967038111)) (node (node (lf 118207768879251) (lf 3260715) (lf 118207768879251) (lf 118207768879251)) (lf 16174686377) (lf 14698504387) (lf 130307497435301)) (node (node (lf 10805813397) (lf 1187845) (lf 10805813397) (lf 10805813397)) (lf 16711622837) (lf 14430150867) (lf 13429734148748914294828))) (node (node (node (lf 73735) (lf 1859763) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 15302008932) (lf 1368103) (lf 1368103)) (lf 12819325103) (lf 999920078253867162)) (node (node (lf 5570207763) (lf 3293443) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 16912449608) (lf 7315365933) (lf 7315365933)) (lf 954875284410613892) (lf 14967054497)) (node (node (lf 252215324504653832) (lf 3350935) (lf 252215324504653832) (lf 252215324504653832)) (lf 12550824083) (lf 15906480331) (lf 131407277777063)) (node (node (lf 10805829787) (lf 14362386518) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 50583239802900) (lf 139104396091565))) (node (node (node (lf 368657) (lf 8389492796) (lf 368657) (lf 368657)) (node (lf 15503581351) (lf 117657945423896) (lf 15503581351) (lf 15503581351)) (lf 12685090993) (lf 14832853197)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 139652339056726) (lf 7449485359) (lf 7449485359)) (lf 118211393151171) (lf 1859683)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (lf 99517816152213) (lf 7449731143) (lf 132506789388457)) (node (node (lf 10805813401) (lf 1187847) (lf 10805813401) (lf 10805813401)) (lf 105015911211163) (lf 1761367) (lf 16175194319))) (node (node (node (lf 253969) (lf 141304358887647) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 131952670539816) (lf 128104447402121) (lf 128104447402121)) (lf 5033730115) (lf 1826911)) (node (node (lf 117110136283283) (lf 3178785) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 136355548954736) (lf 16040583343) (lf 16040583343)) (lf 43985364631560) (lf 1876069)) (node (node (lf 837756402579759250) (lf 3195245) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819161239) (lf 12396716465226540220432) (lf 16040681643)) (node (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (lf 11658900734477227884572) (lf 972895731106496662) (lf 62129856946257)))) (node (node (node (node (lf 1597603) (lf 132506789224625) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 12080783412) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705567) (lf 423388948615217178)) (node (node (lf 139273) (lf 17249050865) (lf 139273) (lf 139273)) (node (lf 11745452195) (lf 126456320278586) (lf 11745452195) (lf 11745452195)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 10671546515) (lf 3309873) (lf 10671546515) (lf 10671546515)) (lf 3557187619) (lf 6241755211) (lf 1062975421309026468)) (node (node (lf 14832607389) (lf 10201636888) (lf 14832607389) (lf 14832607389)) (lf 12416524441) (lf 14698602707) (lf 16980517101))) (node (node (node (lf 1122439) (lf 141303956185305) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 16107315312) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 1810525)) (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 15906218155) (lf 125358553464916) (lf 15906218155) (lf 15906218155)) (lf 1026937276964839556) (lf 17248788697)) (node (node (lf 84122774184073) (lf 3293509) (lf 84122774184073) (lf 84122774184073)) (lf 29140480991253) (lf 14832738501) (lf 1071984270166999206)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 119311307530389) (lf 1957999))) (node (node (node (lf 630829) (lf 140754468831452) (lf 630829) (lf 630829)) (node (lf 31338833174537) (lf 131951596797976) (lf 31338833174537) (lf 31338833174537)) (lf 17248526497) (lf 139103053766869)) (node (node (lf 29139004497941) (lf 3178773) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 136354072559706) (lf 7449468967) (lf 7449468967)) (lf 963883583311200390) (lf 6913024067)) (node (node (lf 10404224882845128286226) (lf 3277149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 14966989007) (lf 1080992019110461608)) (node (node (lf 1335331) (lf 10201653272) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 51682885648454) (lf 132507192058031))) (node (node (node (lf 647175) (lf 140754603065566) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 102266661453876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 69825364451407)) (node (node (lf 117110136348821) (lf 3326241) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695688745) (lf 139654620758136) (lf 62125695688745) (lf 62125695688745)) (lf 1486230763086635074) (lf 59930162274341)) (node (node (lf 4093878299) (lf 3162479) (lf 4093878299) (lf 4093878299)) (lf 104465954029718) (lf 16174948557) (lf 130857723052202)) (node (node (lf 15235113123) (lf 15301927012) (lf 15235113123) (lf 15235113123)) (lf 16980091067) (lf 136903762043093) (lf 508967238280806448))))))
set_option maxRecDepth 524288 in
private def p2470824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16da649c43108dd32460718348991f128c3804bdf8b3e2f7a4c1c0870f9e236c4b58982991b26244a44c8b890a14cc25e4c8983e20dc41b34c878b3218da5e8c89f190e2eac3da8bd0990f218c43086731801308e2bf8c22990b0e64641c24f050d2eae2098baa990314f429c871898ff167c2cb867498fb1f7c129873e98f70e641bc4c7998f219b43dc885e98f32f6c63a4c7783b619bc3674c7590be21843378baa98e72d2428c4c1f89ba307a638c53f096d31be2d084db0e7a17ec3ef87dd024a026a636c603159931ae29f84bc98cb02a40568a2f0c061b4a598cc650f721eec5984c698dca1c72633cc650f6e1ed4598cb3100ea104c4314c6590be21842088b3098c70e14630c0490275317e2cf863d0c6a17ec065866502ed31760dc81c308d92cc63328b3098b710c44414c59876207740a84c57881e0d925e1c6011785315634986ca98a71f4c39e4c518f7e21ba627c6670b95313618b84689897091c1be4c4590720dea60fc7dd0e792f663c28718975b120c2e54b9184aa0df25c3c3b510950ebe1d7884a96bf1bb439e4b27846e0df2499c3b516bd22363ea888c8003042c60f89c900020e2c1c489a1134a2efc5c38ba9177e093c20d8c4480b7021c21088d9130224ca000c001021e042c02d89d108622efc4d28029004e00941a5831b06f60e041cc823717b10996593895a80b700a401380250276016c5c889a480b7016c4ca8029004a26341938bbf0722106c1be887310e208dc34181cd11ee22b44698bad010e270416b824f04c931263cf885e988f132c3954bb98dce20ea000c10b183e272400083890052009c5c8cb91069626a418d8bed084a0e641c089a1046e2ee2000cc1f1392042c4d28bbf08622744193839106fa106c000838b1342093c622c9c110e22e743e089bd138a301e11487570dce2dce3ce871a8003042c4d28bbf0862274420d805b132a009c0128001131a21cc09d81b316e52eee2a58c06975b0c9c5d6841b07020dec11b83931775310e1d28bf0976b0e945da496593122592620cb07107530fe1858466986f0ca41fc836291bb25b445dc0871176237260fcc37183e0e0c453884b0c12305261ec3eb0785307e0858c1f134a0e745f68c3b972226a260fcc370216229c1ce802500522efc5b78431046e274460f8bd8987320dc3be4c038b3e300a61bc9b5186b180c6184c33906216e2618c8a7171930be24184e0985b10144334c2b8f6201d2614c40f10c5309e3e5886e984b1e1442b4c238f6220aa600c7b5180130862188bbe983f21245eb875b0eb227044d689c5137a132c60ec7c118371b643954c198996305e36c872e982b2fac4d84c138db21f043964bed884a2fb2608c24f0e7d303e197843b07b930362b5882898170bcc04d4c098e9e211a603c54d10dd30161d4884a98071a2c2fa4c018f6e01d2477c98911dd2ffe439855910e12ff6043816111aa23c64c588f097f30cbc5fc4bfb8f0e2d8a5fcc3ff07b92fde3ea888097eb177c2ab886e97e71f1c4374bf1862e11ba5f7c68d0a2a18e2132c26513412fb6197837a97d700ac0138be297d31a645f3c7eb10fd2f9625a807497c716142dc4be1864e0e5c1bd4bdf8d3a145431e4bdd895e172a5edc7bb00e92f6613489a097af1d4c1d9884897ab19dc4374bd38fb622025e8c67110bd2f3e3018bcd914e211a5bbc02b004e2dda5e5c5ff108d2f263a5884c978f19dc4394bc5875221225e1c5970bed2f062158b0e977f0c9c1c8837a977b165c2fe86950be92eee4d08bb9805200941344bb78d3e17ea5d6c995131a21cc438855917592ed618b8470975f16645d74bb38a2e18f25d8c66f00e92ebe32a8636975b1f340434bab882201d25b9c11316e6239a5d4c32707260df25d3c9bd173a27025d2c89b10952e8e1d6884c97431f044384b9d8db22e725cfc78713792e7601580290e092e6e264872a97331b643824b9786660cc4010490b930e242a5cac39d10912e4e3e9873e97230c745c7c029004e0d2a5c6c39d10952e2e1d4884c97131e944304b87886227425c2c4cf0bbe15643954b8387522e06452884896ff235c4a2c98712892df626584f496f7163433c84cf0bbd2de61c88b7096ef161c2dc4b75810e234c5b9c8ad11ee07325b8c40f08e12dbe193839706f92db64518846922f260448b4b6b863a0fac1a34b698b1e20ca5b3c53f00e92d96251870496c71b643814b61911e2d7e307884a96bb1e343c7806096b703dc2e74b59881601d25a4c53516912d5e2cb85ff0be92d5638e871b0a821ecc03a4b538e3a1c6c2a084b6969b15ac5a64b5185461e0a5a7c7d30f052d3617b809a911b223443f4b4b8de200825a4c53710bd0f3e41c83cf0c6d2d1e375883a968b035c2db4b43868e2d06101871e967f05d431b4b3d894616d259dc3d310752ce6376883a966f22bc0064b3581ba16da589c00d04222c4a599c5a70b4a0082598c66300e92cbe2048b10965b0cd419b802096571df43c182cb0a6e01d2594c42b07b52c9e4c588f8964b2354591c061164322c44644b1f915a037458ec8ab00192c6e37985170f012c6637986f500412c5e0728b15801a2c4e03088ab1312231a588c7ad0f5601d2587c32907f20f72586c00d010e22bc4c588d4961723540434b09891212143bd4b078b42168c0104b05823a17da581c24f0e85) (q (ReplayFast.packedGroup 6 0x35940a0859f0c7e291c35f8a271ade28ec3768d6a9adf05042cf863f1ace28dc3738d6a9adb167c41d4d6b815602a46aa8a1f1a4a288c42c83e51ad310942364d678db21e1c6474d658282167c357899b13b618fc1aa85f50246359450f83271ab135962cf85f50246291c4cd89db1a4a288c58c8d63865e20ea6b0c7851abf1efc3be4b4b9336276c26d8b4a9abb128c2dd4cab9336276c655883a9ab7225c43f4d438762119a1aac65902831abc05680a900c6019c1aa81411a8619d20a0c6690281356658c883a9aaf083c1a54d53815602a420d8ce099ab02b40558cd49a8b14643bd4141828228dc1aa86af015a02a436988a9147e291c31f8d32965b052c50b45f384921cfa1dfc8a9147d05061aa86af015a02a43698d1106aa351403180670cea291c1df85970d5e02b405486d30156022c4cd808d0c7e21ac5968a3b1aa6215442c878507ca22a451f87f30f8221c420d86e70ef6119c28c801d090a122c2e885f3028204026a9c63f0d5e2cb42cb85f10b2e354c2478d55864e20ea6a9c9db011a1382596c597015a02a43698a470be217d426d8b2d1aa6287a596c5970be2136c4cd89db1a4a288c5968bb89aa7266c4ed839102460c9c010825504460de422583629aa3012427a4d4f892a13d26a6c7bf10e1352e20d83789a930ca45dc4d29865e2ee21dfc6af015a0d5405486d3077e344644b8a4a99ff229c52143bf945e0d546a28a33148e1abc05680a90da619ec31f8d2908b228bc6a28a47146618fc69e867b0b1a33fc30e88730636055420d83bf1a21351e194883a9a8b0d5435780ad0152350e45086d29a6b0cb441d454f8b2e17c21aaca3300c6019c2a78a2f0bfa19d435f863f0bfa28ac5138605142e161c59e8a370b0e1e943738c95143e0d54677c4950b69339e3d78861192a31062078a1e86ab266c4ed88610e3e0d541118c40992f2cf451b4b718996306a5aecc510e79153e2a78a430c1e285c03380630c1219d451586bf0c7e339c464c0ab01520ea45b845a98036007c2d4454f94661abc03180670a9e19ec52588c91a7e19d246bc8d7010d2326519854f0cf6292c35f86af0c7e17143348a47015a02ac46487d51a7a209a464ca3f10aa1e143c38a370dce1c6438f88c910fd235626585e2919320f43f2876304fa325a2a7ca330b1a1afc4eb809d132e18fc2a78a4b0c36187443788730bbe17841708557036211f404388d5131623244a58cef145619a45238d3510aa216451f817f16b933be2da851d09fd2de63a4871892930e245bc8a1e918f042c0a4454f9466163435f86af0152029c31f85df0bc2042c2a786691456330c2da80d7118e052451384e710fe220c3df87d5147e1fec3c2844510c1231e6778a2a8a9f28cc2c685df013a265c31f8a4710aa216430d861d0a4205fc15b854f08fa01844638989129213fa66ac7bf19a935063ab8a1a99830e2c6608a1a9a7f222c62d4d3d8f0a215269dc2a307c534be4ed899b1631346e31f885899c30e7423746af9a36291c670863f0d5e02ac0548431072233a423346af943e338431f8d1b148e3494511842b015602a43578d2e9a6f02b40558d369a7310c45fb4d378faa20a2670cd3719c2023404486550d5134de35786951a36291c52586770c7e34c269ac0ad015621bc42a87bf0f0a209a699c78710a934c605580a910e6106c697cce908d934b63f9877a9a570ca41ee4d29815602a4439885908360f942334d2781fa054a692c3eb10b1348e4398d21883611ba64bc0ab0152325c42c4d1f8f8221ba68ec4251445346e3348ce0969700845a583311075346619783da999b13046664d1581ae345268bc11d1785345624a85d099ef083c5b14ce199c21a5467b4d13841e1c1242ec0ad015620a442e88249a230f745114d0f8dda28ea686c7850e012dfe5bf80869a17038c1a54d0996ca289a683c20f068d3416107870699ef33843458a331456161c3558cf7143e18fc6828c95142d341605480a71a070474680c39b02a133fe30d883310de13ec36b87bf0ef533ee376877a99ef1abc67b8cfb149533f63cf886099f719dc05580a910e6106c207846c99f304740a84b79815602a45bc4cf799c2019c031868b0ce933d62c28c989697276c4cd86ef169533863558ce099e70c9c678c6e5107533ae0a88a1699c31abc5158a2f19c218fc6758cef942e02ac0548cc301c6287c1c8847107ca103c42c8a4699db308450f4ceb8152029c0a580d7198533a61f2885899cf2c7450f4ce5841e0d3a670ca2b0cee3382671c7e5110133860858a2f19bf16142f04cdd81ae038c1b28a1e99b7132c5134cd982a2335e08585e099ab1e7c4134cd38c7e1b42668c68f0da1333e2c285b4999b1efc3954ccb8156029c1d08c829993169c0bb4cc787ca219a662c3ad1091330e2c285b6998302ac0538383190532fe12a8746997b19644314cbb87fe288a65cc39108e132de2508700996b163c4564cb3913a217a658c4950ba532be3c28866995b16242c58b1499570cac19680209953018c4cd836306d60cb40814ca781ae0d9a652c9d7132e027406d80e11629328e1f28362966f17fc51384a3145522be4c588ae916322c424e8b36964b2c940434ca181be0d2264fc0e317c532764638060993719dc3684b1d8b0a3252456c8ad1639326626585de992f0f942384c9581c6) (ReplayFast.packedGroup 6 0x24dc48748c5926e2312043c96b010d22de4b588b692c325ac4b0495592d62552461c96b118523364c088cc9173260445c48b5930222d246cc98711b122ce4c388b2924b261c4924905930e2412475c98711d5238e4c388e29183261c46046e393161b8a4adc98b12ed252e4c5895a925f262c4a549139316244a481c98b120523864c588e09223262449748e79312244246dc98911cd1b8e4b786e291b325c437148d192e61b8a043c8db010d233646c808680c3234403048cb9196018245cc8cd00c1003645c800c916f22dc00648b5916a0032459c8b300192d4637a8b5098df00646374da1808a3682633c89f18cd22ae01488aa99130cc46444da9866236a26cbc39b1b2d31f63788c7c98ef228463b430581460c125a7c6ed169d0c1e0518306839b02840e640e9804e03a2075c02701d50c0e0518302842f00a410b42138052084a10ac0290429044e01c8112822300e4088424180760902121c03b0485134601e84d089ab00f426a44d3807a134a254c02b0951129e01584a6895700ac2554575814a15d2026c0250099012e012804a8aef02942bb4579814a15e2027c025009d039e01380e69c530ea461b4dc3874a370a464c89b119130be0228c2e98e300cc6384ccb8ea6332a635c03318d5137e02284de89c7011427144e5808a1392270c04509c112ee01984ba80a700fc0294581815a1602080c02f020104160178104820700bc0814107805e041a18cc0ab0631014601f8050969b01145a641278082049a25bc033096d04260178108846b00c411a42598086096225ec033097912e601984b8897f00cc25f4233806208ca117c031045d08c60188230845b00c41164c8b8066322a455c6d90dbe1b840068215115626244804e27865e36aa712c5150c69388e1ff8cbc9c4313743a34e1f8da21b2c0ee86109c3b076c2384dc18766370270dc5150ef538662b6855f1051385e41185611055385620d8870960f10945834e138a2a1bb43f3877a9c2314542b74e0f8cee1b32706c2270511382e1d98dbe9c13063c2354e078b1a2aea702c7a10f4601d2701cb1110c1380614d83da9bff062c42c48d391a6021a6fec5090ef537ee34788829b6f132c6db4df98a7e1c7a6fbc695110512b627b84f908ea12b26fac3f310b137ce37687469be3037c1f983489bdf0fcc42c8ded83160d22467c06112d6233a6f5c67b1bd316342ef4de7905a1c026f2c6c91055378e411853d105137863ac884c9bbf076c2364ddd8db22afa457c8af001924fe4b5893e96430c0c0308b21123930e661c83da927b261c49e4ddb87ca0f6a6ecc3e51baf035c1a4493b931624ea6eac3ff10c1374e0fc81f707b537463c286e70e35373e260873c9b9b0aec1ed4dcb8fca221a6e4cc030bea168c0bc4dc785460f6a6e2c203068d370e1148c369b6f36dc3954dc18eb621226dfc759109136f61f288569b731e1c42b4b079b722c1c55d4d598a26124a583c9f307320cbc1bc8bed024626cc1238b071ab136ee2c68abc9b730e641978379049e2b0411b8bed02162aa4265872f1b6f20b42f14db587c60f6c0c98b2a9b670fe42334db18f0a200a6d7c7850ef930ae3d98c2a928726244a14dad8e061c1c36d84a69b57093c1bc4da984aa0e026d3c6350596064c5a480749b4b132c2f24da38d0a21ca6d0c4df0aba15ac4124d9f8ce619c403a4bb18cda2ec26cec5490bbd366e22c844b06f136661b383630336040a6cbc42f02320dea5a9cb531b2b00cc38e4d938db2323a6c8c75b1989363e2518aac9b1b087438d4c0b8086302a6c5c02f006617426c4c59f0c6d361e22186a7110536160e185fa91a726244694d83805e00cc2e94d6f946e0efc0a0863f1add25fe4c4897e9b03021c08888d9130223b26bfc1410cbe0efc6bdc63f1af535f618e83469af728dc51585850b6a128c5134d7988760e021a9c1410cb20d4a6bac65502810d4e0a08655148e0efc1a98a3b0d5e02b4054863f1456161445386d30c1e285c51384cb1aea28fc6bc872b0dbe1b842da85b710aa127c3c78ca49af31efc3e0887f149535d62c28b3d146e02b405587550f3a20aa1a9ca27077e1abc0a08655145616146ba86ed0c7e2cf451b88a7015a02a4369860f142e21244cd89db0b6e16d4071849506a6287a1ecc3d9107535d60a083bf0c7e1d2c51b8d6f944e19545158d658b0a2cf2599c5dd09ed0d4e38e835304462ccc41d4d13881e0da2673c891110533564528c0898bf22946024b4b906216da39cc6d91a250efe5178739077e35e45258a471aca28fc05680ab015218fc5a54b97815a02ac0548b4b90aa21643c283e5104e1efc58ccd7510e1217605680ab0f0a317a1dfcd65077d1ce60a08a2f1aca28fc2cf86af163217ec5a584db172e20ec399873910b9317e3e98826969705042cf86af13b60234270848f1add2c665178d65147e048c08e8a17163213045a5889f1476050432f8a2b0c7e3354395882d0db2339c51b4b4b8282167c5a54b19945e05042cf86af024602244cd89db1632317a6bccd65147e1f543578d65147e35de44a887e9acb050432a8d649aeb106c23647798ef20f8a6b2c1410cb235926b9c08900c635aa6b7c48b0c7a35bc41d4d7181c616ea5cbc99b13b62e5a6b7c08900c60cbc6b5c33302ed317e41d859f0bf6048c197833118be145c0104d659456))) (q (q (ReplayFast.packedGroup 6 0x3d7616a826a9eb706c40d381389e5306b47944f5981660f1c7abc2d905193d5618e83eb1ea7349442b852d1b3e3d340c083c29ea30c741f58d2510ae14b46cf8f4f9be23d3632788b912bd3d2e296864f12c63b0c0304f49802e25da7a3c01713b12dfe5bf80e89e8b078c154828c9e8717942ef80bd02213d0605885910bc13cfe3aa8b949e7b035c2e74f3b84160d325e1c11d06f62f0c1bf83310666172c24180429e7308141464025804e009400081369e6f04740a74f35958a16642e74f33813e02941a480d70ba61254798c4f914493cbe6be8d9f1e5b081458a4f2b8966172a794c31d1b3e0d2445c80b311ea0582793c8d31a4a192c3268d9f19393c96072834c97eb1a0c5fa4f238d06309a790c387063a0fac69288571d8635f476f83490a5a081406e8c9d11de239c0b08ecb851a0f1a24dc8d309362c2a332c65f10be218c2cc8ecb0cc93c7e54687c115153c7625184f49e371b645b2449b993a126c45748b19e3220cc382832311613c6636e86db115d3c5e6618f158a5216e277cc5590b0a1a1441986dd0db63be2789c5890b1622ba788cc63156d3c3e0fb82a49ce7107c7394f0d8b0a2b5a785c3310666266a784c59f1e0e09542fd869d1db93c1e12a84dd1db93c1645d88d7128e23ac08880dd09a63c0e25185b8918323040264f01813e028c1364eff894616d44168b649dfb0b5c16f82669df711ec4194ef9916a22cc47a88d702c20b6c1e44ef78b6e16ec75e84a519393bd6432863707ca05541e14b358b162cd224dc589093616d2779c4950e3d3bc61f288629ddf1bb43be4eed89461c1a775cc63131d3ba6373871e9dcf167c3324ee58f4a26fa771c7a510bd3b8637a82990ef93b7e18e83e901ca0d2276ec019002a010a76dc04904d53a8638e871903e23a8276cc8f112260a341e380b302c13b46372879d1da13b5e37387a90e3d3b5602484f89da71b94768c7490e353ad610786d919ee1f3475a4ecf8f4a28da766c20f1af93b2e2098bab1692150431d8ecb0ba5369e4378b950eaa1d2c63acaf90f822bca5fec2db17f91996431885f1b4e18da331ce770cc6199463a4ecb818a3932764c7bf17a93a2e2c385b50c3a186c439886f02b614742a98e8a9d8f12542dc4ec58f4a1c7a761c3871b3f0c746cf4ec186963afe41685b10e093abe3bd8eaf10c93af62c4858b11592e1e3038b869d7704740a64eb981c6293275bc59511653abe27d8eae9d6b1c14585852b16453ace3cc806112f93ac651c8a0116493abe31f861e9a2b1c1468a834a9d5b165c3008eab823a17d2754c59310653a9e11e823b16193a9618a8571104d3a8e38e87191d430b241164e9f8b9621a425a8baa9d3b04741bd4d9f87ce082c1a34c7384da09ac0f082428f771e943dd8d9f10bd1eee3dd86e710c20b1c15e871f0efa1e04259856718e53a6e1da884e9d3326dc3384e978ad6137a74ac74b17293a4e372874b0e793a4617f88009d1f26fc51b86709d1b107c745c41d16493a2641b837a9d0f272c52186709d0b1d3c4244e8382160dea740c15d162939fe3068b8696ff238c4654673807a1074437855716fe134a338ce770ce619c463acb1118e939f65198019002a005c4b84e7588fe15242db85b501ba139c2918e749cf70c744194e6f9cde057a73cc94d09fd39de42f886308262c4273ac4a91272250c45686e109a539ce20e8d809ce312942da4e6f91e22c2a736c2950efd39ae35286a7003139a6727848f0bed399e1518db49ccb03fc731c40d06c939860e081789cbf0e2c024826c9cbb30ac03a84b50e3d396e17882f50401396612987469caf0a8c702877c9cab38143bd4e5381321594728c78313f60a92727c045008217da726c1c102ed36560188d949c9700c401783669c931bd4723c32b1075391640588130ef5390e2cd86f3107539060e281269c7f1bbc39e4e3d86ca0dac195822e9c77029c0294e3980a6054a71bc033096631e271ac5d1033a172a719c32d0b3a20ea718c12306f538be18c82c51c5b0ae43be4e2b890a12bc5094d459a4a21543c38a8898f30104021837e98df01c40bb4bf9808a010c3a34a138ef627ec3de4a0f93b207dc1bc4a0b8efa1c7c4fbc1f313ed281e1078b6a94070d9c1b282c7045d27fe28b849293f71dec15f878293ef0aec11649f396121b9c25a8d4493df08345b149eb8dde31ba4f3c8a118f100864e3802093c726dc4f349df9366278a4edc9cf13bd27664e589da9337274c4ec498f935e263a4c5c9a7131526264cf8988930f270c4c34981937e26024bbc9a312ed25ce4d5897292e326ec4b84993884a2fe204dc99b013525be4cd896e92d726644b5403f805a00fa01ac991006924de011893680a700b40294051805a0142026c09f0099012e04f804a809f027c027404d806e0132025c0370095013e01b804e8137264c04d40198032026a00bc0170135005600a809a8043281c01049e793ee00824f1c9f30041277e507802093b7282c01049d9942600824c7c9ef0041262e4f380209313277c0104987940600824c0c9ff004125de4f1802092e727ac010497193f600824b7c9db004125ae4ec802081230244010408f811e0082022c0450041010e0218020807f00fc0104035806a008249bc98f0041024e0498020808301040104061926e0182006c937001923fe49b88fe921f) (ReplayFast.packedGroup 6 0x3c9433846738eca0e1c43787c70f821efc439841d083e0c747d885850ce6337c2ef80390982130c5af820f1fe63c047824fb190de1f1c3e087bf10e6107420f83b9145227c45608abf11ae33e47f988eb1f613dfe43787c10dee104c018803313863b94376871e8d5f1abc7ff4f25805e00cc4d986690ba91abe05480ad0d5e1b52320c31d15ee2be455983871efe19dc7928ad11fea2b9c107834b0c8218142fe8a5f01c62b0a320c387063a083c1a580d7138e28fc51e89c5140a3b9c56e900915863bfc5b2864113cf1b6c36e89e6a01319a4803c5970b9d3dfe57b8387156628f45028e3b10e621bc20f841d1efe2b446588a5f19423e3446988d711ee23ac802c1cd1f3532c60ee8cb09eff21bc3df8ab307723dfc2ef84c1099633e45774ee78cb23b9a801ca431396104a800ce771c0610445d84ec5806200cc7624fff815202b43694ffd8cd2218a460c67b0d061a141c38ec3063a2e3c4a288710f9223027fdc5231d190b4e136826905a60c127fac9c7147e104a792c387138e28fc51e89c5140a0c741dc867b1efe2b7432c866516622b0c573820f1d9a0f9443288330f0a1b6c36e8d05094a279a58fc31d07d23c924f3c31d1b3e3b7c1a58b1f1939243e25287891a09104e5c4841313cd19ce439841d083e161441985df08fe134c3398947013e028c4878c729fe70e14650831d171e367c1078f010696038c4f88f691fe63a32778ce8f1de23b327bfc9c7147e16142c68ac30cca2b724b4c8cd161625a434385871646340e24f86410b6933e637687470e7a095c12a87650f4a1df44fb82a50e3e01cc15e8b091efe19a425b4b759c76228457e8af903db2adc67c8b7514c607740f68ad51963181468141ed94c6077433b83871b3e2be455b89cd148a283418e86850d0619ec5708cb110e22e843e488cd161623d47b68ac70b0a3b7c4198b230ae6127c2da84ef0b7214b426180dd1a0a1b8c0b081ed07913db630585990caa18d436685150a1e1602658c67b15c2298c0ee8677139a2914506831d083621b44a28ac70736182c32a81530d9a035c2b88ff506912dd61c38d9f139a2914506804919422ccc56a8ff71eda21c43e48cb1158e038c63181a916e93fe647e81cc9963012433b85fd0b2e153c2fa84c1021613dc09c8573035232c27fbcbbb0aaa13da599cca10092367c34286831eda21c43e488cd161623f47d581cd0ae62ccc09c4f6d90da3a342b987fb1ce714ac76a4cf9956e2be457e89cd148a283471d831d10e621bc20f841d0f7e1f043e388cd161623b447e8f1714c607741cd8e7315aa181467c4e7394c62bcc522841d141a107c46688ed0dda38ec7a184c10e8e1cf412b82550eca3db456385851ce53db652389cf0c16054c0a880f10232276c76e859b0966356278bc387063a01246508fab039a15cc09c8f9b09ee3e242ed8205106607ac13448c191ae2304585891311e23b0c1c3831d0b0a3b7c5fe883316463c5c18e834501ba09a40b081eb1ed93fd640083e505f6119a4a2c67b0d060c7476f8f7d166a25127f9c20f0f120d2c38180d91e313fc6395882d0bbd3fbe3e488709fdb0fbc42c4f8786623e1a7f5c93d11953fa61f68fe78f1e215a16bc2d705be09aa7f2c2b510ad3f8e1f688569fc309ac13482ad0609260e20e841f13053f7e4c287ce9fbb1b8411d872c9fb7172c7ecc4851faf14cc25c4fd592762c8c1068dac9fa7128c55c4fcd9e1620ea6fcc6e71bf23f327e8c34b0b763f3e1018ef29f9b1b9c38f871b10162c2425b4fcb89863efa7e4c8db115a130c7a14caf8b3232ba658cfab161532be32f8cb1195d3f1e2cc865f0b9d3f160f6828c9f8718541e14f29919e24641f5831d1e5138de37385990b9e172c41d80f1066238da7d7cfaf0e793f0625b871e9e730e146484f2996d63ca479c4fbf8b1e177a7decc2f0ba13eee180878f0ff93ee6013802906993ede05188009ddf0a2c3df87c9051a24644678eef14713ed6467820f1f6725ec3cb4fb189823d0a7d7c4c11f5b16142ef4fab870a32846cf8b229e770c741f38f3a9f273e4c31a4fa98f3a1c627d3c8af1ed13e9638f8fa393ee1e027d0c5a7066620ea7cfc7490dca1ebc38d4f9d9646327458588ad0f8e13f42ad4f9b8092318c09c80d902252d1e1988b46995f0e1c7668d0507ca32ba739ce7310653e6630e851f0c4539ce20f841d11ae23ac7b48f430bc2130423f8e730e7a001c37186f70ec93e5e27f86229f2b12542608d509f27070431d4f9186623e3e37a883a9f1b01247b34f8b84ae1d1a7c4c10d115e163c419847f0bbd3e1e128837896bf2d7c5724f85832203140804f83840a03a41a54ded863a37b279ccf39078d311608e8c451d553e0636e86db0a5a2c525fec31d06920f0c1e080dd035e2ff27becf691efa14945914945883a107c7b48e730936235c4668b23001625144b486870b0a178c41985b50dc2127c2694f7f8f4a219a6f6c3e91bd93df64368f690ff614b45914f7b898213dc5124f79840a0d2a650c31d07d232827bbca611eeb167c7554f73800a0a327b8c3871dbd3dbe44f89c69edb0a341e44f6b87da215c15583c09d231f247484f69883e10745854f679776155c27b49ef8f2627ba7b2c0f503413d8e08585f49ec3287c00a8019002e262a7afc5571ce506ae1e1861510e502e60d580b902c1)) (q (ReplayFast.packedGroup 6 0x3c843218e8a93cf1ee44f389f310e63fd41c38a4300a72b4c0298fb09feb0c741f5834901ae107420f886f0f82335c5168ed92006165c7db4f3b94c23eac3c6885699af1f1c3e08d9f063a2e3c20e83eb1a4a215c6f6878d0ff2232c746890b1fe927ce3dc89e713e60e1c1c28a6103ba21cc4f98387070a29845208a09148627241c18cd7158a21bc3e38f3b01ae38e2806cd251fd23fca79dcf3b1fe63492371c47b0dc53fce326864b1d19335e20d89f3070e0e145308a41141227241c183eb063a3fcc56f858d10de1f1c80680d719ae0532806cf3b1a4a400632386491d193fce1c3838514c20e0c778865501ae0d341078e3715d127ce4f988731eb340047f9858d1eb2400e5148f9d8c8634927accb6b040a367c503886f0f8e3da448987c1083a107c18e83eb06922e3c4198d2510ae1b8c23f8ded0c8e1fdc7ac8f9c9fe7107420f900110de3fcc3e08ed8a00300f47d689f09db32dac1028d9f2006090c76c89089fe721bc3e3841d083e2dac1028d9f1ed23b6618e83eb069234946f68ed893e70fac18e834901ae3bc4439841d16d608146cf831d07d60d242d5886f0f821f1c4f98ff30b1a4004484824320063da401e80390bcd400e04f80a304d540064708913051a0f1c0ae815701d13fce5b582051b3e0c741f583491fe637b469249f390de1f1c5b582051b3e0c741f583490bae37c47f9831d1be21f1c3e087bf083a107c1f5834901ae367c5c78a071a4a215c31f86470f0a173c2ea8eb1106a16742cd803317f227cc4fe8a351d1927ce6cf841d083e0c745c78eb10252106c4f94ff5806e31ca4f9c9f31b52025c0934ff3883a107c4fc8a311db23da24f3caf713ce2b447f98ac3070e0fac18e83491e72035c52f8ebb83ba0e6c75d4ff3870e0fac18e85970692035c7dbc5cf1ebf18fc69249e7870e28f450283eb063a279c561858506923ce466f8f410bbe21cc7af886e93cf21cc1c383eb147a281418e834901ae3bc456e8ab3130716342ef886f0996131c4c147b983da279c3dc8a7a98ef077436747b991321ee2632c58514d9279e0f68c7713ce319457c4f17890612e2632c8a718ca2e32778c5990caa173a632ca45141a183c304860314c62b1c56a8ab70d0a1a0c4a288cd11fa28ce07183851dbe073463149e7914e19dc618860313ce31944db867293cf279c618860f114e19dc33d8a331de20e144cf86729deb038c78148dd91ba1a1a778cda7041e3a1c1f28d7c9d0f19cc43186591375369e4df867299f3122c2b184de995f1b3c36a855f0b0131de0f68c77195e2bac618860f0c12180c5318ac715aa2f8c55b4caf914e369a63bc9e7114e21cc6a98673135e26fc5c6860f0c12180c4cf89b3136e2f8e07184a317c52dd647c81cc93cf229c20987a506a6217a0f6c1ed1183230453d496992a215d2460c8a10f73268c50d86739cee19bc80046418d2e1a4c76e41ed9c762dd4320867303da2bf2339ce3b0ce619dc46089cb148625a45698fb10f722b148018ae91486272c3318adf0d0219fc5208a091392279c599cb0b1ed23fba4f3cd9f1dbe243c59147b98cd217f42cb87b918ee1b3c36590090b9607740808539003a12e24b4ca43139619ec3318ade918338ec4608387195e3be4805894519f2279c5998871083e25a478b867f1d0d25a67618387063a2e3c76f8969177615547fb84ef0092128c52d8cb115993a1e1c3887119f22afc78b8abd1d9a2eec32c83e51fe61fea599c38719f23be480589451d860c745c7886d0ab23a1c3408b331de13a1e67c8677063a3a1c4db89bf136626ec2cf84a30cb23bd43c28d049df300dc01d89fd041e09a2778c38720163b0c18e8b8f157e27c47668b0b07d22c8c3c484a11a093a1e67c83870cee3a1c7788ff515b13bc61c386591de23b34251900c9de319dc5af8ee715993a1e5af8abb1dce2af24f3c31d171e27b45578aa9041e243c1a58ebf13ce20ca67cc3871de132be33b8b5f08252f6e0528fb696bf02a405683bf0da12cce76f8968928b10747f747b98bfa33e463b87b917b523065af88c1070e402c33d8ec3063a2e3c0178991135e26fc4dd820f1d9a32bc599834b07d226cc4a280dd1df221c2460cb5f0cee19ec51988c10ce23a1a806c3e51fe63412805cf01041e28d2743c6770cf628cc7434fff94aa3a7e0ee839b08d53a1e1c38e871d3e3fd61078ecd09463bfc1f28d050c7e3fce3c288649d3f198c56c4e878cc62af2460c67b070e0c741dc89ed144a2ab45578665041e2aa41a580e311812d7e33b867b082628ce05480ad1466196436846738ce62d7c569900315d2083c7438e9f15893ec61c28cb114c13a7e71d831d196229841c28d0a9d3306940e64cf98cd2165c74f4b5f8ce63a1c5628585077221bc3df87c115e233e426085de8ce70ee4439886f0f7e1f043e386731f622d7c05480ad077e28bc51d86d10bd233e25afcfb11c76104c3b28b5f0bfa3a627d8ce3b0d5e104c3b28fb116bf3b0c1c3831d171e3c5c76f8b5f041e3fcc4878f011d1a277465889f496bf2abc4fe8a3516be3a3426085731eff127c2774f1795762afc7f98cb114a9104e2098ec58dce3b12339c38710de1f1c3e087bf10e6107420f8f171efe19cc778c6691de13c5e1c3831d171e0ee404e89d7144e28ec58588d311ae33e447b88eb09823c5c7a14fb18b56) (ReplayFast.packedGroup 6 0xd2c10288af127112ae2c685df0c4618742ab851f1d1902f643783e707d20f9420e841f0e4a279c05e8f691d1a22ec466893b125e252c4ad895711da23f432881cd16660f9c1c3841f0fea0c741a5820f18c604d42bc8113001212ac3ca85030a5d02f64f383e5017a2cce06b8c4493cf2b1c51589b3157a2aec44e868b1dcd2586121830504cd02f61c387f5063a0d2c10780bd11a11b8e44e86af1d0d02f62a9854d0f960e1c20f831d1f1a02f4371883291a32b1c5158abf113a104a05ecb3301791b8e18e834b041e08141f383e90dc6002446888d9127e2584467897909563b62371c31d0696083c10283e912721b8c4f340bd863a0d2c10783e707d2160c2e5849513ce02f409a81cd11f2252c4ad8fab1db3194476c49e7863a0d2c10783e707d2279c328893912b63eac76cc7950a5d24e647488f91271279e4ac896311b623fc49cc113039a04d2392c86f07ce0fa41f28387083a107c3fa831d12723da445d88cd010e261447e891f039a0c144f38f41068a1c943e74c4596663bc45708b69913a218a392c2670e4a2da475349e7869604d41028f88927321bc3fa854d0aa6155c7c685e50bbe04342c1858f12722b1c55e889d0cb221963cf886492730e1c4f389390696035c2e78b338cd219545704939840a083c45988ad12f2232c49c8795095614ba4f3c63f0ca2256445682050f733cf41a546158f72014c53b861513ce21cc4f089a114320fac18e8d251fd2192c3268b23078625145ff81af1615279e4d08a191eda21ca30aca7713c2268450c8615186218243018a6d14de3bbc7ac461594ee27844d08a1914f218544f38b3314da31141c48a4d0c0a3bbc5374c45966629b44f089a114320fac18e900d06921a0c0718a6f0c0a2932599c9e11342286418e85fd0c1629bc5268683071234947f48df11ef9279e33b841b14ee27844d08a1913ce0e0c1c48a4d188a29bc341867b14e23b648068a6c93cf279c33b841f13c2268450c8d251fd24034321864b0c9a1a0c5388b2314de23e42cf8f750bea0734526810b01c604d24f3c9e1134228647e1461594f229dc4f089a114322ccc4f38a6d0c2a0e24526860514d629bc2c2900293cf182c4f3838914992cce53b8b3313c228644d08f589c6f079c10a4b3394da29e453b89e7071229341c183eb1a4a215c7f4878714e62ccc4374bc38b2e2f0a599c63f083627844d08a190f8e400471b8a7093cf27844d08a190c2b0fac69288571fd221bc3c687c71bda3a32029c7b9063a014c30a8f27202230c430786090c06279c4ce8385171d279e18e83eb13ce3c841c289dd14aa295c807868516653c8618e83eb13ce3c847fa4f6d87d60c7469288571fd23db41e1878d03023d32790cd250c9a3fa432588cf12320fac18e8f21078225147b950158f822f6a808cf270c2a0fac18e8c310c1e182430189e720220e1452a89dd133a403c8065011863a0fac4f38b8f1fea403c808501381c604da808c3eb063a3ce44ee900ca01f1a0c79c8a569feb0c741f589e714aa2aec33d8f509fe715cc2974fc387d6349442b8fe90f1a37b47bbcf4d0cfe3a3279dc8a71cfd3c9e1f5831d1862183c3048f268c2b30c430786091e7621cc18e83eb13ce18541c289dd133a3d6452a4615863a0fac4f38b8f0c293d564538e9493cf285479c8a288c2b0fac42b878d1fd234946f689e71a4a190c30a49e793e226c44f34f3b87d60c74793ca5f1e722b0a765c4e70b7128ce3c3880293cf2fcc746461587d6349442b8fe91bda1e3420e8f2880a71ee44f38ff50c2a27245048a4100a628cc765838514c218143058ad3158a1a143418b339a4a3fa4326864b166528ce30a8a331ed93b2e30a8f271467290450489c914663b2c1c28a610c0a182c5698ac51ddf1a0c8064a33883a107c5208a090cfe19ec4698ad311ee18142fe8ab514c228cc5624ecb948228244e483eb063a3b2c80686831e753b2e52089c9158a182c7a88a6080a73fd430a8a431d963bbc33d80529ddf3fd430a838514c219dc56f8f7515a61a143418adf148228244e483eb1a4a215c7f4863f0f1a3bbc3268b3396462cca765cecb1eaa3db61f5831d1f8634927aacff50c2a3c9e5208a0913923d54790c3eb063a0f0c4a28bff035e3c9a765cff50c2a3b2c1c28f2114c13cd63c387fa9e43290450489c91a4a3fa4790863f148228244e486771dde3fcc3418f7515a53b2e7658ff49e432b7c33f90009ddf2b1479a8c871f0a3b660ee8f6c9d9718546cf8a411412272433b83eb063a349442b8ded0f1a22e4746895f0cfe1a0c3278adf15a63ce47bb461587d60c741c38d2510ae3fa47dc8347128a37b43c2878d040a18541e088710f823bba30acded063a0fac7dc886d17b6327479488e70c2a3b2a66bcd2507d6215c29683871bda107c20e8e8d0cfe3c847a549e78f72279c7fa887319ae290450489c91db20e14530860b1eb22b12801c5df098e40327acc86f0f8e403276cccd71eb22fcc5208a091db23da27acc3eb063a2b147ac8f3b9e722b4c3028a609db329044e483eb0c163cea66bc3eb063a0e1c7668ec31f722dac1018d2510ae21cc43789450c7e37b43c2878d083e1f043e38cd71d6228d476c86ed20061c7c2de8f329feb0fac57b89c5147a0e1c7668ec31a4a215c6f68fb38a5a3ec64678fb293e7107420f8ec31ee2)))) (q (q (ReplayFast.packedGroup 6 0xeee30a88a904ba106c24d8fff127626ec692863f07752cce74f8a6093770e0c1c3846b03ba29821ddc31d07d6106c49783bb11521fd45b583490406035c77885cf106a165c38d896103ba11b440f86d492c3277450a8a5914ae19ec4c1493b9d3e294a497c02f0066175224dc25d093600bc01989b31ebe1752484c57d18a9126e30a838504ba0fac20d831d16d63ee46cf83490406081406b80d90f2a3bc424d83bb1da63edc3dcc7950b2e0c7441987b9125e2424458492f95a627d45678a2d0dbe335c4578c271ed1242633d85df007a132c26184c714723e9a458c38514623d423dccaad144a27b45588aab0dbe2dec7d343bb91521abc615866b07751e561c28ac5145227c45548cd710de34947a88f8d2001126e2c18fb684bb185418e80bd114609742978ac70f2a0f9424d860f1e72298a3cac25d114614bc563839d08361e5423581cb01c63c42297c6091719097618e825d0f72126c30783e51146354c2978f39133d1ee612e88a3116230c43048a2b136639da12ec25d0936180c30788a31aa61ee429789bf133e26dc5f189ae8a5f228c339449b91462e3212ec8a31862182429740bd8c2a1fd418e80bd04ba0f9424d8a0d148a273457e8387068e0d2410280d712122b1c64880dd14c618140ee839b1c762adc56a81490b0a042c66f85e30d06130c7d349099d860e1c3058a631942311224dc49b12c1187e25a8b78893722741f2841f063a0e1c7618ecd171e0d1c1a482050c3e3dc407180dd093627f44df8a35146e296c2088bab0c0a07745d8851b0afe2abc56686d1193a19dc7e4449b8c3e1ebc1c3831d07ca0d2406e8f71068e08145c78ec3113a107420f841110be18fc32c8141176226444cc89bb1d1619fc24d4665814a027c798461f87ca0e1c18e8347040a2e3c766889d0772242455f89fd137e28d451b85fd0c1619945668a5b15b22ccc30f886e92132424458c6690cda19640a089b31755097620e841f08361fd418e8b69141a29144e68afd0f2a0e1c7618ca1188a2b1c07188b106962bac102892f12761e7410189cd148a28347698af3184e1f2c2aa873104ba2f0c55b4c45939a2914506841d083e17f455b8ad500922f0c26584c711ae021c485891f060a31ca5e1c4f709ea2eec7fd4b6992c22f0c3fa841d1d8622c420d8b690d8219640a0889d08da0c545d887b9137d2f0e44e841b16d219a43608659028226cc236831517612cce55f8ad90bfa0f9e33d8acc817b185405e83e715fa258644e8a43139619ca1f3c41b063a0ee41c383e707ca32444b08a4714c622a44e7c1dd073611bc1618419033638e24b0c31d070e0f946488ecd139e227435789bf14b610444b081dd1762279e2bf86d4939f2274357831d070e0f9464889090cda25865d5802d005e267c4a5c1dd0736054a484c7af19650f9e1c3841b063a0f9c7668c910f2a22743dc88d19d3e296a1f3c387083a107c20d87f5063a0fa41f388b111a228344e68aeb0f2a038c1a58205125e18fc484493b9d1a3da42948f130b7124be0718b35163a16dc78989389213106c3ca80e3063a0d2c10282031152291c4e783bb1da62bcc484886f0cee1b3c0e58f10921327345228a0d063a1f2c7468f690dce3c4c78a8fd0877722a41dd8c2a91a31fd420e83e7116223421ddc1db077522c61c3831d0dee083c5c7834b1df2037475f88b11066242448e86dd0db22582468c89d0d5e369c3dcc89d0f5e21822cac5870c3902f630a80bd1396290c57e8bd11589147e0618100817b185405e851f0b291c962bf86ca8b2b2b1c44e852f936628ac339451f8a3e1c945228a0d0cee0e1c20e841f063a0d2406b8ef115c219fc33d88cd15aa23b447e8ead14c632848028ab68a3f107420f841b07d20f9c1f2852f070e1fd428f8a450f2a2adc0248ff7119a021c47e891f039a0c1409d83451cbd02f630a80bd133202745228bd1145102f61c38615017a3b34468841b0c2a0ee42ca8725139e22a43dc8a6303ba0e6c23782c3083219ac07d86d50d9e2f0c778814d0afa046435447b9870e2734506841d083e0c7455b804919420d241a3886f1ece035c10288cd1de223b447e8ae1039a187c7cd4725913a3c943578bd08b2b106c18e852f0b2a1c9428f879594c622a474f4725870e3b3418e8349068e21bc06b82050f7e311430f851f139e291c5758ad51152165c2e785d1156e19ac3338495009213e46158ea500e91b8e18a88268c3f16342f085df1f12155c7b440bd863a0f9429780bd0b2b0e1c5c7452f941a27c428fc89d1ff90eee236881b0da902f620d83e5017a1b8c43783bd07ce0fa41c3831d0776147c7b48e8d11c23e642ca859301d23de4457451f870e154c311861f0b06163431f851f041e1ee228fce3b0956227443487af1d1d0eee05e83bb0a5e0f9428f46e3958e295444e8e9e8af30774235452f883a107c1f288cd11da22ec4c2886f0fea1f3c3718ab709963d0a1ddc86f07ca107c2ab83bb0a3f1b8c71d84ab95aa32c453143bb87d20e1c18e8f430bbe23a447685910b1e23847c188b4817b21bc1dd83bd07ce0fa420e841f0fea0c7405e84ab0a3e3da474688bb130a3e6441685950b2622bc10281ef1d4e1f3a28fc86f0f7e0ef41f2841f0f96154c311861f0b0616542c9863f0a3e035c2e78ac7158222743cf86ed1d5d147e1f48387063a) (q (ReplayFast.packedGroup 6 0x1d5c4d78987046e092c4df84a30db21cb41528d610e010136008800f002620dc035802d006236540268757062e1d444df827f135e261c11b84a30db21cb438087bf0f0a1df4176832f05490136008800f00260c9c4c5831b106e00cc0188977009a0f941a3820f1f350136008800f00260c9c4c58d9512ee013423881cb117e26240718eea917f00440078013064e262c6ca89771fa201360098011001e0c6c41b8999132200cc011803105f6205c38f89bf041e0d1c1a5826d07ca038c06e80e51d7e21844ed8d531066335c36d8f19115a22fc64e804d0c963bfa6cac011001e004c193898b063620dc017802d1b2a26fc7d38977041e0d1c1a583e501c6267c0ee846b06ea05227e8c1dd08e13e9e01680311f4d3f2610787029f87071c0e083de9f7332444c44fb7907200cc01786690ba53e9e18b82889f3726fc7ccc79d0e3d3e3666f89b69f13180c7c1c8a71809240675e890104253b9610789991322008c4878ee516c93df636d86dd11593dde69f89d29eeb0edc4254b6196c230c279bc02f005a3cda5b0c60316c13db641685b89dcb1b6c36e8b1496c3004c008800f136e3db44d98585064e262c5b0898901c63b944df8f03135d3b96008800f00260c9c4c58f6d13662d844c48ee513b60c6c41b803300621c743ac89771e720fac7b9c32f12e53dc6368883f0d993cf64c489b7193e128c4c74b61876a183c008800f00260c9c4c58ee513b6212c5b0884d1146274c010832f13563cf430a4f6d907218246c54f599106274a7a8c327134d3d2e30789609e7b1d643a989bf17ca261a772c9b71072004c008800f11323cf46c1885f13660e74425860f131226bc1938ee513153cfe36c87009dcb327c2518ee49e7b26dc33489b3002618fc41b806d006226bc6b289bf0f4a3f02673c42b19cd3cce1708b249e631cbc0878ea69e5310cc4404f278f0e0082790c4a51e2b127458a4f138f0a1e1c38f89be9e2300bc01681d102320522777c7ed11013b9e2fe90069db31ea43d380749d5f03f41b24b67899a133c586441590c2217c20a841716cd3a9607185b89d1f06541f04e8b87ba0af41f14e8784521c6a728c5751faa254a71cc7031bef20bc1a34da784521ea43d3836306ce066c03a4b1384122c4a629c6ed18a5354e1f8879310ad335e36e831f10652f9636c87c117ca1caa62ac39706f1311601e8c5497cb1f044378555188a00f44388be5036a1b643c38bdb0ff6234c4a887010aaa148c2ba4c5596462d62622c7c10db21e1c3fd84e70e012f9616e8c1297c70fac1a44bc3874e30da5b4c8971bed2d662aa8b33836a2c2a4f9c58f0986178a4e7c24f07420a124bdc0d906420d2249fc8a51e7d1ee62e785d1033e2f923cace6516b112b638987150a890eee41b8e5084bb09741f58851083618543fa831d07720eec4548795095a1ee44bd893f16d125ee3fa87b915d223461c28a068f730fac4dd8ec3137a27f451a8cd713e625ec3dc44ad87722144454841b063a12b44688a61127f181430581dd073638ec23782c30832067c0cd8149021624fa4c1c0170032010249fcac515a6161455a88a9106617842f186d70cee13042658e1f15e2207c408873c91a30fac18e8f39158a17f449f48b18986131c7d344ad8fea12b45e187b9870e34946f6831d07d63ee442b8ec30f7218143058abb145227c45548f4b19ae260a3dccd2507d6215c29683871bda0c747dc8ec314aa277450a8a530bfa3ddc7a5898314ad12b61f5831d070e324425647958f2a18541dc825d10a20eec45486af07d6106c3dc89cf16d11ee63ca825d093622c23cac6150772097442883bb11521abc20d87950f72273c53047b984ba2f0c3ca86150772097442883bb1152106c71d87b911a125860ee815291a329541cd81dd08de054c161819b08311ee669283eb10ae14b43c2863f070e1fd418e8fb916d6367c1a48ded0406035c76985cf1de2165c468894b12c11e5612e83eb063a3ce430a825d0f2a1ee24aac67f184d1ee65628a411412272469283eb10ae14b43c2863f070a0c746508b6b1b3e0d2464e8203040a3d3406b80d9115a3b4c30985cf0b261ee23cac61504ba12b6256879487770eec20d861512aa2f8c4548b3297c709745e1c38707d6107418e8ec31ee234947dc83490c86192c2d986651e5125561dd825d09370fac18e8f38877709741f586150fea0eec4aa897b16d2182c562838709352da65308a5b13770e1c766497b87d60c741c2849b0bfa281c7dc8d9f15d227f451a8aaf159a335c4c18f5092ab0fac20d87f5115225547ff89bb1666182c2fe8ec313ba267450a8a5314ae335c69288571bda260c7a5495592aa2b143cac9b11d861e524aac5fd095a24fe5698385194234941f58b6b0406215c6cf8a41141227243c2852d1da63a347918af0895b0e1437b83eb0fea0c747618d2510ae3ee46508b6b06921e142968203040a036476988d1009212b44378ff7127e160c2cc87b8927f0c741f5834901ae349442b852d0c7e3ee476185d31e661254746893b807a13d2256c0491f1a1e5c4bd893f12aa15dc25648d1944a27b45588e8d1eee309a1ddc615115209741f5841b077622c446889bb1d9922c630a825d0fea3d7c1f5838509360c745038fb91b3e0d2457489fd146a2abc06b8ef10b9e22c466b859713062b3224dcecd157d) (ReplayFast.packedGroup 6 0x40b62108bfe86e3003c1b881bd0e8e17b409344658396119409c810b17d9408e1f2804d002600440078e9f08da26240e58049027604e41a2810b04d208dc1c0500d84b20e02802d005138e3e663738f98a00b1b9c0a787f50e4620f401980310ec61c727acc3e507fe35f44d54ecb809a0e0c1c38f58829f00cc0098011001e00c48118987205a008481789af029e3b2c4db84cb0dce1c7c3c28399005a00c482f827f046e41843984ecb809a1be62cb8bb8829f0044009800f073240b40109023130e20f402689b3029e231c37c811d06f6106c2188ba113a51be6009800f0022408c4c3905b131640b4010902f136626bc4c480e30df1231e4d989af005e00b44db86110b0a132c0ee88c70bc5053e008800f0026408c4c38399005e00b4765899f1e6e053c4db810b0b0a40342f14ecb80260044007902d00420044009800f20b6262c811898701c626bc81786f9a0c23b2c3c286f913b62284802885e9d970e64016803120be09fc11b872d0ff61cc44168ecaa0c31efc3e089d3112e10c4440505f809a0bec13987fd18f61f0482ec43113a540be0198031205d416e026802f006241661c98366a04700cc0189022a0af15242bb5055892e2c527b6c4a31eda323a7ccc03300623e6237cc7870df21b9c4df50538c862162828cc0312e1413e2c386430b6d41363768740a097241410a50498aaa1caa7dbc7ef1f6d411e176877c887b0a8421e83e29e5b082c79650458d06131c2ef4f81933226440118ccf0e0e3e0438250438ea62132820c033005e17f42cb85cca07f21cc5ff88dca07b0a841f15021933e183c810503b8eb63e9a792c20f1322008c6828703069611ec36e88ad01b20374792899ea073227c43050378f22341481ac52910a940ce059815e9fcf0fc47f3503187622582817c6e70e3940b63ce803300621d5c3904cfd913e33f2815c033005e197c814c5990ba5409e0718999004632542dc818d0a5240961fb88b9125507b60098011001e262c0f689d29e4b003c009801113be182c79250238e9a31a26c5c5971b1540861da89609e7b004c008800f0c06183c79e501f8c96215280ecbfd1e992586017802d12c111161b3844506d1406e67483dca03300bc0168449088a052280bc58d1065360e2cc8d8287eb22e449583f4a02313842fd500f886a225c34d8882a01b132c4d74ef7809a00bc0188ef6a00f225c4414f8d88560ffc1ed4d13809a00bc0188d129eb3392c4d34ef787520d9a624c3f907b52d8617583188d57042c08e8f8c809b004c008800f16c22764193898b18920c6c77b89b30d563d6443183e5009a26247dcc389192101360078013002231243558f5910be1e1477b89b3009a0084017802d073632c40ee89b70292042c1ba8cdf08de19dc7dc46ab9eb2401c4cf802f005a1aac085839b03ba05227acc8a118911aae803899f001e004c0088c490cb225c477b89b3005e00b41cd8cb103ba26dc0a4815319be0dd4355867b1eb1401e77b89b300260044007832713163124071900580260044007863f0cb225c42c385b6997b228465e50038092263a7ffc5230a4a333a7fec18d0312330a7fdc8a110c13dce1e682a49893003c009801113b631247b94ff58d062fca7eac1371d3204ea7dcc6d105f615c44014f51912e37ea624cc4910ae0fac7a84fb78fe2026a7cdc3eb10ad3c4e125842d06fd3bde0098011001e20e4019802f0ba618fc33489db10aa31260098011001e013401088370df300cc0188f12809b22a402645b18a2a026a1e9c2a10ef90d463cf89da809b013469c89d2809b01341c180130022003c18d8839106e26644c88033004600c41a88d8313660f4c4ed8fb70e3e26fc2d889a3074a0ec44c589891aa6038c6f8834b1f3608243258ef68b6326fc1c1831b0b6220cc6b08c490c9a192c36e86db07060c6c4cc89910046214c3c986fb0df232741a385b9115a269c06d83a7133d35866b088548b630c6c7ea885510b21e4c3c88fb90dfe16c41a58f509f7320b44cc8991004616ec38281891f713f5641689991322008c325864d0b5a1c0438287931f73081c6564fb79f6e1e744df4fb78026004400789db07061e1442b8855031a192c18d8f9b189225da7cdc3831332264400980110046003c1d283b1131626246a980e3193a0d2c1048ebd10663bae37e85b898930c6c7a88d05041e22fe2d9834a87a731241a8c63f00260044007804d063626644c8802307a626cc45f89bf06a2276c42a8859056e1e446b08eeb0dfe16ec0c48345193a269c75e83a5040e25da775c00f002600444168d9596ca263a6b0c8330df216d21a8c0130022003c026838307a626cc18d879f10c20f941a8898b07363ee245fc8370066004c008800f00621c7c3c287af10aa276a1e9c0130022003c1e9866913b50f4e41c8d8b0c7e004c008800f10aa1e1445f8d6107a621ba6b0c8391b1620dc3df886d0ef613ec31f80130022003c2fe8655136e25c42c6861a917f20e46c580130022003c43983d38bfa19544db867b12e101360098011001e20e441b8033005e0c9c4c5804d13be362c2e9863f1a72274c45f89db10aa2164692878507ca25cc6b0841b07a6357c4384d618d8211aa45fc0110026003c0268fb713bd01360098011001e2d844ec8327131620dc035802d006201341c389a3062e3e9c3a8832f04fe))) (q (q (ReplayFast.packedGroup 6 0x3b2c7cd49cb809a003c300c37906fa10bc09343618aba13821a8c013001e0044725898b114e14bc4d98033137e3cf44254143841e355c4178b6480db050c4e58b81001e0044009906f13b6392c4c58033137e0d844bb86c50042281c4b98bed084a01ac1a889c3009a0de412b8319114e003c427846f037201b21b0c0130022003c831903b130e00841a8ce7f1091050e4d78033137e013401680130022003c018814313460a14125824f1f4e08dc4c380211826305c36c905d13a6132c396837b13c61efc092809b0d4a221a0a1c04d005e00c483289af02861b1401989bf00260044007820f1dca0d8425184a113be36845b18703138639e46a983510c01368601989bf041e1e140078013002200cc4df89af0946277c0268601130e36841bc8237182e13a41344da1885a10bc04d87d7115240c2300c9af00261f4c3768c530e7e08dc133826905f601246d08601133d39e601989bf1332264400980110046003c416882f0dba1b641a3834b138606246298c9d098222b406c80b1133e178c4f186018c023cda1b0c033137e083c682870517321e1436b89c30fa6314c39f84c1046e13bc133857105f620920a1c25b0d8a00cc4df80130022003c010836113be392c4c5820f02861e143c487870f16276c8158e791dcb126436d87049cf3003c009801112e2276c4c5899100463b94788834b069e20c4190831f02fe063430e86211166154473c4f1180d2004c008800f0312037c6be899f12e63c440bc89929dcb003c0088013131620f44cc8023193a22e4495892f03da0d1a497c99100460c8418f88ac83db003c008801313b60f941fb8861111607b20a1c0130022003c01989bf00421b141b089df1c96262c107825b1332008c3838b630e06126425089c3105e1b741a3834b0312050c4ed892f193a0abc13684ed100524be01989bf041e1c0c4178f24828706241f28011001e004c725898b004200cc4df804d13322644035802307d6354c6998973193a18fc2128bed115a24bc1bc80d904ae267c18c814308cd0d8601989bf009a00bc0098011001e00c42518ee51a0a269c68983611b7a276a772c033137e128c0098011001e1e1c3c589db1a26262c1078b65105a16e406e80e51dc92c9e0858b26a0d719ec2f050318afa2082810cbbb0aed3ede26284f49d971e447a64bef8cf621ca362c00f002600445f789df0d8a27641c18e4b13160e1c4d18389133e182c81846c58706004c008800f1c96262c3628989070a268c831903b130e00842978e7f806626fc0098011001e226c44889db17ca274a362c02f005a39fc30681530d8a24ba5f7c011001e004c1c18ecb1396392c4c5804d17de274c218889106f63edc4c48385134640840e288829f6f0e0c026843106f222447889021110221060088fb7108140861c1804d08620de4448824b110622042b6809a97df41b4008800f00260e0c76589cb1c96262c0348425085a10bc4d58177013640844ed8d250c7e190c5f78970a043004400780130706392c4c5889b109241ac810506d8022003c00983831d96272c725898b20da40868108976a0db3b2c4e58383009a00cc4df80130022003c6d5906b130e41b40108be513b641be44d8848a0db0e0c7d35021870a4082725c04d1c9541760168031050a08dc01989bf00260044007802118264172835c033137e004c007801120c6261c36c8383009a1d6c01089af1ace128c5b289db0e021e14725898b068616ec31f90699132217a831c02d0062273e3a989cea033418c0168031088e40641bb827ea0c700cc4df804d002600440078dab06f6261c08e86d9136e41862c2883297ef271c44a8bf69d9720f42d58383009a00bc0098011001e00c483089c71d96261c463898907124192765c3831d96268c3a88fa6a0c300cc4df8383009a00bc0098011001e00c483189c320d236ac4bb838720c141a61c1804d005e004c008800f0062106c218842d085e274c04d88710f7e1bb48348377049e25dc1c3838b134e267c80c8360a0d301341be87470216130426e89b720cf16142f1506586ce269a831c83d006626fc2d58383009a00bc0098011001e00c44638989071241864d38d1306c2276c1f28db8918f00b465888c712c1417e36f86e11165416e31a90478ada1dea0d3c1a7035221ca817c7e50e8d408e12c82f5208d4016071904e9fab0e6c7ccc11d17d93bde08e860518053b163ce8720829f0bcc12c406d8286180c09340338022003c009814f13963bdc4c5804d00da00cc4e98f99004240bc3ac874b12ee261c3e0805312e60e742128379046e096404c82f505da0dc45dc878307c618cc28c43718dae1cb2019c431029e272c019803106e23ba2420c2f504b10dc6817874b1d8a0134007870910760dc41bc83810746210444185eb1c810dc6009801100da096404c82f505da221c1b887829d8b0e844488dbe86e318bc28c414f829e00cc018900513861b9438f8785002600440078ec510ae276a0a7c0130022003c0a789771d9640144e18031006631a43a48021135e013401783e506d2262c372871f1d8a276c1f58973084a0f741ed876b00d60a8418c902317720fcc44b89d306e211961cd81dd08cd0dc60088013001e25cc21283e5009a26644c88989009211942338371070208dc135826905fe0d1463181371faa069447b891111a6) (ReplayFast.packedGroup 6 0x5e20f6c8070da100be3a88c108047003c0098011006626fc01686c51332008c1cc8977041e00bc1a7834701be20bc38187050a5624ba017c6c500260044007802d006626fc1cc8977041e21044ef802f13860134463834b01be03640f68583167107b60098011001e00b41ce839912ee0ce42d8851d0f0a20cc00780110026276c1f28033137e264401186dd0db622dc496903903d9147600780130022276c8158971006626fc107804d133226440118d050e061b5c36e86db116e22cc49688cb07ee14a428e883b0c42186c2cb83bd0cee26dc5f78f768b631b140098011001e00b401989bf073225dc107802f138626644c88023140e25cc21285b10e061b7436d9037162916c60078013002200cc4df8a0712e60f94026878510a61e1c4e383dd07b61f4c376815505421dec27d862112e205cc2d848c787ca004c008800f005a00cc4df839912ee083c4cc8023105e1c0c38287850a56231c1f9892f993a24bc772898e918f0044009800f1ff6276a420c033137e00b436280130022003c071839912ee083c1a5834f105e20c418e87030b6e0adc42990268ff3132c1a8c4a31aa101b60248fb6805f00cc4df86d90e4600b4362804d00d2004c008800f073a0e441cd8399131626244bb8fc90ff2278c036802f12e20d444b98425108205e44c983dd13b60f9442c863f0c8641044ef4841809a004404a812520190d464e98955002600440078977131609741a8809b8d0221ca017c0130022003c016839113160e6c4c48033137e0e644bb820f0db21b147e4802f0136004c008800f13b640ac4d980e306960d3c418831d204d026e007801300221b14016839113160e644bb8033137e1b647e4806d13a61e143918be5138e2104463800f00260044016839113160e644bb8033137e1b145038973084a1fe44f18723009a096404d895b824a0e02463c399073a00cc3ec830f0ec2208a04dc00f00260044016839113160e644bb8033137e0e743628a0712e6109436c8fc900da274c1cd89890e46013412c809b0702151c08588c7034e400c09c4841801e004c008802d0722262c1cc8977006626fc36286d91f9201b44e98be51152271a036c431006626fc0098011001e01b44ed878717ed01b6445806c8ff300cc4df80130022003c01686d90722262c362839912ee3f24107839b1312175c4ad89d30ff225844b847f9886200cc4df80130022003c3fc86a31a7e220c4ed88951e4d1fe621880130022003c4bb8033137e1b640268127070208dc420872d04ce22043fc8895138d25862188033137e1b642c68cd710660c844d185e1021e25824d1c4310cee401a4b0c723009a26644c88011004617842ef810b16ce0e04167825892b700cc4df80130022003c016839113160e6c4c489991322008c4ad887310de0b844b089710b1a304c66b85df021e04345b34961806626fc0098011001e00b41ce839113160e6c4c4839912ee083c36c86c51f923c8c4ad8b990a56266401188c7005e043c0d38da50bca337c09a84cd094e037c7f5495b80260044007802d073a0e44362839907362624341867b0d0a25c4463c033137e004c008800f0db2262c4bb8fc9041e26644c88351005e231c3968871127308f402d48c78f82231a017c033137e004c008800f056e354c1a789db01c600ba463c99913221f34585895b006626fc1078b990a56008c75a87990d570fcc06f834e86a321ac0098011001e276401989bf12ee262c4cc8991004609746508ec31d6a21c2036c033137e083c67b87851eb22182035cbe5004100c6173846e805f40ac4ef402d92c226cc01989bf0026004400783510d8a01b449c89b7005e00b401888c703ba270c0a4810b0d5619dc725898b00d6276c69f89d3182625c465e83e507fe26ac18e8ecd2032268a035c011001e004c01989bf135e1b14725898b0b0a01ac5ef89ab063a2dac7cd86fb10652f7e01984251c4e3a7c454876480d7214401989bf094616142dc8011001e004c4c580dd199e062c035806907ca106442b84251c4e1e4c4bb820f1f0100c64b089b3006626fc4d784a3002600440078939136e16142dc804d005e00c44c480e320c924e64d789611366004c008800f009a00bc0188bdf1e6e262468989d320ca175c01989bf0946004c008800f01c624e42dc810b0b0e4142689c43116d12f7e4d789611366004c008800f009a2f7c1bd810b023a26246898b6913a5344e2eb804d005e00c48328939806626fc25186c51332008c0718f6d0b7616e409a852d105a162c0d3818716ca24e41088b2297bf00cc4df89af1366128c0098011001e01a420d8425085a10bc21881770136274c439867717be276c689898b1b0625c42cf86590c6d360e2c385b901c618144cf4bdf802600440078bdf12e22e062c389cb8c8616d24b0c9610bfa362a4b0c9cb0c1625824e5c0130022003c1a889b700da00cc026898913962e0408581271c820ddc0de81b91b42264c4ed8e7913a6304c4b88d830c7e406a73cc883110e225439b875c9b43004400780131c96262c3628033137e01ac03489ab1b42274c69f89db0832281c2338273134536860098011001e304c4b8902b1b063d7c4ed4c138b1a41aa5c0c0130022003c725898b0b561b1401989bf009a26640118bed06f626ac20d84311942274c5f789712056276c6a983eb10b2)) (q (ReplayFast.packedGroup 6 0x289c6a08a3b09ce042c3a285d7011a050451b8d6f207622c4515886f0f7e1cf426f859b175922c608589d70152029c04e89970b0a128c2ef85b50b72130426180d703163d040a58a17025613e42928743046e093c50d88c704d105066a08a3b028240ec43787bf11623ebc51548b191622cb62cd8f2a9163175c04685dd89be1cf20a0c8b1148e139c4eb80ad015602744cb863f10aa21643c282b7028221cc43781b10f7e0b844128a3f0f8e35d43c68b0b14563ff459141419162291c273863f10aa1e140a085dd0caa28ac80d84950e3122c63d28d411476139c08587450bae022c044808d0e321c6c24a820311623d844b88a2b0966137c59680d70b92331c1a74b2d811602240468fc71cfa19ec5ae49718152029c2c285b901ae038c59648b18e36080c38c849502161d1451380a9014e019c7438223143622c451584b70b0a16e424180d70296285c0248269046e1d0a458c4b312de167407b85cf1f8e05023a2c0a9014e3302273c7451456139c6a085851476022c044808d0bc2304c81d8e7d0c7e35bc32c85b50dca291c24a8bd910a91d166ba84e71a8228ec81d85e10bca160c4168591098221bc3df8745049e1cf450d86e511611d163df874489cf41442738a2b1aea172c81d85830bc1139e6a08a3b20821d2451f874d1436289c4eb809d011602244cb808d0b0a178460985e312e21a1481d8e7d0c7e19642da8a47093e139c42c8855056e3ff45918e911615414624a905120ca28ac2da863f20c541968288d7520c740ec2f050518116022404685850b1a28ac73e90510caa40ea828cd41147641042c28a2b09660224045808d0b1a39f438887490e9a1b94513886f0f7e1df47788a1b01ae414450b905d8716012409b50518116022404680fd01e23d8430a896f0546288a820c067146e35bc81d886f0f7e178466f8583105a28ac2e584950972343458448b19ade40ec43988b10b95355e1c38d569163289c51b89d7013a265c033849509721c14244820f040e287c4588d47144533ae1c1838b19d540ee05680a91c1d406e2c280ad0152177c33b86cd0c7e16d2660c38302a2330450b4d41a076406c51389d7015a02ac04e8997099632642f28ff1105a16442c787bf0f821f2c439872f147e06c43ce8ea71a82209281dc0890116023433d8e7d015219dc05686cd0caa28ac2c28659148e18fc341868513ae02744cb85b519b616dc42a8859031214ac15b8b2316161f3481cc73105ba21c280dca3720361aba815c0fd0b9d409e382882f0695406e45088a9148e2f9451f5019810e24341204db3815602a46d9500d8f4e12c43bd856b0925401e212900303222c3a801c39106c93fee18b88229faf2c247eb414f86fa053c1bd4fef833a31c47f5c01d02053efe15187809eef0d9c1b1819b1eed3ede19483631f4f100420180749f030cac375836706c61c6c38e819b0a823dde16580749ee70a841ed82f70ef93dbe16a8fee9eb31d4c5d14f3d90aa21643c683ef19393cc67f885df0bca1f2c416858f0b223cc279bc2b5067e0184419897d0df61e5a792c4970b660d3c1a482b503ca0c8458a4f118dd61c7a75bc543033e01d22c9c5931d6d3c260c781788adf1f74349856e9e0f3c1c3378bb11802101c4304e6f8c46186c0d681811cdd3c1e431885f0812300276ec5871065105e588841710c53b66126873e996f1e4465b4ecd87d60fc4210891119393b2e32a8ee69d6b00ac01487069d3f1bec6fb4e41819e390273fca17002e006400a89888c0320e43004e798192041273bc19b020139a61b380c919a132f605580a70506211413f4889911232f220ac4751f7d003e00784148f2b003c3ca4641801e19024c1c00f1305399e0078ed89c07003c7014671801e19c26d3c00f1b4d1ee600787b88cc7003c3314e5d801e3c1a72bc00f1db939560078f089c9f003c72e4e4b801e39da3ddc00f0f7538160078e569bb3003c7334091801e02426dac00f1ca9023e007808e8083003c0204c79801e31e2049c00f0125010e00780429b43003c7274045801e01125fcc00f17f136660078e689857003c6154bb1801e2ec26c5c00f1b69360e0078e0499a3003c6cc4c01801e30025e8c00f17a12cc60078b309757003c5d54c67801e319a5aac00f16a901d600780749657003c5954b11801e2c42597c00f165d32f605680a919a12fde0cf819507bd2f7e2a084b8966712e42e94b138cf621ba4e9c5330a31271e15e8f729387064c0bb49bf857a1e024dbc7bf0e8d26ce15d82a4933f003c4cf49af832e11b24d5c19502f1269e2a58b32933f1efc3e08bf9130d2666007804300820c9c1c8837c8ce7003c3394993894a127458949918cbe16644338dd90ba51d0637687d30e8125c62f185550bc1258611e8efd0e5924be08785e1035204d2339c8a10ce5231e1068207162921061cc84251c4d1b16007804300820c6c18e8d7912e514be104831f069501a6218804d87320dfa019c0e3028500b6453852e80471d6c5b640138dda1fa41e9400f805a003c1cd899e801f00b40078391134d00460248ed520ae13d2007c0130022003c42089df004600cc4df8211005a1b140098011001e0e741cc89d912ee3b0c4b9804d1aa6276a026c425009a01a4007902b07fe264c0bc81bd036e0e0411b826705f60c047b7846c8b6306f4093451d837a) (ReplayFast.packedGroup 6 0x32462c285df0bc2275c04e89970db211fc43788730f921f1c0d88b0b1e3204347824889911231ce2188ce298671e945f14b038e9a2c0a444ca3b02820224045808d06aa222473e858d015a02a436886771932289a464c6af0c1228ac3018a2f0c1e285c5138be30f4a28dc2518c9f11912f8e1aa885e96bf1cac39886e10481264e05680a90d9a1a2c05d8a2e9323077c4b7476d854625ba3b3c36701863342033c3891922038c61940658dce28dc0338a2b00ca291c6bf86d7144e323c3c288a110bd153624784e080cf1b9c03385cd0a9909d61c0827506f51536044808b011a153473e86e7106a01945238d7f0b96174c3768a3b0dea1bcc4b780c3106e1b5c2fe8a27145e132c2c6872f0bbe08dc33d83810862292a2a6c065148e1b9c6bf88350ba61bd4379896f01e2285c2a68a43011a022c04480f71ec20e24062863b0eda2644433831d197501963738065077e35ec6ba806488b305d41f040658dce1d9c0458089011a28dc37686f50de625bc0578c73070601947b0845914562d7c4c98a2f1982285c071904f1cfa33ac511831d17c5330641a811720212d7e325879110a9264e6a98b5f01ca16144eb809d132e33044c98cc69983039436b809d132e1c0438287871e6d2d7e2c289d7013a265c2978cc30b7219343258f1488b30234045808900ca3d8437a84590dda28ec379896f0ece20d436b85d3018a030c6438e7d198228bc2c68833063a2d7c5114cc18de61bb441a901096bf20dc36b858d19b61cbc2ef82370cf60e0421d8a4a88b3019c2e640658de61bd44b7883500ce33045af86f30dea25bc51b8cc118e61d9c41b8835015a02ac045808900ca023451583a5045e0da41f290531cfa18d43b6877308b2215c4138787147d33ae41a8b3e998f1b5c6844c73946e1bcc37a896f106e20d436b8c7319820d9c1018705092a174c6848a2a99831d9c41a808b0112023406b80c501ee18dc515904f1cf931ce51b854d14861bb451d86f30dea25bc0578767106e20d436b808b011201940468f61046631cc3c887931982286c12c8387140e083c3828961092a3374663849d1456174c061837c998f265c04e88cb13ae331c11d88b299bb0fcc6ff834e998f275c04e89971196327445988e7063e0a3c0f74cc1947625bc41a86d70156029c046827f046e289c270872f099628bc09185fa98e71bb451d86f30dea25bc0578767106a1b5c4eb80ab014e02740458089132e023442a87030e0233dc1088209092a14a450d827f046e1cbc23a88ad193a19343248a2b1cfa1dbe2e980c50c6d1d9e3768767149631cc3738a370cee02b40558a3b17ca28fc4378873184e1efc3b78cbd8d6a209a3b7c41b106e1b5c4eb809d132e1e143b7885510ae1c0438183e5031a0acc29483db1d1a288a639c54d14861d9c52580bb145e20d404686ed0dea1bcc270896f024617da5d6c58d193123660458089011a190c3478e7c8ecf19dc0458089011a289c34a8a2f0d1e39f42c68c991a1d15362a688d90c1228ac513876711b220fc3768a3b06a602b405486030da228bc59bc67719e91d9e59b8a3f015a02ac5d68767114620aa5d6c0ad0156228c4144b378dee0d4c41a8067166e287c2e68bad1456174c07b8d2e975b2eb45238787144e1b5c6474bad966e23264648a1e966f1bdc46c83530dae02ac053806506721bb437a8bad147608cc2ff8b37144e28ac38087051ace1e141078a471436217c421883f05112eb65178a3b11b2289c5d68c73148e359c3048a2a98e70d4c8344bad9476132c37a806506721bdc11988d90dae1e1467b8a1b197a08dc3974b5f8b9a174a46cc6ed0dce28dc5af8a3f0d5e236451d4b5f914a1aba46cc899111e291c5f28a4a90eb122425e474582ea18ea2edc6771931173624484b88a9b1b9c51b44e789122f7a0a5c6030d5d0506517869516bd02ee51380bb1f9640ec2ed85cc81770504273810b1a8228ec2a6874d143621d43a48a3f144e275c05480a7013a022c0448997011a02ec06b80b10296285c08780490bb62fcc3a2890b175a22cc7b0823901be038c4698c7314560c046ba85d5193a12542b98ed48e8b02ec3a285db89ce042c05380a901ae052c50b808b0112023433d903b1cfa18fc6ba86591456291c58e8859143e0f94193839119b902ee2ed814109ce042c6a08a3b0a9a1d3450d88750dee275c0458089132e02343a28bad1ec222c445988d90b2202ec419423985fe08e413548b1863e3de23a2c4e70216350451d81410a9a1d3450d874510eb02a40538cea8e8b289c6a08a3b028215343a48a3f17e61d3450d84e713ae02743a2810f0092235c3e482ff10ea0b741354745821602a40538d01142d176e81d85cd8c7e35d46618a2a8a9b139c3a285db0b1e1644418882d0b06350451d8141146e35bc81d8a27116228ac439886f05c206c40458089011a33047b08cc70a9a1f1c2778a3f092a1d442e68a1b01ae355a663c9d7013a265c58588d7115e23ac1048f430e0a0e2424a852f01ae17323a2cd41147628dc6b7903b0e8a289c273887310de0b843df81b113ae02740458089132e023482285df11ae13042618cc10e8e3d841278cd7143622cc1c3820f01620c841a54cc19ade40ec2738bad90e62d7620d897182162efa458c10b094625c450f887308362efa3a2cd411a1d05066a08a3b0dda))))) (q (q (q (ReplayFast.packedGroup 6 0x22404685850b0e28bc1df8e7d0c0a1a2c366406386a60504525814b1882183c5218605145e0d545238a2717ea2f8c2d589d7013a022c0448997011a2e5c31f864d10ba28fc1cd8a1f193a236c64b8a23084a32447b088d30f923dbc438880105ba018c2f184cb09d628ec7138a1b070e09aa031c1290152029c031810b02220524057810686a7052c620860f148605045258605145e0d4c655c873195306c42f04c97932e027459189d71d1a251443986851615287e7f38fe9143e288c648c4251b6521761aa8a47029631043078a270282292c3028a2f0b5602b405580a91152387c33b88731932106c51d846d10ba36f25cbc1411496052c6208605145e0d545238c910d061a1464b8a3f11522e5a652c7bf1c29325e0a08a4b029618145178be306aa291c4eb80ab013a265c42a8859056e0f947fe8c9d11a62514511842508c932461aa8a47029631043028a2f0282292c5f189d7013a265c6488a3f1fea215442c886f10e6178415b8ffd0f9206c45924c918282292c1aa8a47115234c2620c1411496052c05386af114e290c05d8cb1145d2f8e1aa8a470c9621541aa8a470c96052c3c6852b147e22a43578605199e28ba51bc64d10b12366325849f0b690d4e0a08a4b0296022c044808d0d0a1a0451783bf1cfa18144c94141912e052c1aa8a470152029c35781410c1e161451388d906a616d424a84a3146e16dc06b8be31476132c2f1810b0292019469e8c338e321c7c13e876297c70d5452380650116022404687e510fe19dc3478e7d17b3186c42a84fb0f0a1dea1a9c8d90282289c2c28d3706a628ec3a48c9686a7289c3ea835291b30d5452380ad015218fc46c86d086a702ac05688270f0a364c3ce8a3683d71d2c424414b83d602b4054814b0cee0d4c3684b3f9ac212a20a5cb3f149607ac0a58585142e02b405485e102162f8c368863f17b12f8e59f8a4b142e052c1aa8a4711b22f6658e8cec967f07ac357814b0bae16ac05680ab01522cfc51f83530da219dc43787bf105218440a58a170eaa1d6c3a78a27146e286c3fc8a3a86a716ac0f586af0296175c1a98610967f052c59f85ab03d61abc2eb8610967f1fd40f580ad015602a41a986d10cee347c51d8b3f0752348a59fc08d011602247b080ab0152332c1ce86151a3a11ba0f5c1eb19fd26462d2883a92df038c1a741eb907a052c2eb85ab112e07ac52548c9821e1a142f0476d873236aa328c5a7167d154e111836883d7184405d414b945e07ac52188a702950bf624a8bd883d7285c0f58a370aa60bf45254553912e050217ec3bf06aa291c05680ab0152289c17e87850f0e28fc45486d11d92209a17ec4a3191e3db442b88550e0e1b6c36e864b056632920f5ca170b5625bc4648be30ca222a451f8a270112022c0468a2f0aa607ac6198a4b06aa291c6488f6105fa215c42c878d0c9a310217ec355148e3f9c0718a2f0112022c0468e7d0b3e0efc4eb809d132e0fcc1f58a230c6e18d40ba876d05fa214c3c685b7193a3af428b89908edb019443787bf0efa145c3b64c918112022c0468c911cf930ce44b8be283d70d5452385870c8601942db80e3143e16d48298855092a127c24b82b70e3e329410182291436012413481eb03d220ca2a9c355148e275c04e808b0112265c04686770d2a1a2c2a98a4a97c70efc5178355148e275c05680a9013a022c0448997011a1b440a086770d16292c51385539cfa190c2c385b701c216d482988550b2a186c4378873093e0adc0d685531e6525be1df8a2f06aa291c05680a90116022404683e512de0f9450b8a2f06aa291c2d5808b011202345f18c3320a6216473e864d0c961a2c5138c41143e3246517859f077e019431a8517195531064eb809d132e3c940334c3387ca30ca328c65107ca1e14619c35510ae291a5f1ca1707060e241c58a1f143608a422583271c6233424b7c6d10d16414c73e46518f0a0efc5178355148e02b4054808b0112023432886d10d1639f4497c64310a91946328879d147d19465138a170f0a0d5432883bf145e291c032808b011202344978f6101c6413c73e868b0b3e18dc31a894d8a2e20ec068c0d11ae60cd44b7492f942e16ac464892f072232a24a4c10306d124be1aa8a4713ae02744cb82030452286c0248e5f05fe0c0444b8a4b10aa21bc439864d0c961f1c7ad8b249193285c1c183890716287c50d82291951194668882fd945e0efc33b888906aa291c0458089011a215432686430c9639f417e859f0a061942444c54b0ab21fea328c0650116022404681b3035232ac7b080e3071204d217ec9d7013a265c343896712da2c8c45d82fd0f921ff21aac8a106a9140e28b863486ab0d5405680a90d5e1b4433b8be31192290c28183831292285c302860b145e289c51587850152029c66f810b0292035c7b68ece8a072f8c3c283550d5e30cc51b8503145e18142fe8a171456289c7b680e31852287a281c35510c6310451b80ad01520d543688889011a02242eb86a910c60f943098a4b17c61e1433b86af192228ac3058599142e289c71c897b1f961e1442889d7013a265c10482110f3e22bc4598a3f129a2fcc2818651069220c4437892f0f922c2a328c95d145602744cb80d701be174c4658651092a3fca648c889149602b405483550da219dc5f18785144e323c648879f147d) (q (ReplayFast.packedGroup 6 0x80c419885707ca0cec1b48a84a0f3132c33d8aac9d6f1f5c3ec801480c7018c75b4f7780c63dda7dbc0631f6d105e03184169e0f018c7834f8180c63e02339c0630ce5003e031800e8f2b018c3ca464180c619024c1c0631305399e0318e669c07018c701467180c619c2209c0630825369e0318da68f73018c3dc4e5d80c6397272ac0631ca9393e0318e4e9c97018c72547bb80c61eea702c0631c0937660318dd89b6b018c6da401780c6005a00ac0630029006603180189cd7018c7354c2b80c630aa5d8c0631761362e0318d8a9b07018c6c149eb80c627aa600c06318012f460318bd09663018c5984bab80c62eaa633c06318cd2d560318b5480a3018c0284b4d80c62d3203ac06300e92cae0318b2a9623018c5884b2f80c62cba83bc2b707e926ae1f083db037e26aa83ac21116c60adc1a3507395c22fbc580507180c6310400a8019002e0114826506f80c6198432e8074a0db0b1c119506b80c6014413f5065873e3a727a3c06300323d1a831c06304523a1c38e85411eed14ee36786d30a7616027d3c0631f4d201616582c906d507b640281ec9e93018c00c8f489af7018c1be87431af61cfa828c1951bfd410603186670cd601d281dc33300362dbc1cb80c3140540ce32e863aa05f0e94117501b8f021dec17882a4a023018c00b8015003225ca806c77b0efe1bd4804c2ef05493fce06d83a714b1198e031889b0cc53f1e2b1848b0a313f16031850f00ea196c0b386369f7f048c1c04e5b843a396a7d7c0950132137c7bcc01d024d3d063f888869bff06f46ff48198d9e20643664f3787ae1e022b7c4dd0afa15ba799c2f705de1df2792c7490e7d3c5625184ee8a7b14c429e877a9e2722a47fd4f0f83ba1b4a782c8e719393bbe310861b035e40ca767c31508e13b36031882310420c542bf8bb1175621a2090c121011d3ac60e180d49d4f07543674e7597ca2a3272cc0630d72076c6c188269caf092c63d40bf817e057a729c2570e7d179e34288730362179a728c5150a2e137a718ca9d041e29a2715caa10f0e2a726ffc0cb02ed37e6031801513052c5e2c48209162d379e12583789b7b0f8c0fb82589b6707146ba4d9988823bba5f3c6a517cd35fe0318017003200544ed4d7b83862d326bac2f5188135ce09285f49883018c6204d6f8f0e1f545684d6180c61a9c7358017002a35060218041070102f619c80bc9a6f20b473a425d86720972029c25b00a534263798d089a630ccc7184d2f80c6064403a4d23814a394205ec86b017934761f98ecc84bb096c12e48c78052231a5b3c03d16cd185619c86149a231e746fc4d0f80763a9a684c5052019019624480649a032704758461f8f62187a67fc56d1ca533b641a8d98934f02944d34b59807a2d62675c6f11cb1338e37a8fbe99b71f946f94ccb87323c4a663c5fd201133061558fc48e1f0bb478740ab8ac602aa273c70f09cd271e0fe89c6936707cc4d94cbb80c6005c00a8019130d325e06585b09923018c00a8019002e2fe2605c0631815310600b8e5697e7006c1118cd097c703641a540a99ede02a25e9c327023a0e541be4b97803604025a0c32719a21d9c00d814e949700740bb4a478eaa2e0a521c0fd147f0eac1b34a3b874a0d8a517c337107528ae15982af04cd289e0f9822e9447128c10185bb01ae0daa50fc2a30ef9286e1238378942f1e1c67b49d7885622024cbc01b03e233424c9c3271671253636e81e10e0521762188c7a8d5f035c1f2836486ab234c0a5c7cd10e20b7405d4141803a0402068cde70b6902ee36c872c815b1e2c64e40ab89161382054c7c91001018e0318a26814f1e145a0409d8c16349a046c58d011719ec64c40898c92191c5914065896638aa031c0ab112e292c4548a3f114e290c054814b015a018c5158065145e17f4366867710de1f0451d887308361f243e38089011602344c98e7d014e32c450b809d083e288c197876d14360e2c0248f5a813b0d5452380ab112e292c4548a3f13ae02744cb88d302821aba032c0ab112e292c4538a430296018c51580650116022404680bb0d6a034433d8e7d0b3218d44a68c868d5f275c04e805a877f1fcc3be40d180c628ac05588971496229c52180bb0c16285c35a88a9147e0d5452389d7013a022c0448997011a21bc4398bf30f92034473e858d1192234c0438935084205067f490011e7903460a580631456166431b86350a2e03440a04353803605da0a0c065107502ae0a58355148e02b405580a90da219dc0a0868f14960d4c51f886f10e61efc20d882708da1e146de435386aa291c05680a902961b440a0868f1496018c51586af0cee182c50b88730836184c51380ab013a265c698846f08da0e0c1f288570f1a1e3c7a6818b030e04ec0248399143505060318a2b0d5e17f451786091486289c3058a17015a02a40a586d10cee275c04e808b0112265c0468e7d0d5216340a08a3f0bc232642ef8fcb0216043c0868a3b098e0d4c11b824f14360e2c024826904d60bfc6108b0b1ec20814457435380c628ac35785fd015a02a40a586d1011a02243548a2f011639f42c686770bbe13045138c9914760194817414180c628ac35785fd145e0224045808d1cfa163405680a902961b443548a270cee05020a5c0631aea28aa0a0cc99147610c45e9406380c6052c05680a90116) (ReplayFast.packedGroup 6 0x10c1c047338882110c43c87ef214a1ccc04986ef21a60ddc3a3473393061cca86dc331011d436608e839b06fd38d62e88e35020139ae08e8ead073e39ac86bc24b06fd435631f85caa1a7006426b9084a1a304641bf50cf89b60112866c1250fe1256e4ad83811f7e1fc484b90c70081256e221895aa19735d43a14b038dca2c0a864c125085e0e02859c4dd085e10b485950c789b61d1a862c3991e11430e21283dca183093c1cc8751217f35ec3b650bd904e1e1464750bb802a00644cd50b98ada071c17b8016a16f048c2d185faa16342c41be50b5885e302c1938391085a37e41be50b3802e4292858c747215f1fa43f38df8a15b1f743ef8df8a157241446547db8fb6225444250a98a2e406a853c327072636aa852c4db09ba005402247ef84aa1bc400b87ef1c41428e00c8015002e278a850c32707263c22399d07119221ccc41a85faa13f095c72e85faa13b0674081505789ea415c27c509b80ea12d42e5509980e2065c2c086cca12f1bc43778040a12b3344081909380de08ba848c38b009209a2847c2c1063142362ae84dea117182c82085cea113088c1b347f18fde1fc46fc508784563ddc38f50859cd616842fd5083952e2b044208a6c9f8b1a447e25081865a0cac4cd507b85ce0c620ffc77f0ef607fc1524f7f9ffe3dfa800c39b17d93e3607c83649e13093c1be4f078c86188274bc40d081601d26d7cdaf0c6d39862cc8c871b5f18d40b68d6f8a1e01d240ec8350f0627ec38747258b4a169c4c345c38bfe153a2dfc601048e010a1e2c3c9078a0c8c19283ef07da2c522d8c21b06c510ee39f8e970e850d56111871e83e7165c2d88ad108762b5c3398ad503e62a6441e859d0b36278c2cc8acb107220d440e81f703e216fc1238a6f04ba2a141c883631cca0f9420583551c9e2b322dfc5970b3a166c4f18599159607cc54c867315aa10ec56b881d03e216c4568883910e628ac33b8a8511520e441b183670f2a16fc2e18724903b165c2d88ad108762b5c3398ad50b322b2c0f98a99107a16742cd89e31072207420d842d085e21cc00b86770afa22a45158a85072218043058f0e94570fac18e81ab1a49207656b837918f60e445378a8507d60c74692825d035516c62cb843b15ae19cc56a81f3153216645658a2d13ea26d4044c945011216c42dec7c70cfe21ba2d8c41f1fd240044698f3c811325147f4887317fe1a044698b0b01123cf221dc5970b3a166c4f185b1086610d400b88970fd610ea2d8c5970b3a166c4f188970876220c2b6869b0fda005a21fc29f002d10ee43f8881038e1a6421980168813222c33843cb89be1d1a14bc255048e1d8a0f9c597106a10fc56685b108122b5c14b83e503e6106c1e58871113a1efc56a8daf10ad07ce2cb843f159a16c420482970b3a166c4f1883903e6064c69d41f38b2e10fc56685b108120a5c1f285990b3a166c4f1883903e60f8c44e81791cc22b540de81b710b218fc21d81f1070110ee615883516aa1c7c21d85bd0a3b207436741f3906a07ca14bc5970b3a166c4f18599107220d428e8a2b07b607ce0f982971c9d28ae15183e1037e05e228ec59715ae16742cd89e3107201bc28e841b10e619dc82082a307c206fc0c78a2b1653109c00b4a2b8afa22a4368451d8b2e16742cd89e31072371a21dc8350d9a1b442de871f10261c72204c5970b3a166c4f18839165210ac1f28597087e2b342d8843b0b3a166c4f18599107220d428e8409033e064c0cc8ad507c6215c0f987850e3e1c6c2de88931102203436a451d93c630ac783443b8b2e16742cd89e30b3220e441a807100e6393c0f881f308760e0428e83e28b63165c2ce859b13c620e42d88a2b15aa35bc3c2885707ca2ca61518b289adf20e42cc859d0b2e166c4f1843f159a16c46b788350e3e12d4783c2a30efa338c3f585189bb70ff41fd80749adf07c40f9842b07b60f8c1fe8179037a0e02515c5b110723c1c7c649ab8812101c03a45b18b2e2b5c2cc8acb15a210fc566907b0b3a166c4f18a2d13ea26d441c8835054616c420d887117fe21cc3df87c10f921a045a8877d159e234c3c28e670f4a1e9c0be8ad51f8e215c42a87470c8e08dc1248c9d145629ba2d8c9e305460f6c1f18d8b032605e404b8095037a36a43f9443f8b2e1bdc783843f0b622b444d583e507fe36e456a49ab8b2e166456b859d107220d41f083db037e106c0bc887100e201bc3df877d0ce61ef22d8c597087e2b5c2cc8acb1e0e167441c8835113a2b541aa83e513560f841ed81bf083605e4784887110e601c43df86770b2e16742cd89e30b3220d45a8877d1f8e146440c857d0da2204c39e85b1159d0d5651689f5136a215c42c87850f261e44324877d193a1efc3e9887110de2b3c0da867f06a910fe2cb8f07107210fc7c68ad4887f3c1c2cb859d0b36278c2cc8839087e2b443c3885707ca2ca221fc83921021f843f18d6f002e215c21f8ddaa10320d43be87a116a214642b28d769e0f165c2ce859b0546278a44ec89d1e0d41fe1518200a0f70e0c2cb859d0b36278c41c907b150a0e1c537824720f941ee1c185970b3a166c4f1883920f641f62128378a0f70e0c0f88c368b63165c2ce859b13c60a8c2df88390b0620d483d860b017621c411b841b07c616c41c0507b8db21efc3e0877d15a21e143cf8ad50e06))) (q (q (ReplayFast.packedGroup 6 0x2a846928a8ca2f70a543be50db8666436a819c7871f3512f670986ed097a3f6425c915b0ef640cc03887e90382455225ec6ed1c2631ac25e8c8b00e61e047c9843f2035445e125837907020e7c88b5179844a0d8a8bbc68b0a9d33ee67d8fd78b3212ea67dcfd719f639367ec8f9299f733ec8a8831700e214cc25d915b0c7645a472685cf1d6e32f28bacaa716022a4c8b9c3eb078d45c637a843f0ef945be37a82990f01459e0b3817122ce01d28b6c1bd02e20e040fb808ea2d701d415280f5012145a631a91610c7533ee7ec87610fa633ea8b3cee1011d45968868368a2c70dec1bc804104a237e28b0c1c12219457e41d8735070145763ef830f2205456e7ec84b90a7e18d28acc20f1521455e1878826a2ab00540bb514b8caa31aa89fc3a906c94386194914a87af1d5425c43d587aa44fc24484850b4a1e047998b0907ae18f40e390e0a2a70a6c3c051518eae12e28a7c83b066e0cd46d0514d8e1620ea8a5c335046144ce194913299ff3ccc14d85cd8efa1e0428a87f287ab0f542e6870b1e6644fc00f879519fe071c00c513f87aa195489f5149a212333c8a3d12515ad45162e28c70a28700fc13f51418caa31c23cac5a50f2944fe63883d4a27b333c4ef513b90763924196808e8f2b007428b8794a27329f45498f3914c944d632d8074a23b2b1c2c28ad4a2132a5c5648615150543e61c99120889f113c22886d2a01b0c9c87c4b3184020242445c88b166139b61ca91208b9b0f542e681c70c4e39b48068b0921c315b400c500d87aa3f5e29f84b88b9b17341ea4f37864e447259dc1c3037e023c19980d48b9b14fc25f8fd909721664330863d003a173244fce9706c91e563ca863c90fb0c5444f4795832a17360df817687ab106c87085cd1e6e1c2c79987950966442443e83d5225e024c87f487d8b320f5443e8b3b0ef90f562cc8c8707aa2ee23cac795038e173479b870b1e664034870841b225a3f5a3cac5cd225a1e52899cfa706d13cde8068f370b9a44cc89a90e12212106c7ec8fd79fae15b400c90fea26b173417b8fd91fad285e50b8afaa26744dc79b500d8856173279bc5cd21c2322c88087450f2a3cdc7eb856d003212ea7ebc77b0efe20d41eb863a9e6f0bdc58480908f2b18d431c88351e6d17362e68fd709664384884870b1e661c5425a879519fe106c80690ff802a44ca806cfd72212173438590e10e2a12cc25a868f0f2b1664799841b190e18d4712815502ee14544b9819310ce276c3ca8c3d1ec13f5e2e6870b1e6643847eb81c719fe006443a4fd78b9a1c2c870850310e938962d38e25002921d68969135096d173687f90e110ea442489b85cd003a00542b68fd68b9b438443a91090b323f6431d817700e201bc2e6901a9faf3f5c80684b8a26f16647ec8634a1ff0bdc7eb8e6c98df2ba457f8afd21fe2bc243acc8b220239b4637910f0c6a33fc2b68875201b01cc8064c6f991631bc00c863b097a20d489ac073203539b617b8e6d201944ce5e3899aa26321cc4cd512f802a15943a2c5a70e891e5619383910f2a0d8a882caa315fe441453c5129a2522a92896c533090a12da895caa5160244a653d80531521449e74b8368a24b2a6430a8a84a2470c9c3b3837c804b00944ce5121864e0d9a718ce3114fd447e2fe911aa23b0e44501511b8bea153c6fc812309ae011265ec6b31979446624184dea22f032c0935115802a0082889c041029d44461938c56a21f16942d3809298df006400a8c6f0979227e44f8826a21b0314879510b8b4a169c04850ff97ca2bda875c21f0599438687590e1221243fc00b45e98bd2137a884c1c7037e321a87fc6f51e654386875801f21fe438437587152212005c0b981c70c72143c25b5109866a0bcc883c29d0401438687090ffa1d643fa882c053151d440e4548826a1ff007c25d84b70dd61c54038853321fe44060e381bf0c7143fe00d8017181605dc177863b10720802875d0eb0b321bd428a877b217218d287ec33121f203fc10f8074a1e706440bb50478aca411a61ec31d187943ae28a90eaa1e32b0c2c28ad0a1d743ac87886eb208e43ca87dcbab10cd43e674b90f787220d8a87aca990b0a2a5a879c097003e006c31c817700e212da878d0eb012e322c00d801f097a01c40bb80730c7215b480650ef874e3aba50bca7d15da2bd450b8a92a1db2bbc2658ab2a1d7145467150e986220b32873c6f1107543961238200a1c7007c25b853319c543866458ce2933f267c3e086ed130d437e1c1837ca1bb14947a6406b80d62602869c0750a1e36d2866caf30c862b6a85dc4cb09dd4296038807308313c3e4548f0ea10b0cdc1f145038b4a140a7c6c229074a0daa2a6c8350dca17dc2fa85690a993d060d981389dc7005c85d49e79152279a740c30b1ac310b42374b17862e1d44143498396ca2cd42dd8b170b69197e32f8ee292b7333c2da8587159521ee03a8e971f1921e6192883285fb1fec17e84ee8fdf08941b5479b8dca1d3439f415782ae3a02399c06112fa1e6a220c4410d4e1a94639887b10ee1ccc6b0883719211cce35386a50e66095c3f788370662433c3a347ef84ae0e044ad85ef19d51cce199801504ae3efa220c4410e66316a220c01b216e1fbc220844321491fbe85b8333110e1cec7df47338e66221c7a090cd1b52433c2fd90851072) (ReplayFast.packedGroup 6 0x14cc31883df05360a8403a83190c123bc445389ae8d470f5425e8dc7048b10f43aa84bd1fb21d144c0875b12ee1d3c4c38495048a1ce44c5443da2660a7425e83d5092a43a4351912f0eea373421e87790e8a18ec7c9809101260f443bf87f310ee217c8c4443d892a271c29989ab225e0f3421e91c49b9b44cc351877507aa12f4874912f092a37343bc88670e8a47126e6d1330d461dd41ea84bd21d244bc14e849520b637343a291bf0ef621dc43491c49b9b44cc351877507aa12f4874912f092a18c443383dd066e47123bac3d5097a43a48978677053a1dd46e691510a661d1431d83d10efe1efc3ea886f133544be67186311a751de641b86310ef11dd68748677053a12f41ea8dc71b9a454403880730a6614e43a28f930122024c897883707b61dd418b9102a25f470c8698c511dc5371e19a8dc69b9b44cc3b086a3a1d244cc14e84bd07aa1c2c38a905b0d461d5c6e689c70a661a3c1e6c9c70c6234ec82d8677077e0f8c14d82a100ea066c1e691cd225d0f364c380211a3e266a1dfc337079a02441df4dcda2be1a3c607c677237e18c46e683dc8d471c5438590e9097a0f5435191cf181e457e19a82a31ba60802607cc0f0cee457c318832f07b9457e3a2915f0ef5303e3ea877b0c62303a351c70b21d20a7425e83d5239e1a8c4e386311a7619dc5dc8337079a266c628877c938f46f431d46a3853a1c2c82d84bd0faa1a8c21e877d22e202444e38bb8a39f44cc3b14d3b866a34ea8e6c1c501a910f6351833702ea10f489750e9853a456c25e829d1b5e0a6c38a91cf239a43a28e7c4bd053a36bc14d870b0efa1c5489991cf059a203c3b151cf897a0a748e6c3fb1b5d472e123837904fa08028abc7e3112a455a8e4c86d0e61101e14e84bd1b5e101c433515f98a2266a8acc335177144ce14e84bd21c71bb46b14dcd866e00844cd8d41933e21ba65ec5690ada1d1a616c6f11916094c00b4949a2b229ea14ec5a710720f5414e8d4086b722a470f429d8b32438c25e4245897a0f541948949048a14fc2e4906f1f4e37348994245897a25242cc83291672252412286091de203dc1ea8dfb0b3212f414e8c2d1fb212e40398ce3231a1d6c1178e28848b12f44a485990652125412285c706b63f643a28b39197940ae19483f921dd32f63b0832919c626044c386d90e0a080c82c435b8e2a12d4899429d86524532122c9490b32173c07b902b097a0ca41ea91c9048a3f648d98cbd22bd09162cc85cf239203dc81591cb1fb21d84028915b1f261a341228091072645b2122c3290436005c14e8245061a0f6c1ad827ea3971d748e4c0ff065212d47d38e0100e9252663889490975471e1018706a38b0244049808f2311441e0a58b249917441c00b49498e2a12f41ea8c8b0e8a12dc038832907f22f0c4a451c38faa434a8e0cce3012646fe3bd8cfb0fe546f61e8878099170ca42998c8b1f4e1c541ed8d2b22660a6c6974cbd997a049a8d5c59922d2173a8c6c0910126023c035514b84ae0de225ec4bd2356182477886a1229616648c651bb9fae053a8d5c6a10975462e3e087308d43462c25e87590eaa1c2c35091ab231612d425e871507523a5c1b585c71f0534b667d905b1a59462e25e874b0eaa1c2c3508c71231546e63078f828ee71dcc41d51b7864e0e5c890883b03ea280a350c4bd07aa22445c6883f108a220c44086a30d421fb48b64d6b907218ec7c98d6a9bf7223c6fd51418666024225ed141097946d608c8df8a367167c3458634a363343c39751958c1640aa8b6cc411bf20dfa8b5c56909c13d4601291ac9e1b2a8430a8a8c8197032c0204bb78b3e2eda65ec1c5037a18e243acf0d159112f625e870b10ea12d47a8916d0eae1c541ea91b10b32416c454900d23661df48b89195190e32f437182bd062a1ae42364cbd854a45ac1878cbd0b9d46ce3df87d91d6e40447718f491ec209744385195a32a393c14a9154a36312f438588750b32436c41d51a995ea2ae48cf8ad6a34f1a446439167036e3916405880d0da121d625e916d0e1644b425b88750ef61e0472285390fae10fc3488639036e1b428c9c18f1ad5416e28a905aa3030a54184c30905992cc621f8b30a2db3d4425e87150e160f548b6918b0b3212d43b191a5230246a48cd8331052e10fc100516d9ea212f438583d50e9a45b42cc8cf3234d45b6709912d10ea464c3c083311b5245b40e2863894770c9c51d51af858610628d6cded1e99462e89684b710ea1dec3c08cfb00e2006c8c580970fe546ae2cc91a7a34e20ea8cec331233946a61cc80150496332c185811520d546068d28691230218da8d3cf0b06620ccc4b986151315469628a868d0c692cc63be8d7516621fca8d1c3c1035a05828cbc839070231048cb8042a343200415887fa9eaf0f1c7ab83c2a33f132c398519d8666466e1cc8c78a333132c7f84e09832638227a8c3d51ea1465e41c8251070126be0cd89aea32b01bc0b580910549464e896887519f6005a8c8d0ab0425463e2dc818b0b6933ae6488ceb17f146367ec91689faf030c02044bd9fae12f28c5c177087e15b431c4cfb8ef60bc43c044bd99f612f43ae406b802a35fc65d801700d63b8a8c4c0151afe32ec00b89810042461e3c38f3ea30b2b545638a91193e298a8c1c2190401460604a87f322cd45fe04a87f2a2fb)) (q (ReplayFast.packedGroup 6 0x282c51c8a0113822bcc53a8a8b07d634947cd825d070e367c296887110e62ffc6f6901c94171b9c3098a0b13c2286453d8a6b14ce29bc1f58d25063a3c8c7a087bf0efa0a2c7a883c710da3da40c08da511e202e27a0c4cb10e2311c398841d083e1b8480c4a0b8dce282c7a04fc38216419a7aec1f720453d461f5831d07813d06438841b083e097450e89a515022a142658c471e4636dc39886df021608dc687837f021a3b2e1cd8a4e92731b9c4f48a21152a2a7c5348a9914163c8c2658db710e221bc39881b3127102f630985d71d9628345228af3154a29ec55b8a91017a0e1c77b8a63009221c44398bff0f9a23740d38f409d97184c7658a3914ea2a2c54f83eb063a0e1c77b8a5d1f7234947cd8d9f0a5a3d42765c59f0bae1b9c3098fc30d163bdc7658f5d0f7e1dec28b80ab216e17ec092917100813b2e5338a4d07d60c741c483491f72035c7658a6c9ebb21c412e8f5d1501411e1c3838b149d3d7620e841f04ba28744f28a4f00923d744374fc38dce282c53f8a69070e2a544378871036a28844f485d70c263bdc52880491dd23d7646e8bbb099213da774c23d1eb9282e3df8a0a835306a409c4d4989ea13dc291857699ff166432a9194981f1c4415e47459bb62ca21e6c3cd1cce1ea43d3816d1bb6372c5fb86770e8a1dc428a85170c520f847e1841b084e0cd487f47458e8a18ec41c85a507c20f74151841b22612fde6d7863910721dc41f042bf87f60afc1ed4b29865e430a4bbd06f190d18c655b84cb15a9189e21c8b2888b30cdc22c43cd848a25dc37386310c4e1c944cd85a719fe411c1e68f33038e3b8a392c5a521a518c6373833519c60a8c834850f0a2a1df411080750fe605b47998d3a8c4f1b9c4bb82450c4e0ca438f8223177216942d387252382008428786330f823e9c70a8d2a8c4f1b9c4bb8bf7208e46fc28b83cd08363ccc0e3801721fd0f3682391bf0a2e18c431786270a1e34ec1e68c0e97ef1b9c4bb82451dd22fdc2d285a7238214543198d49054634ec3be8f330fe535262d285a72382145441c80910082261c01087f30f821df443889f7083609d25fbc24512ee3ba437390d319fe4704897850f0a2a0a8c110877d1b5e01d43f98f3317ed33fe19b81751b9a194431e8cff1e66143c28a80751a920052897c24521a6024c04887f30efa0a6c874cdcb1b5d434e28b84930ef615ac8df506999c60a8c10085150efa0bd43f95021a0de174a7a3c5a50c6e18d40b6850b00e937360ba86511d16372a22fc6cb08be1b324bbc2450eae25dc3738d1107a63b8c6e686e71a220f4c7718173087234ec38f83d593ee0f54116487b874e21ea6e6c3290e3e088c6e64d49838641a2635c0151e8d25de3738757048a31ac38f822b04460ca46a489771b9b2ee42d285a7011d25de37383d304b20ca468887f5197600646fc8015214625ac4bb898f006a132c7918bb90b0616642f38dcd13be1efc3e68f7f0ef6434c45d8dcb0c66100c4ab902109ee012473f81d901f206826a4c59f1a9141a60ce80d4a0b7161446a4c6b8dce0f4c6888757048a1b9c635871e9b9b21c420d838098d727dc3be87810f7e21c420d8dcd18d605cc41c83e298d727dc6358dcd93ee005c11682c71a310f4e3ec83d29b97195c89a4d2d8c0a3c3a688c5150fae1dea635c17307aa3f125dbcf8507c51476213851c966319542e549c791a6246c18241ef840a0c7c11d81ee9357144400c46a18c0a077420344bd8dc601d2227c57d089d0f5616383de848b0af425e83d51b960912312c5a5003205cc31e4245848a14fc31282450caa0af43a4874d0e1612f4122853f0c7e125489684b7003a1694241863d032a271c6ff8177176e33cc8a442bd848a14fc4d584bf16621a8424285a5003a12f4122853f07aa18f40ca817700ea06dc6358b1b057a0ae444b846c98d72cc435084850b4a12f431e801d048a06540bb80970e1646fc59886a1090a169425e863d003a09140ca8177036e26ac29f80750e2a0f546888b091636203c15e846c8c5720e43158e8a985b1b0c2364b319356091429f912d097a12dc2d2863d032a1c2c4e3d15300e9270e02280410bf126ae32a824490ef0c546ed82cc90cf1d5425f46299bb60f7a312c655097d12f625e8489048a189c67d86a2897b09141ea84bd228a189c312863f092a44bc3148837066e1e046d0829b13c641bc89e46298c5218941f1914d053641bc6354779914e382442286ce8eeb182420347738d3a1a7c00c46a38d1a1a4400c451d861e11b221ec9c322c9101e28e86cc848b0914244848505390f66541820f14d90c261fd829306110f5e12582f8879f083c53c43bf8abe15b4413429d8b4a3e4c82d8cfb0031091621e829d097a0f541ec82450ca218d431b8daf080e0f3c0b983d1058e0efc3b98886877f14cc1eb8515097a0efc37a8c2d16610efe29983d70a2a02443ba877d0e161de2122c43d20d20f5425e912f048a0f6421e8dfb07aa12f4897829d077e1a8c3a289c70ef31bb48c646a39fb20efe1ea84bd225e10f414e870b0e96416c1df8bb887b310f414e84bd07aa371c351886707b2194431a8daf0122024c14d8c3919ce1dd63f9874b1fb10f661ea843d1bf61a8c1ea84bd1b8e0a743ba8fd90e8a18ec8c686ed07b21e023bac6a307aa12f421e829d0e161d2c3ac8d2d225a) (ReplayFast.packedGroup 6 0xa9c080914504b61fd431f8295120203464e68a0d15e62adc5638a910db2128c5b285b50412162c2c488b31d7a03444bc88bd0b761e6407191ba920318fc189867710b222a41f289010de6145c3ca8d1119f611b40ea8018920318fc1898fd103aa1b0c75b910312021f5c3ec80169fa30c4c31f88a910b20f941cc84709d6f07543618eb722052fde1d88fd0920325cc692898a852b184c8a2825b02020a9c19c8559044a0c4c6748bf7059a1bcc14a8d11233a00622acc9cd141a29145798ab7158e2a9436c84a316ca333c2da8831120207840f180bb10da15643e683c9035e23725fbc225062619dc67482cd05320a545fb85a7226a18f428a8015233b22a40ea8bb4a26b0cb489a4bf7807e010c1d2827e820319dc05e81010f0a1e8c6c18e6102da2fdc5ce8aea97ef1e1442a88570c7e0f945fb4b9d95e62adc6c98ac6820302f408091450cee09145ce4eb18a1e338a5cecaeb1b2a434c5ce8dcb00ea19446d7816d233a26025cecd9505363ac45ce863f0ca218dc8d2898102e646f25cec85907ca21dc22c82191301040605e9145173a166433b8d950caa2ebc3288daf02da19542cc918906260a6c12290d311520fec43b827d08e207740808b329d6320e441a877d0f021efc319887108360f8a6e6c3371b9a3ac400a4d958de6145c68883d30c492e761228677228a434c5ce8d951b9601d428186511b5e05b44c3919d906a47026cacac115622bcc25190d305360c4c58d8d950ca2261c10c88769b2b0a6c58d863f0b6a20b48d44b9d848a434c33b91450db222a48ce8d951b9601d428186511b5e05b441a85830b3e2e7486191c1131625ac4ed89df13c6354c81a814b17ea421a8e0c2a31a7632943be4d958db2434c14d8313163636528dec6f507a6005a6cacddb1b2a2c1a8ddc04b0a4e13e28d4cce91b2b0b3422c8203043236528cec24521a646247d3807503b62ed2869c57f21a546262008313053608941664dd98dea0cd46ec517599c6371c2878ddaa2cb0cdc6e6515f8f96133c395515184b20dfa8a6c23722930c9c1c88378a28b02f43b04e61a0de398289ec29921d53ece7d98074a1e7321c28183cd2052459c8794f49802a3d2289ac0c506d144ce6c184bca2631f6418784271cb211b277ecefd10e20b5416e826693ff1bcc4ff512f8a5a1c0287fc29b00e9434e3d0850f0cae151281ac791206a3cfa861c03d00761cba686c6d91f9a052c5ce886d036a02ec395803b0aaa421c46e4a3787e628da15ec4951a1a0af2513c2bb144d421e3428b0b164641a63268ffd10b13f3625287910e013d764a084a69e17042c09c4e6391520e442bf881f0afa3a5c85a8468996742d41bd4c3380e6421a507c57f00e90f3607b9028817b19cc05e42758f5e196465940bd981e3d74507827516020f3455380bd15f62bd450889d11492303c549831d0dce398c7f48f9b1a4a1e143c68c330e4a3c2c7e687bf0f8a1f0c3be828b22ea3d440d6818116493f3655c8af515ae46a45938db69cc70f3405e827515262c042cf86e7154e303c7cd87850e4a3f326b7c64d0c96327213acc0f1cc609d4507c327203109d613a8e6315e2303c05e8afd079a2a8c57b87c1151e0e645078ad3148228244e488711e463da47cd86e70f0a1e3c3c6871f16460874113817d1ade406a507c59f1cc61b9c13a8af1017a2bdc3e08c0f10e221bc20d86771a6241a48ce8a0f2396466a834c6e70a2e434c281863d032a399a731c3cd04ea2a8c05e8615151e0e4413a80bd079a2a8c30a8a8f064e1b9c6078c750e4a31e4115822320362764287807501e6398a13ac275064e303c7ae90198726369e11486e71b4e1c7a7aec0bd0ec5371608a804098f30c9c38f83670dd21bac8dd4c758e261e9c7bb47738dbe1caa2e6d0231eba09442e64275879a02f43b1901904b61b9c607877318ea106c6e28c79107216942d3827500820a5c63d4dc5941a29145798ab715f2430c56a4c7590e231d418e8f1e98f3303c1e680bd0ec640643b986e7083637144378f1f07320c741f58f9b1a4a029c3c2863f07121c9438f8203043a09c41a68c7906fe035c08a810b0ba6295c66f8a549b8b106c12d86e70cee21b487f90691f36349405387850c7e0e0c38f86350c6e0874113850f1b8a31e2834ca1d13ca2a2c540906915091dce373859f10760c6c63a841b233a145c86984931cce1dcc31a81950c791dce2f78ccb0ee5029e7cd80a716d5406612d86e7181e2a9454a8aa1153e1f0451089e910e221bc0da8677225e2a642658c470d061cc437082dd203144be2cf883b06620ccc4b990ff8a06434c31f8d3ca187347c3e090698d063d026e2c16b00e931d64388f1f18ea34d61f58f9b0f0a24e205ec3cd181e1b9c3ce80bd1a6a1c7c11582232036145c840899b0b4e20ea69acb01154e1d5c3ce86e7181e2a4c18e83eb0e3e2bfc53e8a93070e371205ecc0f017a1e74373871f079a1b9c115879d044634d443887bf0efa26cc8858d549a6b1b9c3ce901b0a2e344420d8d352043023c048839122d940762cf8d549f67166407f90209abf05ac31b4d358b4e34d205ec3cd0f3a1d5c05e8d5f15f9352645d89571a91357e5478aa3063a0fac53c86e704ba24e2505c18b1f6524e61e088710516357a05ec3cd0f3a1b9c6888757181e02f20d4c1b3035102f630980bd1272)))) (q (q (ReplayFast.packedGroup 6 0xb0c13f498390e62ffc5fe497981f63bc205ec59f0edd019e05e80670eb924062b887fa90ef10b488b476f8b4a169c2df46a195862f9456343cd95a22f9456a42bd873210941bf4219816e03a2033c067228a086434686911dc62ae457a868b15ae132c33b85e50216332a10ccc67017a019c5768af50db22c0410c8aa70d4216648a282bd079a2a4c7cd8d250f0a18fc4c4876f12f10f3605e806715da2bd436c9145057a1a8410c8877205203fc1e6840b131121de1d285990db21984837840b22f2333484043cd9b060f32350c87700ce2b2410c8b01017a2bb457a8aff1572128c48089830d422b5c656835a93072a9c549831d07d62b247dc8a649203019c05e8aed10ee1d8457a86d915922bb455c8c8f0f0a03444808e9700ea076c5da487780ce08645538b010c7e21dc43ccd25152521de31f806715922c0405e8aed15ea1b6442c83e50ec20e9451147779d7a21e4456421980ce08643288e250a06376c4cd87a11d61086603380bd13062b24837865d07f61e8c14d8d9508b221dc3bb899b043243841f049838c7e019c6438b01017a2bd457686d91f9a2a4c50889d11492354c4c18ab8990f0fe40338e2500ce0fe46c44a239572288c5b247778c5a05d48b7899a879b166431a850f190e140c12290f3101e1ddc81483cd1a5e43ac4cd4e258ca2140c4cd82a3066a371c1f081bf02da360c7124d898cb6372c6c18d89053636543eb87d908b23b8c4cd81731b6b0cd41f04d89853636547708459133534d617783dc9a1b0c3c3ec8e58999318d46648638995b15c485d4b9d9bb6109c2364a1b9d8220ca4f1c01b020527661d2822504fd019e633806693170e644bbc86d1a62466a436c3311435019e033887310de1efc8a2841b10d925d6052809f145a132c27b486d87320c5c06888a908de11a40ed81d503ba01d48998051058e15f413f824b1881205625186d916ca3f346a98a37041232744658c8d1d7a14044198321116613142404401996e20b446c42cd867e16e214ac64d1fd903463d0824521a5019e0338afd0cee4514068859908022a3c1668aa3052a41bc4bb85030c6a143c03a816702d6276471288138f0a3e6a14ac0bd0cee0a52166c6771cc21e8c1898d950599100606885990cee02f4200906f0a0618d48ad850f1f6510068a2867701a2100405e82958f460a52200c5591cc103460338afd017a2ba45788ab5158a20540688a8f1aa62a8c1f584a30db2216432587051482272450486130801034633b881300ce451440a867710da28fc1228dcb01a121b60338afd228a19dc6da481580ce19dc4368813902620543d181011b0521b643689749307128c4c149759b2a09148698dcb00ea36bc328816d106a276469d82a31c4a06ec722877c90db36548a28313059b0fec166480b8b7616d40728cac8ab31e8c8c442cd8536116416689d881a3434c03a80d110162762200c4a30db228dc1048c9d1d7a32344198321115a131424085510a01073e200822506520d8a0b8c7931fc5019e0338d830f4620544098677017a05c42cc906f12ee18d40c88fd9205105c633b81019b961b2c36881d9031e36243084067820219dc05e8171147e019c0e7859920de15644bb41cf820202f40338a9d15d645145578ae513fa28d40b882450cee096c55f81cf15120c741f58d251f7218fc52d90d300ea07642038605159a1a0c2c288330dae34d44368f40839f019c0808171147e19dc8a280bd039d156631a850f00ea059c0b58e251301073e12290d31b9601d4068880b1301034610d832b1c4a073c0b384070c6e167c4f1406782e209140808677228a096c3fa898900ce27345068af3156e2b1c55286d916ca2e7415a855906720c7410480d110663af429689750f3115665ce8ac7156e2bcc36c8b65056a29144e687f50c26434c2ac80750a5a05f475949898b32064e83789770c6a143c697902880cf04040b8819300cd261e6a98c9c80cf28fc122867721a6372c03a880b02fa19dc68680671c4a073c0b384070c6e20e42cf8d970c21019e33b89df1316263c4c384a307d61a8403389889a1b184c54b8a7f135227a45108a9f12e6354c81a814b1c4a327468681a317fe234a0c9c17103264512712c6f51a22357e7128016947f007c37990a88327091433b90d31b9601d40c9880b8b4e357a0c9c6771b96140c12290d300ea064c4c38a3f1016203436586d103b2184251fc6f51a220cac10d9171039e101c4f1c61101f228fa4c3c9df130e00d44c7896b126e278c25186d9206a052c34187051e7e0ad484341939b96167c31b8193031e2ed2712c7d922e12ed64548bb482e3040433b80bd228a05c45758a9d146a26f415387f5052a2afc7128a891a4a3e6c51b864b1f61389614a8db5862601bc11289010c7e33a41d288a9176a2fdc1b58eb7020505c60808677017a0a540b84ccd8de6145c2498ccd1b6925e66438503062601bc039824502ee38948b381bf036e0b34405846f076239dc81442958b3201cc32a8baf0a06469c8868b3282e30a54080914512f201bc33b81710cee140c03788a91c4a1bd47708d11101a1f6436881d5002d38964c5808f12e6261c18e81770db220cc2c1863682e3169c31b91a51bfe05c46658014859b086414c82cc92f319dc480c225062601bc03983a511523a5c8ce8bf723020dac7128102852b) (q (ReplayFast.packedGroup 6 0x87480d476f84462d4a350d12d02ef33ec0bb4601914e183c74d45cda1e22f9443a449b94d2294454a8033870a00ca221cd0714dd101e18b8287051207c4836823308e20b246f243718d422afa081c3270b4e1694300912f19a10316062819102050a6618d8831168a0d920bbc9b30f0103360bb8663019905de066829902ee37ec447887f05ee1fac21a8cba853305dc14c8a8b080e05dc57a8a9f019a0dc457287590c290dc60bb8af3153e101c8198aee8533101c0668eb1113e03342038eb11c8a1d7a0bbc0cd102a39240668177181e444c06681770eb2110c203912b080e110c0bb80cd0b9a1d64453893309360e746079109228e161414c876f14d2294407183851e720d2c1f2820306e23b5c73381db10ef11ac238842d06311dbe1f587258c2a44e214cc31d154e2a543e084cb0531126e5508ac314ee126c52f45cd819a0e743ac8c0f15262a3478f83710f0a1ea47338dcb03b624047b843718dce1c7c39285cd13ee1e043be85150fe610b47c3914106f10a6618d88710836064e74185e282ef05dc06685990caa444c7268d7682ef05dc40a80cc82ef2234203837102ee0a646e54177911a0dc40c984bf02ed0dc628180cd080e0dc485b83a1114e24cc3b781930c6e46942c08fe3012a21da85bc5030b3e18d441d80ab0dea17ec85b80409c233c3457d4c038c2a2a2235ecaf90f822c02271cae70f822bb21b9c09722fd0dc6198833323190a6641a88390b4e16948c682470532460a0bbc0cd111a0e842038dcb1806196c4538311109624cc35e86c100a21dbc740846f08e205dc217827f09c601ac11b83731c2220ec3df8370a10342045314e478a861ef263cc22b1dad1c363758e4682ef27fc0bb84e48e131c343848c7898ab0c9c04a842f04b23152889c5990caa18242e54fb3802e4452221c0cd08861d641cb8327181e1b9c63a8d5518f2169c2d2822322252fce1958bf29d631b9c3ac8c0f072e0c9c6aa8c750b4e169438f85cd044601045b74e4998060332221c0cd1806110a722c0cd0b3e3924203832710761bcc8c690b7024602ac2708b6f0c7a025c138910d21f1110e0668e451bf6223c43f87ed0fd6110c6ba8df916dd391620380cd113f223445383ad064e24cc3b78e4910761bcc8c68193201a227c11280f300e9064e03880730a1e195c0c98cc891a30054758488d880e1d7a40ac89118b51dd610180d72241101e0668775102a03344468c03151603343aa8ae515622b042518acf193e101c52e488d819a1d543ad88a31806234240ac0cd0eea03343aa888d102a2bb436c8aa71572034460188751c8a39ec5494e4590ea2b2457686d91c8920560668775102a2b1c066875515d61b64552875b01a2300c56a8585226a39ec5484815819a1dd40668c030eaa1d6c40a8abf153a29cc7d98a89063a0fac79c840714b53ece3aa875b114623421d7c60f075d234660283971f66183c2d385a522662d0240ac6d9019a300c068861311a226a45108a99152e43d44f48a951e46391440a8a7e9c8b0ea474b913691a31b640668c0301a21d6c3aa91351c8a1d6c203914514de295c4688a849a0f0e1468351458db21d6c8a184a30b0a45143fc8c9f14cd451673d8a4ea28729b454183d914aa0fac1c28d7c880f0e743ad8e3b03ba183c0a88153080e045432d8106a26f44dc18d8832a26f0d8c1018b64a26b0ea47d9900d2372169c2d291338c0244be0f8804298cb31945375051864e42d48b14fb3872e392419391b71076053c3798fd68eeb166432a8baf0c121dd47d985ce9807180c2cf8c030be202ac828511785820b1c23650df8afe3a5a828c63520a218f2869c6df11653b86219843518d5386e115871e911708a487c4177812e007428881770c79033606680671116434a6adc529225d32b654486d91515221e2b585670926024a3b5c89718b5114673387690cb63b82066ccad019a1d8a080c7eb1c35033686986e7181e019c8708dcb0a06221c27080cd02022bcc55b8ad5099611443df87ed0e6235fc11b81931072169c4ed821d04021dac38f41939b963f1431a410180ce434c3738c0f21c2372c2818887020220e42d381930fda356c047821d0e3e399c3b48ee182ce18e26adc6e71aea40446ad90191ec1356e6fc90df014d064e03390d3181e43846e58503110e1142080c06721a6303c8708dcb195a064c44386350a1e160403a8897020103366e585030b3e17ec41d80cd06620102443c7eb1ab5064e60781930ec50aee15d8b1a83271664870819288a321fc4438435086611542288ee11816005c00a8713228543ce51083f4a1d714544fd50e1844e3b5a869ccad0eb942ee28a8a12837706ec0e181509e4f005400b8f27130142a61d2821b06d5227e1d2889ea10f0c442335081958e2b5458e8a909fdb1f8c21988849a231b9c6884fe38c6e3f4636881b7031e45527d9c1b722193d067b083eb20213b863738f330efa26cc38f4ec1870e281a75bca3912ea2892758c0170032260273bcaaf15ca2afc67a8acc9c8b2aa45558a811c4b161473d4d95953e2a6454a90f5193136260ed86d09aef44dc2cc8637221a174a14ec6f30a2e0a72666c77d106e0f8a4ffc5a513fd045e08b8040995b019c3ea868f1aed321e14d89891636266a5fed169205123164628940944729fc1c48a5093130a6c22c427f858e) (ReplayFast.packedGroup 6 0xea41b2842507f22c3c23581dd01890346212806b097e1f6403584bf127e026427280d1061e228c6f18829173a1b2442348679bbe30aa25fc06b114624fc203832f073a24cc5f68379192e36f2203c8a30eb6101c40a805081a30a8406884bf10ce33340ba9138897f1e846c184bf02da421489ccdd913fe024289bcac715d62adc5488a7b0066298a080ce7f1e922344409810100663d827a3c2c90465198e6e58f46819b007c751406b907a01ac018c0cd113e1a3434880310cc544ce54e8a9f154e2a845f28aa48cc7198c53f406b80d61a34348912f914e30c4212839d0d6e11bc46282e722d942ee373829b1cce1e026e9c60f1eea1d7c423488780a20a22315c3b503ba183c0a6406b9c46374c89986571b96376c4c4862b0852109c03590bb106a1bd444350bb883642ec3df8871225d18ae6e589891b8e18ac44351339c46374c45386510a0644cc8c649af935e2b3a89aca5d14be2f9452d5133884a0e745ca886d0ebd221e8c686f30a2e140c32b84bf142627fc44384e4a25f2bd456b8ab916e22bb288fc5a5221e01048cb511b8e3a0b2438c51158c4a05cc8b28d3b011d189604a80970c4944461158368a1e70edc6f04e239132388a441c42b1105435e1078a1a9ceb2a2c5498a911cea2a2285bc0e306994266038806f0f79422617a8782964b26f44fe8a351649414602280410bf53ede08e83a31f6e3a72808c30d04960a1a78dcaf31e362baa69acd3507c13f1e0928df89f1f0cd47c74be196de302c5f04f0b9e1617ea6f3c32f086e379a625c11d18953efe2a084be9f6f302c1be4dc1914a37026e9c6e7084a0cbc1ce89911f422fb41bc80411ba645d41fe8e6686e30dc45604fa98dce0ca4111907e9f4f01bc1158b549dc30ca47d38fb706ca08ac07c80749cef1c7c122871a9af331046fc832f1af1231619783788ee713343b9404f809e23142544e25892a1732312c5170c49319e439886f08361efc6ec49918de626424d7c3cd15990dc61b88ac880630ea44538c31064e42d41bc86b7006245b24c7ce9708e11fae3df87259b06440a331c89f0d1e19dc5498663131e3c7c4374663913e1a3c5498a8b0d1a1a445448725151a2f943318a908e4b2a245428a8b114e319c4d78a91150245145ca45cd8dce3ea214cc2991065110e454830f0f3a1f644114193873e435a066c0cd0cee0ce4347819308862a7c55386d9153a263c68f8aa088871b5c347868d0d2219dc331844315ea2bcc1f585cd15de185442b87850f0e46fc572912d0eb21c622e6ccbb114e0c3c1ce842d1a1a11ba221c66306721b6477085cd0e4a110c4538e0b0c29110e36c84428e4b0ce44c78acd19ea2aba2e6c3390cc63b8456b8cf51571110e68f8ae68327064c5608acf0b0a39ec54f4193819a1a343488443152e404487a8a99152a132c830831b073a10b40c944438cc60c74066868f0d1a1a4419c8ee10886418456a444386721a44346868f0cee3b8422185cd0e4a38945668759228d1c9645386010e4a0ecc42786b700a23894851830b08de302c143472587d60c7419c87248b9b0c742e6883288870ce477089af088639dc67a87eb0eaa2aba73bc93f15991fae3f58e76935f229c30081dd076a183c3ad8e3b02a6054408a8df9020e0c3c21689ae88870fac18e8fbf0eb638942218a569f7f1bdc1f5831d0672389452b8051080e110a770c101158e2b244538ee106e2382c8844ee19dc2263c55f4ee1861e229c77081dd076a3582770c6f700a2450c3ad84078766101c011498f8eaa1faa49ccb1d14c9040600a80190201204e00a8019002e263a080c01713bd033644f80cd15e23efc7708af715461b64574841315fa1b5c5698ac502022bfc40983eb1482272418e8a091fea24e442b8a371fce1e34746410195460fac0804ee18db22ba419c87ea8203225c42b878502023b844414fbf913e2a8c18e8ad320c22b127b8c0e50b6d3cf63c5821116c51de67f48f3c8e1706543bc41038b3e040a384c70b0e113c1e2c38f068f770ccc7df440388063dc232fc65f0f7532463f2888f10fe1a3c37686991102071c605874719220bbc3c18f330a6e3f1a691ceb51a45101e45484069b9b05d46e64d37807a34da6d6ceb51b591de60ed877884bb21ac12e47098dca1c22810c39120a1401e4d490f2938f028c4e34fef8b2e446a7f6c597223d01ae00c806a9fc7067484c4e598d763962029c33900a508fe370823e9e4f00647934d0d8d763432228c69108a13b36049902099170cd46454e5591523b324ecc2571ca925e6305897890fb0c444ec41ef8dc207ba3dbc7b710f93e8e18e91729f0317f48bb47958f2a140a65fc6f1197d3a061cc8e809d77181475d4e5b8dd6396a458c38711613dc619390069cbb095c72e4e058dea3812758c8951fd93a6e1c891108bd315a42f44e8386564222720c5c91fdd187e372861e8827228420941b7836e464a2f5c5eb1c81274e24289d280c70b2c031423f8f8a08fc3964e4d8f862c2a688c79d1a2139260598f568d431a8438d4e45906a16945a94dfb89462a526f2c8a717890a6667482989aef08a451d4cb58b2232d2683c2231f0133462f18c0f89962ae25a2c53f0e31227e066888d914e2e523f5c7eb111920563078814911b1b9c3ce87190e3644b47d14815876e213a3f5c6e70f3a1c6438d912d044e))) (q (q (ReplayFast.packedGroup 6 0x106c8cd4b2f8032005c00a803f18820a1e1cc8286908b2cbc8fb410197f23b8a010cc31002e006400a80451bf218243078d41108a3b8c01091890ea62f8408048459a8221146fc8c41241135066fc8c412416006400b80151dc628bc010cd412146005c00c80150c12480c0108cbb006239f4906c67b1a3d35063018d40a4170e74904c43106fd350600c8015002e01146fc85f90d2a006400a8017008a37e42fc8677240600846a08ee2a40f161c902c64316792dce3aa8b72a40737e400c8017188200545b78f61114a24fc4c08b951b821d3c7a488131976083c36c802d16ca277a900c5971b4133b6676874296b71efc6f945eb838a049c2f58b5aa397182c795516d864e418a89cc5ef038a339a844c5971671396e418838906911eee58184db049e1d34372889f232e1eec89c83311b52396c7e34f0783e6173a4dfc063033e1bcc38f853f090a26fc03a4b3f8b3612cc2e980630e3d073e1d281ce8f2f28c43478a488013161c82988550b6a0adc0c4852b193a22e403088e5128225f43cb800901ce0cf484488328013002405a8b3e8f2f161c2da852b09461e5a2a8c00901663c1c2ca855109fd43a62cb8e330e1a20ec6a38da1096628fc8e55095848a444a838c6091de1177684a9071199a1772838c6f121d245b404990708187280c0618c90a3ff255c82b51e98cf63eb243ac8750d1e36ee6dd91e9157547f682791fb8b7247e655b84a315d536ee8f48dba97071d3c5c151798d2e180c2fa4ba38eb62e8a8b5c85510b214840bf90769c6b45e403a4b578b2e174471a80c3003a2d5c8b585f6815b1e2405651f790c61eb63d68bb0a3eb08ac03a50899efa1e5a6c0c7531091251e37687531b791dd63ba85b88bbf1c3c84444d39176251c2c28cdf0bbe360400484d2a3e72b2443a85b8a3e31b946088b03085e2d328f7c8371072124a8f6c0ef133147ae3478066a3d3161c2c28acaa3cf09bc3a151e5865a0d928f1ce970fde01d28f0c7f30775477e4d78ad6a3bb086c1238284a3b7150480d51d987120c845f151d78c122f320bbc20302ee1b5c38251d58ac215b436951d38b0e2b8a8e8c5f5023635ba8e7c3b3208600c28e6c6e50e96227c1e551cb90723caa8d5cfd92355471654d8f9b150d07e60fc8839106e227c39f87e90ed23e4c00b4a3f8dce399c38f822b0446406c29a807485770aec51f4fd395923f4c576518da31a2b12716c7a31c5a208a8e1c22b0e353ece00c8fb2975337e46208ba8a3833ffc3fd8e878a5614b4667476b8e9a3a1a347c68f0ed546f62ba87faa3770bfc4694d9d911236743fd501f8f1a407a662c753198946de24584dea35f1b943a4873ca19712542dd4d6f802a432a3bccfe91ade1de28d4c161078d469e3788a02a0b3035c82c519d84520eac1b15197849e1e6a8c9c03d0072419c4fa518d956a128c5744f258dca3c925aacb55044e01d2109c90304250f2e37283caa3131d2c3728ce697533d845d48f4899b7310466d5183807236028c0c6ed0ea6388a165c46908de376c74b82cb033210628bfc489097545de18a88229ecb05ac7b2500b827228520a3c46d028e11a21ebca1d20162862186c30d07ad45d653d878714ed45ce5758c1b15e545c6125885ca2df2bcc5458f9b153d3c461118f10a23f447c54f516d8dde1bc4048516785ca26ca60ccab715aa306457551658a0618d431b850f02ce360c8b3515b8e363d34101818b069931de3058c769e1713042758f0a9c1b0c4470651439c7605228a0c6eb04421c6a897c0fd06d50c4e189828905922092888ce972221447e54583eb15e5445623591af08dd43ae5758a911f9229ea874c6ef0de2023a122c7110489350e0e88d42a1cf09343cd50bf9bb60f6a84ac48b1c7d3b6619890e689cf3f643bf8fd909ce1e0a5fcc019002a310400b8bf89c471fa476c4de389be339a25bcb531d4608b403984b69b7b093c1d090be992342545014c7d8fd21e0a5fcc04519b528be376913889cb13946488030933731f400b44e589ca1a44272868d225d26262b4856d0e7924e617582e70e7d18ae17682f10e7d139601886ed006218ac2724663959224e456b462ba2b614543f390eb221e372c31a44e5806213943a787d318a6189487486630b3e137a312c29b0f461df2272c03109ca006c00f862b0b3e137c31280170fd233aa312c03109ca10a4312462b866a439a312d1151b79139601884e50b4a169c5fc899b0f7e38542d285a7011e447a272c031145e1d2c3a98e2309ca43a46a3806f0c4a26240838de30fd242bc3158100931319444c4801500c6004a6f1cbf90a2e284a517ce230062450c27290e9145e45048b28de322721ea428b80190fd2284a517c031228618963128a2f011d456e28a87e716a145562b38563197d451626c8492a28716942d39138a283339c6058b4d0e7d373669a8dcca273010c0228742a197006400b90509357026404b85a5135618d2842cac915722a4c53e8a6500662bb26f1d165222a004c00c8017008a36ba6decdd90fd2005a6d7d0cb19d5339e3a18d750e7933362b385630e79227e39f856b0e8500c6018868f19ce227a423cddb08d52056451875b1029139603986571b5d00c661a8030897f2bd455c8afb1ace2bb222cc0c507c1034689a8a6280d734d422c8335012100c641e803100d6228c068832907f2) (ReplayFast.packedGroup 6 0xb2411745bf9312339a20bc74d0b7d09de41c8e6884e71d4c6f2426f8ea618020ddceb5137903be42b8ae080870e9413780ef0086023c19585b08087010c137848d14760d5c59c404384de03bc048841718ae399c7df86ed074a06ec3f38ceb0e8e0924021851323de0d8a0ddc26f01de035c048841718ae399c7df86ed074a1e143f2873d0e8e09341248277008609cc00a81bb13fe106c21484350c0a36ec63589cb17c228a44f889b115862af40448a9697c336ec63585b917c2190c6c78ad898d747ec56347e584de024420b8c571cce3efc3c287bf0ed21f943f480150dda0e946358363107247bc89d4c6b83a203bc37683a50406086c1ab808f107626442c18c6b08ce106c65d8cda98d709ec8f3480588520f6a29bc7e70fd20052137c1dd074a105c62b91e30a6e0dac73388051c8e02447df86ed18d609ec137889f17d131ae1d291e518d533ae39e82710e8d31ae1d28467215231ac1b24cdb956e2bac7768ac698d7023c20d86ed065235ac8f79009219e1e0c6dd87bf0fca31ac65d8ae1160219ec56a4cbb90e2272a635cc6b10de272e5718ac91fa6272a635c86f1601315e038806f081a03e47c687bc882f105c58880f91d3509ce12682731a8600525f8d0cf0e8e2fc46054c3195fe2b4c6098ade882f0e9461888a1074a105c4028bb11851105e4508091213a105a620c40f08b130c61968c5701e62c425fec5a70b4a023a5f8c1c71b0916fe372906281230c9c04985410a862fc41d28091003e086c3788a431076165c2df4bf98ea20c5c1404bf181ee16742e94be9a16a429a048cbe9011f023c0484be9864e166c377883a81270e947328e971c690246049809100292f8642a907315a92ea63e986ed0f422094298877a9727059c31d4b7f8f4215fc4104b2f9bb610a42364b17849e1d444c14a2f8c862b8a515cac50c862b7a3efc7df0fba00524efc6110d9d276e32085fa938719ec570499f8bfa17c24ccc8a1175611aa4c1c6ed1725260652b8a6f15562aec0198acc92e70ae418c44898912007c03991da92df0e5474e452f8412001c297834703122dfa3ddd1970f76093c5818b4d03860df426d90da92d741bc5fe495990de0b84439493787622fc2447d00f111e36645f480148117161c045445990c619bc70144058a82172a022c365144e116201ac4051711006621d848d0e8500563a08ee3002e006400a8045006a336c65d47418e82008401f8f490032005c00a8973126e106c12e8ecd1ec124de00c8015002e00d465d804510e21efc67580350dda32ea359c34b068e062415b9024820301246a44035802e006400a803513b624dc4b983ff02023b8c3598ba119fa3eca359c02118d600fc7a480150032005c01a89db13323d841c38df91882106c359831b070124de0108c6b007e3d2400a8019002e00d44ed89991ec20e1c18e86b3914219c420989df13021b6486b403582023b8c00c8017002a1acc4ef8741204200d2468c6430d0d1d066fc8c410e8100d60108c6b1ec228dc01f8f49070e006400b801512d600d44b98f4104ba28ac4c18870908b106c5e34813984e1f2c2aa87308d8b20bc18f83211166343c46b87cd0e591ace00c8015002e1acc2d5802118d600fc7a481011dc625ac49b8df9188240847b083870d8a20bc3a089731e8209745158f528e83109419783808d8b20cc73d831b12e610941c046b3905a00fc7a481011dc6006400b801512d624dc35990a31e4616442c786c50d0a17648d846c58202005400b80190d66428c2c785911dc600fc7a48f23105a25ac49b88731026132c6d2872f0362343a359c0170032005435941019bf2006400b80150d1e39f4080858d0b0e428c5de89de8203006400b80150202260436c88330d8a3d846fc8c2088131e943738fa48203005c00c80150202104c4ed4101802e006400a810113be1a3c73e86431af21d02080c4091afe35e43478e7d1bf22ef4851858d0d1e39f43a086490c8e006400a801712e600fc7a4896b126e00d46fc8c41020230849048f611e820e6c3628d9f16d60d2473f88331196081406c90d28e83006400a801712e637e46928c211ec104061c1920880d321146ea406792b214b464e864f056a25ba01fc019007e019c8518015002e414441c8583138617f44ef86051cfe204c0808cbb00d23ecc18b8b2f0eae260436c84a316ca3a942dc820320b23d8201fc0691f660c5c01f88d10eae2cba359c5fd240100fe03390a30d1639f4409825b0032005c00a803f0c0a17f473f89df0946161c7528ba8807f019c85188130032005c00a803f1bf231646d092011cfe160c4ef84a31d4a26647b0428787ca414a080c0691f6622a418b80672146005c00c8015008a00fc6fc8c410ea22c5c6768daf05060e9441a86e5046635bc16486b3105501a603390a31026006400b801500d232ec080899f145e1d344c08bd50032005c00a89c320a217f42c1859f13be19cc73e84a3139635fa080c069020232ea034cdf918820a1c0348ee2850f1f0400c8017002a2f82033c0671dc637e4620806880cf005c00c8015008a310403386731afe0a1c3a686e50e850a1e00b8019002a011462082871bf23c9c42b90a110823d02143c7510e81019e4098cbb00ce023473e4067997600844358019002e005401f8c4100ce2fe47d98317050d2fe63e08be190e2)) (q (ReplayFast.packedGroup 6 0x1b9c2d3808f0b4a140c28b86a30cee1a2c2ef87e90c66130467991970bb918ce4ff82452099169e3d48dcb0b4e4694733816b0c6e1a4400a868b0c761da400e86e709be3e2a2eed1091f5a451a010c7a91b96399c3738021003600742d3816b0c6e46946b7868b0d2200c43a58de280431ea46e586e70042023c2d285030a2e1a8c6b780310e9618ac63e40219cce00842ee8633006203fc838463384460cac373883b0e96166472240218f52372c0358e670f4e1b9c697816720e200c43a581f9107618cc01087e7103a227a2eec7a91b961b9c32885990b3e00c43a58d090c721da42ee4d098d221a343178021804210fe21f8c7c8ca31ea46e58e670c7618dc8d28fc50ed21a2c00a8d09006225e432890709a13007c12991cc8ca3399c0cb87a91b9646943d3879d020a18242c088a70da901ae32886910d1a399c0b687a91b96005468485170f4e376c0354d099a12442c31d4d099a7642e45a846519cce05b43d386511bb633b2328ce6702da2ecc19b87a90ca234240478063033a169c6e64d098ca2443c28a863d032a05d403a8d09011d39b62c28bf4866f0cd419b4e61905a21542d6870083f720dc1be81fb029d392e174908e9c7f02443b54d879c763d2a5efc0fd1cd901967ec806517be1dea6bcc8a7126534c6215846a97e30e8c08e8bf110722e442d14bf18746181c7558b0509ba0b040e38bf1106e3eda160cd3105812fc63038b0509ba3aac0e38fb7169a0cc41998bf08e8742cc21787430b7e0ddc84f4c91881a119a160d0cf0bde36a2119c7530742273c64182c104651cd61cb83271db2324441d8735207535d626d8e3e9a83229c5c34b53952e294454a8a6900662a724ecc09703aa1a5c29d40d181a229924cccef514991b06360899893af29c42c38a6c932318fc725498189462ac2462ca6b14de326453a411f93022a1206ac0d5011d010608f8040904b474c56447e1959e19ec56d43e787ce2b623edc89113ad1a660ee88a908e117ae1938bd3023a365c4ec445d864e10c41bc845d0d3622143ed87e11aea09640ea81f108de40345a088110cce1b4222ec43118420c9c1878eb11ac23e1c23486950d721adc0cc86b122ae17ac61582c90ecd0bb61628bb0852f209422e8820833f150c0318d78822b299c1c18389033e228453d88a9112e29f430a8a690d32293419781dd10be0f941fd8ddb07fa365c8008379022a0bb40bc8dcb065e0de411b8e9d14de20f4462868d234a39843288503106a07c414b825516a629d46a08a72918b0cbc4c8916285db0f8c0fb82ed04b21f963768c250fc9217e197846710be0ae41ed485f865e0c6417283da833f29340ee8a67033e1a64237846b0d320b0c5b0907b10be220453e485f8d3218544628a688d3310c42128a7d0c2a29a20cfca4d03ba358434c819f0c16410418a847108de018c21780150afa0efc369419f949a077434c89991ac229b442f80150afa067c08e8a6f1b0e01cc03783150cea11c4237868f00c6106c53e8d4d0dc5361e4cc8a7b1b9629c46c3828708d5361e20d843117de29f24cccd871761067e52681dd0d3218fc5338a7b033e11ac2128d2514d1067e52681dd1ac2217c00a857d0d32018c0cf841b0862111c53e879f9a9a440a0cfc19f149a07743cf846e90bf293434c81dd085e046442f846b08de067c3cfc2c313311a660ee8d6114ce1e7c34c8015085e0464235846f058638ec0a4819b1333400420c469994f607744d08a190afa1b5436886050c1619dc346869914de31945368a7114fa190c30e861b10b221545f789590a4206b468e479f83ba358442f8d87002a15f436885650ada1e7c235899907fe1ed40ff4d8788223b3a3cfc79f10d2111c1df485f83ba10bc4cc866d0f6a217a6b0c30f1ac10d0e1a185b898531a6c62d4be78dc220cc0f4872e9713103c4508868907f212c41f884896f3145c04747ab97ce36646c38014881310243d5476f803e1bac3b74a3f8dca2de2196c32b065a023a01ac0f9072a0d92007c0350f4a30a45c4800f033e28fa793c0f3011d1a6e34c869a9d9b16a48ac4ea9818a0d925b9c10b18252d263738b72937f065c43b47ab8dce1e945c4885f033e01d416389bf1f8110263d5885f169214fc204469b8d360052035c06b1a6a07f419bc337011d303626f908d18190c4e2b481c500290a1612787511b563c240e18d7b215a425c378904d024604548468051062608cc1424e9b873e434273fc01f0de210ea73ec60916d939a61c48dc115fd03ae09c813b016203aa71ac821104615f44e991670efd033644f8743087644640664e218fae1f6400a4e039f8a3e4a6fcc5a319e136d65f78ad09b5f2a9c7cd8a9283db018c0f64da1906a1df42b387809b3f1f9c71045a38b4616840474d8f87322fb26c4c437207920fe41f8c409b0b2acc55b8aaf17ca2ac2353c6a7002935fe5408cf5150935e61ee82bf032a01d26b7c60917c2173c7958d4381ea023a328c5030ca2023a6a0cbe521da305a634c6e518d21c6c2a08f7699fb161c82785b511b2038406d9054976716945d94ced854636d2675c7cd083a21c2673c8a91b11336e36f8ea899770054129843f0fd20be2635c6ef09b617c43498c578bee44e42f84be1a082426a51dce6713971c6c38c822b096a01d24c4c0ff0cd6173a3f2d0af0ef6004c28480148593) (ReplayFast.packedGroup 6 0x22f464e852d0a4e16ec27c80e3009539160d381cc9c671d348f54b058c0a2c125cdc7cb1735380e3a88f129bc7182c2ea4de18db220cc5fd833b10ad37360ee88a9126d22fe37e88be8577005c01082bb0e3536f63a98dbd0c020cc419380510465008637680209b470ecc304904296df0e5c193825506f22dbc662c1c3024d268e4d1802d152d2d4e3048f829323226c4c849a39ada2a5445389a316a60ea40f58a9d094633148dc8b830b562f147158735153a16ac8e382769b330cb441d4d8981b616e25a9c5ab134629fc446874b0ea635e45a949a3953e2a5461a8a99099600b454b8031153647a467a89a3154d2db63aa8b6c9adf1ba40474ca78406329a6b6c673154934be1048a1b19ad34260ee839b08dd340e6ad8e70990f03dc41d46418f16083477645518b462f4c4b7824b0c81057e2c3861d0c3615440af808309fd31ae32680e10b6d312e3258ccf0a562152622d035220d17be33b85ef136e21ba614c74d23e21db2004c009209d2f3e19080dd0695286e416883114352ebe37786f11fad2e4e82085ca96f32f848a080f093ff182c2e78b2d01e1276e26086770a9d25be3028eaa92d7041441d49698d1e321a43bc5a313b5207641e825c8fdb0cc46254035864e00d22d0c5a118d516761978d8886670c9c4b741058b360cca07bc3310209023e07b808e82d305a4047416382c6023a0b7c16f011d048e091808e81db03b404740f181e2023a0bac175011d031e063808e81a7034c04740c98192023a199c59d011d0416199808e819f033c04740af815e023a00ec01d0209041e00e810682f300740bc401b803605e2093c01b024d1e9653d9091156d1dc652a8a5920a6298a394ca710c8629b2389ca6314f6417455b470d9cce3682385c21d20d51a8e2c38d028ca3225c6cc8c28832f065c319c8a71c15177e0cb8759179d12de1d98de083332a1c30a8a9a831f06640c78cec832f00b43d2888f032e1ea473387a70f3a12dc2ef912a896f223c0cb87a91cce1e9c3ce84b72212177e1ce88a703b6376c43b45a59af2297a25bc7850f3a399c00b85a5032e1e9c373892f15ba2b6c2ef85d71a3e471433b8d631d9a12dc212870b0e89177e61a8aca8bbb035c82745a58f4a005c447878516022b8c016892f1591133e3218b1c896f12dc2438ea288a33264556443f8fda1a6a1e5ce331c86023a0cbc7a71d2e0ea43d48e670f3a37943ac871306d6065c4538876853f4334560416b88e2392c23540f59a3e2bca035cb010d7a21c2010cfa11f22023a00bc7a91b9600843d2829f0f3a399c03580170b4e0f2c3478785087e023c0b580f5175e3bc433b86b71eca0f948b788571a3e2c0221fc331004216645dc443d9b96380a14fc7a900d600842d385990dce38cc14f43cb8b321e1457c8aa11f36215c54683e503b63d9414fc70d011d07e68c989f081e714943fd402183f21a3c00b87a50f3a01ac3098e6702fa1e14010803b053e03cc1e58ad5136a2b5c5168acf15321f044378889203e3fa4746887081e72a5c5638ac9136228a40798ac087971e143ce87a51cce05f4347806b002e07e4010803b053e184c2c28beb07962a9c580879715ea407c7f48779164625944a9843f11121a240d985e320b610f221fcfad19ea133c21ec72923790f2e5f5858500762fd41e58a9f15e628e44a2901f1fd234047468da2879716145fa8beb00761f045d08d1f17b647043fd87fd036a0b7446988d712a2327448585750602132c5f38240853f271414f402183f21a3c00b87a50f3a01ac733817d0f0a00844e28a05053f28f457c8afb15862bbc550885710aa0fb43258c9d19d62b4473682459d1a07f66d188d283f31ea46e58e670b3e46cc34581f90c6e145c081c16b011d008600b80211582005c3d28af300d62a7c733817d0f0a1b9c42b901f1fd2447c4e08a3914021a3c57a894502061f1c6808e8d10e61a1480e8ace8207270451c8a010d1e2bd443788711d1a40743418ace80431e94347806b0c26399c0be878500422a5c5638ac9136228a4079c7c10ff621547f490dc80431a3c3d2806b1cce05f43c28021135228845528aa70f8221bc42b901f0ffa1cc443882af1ede3112010c7850f3a1e9473386130d1e01ac010801723d61ea46e587a703fa040c42b8f9b07ca03cc54941038f82091443840f3864e0e4443d8d0706ca040c0798b7922d1091634787850f3a1e9430981fd1cce05f420e841f0f8221bc3fd8889014a407c7f48731188a00f45f588dc83fb2c045068a450d7a1fec43788890e6221c44a2841f11ba234c7ff84cb12d107e637383311ad9005e2d281f90a2a1da40fe80170b3e3e4200bc01704a610fa0fec1f90ed214542d2801f0f523f142cf8255079507e60fc85a500361e7434780210f52372c0358e670f4e1b9c8d98245053e1e0c4d9870f03fa10fc04b868d0c7234bc0c7843d0e8e1e6c260855d1c76442436691470c22419c085839b029110fe00f83ca853f16943f38451002d091614f8c7c83f316943d48dcb1cce1b9c2cc91a503f22e4c100c43f002d07e63d48dcb0b3246942d2801f1f8a1dc43b4801704a607e42e585fd079507e637382450e2e07e410045a58f52372c0358e670dce16942cc91a50b4e023c0b580f50c7640a47738fc5048a378a2d3c5990a2e12cc4b545a58f3a1a3c3d48dcb00d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25a427344cf8d1e133c5498fa71b95133e19c863f0d1e372c32b88a9062a1ecc411882b1c2e1b0c26788110ebf2e7400a422184421b946e5822b0ebd2cae4538bd6844f004c00a42218dca1a3c31f8dcb0cb22c0426783fb002e088473b41099b96089c3af41078212041c6e280f706f51d663ac91ea945f003c53e838715fd285e3a491ea90f30cf45a547f38ea247aa3f4c8390aa6168a3f0c32721ed088611089688ebf005c73b47398dd247b2353c6dd06470c8c419465f906e0c6c5a144779172232c47a88b308ee3bba2e1d14b236a0dea29dc185031204ea273ca7d001e2a9c5499105070e2daa267c879154d121e8ef83e70fc219ec5f28ae087972ff441d42c581ae17520e0c337107506fe07e87b8819b17fc66a86a716ad003e016800f15f6228c0668c09037e2a4c0078afb15ea033453e8b6d15da3f4c39c41bf801e2bec4518c05019b2b240078afb0ce62c0445186030c1e2b5c43a8a65019a00c45718643037e2a4c5e287551fa616d20dfc673099e2c02066c60f14ca180c43a8ac9001e2bec3a78b831526421407186e5019a3b1c750400f914e00b461a887515ae2ae4564893314ca06fc576800f16022e541ce874b15ea00c42658ae3099e2a4c1938bf3029e042c2f1400f9132197c00741bf9ece2ae453e87870dee292450881bf005a2b247e981c115ae21d46b2864d0c9635e453287011b121b6c463870681930e5c1938b6f019107067c48dae837f1fd455c87870dee0b1427386ed186a2b5c24381bf0fd207020dfc8510dee444c29d8329037e0f2c721807100de0a8c3de8ea28a77182479d885710aa0f9431f85d50b963e14676810489cf21443fa875f2076285c3048b8a83831fd455c88510dee1efc0e08af50fe615b42b5903b0b862dc456b41c195721f9c00a8c3515ae0704243cac909ca28bc6b241c1858a1fd43c38609114e10a40ea853b038234ec42a810521a90b1655c88510dee3f641628ac909ca40ec8bf8fbf09762b8c67d877b090e190c3f38d471aca00548428ad7023645e2162c4950fea1e1c42882c509ce3cfc57a44e78546041487142c58dee30d456b8b2b1fb22ae427387bf16e22bd437687e70f0200542a087bd058a229c7f2c1d5165d2cae37b8ab90542139c3df87e916e22bd20dfc3290796376459581bf00352cae19483cb05462cac6764f678ce62c02161c3b503ba11bc23590a5058601d40cd8d869d471df43c085670a313a761ed8439887210dc00a4e6b821e04345864d17906e1bc4377808f234d33fe5f68c9716511dd63ba8704848b3594325864d0ef23fa41224cd9a1fa023a35ec6bd15e531667a4914b00292d6e376901c90bb1f4c3be456987e23f946fb42c19af20e6c42e8ad11a2e047475684c10ad23d246598e9d21b23a241608331046e2bbc61780ab16b61d8c7518c1715cd2d6e68b8ead0ad23d241cd8e9d01ee0cc4160811d2002332c73591e090bb336442e8add0d1e2bec5598a3d140a0e6c3058b5b02163164023886f12b221cc7b3841b03620dfc6a4824f21d92d6e5598da515de2d6c26085e496b7093c5ad886e99b3217456e868f1af22bdc1cd8a771c7607743058cff02a2054c7088a8d0216035c212885f070e17841f28831069121761cd858d10ba38ec0ee860b19b12176559858d19322bbc42e860b064e210482c863f0cd245f457c505983ba03dc41c8837049e0e6c82885cf095e120c07d80750e8e0c443df8c9310de2bea82ac02d15ee182c56881f31e512176559858d19322bbc127876d10ba106c5f78afaa0a320e42e54f29823a35cc7568ccb0d26005218cc43107360774684846b05860c645b08f288f732cfc11587b90ba20d94259832c967f0d9c59f836a9c9303a40038e488257130c23d89f3025613d259fc837167e0cb2593d05d164e42426b7c6eb1add413641b832d209312cc38f503d8e1a1fca81dcb0115da2bd47e99186a0631fb42a84069913201a2812c649119539363e28e4ca01f01d482086cb0a72172a064c83b140609dc06490931fd510266408580801f003c2044f8183aa11ac237840b063133f63218cfc9a8b29640718abc80432a348078a890f0e215c1f78d4502e200845338a810b561e1c50e89e5134a02245438f4d1f0214a42b984c10e0e200c13184f280432a34544878710d639d4541892f150e167c34585f109b60082807ca890f0e28744f289a50bfa18145418a81149e323c3bc900f1ed9408671d8cb083fb3c344d1886b2256300c3c38615134a279450e8a8502e2215c6a2802d07de2a0c32587791fea3a344a281fca01f036c7be4fc59f0a17427e0c58d0cfa043c2f040098c8600227dbc63f0d9935ce34b8d7285bf1cbc16f872a8d4f17fc62f46a58d4a1a9a7d9c3991bcd37d63248df49f4b410463b481183aa22a4408857f165d25c620d897118253e860c3813a8ac715a42b186349f1b32fc09183770dde1d1a7bbccbf1aea048c7bb4f878ea2093c8264f77a09a095c43b4f65862a41027b0c8a90fbe40c43ef8015061e208a655c68519553d4e4528e849e9310b4217801499670c9c6594f41a16a0cca795c8a91d2e11ac23481db1db30c5403a4ecf8d362212065c0cb037a006a065c0cb037a05e2649c89719253b362fe84dd0be13ac661387cb20913aae6bd83789c97128c4168705191e083c10882091d7a) (q (ReplayFast.packedGroup 6 0x241c48c8833042a0b6406089d6940f0a740148f9b0f0e0fac42c852d1fce00fc18e8a370ef2233c47788e7120e0b641da8349070e085400389d783c6468a1daca3707d621647cd831d0b5e03744198161035a0ed214ec3eb0ca2216431f8f9b0a5a1e147f3803f063a0ce46be834d07060e1c1c480270316045445c88cf119623d447289191c9216bc06e8833076a106c4ea8a1115c60a7407b8dab20be2bd24eac41d083e33048d443b59ea230f41da8cc0922f0fac00b86510fea21647cd852d1fce00fc18e861320a619245158ac9136227c445c88cf1196239448c8053096e35f41a683891c9112de1f588590c923e6c296803f063a12dc48b49cf9e8a3d424cacadd20a62b0a16cc3eb063a0f0c7d182d91e89245e1458832912718fc7738a2a910f225c639484d957e190c56c475b941227245864729802e2b7c5388ec115b118364498d388c031e7470b45e98eae3fea2b1c757062e139e1cc8288896f185c2c981e31f450f067be8832802f223c00b42c39aa61e3c573428b856a42ac3ac4017802e0a2c1618aed001e3e6c3c38afb0eb639f200bc01705860fac4478ae320a62b2200bc28b05861a3c00784e70ea60f048e784b71306005c1248bfc896f12dc57640178d1e003c8c08753002e1f4c62985631dc63e4c8b285170bd10f06161868f001e139c3a9801707d60c742cc83c11099139e14582c30d1e005c1dc80310b320f048d585ca87830a2c1618aed078212de8198afa87831834532800f1cd22dac10184e685170a2c34782c30c66003a145c4b705860fac4478ae320a6182456441f7851607dc6a583c0896f0b0c25b888f001d0b0e01682c2876b02040b042c3858600c44538729076a3a5455f43b58e520b0c01883390dee40cc561874f0c02101c52a83b5070a29b2394c2c300621ca4819839d114e0c741f588490e9e1d4c2d28f3914ed1ca645382c300620e740f583390e521d3c3a98c028e53229c0f583eb063a180452d90b71e72014410189cf14e50b0e1ce82c2876b0fac18e834916d60ce45038eb907b10b0e39483b5114e0fac0f5891720663a141f58ac3058627145028643110e216a48bd053157d0ed64538917076a18040f5874f15b240cc56e4917957a0fac18e8a591a8a3ce41a48a7107063602394c3eb063a1ca448b8abd15b2229c6bc8a591e72382c53849178e520ce41dc8f9d157e24fc435863322111ca61f587291582414c56d48878f221e4c01f83eb063a39ec66b86db0df6055c7ab8b1f1e091ca61f5831d17ca1b644198dbb05862af456e872913ae180c0114729841e3afc1a642c38b0e2b0c69288a50b0e36ec1f58851063a0ce41dc86170c060f0c011841b07b21ca41618d7d070a2952426c84d0b9e0e0c6eb485d8dda2172273c0230eb60ecc18b860d110d00fe01f8a4109ce00b4514455f911e292201fc3eb063a157c06b83490712285402c805500f201ec02b8077007e2c941a6820904060e0c7608a19107a139c51489d5132a3e6c42c87850f0e1bec31f8a3d10660c5c48b8a310c2e164c4bcc9151ead245e14e87f301e2091c140455f80b2015403c807b00ae01dc01f8b251d82286405180a5063a157c51889170712285475d8a2d0b1a20cc36c8a39162e25a65198a3c922f157c518805900aa01e403d805700ee00fc59284e714520c745b589691066163448b8a2c92d31bec7cd455f89ce28a41f588590c7e157c814482b81ae0d3410180a78dce39da01fc3eb007e216431f8f9b0f0a139c5148a310b3220f405383870712286450a8e330c16472c4bc8b791de1029e37380a6807f139c51483eb063a00fc2c68a2d10b218fc77380d71055245e7af8ee6905717f42c183491cb60e1c50a8f29143100fe7cd831d10661b5c2738a290f0a349431f882b007e029e053855f892a199201fca3d014601ec03c807700b201540528057070e0e2450c8a150c162cb407b8c291a0200fc44b8a490f82200201fca250c16077463b8e810daa19dc2af8c99007e2764516482b90560e1c1c48a19142a1d5c18b88a91a12385c7a4482b89ce28a4512809f00f601e403b805900aa015c1f5831d16d60d24053820301ae12547698ee71a022df45164797870e0e2450c8a15062e10c468444e79a4a16ac3218a310f2e139c52080311056035c0718a150c1e245c51a8b6d21e6185248bc26f1432281c1c18d86905716ac018807b00f201dc02c805500ae0fac18e8349069a0e0c4158a150c1e2f24592820f04de2862415c5ab00620e145958a188f671bb46de44e78c8628c41f5831d1f72285427385851dee28b2273c4e714320c741f586431f361e1441e8a310c7e20cc3d980dd069a080c37d8a351c663b1c39047b3863a20cc7cd8a3100f201dc02a87b311e624540b08cc11f451ece18e883314321e144ea89950f6622cc3708cd7147228d414e80f718511ece23986db0dbe03dc51a8c2914711d6637d8e3689cf190c3cb8f9b107a01e403b805507d60c741c3825d06923d4461e80dd0b5e058441988f5122e330223cc4791df5133e32488588443228433840178caa1a3c007801700621d4c8e7822114ca2b243018de51fa62b5c163cc9f15250886347800f0c1e473a084ce43011d005e34782210212005c32c8b0082131a3c8f58759001d005e37384cf02121a3c6e580171cee4504101822b058e) (ReplayFast.packedGroup 6 0x24642c8858f116d01fe14e801707d60c7403f8af7140a297c029815b1f723e6c1f588590a5a02dc15a8029007e0c741c48f4e80ff02dc14e8017007e0fac18e807f035607b45308203041e2ba479c838512f637c41028dd110b6191c56f879d014d08161078ae90416282401482031e5a08147a68fb110b5081666d8ed115e107b600b81ab00fe0aec53c88a9073207b20d5c07f05760fac42c8157035637b400241ab91520ce41c181ed0229001618e803f016e00a41f588591f3614b41458833056a233c48c83490b5e3d340ad8617000a3d5a0abc0b71f360ad41f588590a5a00a414e803f035501fe05b8029053a00fc1f581571f36216429682b500fe06ae76083871bda3ec203fc01700fe2774526815b0fe629620adc0b71f360ad41f588590a5a00a401f84b7204901fe05b8f9b056a0fac42c852d005200fc18e83891f7237c40d58f4d119601fc25b4157816e00a400b803f07d60c745048a6105b22b7c0ad8a790eae1d445748ab515e208441048cdb0db220cc65b859302ae25e20adc017016e0b6456f803f07d60c74107838515d237c44bd874905862ad4578864710b6149c290815b099219fc3e5855a82b7005c05b82d9063a0fac1078ae915be00fc1c2897b041600a450482050e922bc466d88b3122a3d5c0ad88af156a01247b48d0f0eb63d44168826a85b3285c3f983cf15d10b0e5048029041e3cb4574874919b62bc215dc8a90afa0aec16c8017012e02dc014829d007e0fac7cd88590f0a14b415a82c315be19247d88e21041e209c18b8a7885b3151c05b8029053a005c01f83eb1f36216429682b505860b642d581ab13ba29643248fb11196083c25b41ab816e3e6c15a83eb10b214b40148017007e0c741c48df11e9a06ac20f825d1d1a107414590c313c21d4468042d9816e3e6c15a83eb10b214b4014803f10a20c743b883891f7237c44f88abd1d1a06aa161c7851c2647aa15dc57d11523e6c3c287d7104107de0ee80bd0d3107b618b8f4908de07543a0812d80a2404205ec57d1c2e20a470c81ec816f0c741f5834d004e0a7401f8f9b10b214b40c5812d0dee3ec418e83eb069a21640c58f9b1afa194400b82ab1ed60f1c0d680b3016e190c85b816111e6249405e82d915fd02f618e83eb1ed602dc85b85ab054e04b415d8d7d070619444288339070e04543ab815514ca1dc468880bd088610f43a041558836373205bc31d07d60d347cd82ab078e02cc0aa8f6b035a106c05b812d10b2062c3c282bb01ae35f41c1833905860e1c1c48833022a03a436b88df11de058430981f71b9a29520fbc757077207dc38d8719043a12cc07b80d5008238844548e3485870c741f5834d1f360aac1e380b31ed621640c58d7d0ca2005c57f8ac5058603a4470892305b309741c742c385763e6c3c2812d002e1b9c18e8f6b0ca22bfc20e83eb069a0aac1e380b302aa06b405b80d71afa0e0c01f8129070a014453c85630eae2c5c0fb821d0e32404457884b310661b8436f80f70eb603542a38041002902de096831d07d60d3442c818b1f3635f414e8017007e0ee42c185af016e0b0c15382ab1ed60f1c0d6861702c223cc47180e907122b1456f86e70b4e321a161c6f7031614b40138fb0825b0c741f5834d10b2062c31f8f9b0a5a035c0138d7d0ca2005c01f82c30b5e02dc16c80e9071204b45748ac51aa63d343098ee718610b661f588591f3614b4328803f063a237c47288ef1172354c1558f6b15da0f1c20f861702c10b0e18e83eb069a21640c58f9b0a5a009c6be8017007e20cc161838901b228245748f7d130d0b0e18e88331f360fac1a68859031614b415d80271afa0a743288017007e0ce41618ae913fa2bb47d8838705563dac08a8b17078e2b9405986e10dbe22d445b88f511ca24644ea905301d10b0e1f5885903163e6c2968027007e0c746a98cd71172233c47a88e5123239247ab864307690aee18e83eb069a009c6be829d002e00fc57b8a051f3621641c4852d03160aec57382c31172233c64e88e5123239242d780dd07810aee14e83eb1afa005c57b838914be0c741a6865110b218fc1dc83391c22035c1c182d915863aec2d78ad107d6005c328829d132a0ee419c8e11063a20cc36b8f9b0f0a39dc10e8bfd1c661c64559912d0eb2326415d8aee8eb30fac42c863f0cee18d216cc1f70c16173a0fbc8351072041410e81f721c90a763288017007e0fac18e8f9b10b23f9c29689170b560a74309864905b235f41a6802701ae2c8c45c88cf11ca2464724838914122bfc4498ad31fea3da45f742d9853a0fac32887f51fce21647cd852d007e192401488cf12320b640ae8617120e22e447289170b560c74419875904b6014c5088a2f1e5e0d2423f84791c92354455c429d922e16ac1f588591f3614b47f3803f13ae0a740148a07070e46b2503c9d7053a3e6c3c383eb10b23f9c51549d787720ce400b86510fea3e6c3c2878707d6216448b85ab0a5a3f9c01f831d13922b7c57491050dce38cc8ad4917807e005c50389c90ca21fd4562877911ce23bc51b8aff122e0fac42c8f9b063a014c4eb834d0b5e03741da883313aa0f0a503c9170ca21fd47cd87871fce0fac42c829d140e2b240298a2b93ae06047d182d903c6412c48a49d780523e6c3c383eb10b214b47f3803f063a22e4467828b11ea))) (q (q (ReplayFast.packedGroup 6 0x139c5168bd31f32287400b8a2089cf0b4427343c185a20f04273c5d71d6d0f0621e88710836028c04f826b046e28b42738a2921b22854051809f019a2904135823701420f0409c80e302162874193838089cf027c0668a41087a28b4437867701423ab40f98a150272042c2fe85f489a310f403b807900ae01ec02a805905a2340480a8a3c84eb09d450e840f013e0c9c780820301420d8c1b4839501ae04ec50a44c9864e103c87b427584b6028c04f833904d63c041eb8203019a290421e807700f2015c03d805500b20b446808275113a28c451084c9145a134450a83c101ae038c6638a2889a31ebc302811d0cca153477944c98b1a37ac3938e7a88bb0e4422e8c5b0d3607746b044b78216402a21ec65114910fae3398a44819b033451e807700f2015c03d805500b20b4468080a3014a20043e0855e819b229416880a107d6287451286651d6e12545c380cd142a28a4203c0e318c50fae03b807900ae01ec02a805905a234045128f8912e90f0604f80a1071604ea168c2d1013e02947bd86ed18a61cf41e08a3c879f0e9c0ee8d26876b028c0528a328743382406542d98f3a2172168c673148a0ed41c1805700b201dc03c807b00aa0b44592825b013e02941e78a4107160e1c50a8a1d05b2182c5128a29094613e216cc3271b2e077437683a10f0a1e1c51e88a91cc6358471d8f0f002a252c16c8cbc87430c9c05180a510ae21541f2836321de28a43218a3116722ff440181f1074228f21e7c05700b201dc03c807b00aa0b4459280a3014a1d3c4b443b58146027c1da823704d50f063df8bda876b0ed4520874f147a015c02c807700f201ec02a82d1164a3c0451286ed0146027c052866509ee1bfc26087470f7e1ffa1dac2d1107a096c051809f04d608dc3b283a18dda027c05287d3071f3dec3a342d185a21d2451e874b14821bb4051809f071e28741c3826b046e26dc5ed438f944a1d241d0874b14820e2c1c78a14874328f437680a3013e029478084f9040612546d8871e871f0b441c1832718ea365c1a6873704aa095c16c801506ce0d9411583f91d2e0a94284877e869b1bb485842d98dda1cdc12a825723da0054289877a85a32894163c4c10587027c05284f6857721c443781b505760b0c5858a31162628b2161c9f9162627d215dc6830cfe2b2a154cf6f06050a062e9849502ed09ce42b8b631cc20fbc1f686a7232109be3fe8d9d2375086637391c2840b0c9c80141ed9fba08ec60b855709a1078e0ea86c3035b38848814161874e1a620aecaa7002e2a4a0aac137034a04ea0a6c3a5186d003e453814d001e05546df415791463644203414d82ae05840a6815d15250586007882510ea180c8e7414d801e09cc0a6415d82ae2b240ae8a651fa63a920aec00f04de05365768af50db2057456b8603029a2bec0ab8ac91572323c3398787160105760ab8fd31592003c0ae88a3102a36441638a6482bb2bd455c8157159200c44128aed15f605746b38b011882374c5498ef514c905760ab88992075055e4538609109605561d0800e829b008c007403f8b32140c31a832d0a1e024a00bc0170ca201fc57f814d07d60c745178349016e29f47618ec100520a7401f8f9b141621620a6c651053a01fc57d831702aa005c57f80b7007e0c74454814d07060e245328dcd1e92106c0fb8f51187a1fcc0f182a915c605740ab414d8ca20a7403f8afb016e080c0b08aed029a06ae0288562829b194414e807f15f60584576875707d602dc101831d06922ae406b88a9062e055412d8029007e07741d88dcd03ee0a0420d8c0b1ea2070c0f182a9029a08543058605120e2b2443a88d9119d0586328807f07d602dc00b829d15f60c741a481ab016622a418b8155007e0844104815702c229941d88dcd03ee3d220b0c31d007e005c32880b700fe0a7457d815504120fac1a481ab016608440ab8203062e04a40b041ab87d60c740aa8651053a01fc57d8017016e00fc1e18fa30836078c1548dcd14ca25ec0ab841b1b9a0c5c101816180a2139a0abc25b142200a43f987570ea22b8c57681571571056e1cc846e82af2bd44558cdb196e2c520aac651053a01fc57d801715fe0fac18e8859030237b41e183890836373453240c19cba1cfa053c65518ed02062be8f0e80ff0a74002807f016e00a401f83eb1f36216415a852d014e03047a881e31f6a3e6c1f588590a5a02dc15a8029007e232c00b8a09063a0a2c25b80811065030605b80291f360fac42c852d056a00fc03f8005014e22e449388e5002e04a418e825d05160e3c1a488330b5e0862053c017053a2bdc1f58851063a0ce41dc817d030237b41e183831152077420d9114800b01fc1f5831d067221640538005030237b40ab83c302aa0452040c0b71f360ad41f588590a5a00fc01488cf123222e447a831d1eae03040b08081035a273a002c0b700523e6c1f588590a5a0ad401f88b911ea3274053807f063a0ce445481dd02ae0a2c0028833022a24dc20d8f51187a078c06086171e9a058403e8ebc814f3e6c1f588590a5a01fc05b8029053a00fc18e8a0500a6056c56e80a70b5628dc14588331dee43c2053c29d15ba28141dc8651067238447cd83eb10b214b405b82b50f0a00a401f831d15863d3430581811f4641540f180a715ce20ac77840a7856a00a437d8f571066) (ReplayFast.packedGroup 6 0x279408e8f4117a6026426e825510ed01e612d89f1007600dc13482030882279477c809f13ba3f544f48079142201ec500807f0c2a3e7c5064441800a00dc01d8269040609ac15689f100f6280403e8039131a0e442648a0d088227e42f589dd026e04e407080d706d63a5c28d845d91723fe2220c32713e2328c829407980f227d403d844114010b9e1c4901283f3225c22e8318810300b404081f880f301e44f84279894600dc49d409f806e00e4809408180f628044538bd713c2180c4538081013e277460289e5070a3be204fc07b17e22802040c07b14021d2c5e68081070601ec500874b006e00e42ff8607108627c44ee813701c62f144f2408180f628043018bc880f702044fa807b013e1c8c01d803d21861b5c36c89fd0bbe1cc43df84b714221f0450287551692208c4248279148e0b9a25bc88110fe3ccc35242e797961c6438d912d13ee1dfa03dca0900f6284404089f5013e1eaa03dc08113ea01ec17385a3076a4082173c07b010227d4173869312dd0b9e04089f500f618146b982e6876b0e7c3f642e7810227d404f80151e9243641738d0880f727741da89e10716027c01d8037007a09ac03d8c170e620bec50289fd0f7e1e7441389ed088b15c427b43b5807600dc01e8c1713fa01ec5028757076a27b204fc09f112e01ec50843eb871625bc4ee43b59c4a13d2163c6e91aa9029606b813713b9027e4548a04810327b401d8039007a1cbc41688d480f700ec01e918a80f3175c8c94077872e20e441a80c90186053a02cc327049e429c1c990a11af62ebc1b2405785460a6c0b781650a1a01d202ac9c315a9008e3258e70800b28940118a31000a29041638031222612541da8a2d00ee01e402b807b00aa0164680809f014a132c278402380ee01e402b807b00aa01641638d01076a28b40028a41111e292433d80230c1228a467a8a2480470014520808114320fac0118a3c87d70ed4516807700f2015c03d805500b20b1c68080051482223c9068a48876b0014520855f000a290403b807900ae01ec02a8059058e34040408a19076a2914301863300462c945f28a3c876b020450c800514820ecc3018ba4858f020450c800516562902161c8a908da20a40ea82758afa00520fbc66713cd006641a8018835b0f740b4c16900e904c63218cce819b0ec42bc40a183c611b2002c005145a03340408a19144a028451c82c71605028626582c2800b01dc03c805700f6015402c80cd010228641cc87bb1a0209d450e81ad148a07dc050832f1a2628840028a488143020450c8131013e02841bd9065096d07de06680811432106c2188f4914922e8451e8757062e22a430041ad8826033613a8a1d019a0cbc510801707d5033602b805900ee01e403d8055164a11145248275143a04c40408a19013e02840d684251e92288400b8a451142033451c90c5021604e450a811d03ba28b46098a310cb21a344d586d11b8a15842ae8cbe819b09d450e84251442005c52288a10836020450c83990e461b6473d8ba10b0628f418b80cd0f6a30045d58e1c819b3d242be808114320c5c2179103077e289475b8b4d019a17c42fe8a28835b015c02c807700f201ec02a8b25010228641cc8275143a07dc52283b5035a22a451e41f784ea287409884d103ee28f2268c0811432027c0508dcd142a04ec0718bd1145106b602b805900ee01e403d8055164a020450c83b5000a28f4510831708d211bc1f28ddb03aa215c2bf8785035911160408a1904ea287444b91710d36220c69f8a21002e291213ac08114320e4c13a40a38782028a0fbc1f717b510f60288c8285a32f1c3684131870604c450a8389143a09d613a82d117b628f2168c275010228644548d3914920f5c168440f8fba2fa21ebc8a910e2106c62181d51c410e3e3ab8c2285a322a40408a191a7229241688a45062e09d4438841b1e5611a42bf83e5184a209a13ac081143209d451e87bf144a0c9c04f807b00f201dc02c8055014a015c33284f7092a13047c38d011d6e132c6d38b25094628a40f985fd189e024a168c8a9062e1324207822519722ec40ed8c01171109d60408a19064e1efc13a81f7149109d644b843122e23b3a098c081143207740988a3d17b61efc0fb8a49112e10c47408ece83ef1efc0408a19013e02943e08a39049e1bb41c74131870604c450e883d0102286403d807900ee016402a8057062e22a46e686990f2e106c2128f4907ca292451081f7063a1d5c3a887f3164a340451886d91cf60f0c30c88728263020450c9031064e09d441a83c1010228640988a3505a245b21e0ca430436041213ac081143240c419380a304ea04c451a82d10ede1ce48b642d1810228643a68eb684eb020450c807b00f201dc02c805500ae222c592813194522894066c4a30cc9028e07e8a43044a422a040c2d11d6e033452080a3071628541c38a1d087a01dc03c805700f6015402c82d11a020ccc7a0841b10e621c433b87c1147a181404040a381460b4475b40a387821efc051809f09a209d4522826b046e096c0988391143a0f5c00b879d0dce288419784251bb2362c3bd90c90702048c1508513002904c62738a150146027c2688275148a09ac11b8f010406028427c8a21002e2874193837906fa042c09880d7088913e6197907c89cf028c04f84d104ea291413582370736)) (q (ReplayFast.packedGroup 6 0x1d21aac83506aa041238bcc1f0fbe394c00a45418a821c5c80647ed8bfa2b523ddc7c10f733dbc3fe47af81320e647a48c3e8f57086c0a64797831a11723bcc22317851dde1f582ac88a3114456d47719bba2b023adc3cf027909be1378d1e890f09e409e42739bb611a2137d1df0cf6121c56e4005800a09ca017c02f000a09ba145c00505151d660028fb088ef00bc00284768e8300bc0028e4a8e77001486e4009805e00140044739805e00147354737805e001481f4245800a00bc1224733805e0014726405b805e001402d4727800a00bc62240ad800a02b2297c0050a5d1c76002802f1e591b16017800519f91ace002802f0d89134e017800509a51a9601780051e41019e00280668d2b00148b54665800a1aca080c02f000a040232cc0052321186600287788c2f00148c14607805e32d2300c005164117fe0028eb28bd7001439945e5805e1dda1fac00507e9177e01789c68b93001401788dc8b8b00140178d488b830014017880a878b001401783c48b4f00bc7be4089800a00bc0444593800a41da2bcc02f000a39ba2b1c02f0b25157e0028d1c8abb00140178f308ab700bc00288c68a9b00bc4d34503800a2d6227ac00516cd13c60178ebc89cf00147d544d1805e3c62264c02f000a3da225bc005005e3a3222ec0051e990036017800c888300bc45a4433805e22ba1f5c02f11650f3e01788ac85cb00bc0028b0a855b00bc00288d684f3001401788d2844300bc00288ba843b00bc00288cc810f00bc002808683eb001445c41d7800a233a030c00500c1060e00288ca82c70014591413d800a3272099c0051a1d048653a8a7317ca29da08bc1d31146183c0a8884f101a071436940b787f22012053c37d198a0de2052d0411dcd01ee196807a8103032c2fb407d822e17d201fc1f523da1ba4117401b912a1a3c1d383f906522f04215803f1c1207440bc801b00f747b41b2407985ca25ca01fc3f91a6100f656e8643158500e60028beb007100ee00f901a80733ff483b40378d261a5c00a402f805e01e401e89e5007e281401b8383064e39946c1403780f628040178079007a279404889e1007600dc134820300f200f44f2803700720e445ef80a5224100f61108a0d00f62804090803d13ba02045048387007e28140178221141a01e403d8a01007600dc00b89e904d63be417d861f185610941cd8ddb03ae119a01ec081141227b401f8a0500f6280401d803d2122080c10789fd1aa21b94220403f93da01f44f280b713c200fc05389dc816f0884506807b016e2802053c0811412088450681dd007600dc1c3801713d209ac17d839b2002324c09e8a1080fb27b4017807900f6280404889e11c7600fc4ee860b079d00fe0028081141200ec01b807d0072263401e838b20ba424413584f702720ab42b9818308b900be4f68081141201e401b8039007a00bc05389f509ea13dc2f185e5092a15cc2c188310b1a19dc4fc86550266182c4ee816313ca40a406b905d007e27820b1c005044228340408a09006e01f401c898d1fce0e246f8845d027104ce5988078814f27b40178133142201e41108a0d0b2e17f405389e5131201ec50081630c7e34cc4fe86e521d1058e03c8037007a353c2e540a782c601e42fe859700f628043fa80a713fa09e43df886f0cee17d42a784db0e7635cc091807b14021b9410e8c8b0e3627a43a6861484f3029c4fe816300f628043fa82790d2e00548738615002627a213cc0790bfa165c03d8a010a9e136c6b98079014e27f403d8a010dca058c2fe85970fea00548738615229e27a2099c16300f217f43fa807b1402225c5de869513b21fc444284330029029e1108a0d00f62804053812193c202de00b884113d100be0178a04814f083c13c402f93da22a403c8037007200f401789f509ee13d42f185e50ae212542c6867713f2195481480a70da2035c4ee81cb026500be01788a900f201ec50085970bfa02dc0ea86970d9e07dc2fa854f208219ac08d81c309b60c5423684b902423a5c5cb85d0816f058c05b801482c701e42cb807b14021a4c76640b780f628044f6802f1ec21d444f080790bfa165c01b803d22ba15c42bf80b70d5a172c24a84f2816f01e42fe8597010228244fe8221141a00ec01b803d0a9e0fac78b85cb0c7e215413486ff09e500be03d8a010e9200bc03c86e50e3212cc76982030c3e08845068f6103aa12dc03a821d02c63a5c6ed89e5016e27a210ec203043a088c4f0827913c9058e6a18163034109e60408279141112de0ea809711523d2488b402f80f201ec50086e50e921c642e085c90b8a00bc2598ed30406187c4f68221141a0204504803b096e27a45b589e51f4e1dac196887b13c242444ee44b780f201ec500861f1bb622a425b402f80f2020450483830f7227941c3838913c200bc4ee4279870e09e225bc07b140201e476982030e92187c3728221141a3d8482081d5062a3e9c2388b2f13ca0e0c5b589e88443088403c4441892a1d2438e4279807600dc134413d80f200dc01c803d023a27d427a84f70bca37ac24a85710cee27e430586550d9a04f42ea407984f201e44fe427993e209e44f6407980f227844f8807b1402464c04fc3990f7500be03d8a010dca1d44127802f23e23a6c3ef407f9f4e21ea03cc9f123260204504807b140201e41c5838713ba) (ReplayFast.packedGroup 6 0x16ac0fe83a9114e06dc0f58031022e223c0078e0b23723e242a99053125e0f9415b860f045605ac0ed80750a3608045688acf136a1f044aa8871083618bc40a89a2840316ac0fe83a9114e06dc0f58031022e223c007867b0b4906de0fe85530b5608040db81fd1f122b342c289bd067216ac447800f022e0f9c42685950c36414c5f783bd0d2908060fe8f890aa616ac10081171b76190c4978787167a2aca100c55303fa16ac0dbc8a700622f5c2728f8323720ea4100860f02d6076c35b81b7227e278c1e5420188163a5c2068dcb0a1e35ac41d8201199202548808f808c1f0dac1b1860f0659154e0fe8a470b5607f45c18031022e161c4518d9110a2223c00783a918be24bc3c2905307ca154c71e80d723f9154e03983151e56154c20d879e8aa71b242bf898e8743122c3c1419d833a1b520e9c1d302320542119c0150afa1a4c69641fd8aa608cc0fe88a3022e190c692905313460f941d045538466045c32185870aa61d3a119c74b03fb154c447800f0b562144119882509ca30d40fe48258aa6045c4128ab3155e22363c3892e904b045c32185871af2154c4128b3d114e2e3452d8b1d18d920963218587167a2a22119cd7900a2154c447800f0b56214444c8233022e44d473a858701c647f23aac52b0b691d3e5448b3d15011d2e2d588a7006213943a78cd50c061bb43e9898318a638b43878e51169d16963218587111e209400745538aa6045c447800f111a1d2c3aa8c350b4a0ece1d98a849127483454545a5911e22343a58c350eaa154c08b800f112616946bc8a57241a2972449d005022d154e2d5855291230e7421283a106f60de41fe80cb1a76167412c4883818a33b2427c8930951212e7c685fa904b21543c2861b09f621bc3df8824902b2c3c1fc8329018a44fa3edc5e512a11ece3ed8891073a220c27c8bed0ada36ca320c06123fd18be1f784b68c1f3fac03789be84032ff4376868d0d2218bc10043a3933229aa137c6730089032611b8eaa80ab05bc1ee4045819246e4022881507460114447884b00aa2c0457c87b304de2bca1d1cd4101910116548805515d625240228ab7005a2b1c06483a300aa183c451884f0e9e3c6a022c05515d62adc53d802d158e223c42580450b0e47e44e68af9121e1c1477286410dba1ca42dc4815902a03260168ac7111e212c022858700aa47e453180c91d4a2a42119c947066208ca064cc35064e226c4a380550dda00b4064489b911e212c022802d158e2bcc02a8aeb072e47e42c386d90ee9212e4538055005a22644258933226d22663d98030909700b40188b5b005a00c419391b916de1bb41e544d189a20b9241fc4a70e091fe62ba87f780c2255a02ac055005a2b1a02acf55111e2adc5798c350fee2c0402a8cf515a91fde2a9909523ad154e7aa803083e307c412c44858dd2121438c432b8656154a3cac7b1168906de1968795176606dc235472981ba03943ad47099e2a1fdc6474609874e44ba2f0c4d71ab10ece78f8b12801b20bc18f83210e0a00347ae43af83ae247a122c8eb0559055e1d3811703ba2af46b08aad1c76128c658895b159636ec31f85b901ae450c08581190bc2005433b857d1c3d045e4478045808a268c007870915b226e43398ae1022e2d4c7c48abd15962ab40ab8add1fea251412241578e122b6408b8b53157a2ab47c48acb114e0ebc52c815714e22e0c3fc8ada822f19cc57080451346055c3848729150d01161d983e50e122b640348ae1008a36e456e404587660ff46ed88a7008a2a1c0ab8609107e115c08b8b7f1c0a1d3c187825909f1045e0ab8e3b155a29c43848ad91c42203c08b91d714b200cc55e483f8f4215fc45391031c42075467046099bb61e842148427088e38841dbd1030afa15fc7f2801487670ecc45183a1873a2fb421283a116510ece0348ae1008a2a1c0ab8a710e122b641078add0f0e215c1f889b9155a3bb481b879710a90116384815706520ea41fc8e2923722d4c02243ad8f8e0b920abc15713220eb20abc15716562b6a0abc88f001e2b843848ad917ca055c56e43ad875a2af41db86090766212a1dbc8a5076e0eb455e883f1b462b6a41fcadd0e122b645f28891001d0ede44d8ae0875b0eb452c860f076e22647ba43b7875a296440a8add111e003c30783b70e122b645708be520862b6a1d6c8ad150e0eb44578ae1113220fa457caad115e1c2456c86031aca2b2a457c8ad150e1c2456c8ba31eb22b746b38ada915b1c2456c80e31aba2ab2384c8a70e1120f66ec810483f71bac37281fa8e13223c41e802d0e1222b456d470995be382c49988af178a3e241d48bf30e460c9c62a8709029e3de40678c86915f2ab456f8e0b001e22bc56584cb127e0e7456e87c1116613e411b87309167066400748af986a2b7a456ce9515bd22ae1948c48913b0ab448582408d8f1b1c364816a912b062c7d0489380c22502053c331014d221607b8123029d220608285d283f71ba46e281fa90ff1b9c51d47ef843643e21d5c3ab0fdd217604785ce90b71bb442d41bf81fa06fc741810490b71f9c3c14849820a3662421c4b3066d0f0641c83c0906b04142cb8255003109261248104905717d47f1851e904b1b9c3bd4249849239fa405d1f520192016260854e8fff024c1d284b51b4d1fce1c88e651ccd1fc607f8d6f1c36)))) (q (q (ReplayFast.packedGroup 6 0x2b7c5938aac821f0e4453888b31d2e0f9452c82bb01ae0fe454d8aad0a36043c2d580051372012409d81cb03ee2b747f48859030e1172087c5ab000a17f45658aad009204ec09b810f10b2061c327826503990aee52c851b0b560e44002811715be26e48908203155a012472f885710b20ac444a845c800b045c56f83830576001455e884d14e20e2c52c88b383ba182c71d8d26909b0aec0028abd070626e419380930a36213442a885707ca1e5c159836307da08a454d8ad916c6210456d484d909a2b7415d8005157a1e1c459484d8576001455e8383022e2b7c454860d15c613a452c838b14e20c9c2a9831701260f5c3e7c7a1104d16b619380930cce154c45489e70d9616b4224886d0e9f04145ee874e8b5b0c9c049831708d20d8c7a4821b077e041420244e983ba182c0fb8d271d2e2ed471d407f8ca22b8a002c5ab05760e0c08b8adf064e001456c807f02520e2c538822918521d9c56d8c0718422b7457187c109d2125480c407f85760e0c52c807f2062408203fca590576001456c8327116e2a6c19c8383137201fc12d88b5071a301c325864d12462b7423acfe902c501fe2d58dbb15962ab40ee82bb000a2b6419388b7153626e40fc8ae31cda23648348cab02ae2b74454855300fe09e4110813d130a0fb442c863f0da219dc67a87cf10dd01fe08b8ceb12b22b6c33b86e50e920d6c3ca807e82af251413c8618800b22dc54d82bb022e2b7c0ab838b08ea2b7445485531a722b8c5388317115222dc54d82bb067226e41eb8829104e2ab43a887850802001456d43d78f7e0f5a23ac33913721e1c699864b0c9a3fa473086a70cb221320abc5ab057629642d6815715ba1e1c42b8475109922e6655827882af22a40ab45ad94b222dc54d85ab05760ce41c1825b20620e345658dbb155a248c2518ccf231e05c42d648b7857622dc45c8dc315b122e615d88b707720ce41c189b907f210944208adb11722b744548c4c91731b647e687871a662fec42b864d05660fd245bc11715be29c41c5860f14b122d61148ce906c522ce3ff8ad8915f1b64758872685772a1c15d811715be0e2452c838714e20e0c44d8acb002e2a6c2128e271b9a2b6c56e8aad099619445718ff50f82347c4388c470e621a1437082dd113922b638183418682215a44dc60b0b2e3ca215dc11715be0e2452c838305763e6442e42bb957a0e0c08b8adf070e29c41c48a591596226c56e89b9002e41a47f3901f1536058c2128e2715b619445718d1f0f820aec83c903891470b74398489b9b9a2266212885d802e2a6a37fc3170d31182619c822d062e22a428e8b2f1c2e005223fc18907e911d610183e510ba182455e428b83c222720f2c44111f902d642b82b5137207d4472816312a6161423a828b0df616e441981e5016a19640738011155911d615a8758851726e442b82b50dfe1d620aac28b14b20554556428b82522af4326864b1372215c23a82b50b7216b419f80dd11d20a2c830871d08fe22647d644758c9a192c2d585b306920c7c1908857056a16b409e88e9079e11d420a88998bc606cc08848678dc20faa42ecaad0f0e398410189b911b2215c2518f6d191e0f94159918f01ae0d1436e86db150e19642ad8ff306d521367768aac90872bd43478ada904b2b643478aec902b07d43ac892b10aa0fda073c5b9231e039a3dbcbf51896121a19ac33520fd1e7e3ef8f2486ef0ddc6bd474f820a2172097c12f0b89197e421865e8e971b6460b82df11391cd611b90908e43126438046c982d609ba2d6c5ad0c8e190c4d881628b5b26e455e864b02c513a611483931116035c2dc882d1b761cb4818823722450a2e55e864d0c9626e4419828b10ad0a7e08b8adf157a038c2dc85b70c9a192c4dc829f0b5a13a214fc11715be2af407189b90b720a7c2d6c49715590a7e07185b70c9a192c1c48fe7030624f4482816311f204f414f834912f607941e7429f81c60e242db864d0c9616e419d8833117e079c14f84a889d30e240718d0b23b20d3c18f83cf07e204f20aacabd01c6045c56f8389007a16dc2dc84970c9a23644dc86c902aa20bc0f3834907e2058c0c188f9120a0a7e10a8c6303573a6482e4155957a193408b8adf071226e441981e506760c841e7806710ad00f64dc8abd022e2b7c07186c915b20e2441885890b1637c41a5815515ba00f424f81ab0e3a1d5c53841ab840612547624155957a038c08b8adf071220c41a582031cb60fc46f8858b0b1220b44dc86c915b2407c01e871d02c6060c24a85ad14e20fac42a81e10f0a1c843a68adb0e5e1cb427481550e6500f608b8adf07122af407189b90b7216ec4188dbb0b12162c72d864b0c9a0d2c42983f10e3a29c40d5803d157a192c32689b902c624745388851002e2a6c6898ae305521ff43e08841053d06ae071811715be0e241a5820313721b2456c812903551b2625185b91aba19343a046b395060ccc55d469587163b6a307c1dd072a0fe4212846b1152217a301c29d01122a1a2d2c315165d16561da85a28aa70e442bf857d1e923caa1f3c7b717610f2e18b8bf6877b22a43ab831710ce3fea1d4cd5302790a6677286b28403223c0078603011a2aea03bcb6f00ee1cd20fecccd236d06de37886ef23da469a0b5c16b0dda07f41d485ab0062045c2c381fd0c8605ac36b829882d7) (q (ReplayFast.packedGroup 6 0xcdc584871e821f02d454381e115c203240b48add15b2005c54d80ef000a22a413d8c39053a0a8414d857d0afe043a14ecc391b8e2b6408b8821104e0bec18b8a710ec2083c13386ed046e1dec02b83dd066e122c3a3427b816a2a1c064816915ba07845708aad01de354c45489b90f0a360c42b885503b611b418b8a71041e40dc776879681df0784570816915ba02d454380ef0afe376c42e40ef87ca09ec3c281e101dd09ee1f2816915ba078457080051152032405a8a8713722084413831708b60c3c5388ecf15c6216400b863f15361b446ed88570cee00dc28d8acb04f62b641078d531d3e0d3c66e87050b66117213dc87313721d245568adb08a236947e58c27099620b42c881b102661cba0f0c1e108262b620f0c0c902d22b7413d88a90572078414e86b9103611b20f0c2b902d22b7445481e0857305a456e88a9022e2b7c05a8a8707ca0ffc5d58a9b0afe1ed44138317137629c213dc8a904f62eac336857f0f6a1b4422d882684f722a413d829d1802206c6ef429d8afe22a472a90fb103e30b213dc8a907ce21a46738c0082d30aec06480b5150e26e43288ae30c062a6c6ec827b1fce05a213dc00507e6215c51b87850f0e2af456c81050cbe2ee20b4c0c9016a26e43018a9b1bb20a743c2878715b21b9c3bd877d05420ae40aa885907ca015c1ee8337090a144c58480150e3e07541ea827d04f6119a02bc2a10536015c00a85090a2605a20aac9b90f1a04f44b2891111b6058c00280b5150e214c22e85ab05d202144ac86870b0a0a7c0aa8347179e0c7c1e7811108610ba681682e485730a8414d81a3002a142428981690e890a7642b885501e61f0456d86ed053a192c55e81051ac50a761f2811715be1fd405a8a8713721e5c09e85ab065e21041ed8a7100f2119452c8d45053e22c427840f3937221bc43880f30f72058c2a687fa84cb00f414f410f80ea00540b28b28819302d4543826515c2043c0648add0afa10e442e40c98ca22b8c13280c8821f19441328ae3021e2b74064cae1016a26e430180c8821f0994570810f016a440c3c285ae84cb09943288ae305720a72168c1db16210ae6450841b1756112433682d084cb09947a4429d91421162132c8a10af62eac22c410f816a2a1c22a82e9088e043c132842b086a2a6c00a857d15ba0ae414e8ae085730bb4431426595c6043c2268add05720ba420d8264889b0ba405a844d150d0ae60878571088e0ba422a80b5150e0ae4226c57d103e206c00a8e550852217457042b995b20bec56e880310021e143c387c115c22b6c43486ed0efa0ae45d8410f888e115405a810f15ba113456c845915c21e1c2d7c42523890bb61768860889b11342098ae0889b043c56e80b5150e1134215829d153511360878add05d2106c571826597422b6c37282651c5d0f5e3018a9a84cb2e848cb8ada821f0ba420d810f0cee1a6c4398ae283c30f9c432410f88a6113422a80b5150e1b4c36886c111322b82064c425153502d61328add115202d469c8ae2816b099456e82bb0aa602d418b83d7220621142d78bb4816b0aec002826514e2043c05a8abd14b2032456d81e1159636ec4648e6d155a012426588b782021f34774887083c30aec0878391016a22dc56c8bf301922b6c55e8a5914e2045c56f8005064e26e44428aad1682053c239804903c2080c085826918d62c9c09c823b01b6069c0f281cc916f0aec13288b681930aec13280c915b222de556810f157a02d452c8a711372128c0f084010b72463c00880db116b25444a985a702c6323c15a870481930aec05a8a5914e2045c56f8391064e099456e87490dca31a41018aad01924242459c317074a11a244ac7d315b5213615982af1cbd21161f28e9710ae15fc3c2910290271e440b145df876e16be0ed8d82886327cc556426584ca2a6c21280ca84cb0aec3288ae3000a099456d843110e221cc3df85af0d0a2b2c55685df214e0ccc5388a59009206a22efc6ed085a3d248598d9f197e3e3443b45af8ca22b8c15d826515b610c443887bf128a2ffc1dc83271372055c39b8abd0bae043c8538be90122428404980a3085e1424093807320121dfa218c391064e26e420d841f214e452c5df810f157a055c2a38ff5002a049456542658576194457189b917ca2e843e08ad910de06d4193839108622a6c20e826502ae2af43ff810e84cb1a0c132443185760fe46e182050c1e043c0628b28857719cc570426597421f0420d841f10de0de40fcc5c9046e204a065cbbf0806032c58741e1822e2b7c0fc81e108622b8a0f0c41b009200140f081a910e507e61c8832706f22efc11b810b2122417410180d70b5e33a41b541e18092045c56f858b0b1220c400289b9083610945ff88711536055c16b8f6b055a177c1f58e5f03c21a5205ac10f064e02d42c1882d1b762f4c08e8333046e365c610841b15c621cc33b85fb213e13043978ada816b043c55e80b504ca02d471d8117021e2af41c889b90c7e07740fc860f19622b8c54d8acb1cda32ac0ab8add1152154c1ad884508d502d608b8005021e2af455688d914e238ec19c89b907ca0fe454d88590c7e19340fc8cb115c62b2c7368cab02ae2b7405a855306b63bf433b822110de33d47ef42658b6e035c102410f87220c9c538810f1d5e08141b180d7040629641c88327022e) (ReplayFast.packedGroup 6 0x1e6c608848f106e0a121b0c3610bf510fe08e839f06f910de37486eb024503d607a8af8886b12e42ea402d805a277a218c02d23190d6e016835a882700b46374411805a441212ec02d04b910160168a7887ff00b44e443e7805a2bda1efc02d15f90f5e0168ab487ab00b456943d1805a18421dec02d15890e760168a8e872f00b4530438f805a1d8a1b4c02d15e10d5e016875c866b00b4574431b805a1d92186c02d0ec10a0e2e584951e7d09be14183b100a108060928b90835f00ac4d88ccf136902fe30d8621035e02fa0fec1fd0e7905ae22088ec80ab0cdc02a40e18efa015c3bd4077854210dc18640458b6a16dc07086a480630f9410187e0805b00b45a98045005a46e47c488a700ee00b4137816b1f060c6c0188ac104020012022c26f02d621440168de5111e1d4c3198dc106e100b63648045005a2a0a022c26f008a005c4d1431b86361b24554431b808a268c1378b53002e2a020f5c68f000904261ab810880ef0e5c5e281eb00ed06de41b81b684a3094401b42eb87f6020614d83db07be20dc19b91531636122c04041b98a8610120cbcddb1871041e2a185350efd032e29985d280d31bd419a4045805a139461a831b0f6601a4022816b05d60cbc1ce84f917da06e46e286f30196224481188a5032e0dc2065c4e5186a0c6c034839d17da06e46e2832f0de620ec24684911b2e109406582eb1ea642bc71d8e930ef642640838f4a83730e745f684f9084a139461a831b05d60cbc64b859d07c6096459c8f53019e01e47bc81b9114e11ba18dc5a91f210bb66fe807485d701a4022816b160d0ba60138029069d0b464d18aa2801f003c57f414f864e0df44cb814e85771bd450f403d89ea0c8401e42b9905a3baa073c1830d4a238c073429f8eea1a9c24e85e4853b1ba4824427b86420faa132c6ed049e367c7a4876d009a03dc09290af218d078616e805a837f0fe41948369205e0d920d6c0b1086506662d182a31b4105a619283ea82ab16544b7414593663b4a079c7c11fea132c62387310dc22272077c60b072a06fa064c5271ce502d61108fde80ff0a843738d8a800b01fc57180c91d92001203fc005087e032201ec5911065001603f80b5019203bc0cc8ae115ba03cc0f0827b02d20514002878d007a05540778add01921efc5d0886f10b202d454381b501921efc4dc839b1f32157c56582dd20f21cc20aacadb0fce045e1cd832f0b8500f60b4819915c203cc0a2800503ba02d40778add0f0e2b6437381e10f1a1e3c4dc863f007a16ac305845d0d9a2cb40be811700e614c45f08ce30209045e87f8ea2807b066457080f3157a193406487bf10e221bc0da80ef15ba1e3c05a81e107720552002c11715be02d454380c901de2b74002878715b21b9c0f0827b0f1a1e3c4dc8a59007a06b41f28ddb10b2099455e8fb910620a7a132c5ab096a117438f82030d5500f656c86e7019202d4543863f0d7e0a7401e8dc72082041414d915307be159c4e98fc4828b02d454380c901de2b740cc8ae101e61e1c56c86e703c209ec3c6878f02d2051431f8265053a00f4820866b0cce0a6c8a983df1d46159c4e9817921c23b5c04a81d5211e2cba01eca5913722af46a285b70b1200f42dd8a37109d0a7631f8ce884cb051431f80b5019203bc56e819915c203cc3c38ad903c209ec0b481dd19d21b9c236846b05d60ec45b0908f22a6159c4e98ed6828b02d406480ef15ba066457080f303c209ec0b48145035a0774368846d08d615841d8858100e62d820d6c11715be02d454380c901de2b74002878715b2078413d878d0f1e26e452c81ad157a351414f8265146e162472d806110a6250425485ba835b02d40d68a8684f7106c21c8ba10fce2b6a0d6c6e71b8e041413d829d09663a8c19b829b03590a7638f85d30406035c7c2834b06360f7213dc10500e212d42e981411f0a031c1ee4145816a03243df80ef03322b8456e80f30f0e2b6437381e102d22a1c6ed83fd10e2106c556827b0ae2158429885391002338c3c08cfb05f60f4400a81d50d9e11bc0e481450a3e2964440826484f7066457080b501de2b74079878715b21b9c0f08ddb155a2a1c1f288590f1a1e3c002816913721b440ee8a5904ca16ac25a845d0e3e080c66e41e195ba26e41eb419982d2045c56f80b5150e22840cc81dd14b2078443483e507fe2a6c18e8fb90ce22af20f0c8a102d22ec42088860833322840b480ef016a07846ea819883c3228406487bf03c22ec420883111631078645080ef15ba03243df86d10ae20e64400887105f634820b4c78501e62b84168878501e62b8445080ef15ba03243df87ad12021b42079c0ef15ba03243df80b5150e21547f3885707e603ca077c0c901de201c0f08ae102d218fc13d8ce71b0509ee064867704f62b8c3f1869a84f7314406441e1900e202445487b518022eac33781db08da1b440e3c2f7038e15b400a41699a7a03be55680ef15b203243df816915c621bc44a8871036a1b645b8814b1d6217220b4c7d50191043e18b838e81df1bdc45487f501921efc05a8a871372104c3ea86e71c422b8457181d510de19dc00b8a9b08522044368863f10b20f941f983f1102a11b46e3851b101e0c54304871a819302d454380c902d22b740f08ae101de043c1de879d0dce005c54d8dc718721dec4fb805707ba))) (q (q (ReplayFast.packedGroup 6 0xc6a013c02b004e00a481389a4920b2fac4da49018b0e19147b848f38dde3032476c1730c2218d221bc52f0c06358c21b85f491cb04cc39647f99ffe1fe2470cb1315a1233e534819314a1152e29786030be112962a4854b1f59090631e88ce815b0b9413c8163015a129479f41e983d20902465c5d911951dde24e877691bf1b6c2a8483990660b345b246019072180407b48dd8ae614b440148db84f60d1a384c6d916e2132c38441ad8b0a3f2c66f8f030d4e06b246bc16d00e9234e3088014919f1fe440046c98b321b2213dc31f04f5233610487049197335c01e48c78de614343bd48bf8a1e0014427c84f02e6388245dc67b18ce0412453c6e51ac51ad632f83a10d6a173a452c89117de2e8456743b387662a4a450c60308ee22667ed83a0912b0c9421944c78b7a2ae456b84c70cf237a2448cdb515f5223e8aa885a8fdf144439c417b8e9e01d206ac3c100e20c9c3f785d3095e048c4bb80d5167605ea1e0c597020a0f04053c247014d2206285808e90d3077430581f690cb06d4654486384aa029a430c1f512bd0de600f8337084a09541bc83810736049a0c7c57d003e0cdc7028b510546063c1fe85651d1e1b4242fc01f1c0a2d440388518833b01d443d836507a20672392c1db08a61c92238c5af0d4a3a5c18a87a303c611c22d8c32d0b62023a3ffc229209a1ffa42ec0e1161d21461fc8713002610e400a81731a55213e0b6881b1c0a05d2422c8a90b5e42943458438906f19cc1ef481b8a2e1bcc3bd46f18f26084438145f38de217ca38dc52f0e3518b614d9153087218b431447b38a2a10e238ec6050f6501f630280370b461c7403e48158dce07743f1843910120fec843480983ba1a94403850f1bb61dd403a480799f6338c00a85990c220e823f1c5150c72338c39e47d5810a1a1a3e5c0130dda0aec3bd85150a2e143c21c80151bb601521d6c7c907591c4e37687e70e251ee633b83a08f6b1dec312850f00e91ece01b91d08f5b19cc54847a58e021c1c36e82b30a651e7e321868a8f3703ec6c1434186821c1a1a1c3431dd91e0606b8de286071f24181477582da33b40d0859901da180628b800484270abc30082a9196e128448e86dd04261c1a3b5c2af10ad1d9634281568ec7059c31a4761802e0b423aec50707411d4e03a816d0c691cf635285990c751ce630483a08e5f2f8407d80a48e530fec1fe8be08e3b18142d0471b8a1e0e82389c5150ef51bd619c8387022917de8a586f484a317dc1c085f904a2168a37acfc706f51bae114839322451b3637287471f1a32fc7c588768d9305d431a45e5802a1f7c7c5432386461792360c07300de18da35fc6e50e921c5a35cc4e1185e0a742e8822b028119a63358667101619a463f85fd0bea1aa46b9851f0d223ef2354c6670cd619a463f899e8d4b16bc2f080748d3f3d24236469d849e01322b3c8a90afa159c67384bc875f1aac1d782d2821f22a408742f5861e0bd441346918e923d82178c30f05e2209a347c68b00291a3645481730c22075431a852f00591a2e2be86090da119d60b9861107ba20e431a46718a3a00520b7c16f039118ae3ab88a9062e07546118b2e87c70cdc00a899b0c560f8a310c9eb0c421c5a137c31704de2fe2337c6eb1b1919b637484b30e310f8e0ba83e2858f33cc16388848b3f18842cf80148cc30e141cb465f87424584002465d8ac6060a067c0a7019e0df21cac6f10dde0c9c1ca8dc51e1206da2b6c56d14c5196e321858717b1196619c8389050a005c531465798161e7a0dbc6e5036d195637882551d5518f63fe852710010bce5e982f30665055601b81548c771824183c51507410aa6154830680070c7c00140bf906202fa2d4c4250b510dd62c391fc81c30aec070436f86de0dd2246c693091918e603790ba8c27184c35446378c2619d20bcc61302f11466309851882f7184c0bd40058c76001231ac637000905d60ba80048207040c00245118a220012319c65d000918be33080048c5b18b4002416782ce00120b6c16d000905ce0b980048a17142c00246218d3e0012308c6910009182634680048c071a2c00245e18cb600122d7c657000916b632a80048a2b1454002459f8d3a0012283c5070009145e28b80048a1f143c002459997fa0012297c59f000911de2cc800485d3009c23b415f8c86057a033c2e900cd07b600581ec8007000c29745a98736217a2cdc3ed0c5d16561d285ac8b03162c6c4456d8f4a0f7a2b0c71307bd0dde3ab8b5486eb0dd41bb455f871631822a8c0270e51000600087388633225c18c45438f82466229cc0290e3914d601586a48a6700a432c4531806e3fb2198c42d1cad08061988200822f3d2408b44e9874e13a2272c6f30bc109262cb824889231b9471f40b7865202da247c32f1d3912362cb8ecc89170e4465944898dca345a242c39323b90ed61da855088b314cc2444455874a478a228c59b239511363a691f088831bb4711439f8dda31f208ec39f0239015e151805684331ea410c443f8dca1daa142ca2305a1045608a8404838f1f7c142411d823a0ed42d181c6874318d400242f78c7200120e3c24f1e120dfc41b80f709b6431c0e385fa85df18f4002424589963fc47a187cb0f9a09120c9c11d076a168c4b78b05006e092c0c9843f05de0bdc41b83a101ed0a163a8824f1f0e) (ReplayFast.packedGroup 6 0x1834564424b99ae052c6a99035002e19ec6fa8bef027a1c9c2bc83cf08fa179a0d7c58f0b22018409e8941079e129c466411d82963ac46a9883319ae32ac19084f50e4e178c3a58617041e0e1c355407d8c1a01f2045c643035e002203ec67300661fd403e811d137a2bac576808b05be092c52d42df8ce62bac5578017153a28dc3fa80e306ea180c29780e505be325431f8635063f05b46c1884e85bf19cc0718aeb137a396c1f8813d09e2077c3ac88550c7e0e8a072c64b093e35c2033c389146e236464a8ea51066125c18f832104f60f3c0c183f100ce215a045caaf15ca2b3433989bd15d6161479184cb17ce0ea452d808b002e2a7445481dd01ca37341e588451bb5039633989bd15d6161479184cb17ce0ea452d81dd115232ac01e88d9002e2a7451b87f50dea15a43ac816710aa215c167839b01ca0f944c3403d85be00f21d4c58511b2416c2658a3707123a940868497079e000409e856905bd00f62c2883306420c7c01e861720cd04763fa803300fa11041d486d906a22e9c08e8a371a5e335c37a83890e82064c52943a993822ac425183a9105a1b7436d8f030802354c2a844418ce61fd44e68ab723f22bcc36c83a996ca083c1048211107220c43a084f100ba22f44a885c120ae06347dc804a86a30d441d486d9146e2e9c08e8cd70b0a1d0455543a9959e27045588585094628dc59e8f030c96037441c85a707510d46339911d156e47e457982cd8db220e213acd2f023b354c51b8fcd027a13c441983210a6a0b34382407d8ce600cc3fa8a91134a2a245498a8b00fa0474094824b8012160208eca8b150232b45cd8a8916ca2a042518f3f0f0a080c08e8235112504763398a911502052c2518f3f0f221e1415a82030fea047411ac8a9062e0e644c1906b1c42092c13a9102823b19cc5278a911502128c4d28a6706a2081c76a80110d8a2544301852f04f2069c785407d8ce62a444d28a85122a3c8c8348cab0e4e1e4c5b182b310ad00ce019807d023a408203ec07d077a00cc218867307aa16141ef823501ae16e211acb171c76161445481dd073635840a48119002a16d4072c63f0f3d01f6306867300fa2b1c5648a83157e00cc00b8a9701ca152455d40e58ce62a0c563849b002e2a5c5838129155219cc5638a831aa626c453683d9206e337477e8003027a181c82288b880fb00cc072807d204107663398aeb156e47e4697814280fb1f4c3a884410be601f20a1c67314f625240a18d0516ca3bfc7728df70a5a0adc2a8416799561eda072c0e502ce1f4c376803302521fd458b8017120a076454e90e30c4a002411a859883b3059c072801700662c5c48287d302521fd400484df0f0a360c42b81d90bc20f943ba8a951c623bb2072c67302ce126c56a867315d627343fa8b1714f6252455b814316ca3bb40728e9f1d0e0adc2ff41678ce62a4454489a5006604a43fa800902ce1606301852f12dd059e48a8b1702cd08363d2885682cf299c3398a9115262a1465590690fea269409480090ce62a1454889a50fa62a042518f03167a035c31f84df0f0a360c42b870703b20f9410681a10f6e059c16788a90d1d137e389881b09be03dc65f859916711356301852f0be9126e0e386f48067183401943a38742145c36440338ce60e8c26a8033158e005c2a48a9680672c5c2a4867300662a7400b8aea806700cc00b849a8a931f4c3768b1721c618942d18235846a095403440338ce6298c55b803314f5135633983a30bae1c8c3fa8a9115122a0c5278a810946100458b86ed0fa6299c1a88ed5002213042a489511be63e2c65f894310ee1354239812289870ff44bd43a387460cd41ce83bd072e038c0e38405070a050c1eb41c791520c5c1cc8983038d0ebe0b9868d1d161a921d1c6730fea2c5c3e98893226e421401284c3023e2afc5368a5507b22aa46a9903700920eba08fc673112644dc0128a37023e29cc52d8acd155e038c64f8585195622c424b8136823f19cc89b8a37112600944c283a31aa6008c08f820f027a32ac5fa8efd04f1130e339913715122a0c5278a851502299c1a8840120d2128c26084c30b0237cc2ad8734931b0c5c3a88c84877f15fc1e8835b13ce075422d83bf0c25261e21c801503aa11aa4c2cc65041e286a4c1c1d5085e11ba4bdc43908d910f61cc811d087925e6259810292eb3d242fb46398c7e432a316c6e70c5a145431c4973835a1322179c2f303e22f4a2e1cf490b8525a620d914c8053168c01482010a6d257e52a838915050eee1328399014e1bb4420824f10de21cc3df841b0e8e1db434e8cf91f5e0eea4adc65f0ba5251e297859f125524fe2978992927718fc31a49379f82016a499c51705dd24ae183863502e60052493c0ab0741224e823811489cf224c54241a5834a139c5ba469585ba1a521a8ca4f14ce0d445404925960e29b248bc67b19562fbc4ac841b00b61db430a48e18b4e04f22abcad10cf62b0c4708bef1f5a337c1708557036202d21a6c399049e43143b68331069a3d241898306922b2a0c2c28a8483cb161c70341378092157c09b81cd021a0792415c48d0bfa165c415486799b6219c41942b98aa20ae41a54417864e0e4c20b490f84520e3a0b5c16b022107b62c58589027a156c4a184f116ca07b22f6c6550b3100a637685a304aa32fc39f85ed2142)) (q (ReplayFast.packedGroup 6 0x355c1e4c78114c90b6e3398b0114fa1bb457d87d30f0a1dec27d90371aa627446fa81d7123e083c2d582d31572000e81b8d531bea07d447a8183002e083c772804904f6000c6ab83470ac605fe4298eee8167017c019817f01661c8c2d588550c7e005c42b83e5001629a453b87d30e4622a453580ad03e629bc2fe848d10be0a342f885f50d96136c7eb857f08690a364549131006d002e42a86491d6a191c6a9800a816719cc0bf805f14f625248758707105e1b7436d84951aae38e416d867301ae29ec14680b285b719cc2508ab6851b00cc15386730e4641042ea8ab7015a1fb2059c673031227340eb813d123224b41e783f7016620741e4887105b60a32121c7931bea1e44005c1d7123e060c49e890d001505fe3c2805f0e4600cc2d5802702fe37d43c98791002e075c0c1890d123e24f400583d914ed002e1078efd060a099c121800b00061b7472f883e87b322a43e986ed0e4629a4535832f084a038400980ad0ef62ca43a283b714de142422b85f682ff19cc013894907b219cc53d8723088a2adc71d817f0bfe0ac40568e5f095505fe339849b069e0d2c0bf8185106218742af867b0955126e33980d701be298c305894a888b19cc53d852b0a4e1484382882d0c362adc71d867b1daa12aa1ecc6731292009c33983df0a5a16ac55b8ee50ca60f644ae82b711b50f7e0c5818d069d0f66430865286a318443b14341975220a403a857d04c7076c26141438ea21e143e98f1281d70124075405f8ce62a4c5448a91006616ac0a18d3300be098c109c67315221e1c42b8673108229fc4a28a9107da096c0c68787134a1cec40182131501098e33989a5152202244208a7e80bf2a4c0a18673006616ac54889a51512299c1a08d330f0e215c0c687f506861b5c540831b04c6017c7dd87c704d9098e699818d0f0e1e5c39d852911ba3cd438382630f7e373c27943419a661e1c42b818d0b7a022432383f504db0acc1808707100609b42768d2282872a340e38a930ce6299c5468a89134a2a4439180330b56050c42a88570c7e06345408e3b06820d0c1e28a4f06a21c1c72f84a1055e11721e2c8a9073607743058d610d16074c00a4351831a0acc37e873b1da90d0e0c687031ab60acc22e43418ce62a040c689a51522191c0568a851962293c024884d01d50b86187801482872a34533872300661e1437687d3150238ec0a185d7015a137a0a1ca81150a07cc2fe848d196235cc2f28a4f002a1304024844522b903ae0b1818311f2238c72280ea815b16345f78b131956411417080b4806719cc01980ad066a050c20983e70ce60f7c1de888d03d5050e056833500660f9c1de839d0ce60f7c3c3892f02850b7e17283ad17763cd20a1c67307be1e1c819885705a20f940a142758b0e219a056c673006602b45418abf158e2b0c3c382750ee23f245368b070573005c54b42758ce602b45638abf150600cc561872304ea0e1c00b908284eb19cc5638a830f0e26c469980171aa6215c54b83f3160e221c53683d9159240dc7e48efd08ba058c09e882d105e1b6c2d385bd05ca32340eccd5709fe02cc34086228287438c06ec5991b8e0a8c4478626815b194433980330572037405689bd15d62abc5738aed15ca138c68f8a37002e3f9c80f887100c2075c0da896d126a1084042c871036a02147b782dd10021cb439884cb11a234da056c67301ba0ae40198351015a1bd41c4819301a1047e0428f6f048102b613a8673174e1af457c8b0115e621c48b9886f1e7a052c0da8555015a3b7c02d40dd8ce600cc06e8aed15d60ae45578a3715ce3f9c4de901f02c623e47228017153a047c4208fd514e6101c52d411f8ce62bac0198a3715ce3f9c4de901f02c6005c54e8acd0b0a32ac0b383ad1ede2c4c3fe88410f0a1c4c08b811e81bb0ae401980dd0dea21041328143002e38ac6fd8340828719cc55b91f915f244741a18f031072335c3c4878b11bd037615c80dd04ea19cc6978ab723f209940a140dd8ce600cc0138275156e47e457c8b0103b2447456a828f0b7220e47368cab128a037426842cd8b0a39b43fc8e9102cd0ae63398033152226945448a93151a1e1c54084a31a66192c3268c8f1eda3bb442b86dd0db60acc3d28163027a0fd412d855b11ce251401080b301620a345428cdf20ce140c1e242759aa60ae40138274857320bc41686dd0db6008c15c428f8ce621045524155915207746588d6102aa38ea03ec31d1faa0b42019c67300fa0cd401983690db20ef41ce83d708620b7c14783831066160c2c2858707aa180c4b78397070a1014454831713063e4471082cd0f461e8439e8f4905950b3630191031036048c1b0428f8ce60da436c83df07fe0b342c5858909362d9410483eb094e0844147864b0305129e32685ba893719cc1ef82cd0b12364c3c987911a5e154216fc6d9077a20c441c428f8b1614d42dd41ef87e2215a03ec03300fa2afc3b882df0ce61fd44d88a83158e2b0455481331576005c54b814b1d62354c81a849b03ae246414784a70b06358c7c786f3015e11f40f78924894f20cc66b832108f9126e0be8df507e6360c301852f10b2213c49d447d80c204f44ab83cf0aee126426284ee8267052c7588d53099604742c78591182e20c4220872704f217140998def117a0e2402544418d0a21cc0d88da485bf) (ReplayFast.packedGroup 6 0x2e00185fd0fea2e9c2d58a750016050a001c7f5174e03a436c800314de04cc5354003974e03a481a86d91d6222a43fa80170b56083c67b8785053207cc54c830d15563b9400185ad055d000e1078d531bea04f40b18c8d123a13fc00182d2853333dc3c288a90fea2e9c00b824308ee16b41868299055f23b44278e210c6a208c30482e085331b64125c1331529090e36c858d10660c8412540e98fea354c00b85ab14ea2a7c10790371dfa002c23b85ad11da38845588ee519ba0abc0b181830f0a2474471827b0576206c1828d57015e397c074400b8486002a0a1c5ad114103ae49b8bee818319cc0298a93004e2a2c53389ef206a39d406080330bfa165c6b98e2114ce269401385ab11520c3471d8a8116fe32c452780eb02fa360c8bb8074818319cc0138a8b152632b473a8033150a299c758814b0fea38ec54084cb011a11042d6806582020f14527405f90620c9465584f504420b946f5894f08661404240400d8db2311c3b9800c80a719cc0138af30db22c0453d8a91006643ac0a58eb100be2be402986bd174221bc0da805a80bf19cc5488a7b15e625245cc852b0fea017c55284950f0a273433280650b2e17f47ea8d731c420aec2988fc50b390196339883115e61b647588a7b139a2b543188ab70bce0a6202fc673139a017c76185fe804f221c013405f87d226ea013c6730066017c013806516022bb43c3801710ae2a9c1f980c1206e050a060c6731602005c5538fe713a234cc31f8787027a03040a1c84114f903064e8820f1a0a3f2424a882f0b4e355c8ec83c880cb03040a1806500be005c1a240c18ce60304376814304b6019401387f500be00cc2d587871a6606ec7f3885706860fcc3cb873b0a363cd440187bf0f921f1c17d82a91426246c28b851504f2169c0d180af002a10b465d426d8f2e215a0a1c67300ca00cc0608477004e1fd402f85ab0b5a1bb40a185170fde0e8400286110a6e00543bd878321320a8452541438ce61bb47f387f50c2a050c4de8a9d11da0cdc29b80b30f0a215442b87970a3609b20a1c6730dda3f9c3fa86150f0e34cc75a88570f2e146c29290370ff629a43df8143066e09b650987bd0a2a10e415f4065804e0304019826d00ca19cc2d6847715aa1fb4301889880cb175c2d68477049e06f4032867707421da467c8df280cb19cc37687f510de21cc1dd87bf0836182c03290510ed906f63898f490eda1a7430084df037a14da162c673156d09b63398033018216b40138aeb0fea273423b805f0b5629ec4a4912911da02cc3c290eb1a0a38e4162882d105e1fb43058d5717ea298c55b818901b2128413688e0858b19cc53d8aeb006643ac682882f092a0b146ab434590822a72060c0c1004e0d1402f80170b7a0c0c132834190822a62060c345004e1fd402f803306360fdc01387f506360d1421a805f1fce37d401986ed06822b340f980c08683163433d8959068110d63c6864710a90fde7f38df5002e16f42d587871a66089c75a8647027a1bb418181f303b229bc060c48d0bfa03020eccc8d1d6a083c7e48efd1dca20b441785a703b209e21a2c673068a0f3c1328ad487b300dc2a743cf97de304c20d810b0d390d1601387f50b7a017c019831b0c2a19cc376830315aa07cc3f6848d0183315c3768d730a6e0302181c58d0cf62fbc43282db92b2016a161c5631065089e7f38df50b7a1e1c6998eb50c8e075c0b18183123e254c49e85751b5a3cd4401820f060502ce3898226804f009c02f81c70166005c16140b38ce6071c57c4027806602cc02f802705b62b9a1a0ccab17ea2c9216dc67314e62bac4de84770b5616b44548aaf002e2a7416d885510ae0f941f883f30f2e1cec2948ed514b6077463b868b0a3a234a16dc78502850abe42b88551aa61e5a013c033016611dc02f85ad055e22a401386030bfa17c42fa82b18d9631dc36784db0afe076c25c851f0ba90abe3398033016616b423b805f0b562be44e28e1114ee083c6a9903702861e1442a83df08b9050e3e580130a6e18444954027806616ac0a182af10aa354c00b802710ae0d0c1f287970dae146c81b8a690fa6189403a816d16510abe3c287d309bd050e33980271c7629ec4a48ab71dca050c16d8a630ada397c8ec82b1129a341471c83eb09420abc0c142db8b5a0f12158ce5f056203242ff41438ce616b41e2849b14c63394024853a816702cc0a181c715cd050e0598143162e2bea0a1c2db00be02cc6a98df5002e009c0a182c390822a82137c723049b02d4568414380661d4418b88a90286215442b864707ca058c1248341091a17f412686770cfe1a042fa82e518ba0b3c00a424d862e1d4443788730f7e106c78985f305863d1c126826e868322a439180b515321bb43e98625068102d62c6867b16262fd4655895901690b6e3398af9038e02ca02ac055002902ce02f803301662bb416d867314e62b9c57589bd0e46005c42a8a9d0c8e192442b83e507e22abc0eb8163123e23e472280ad159a07cc24683cf14b601242af834505a50f3e45481dd0a3a1c7216dc0330ce62bac376878515ce1f4c00b8a9d0c4a004c5738723208222a455780ad159a17f424680371d4e0052059c67300be00cc2d580b31602274453e820f1bea354c81b81d70306247c49e82db1f9221543838dad05a620bc31f84950092))))) (q (q (q (ReplayFast.packedGroup 6 0x47e21ecc67322390f3633991de879319cc8b943bb8ce645d21b8c673135d0d163398f1a868719cc73a433b8ce6391a184c67321010c16339837085a719cc1e642cb8ce6104a14cc673230909fe339912a84fb19cc509424b8ce62732121c67314c5089e3398ac6842319cc57c42098ce62bca0f4c67315a906be3398418828319cc575400b8f26204a001c65100062a24013800b006619cc5728ae715da138c575886f0cee2e8420d8017153a0504566920d032f11dc08e41418ce62b945738aed09c62e84575886f036a19dc20d8017153a3f9c2cb85fd023a10d46fa85bd164a0b744028730823b16b405f892b0a2e143c150811c8017183400540bf88ee16b41d0400b8006002c05f8acd15da009c57280c1811a2aba05fc67300062bac0138a890066005c54e8053846217f42cb8d731c420aec02940779152065a029c2310bfa165c6b9853101d201dc186400b80062a2401986730b5a2bac00b8a9d000b11dc18f800b0f660012023c5ad115217f402986030d9e1b2c63b81db0afa30bc27081410ba9002e005831f1bb618a41ee829b066e01d428b862f000900367ea8a64801718cc3d088be800719443398027006616ac001800d008e39d45d380c1017e002c57d40bf8db2354c3c38d331bc22fec42b8d5b0412063432e8796801719cc06085ab002e44cc05f84770b5a002c3018185928e0e8415084270a2e143c08ec337217d002e3398ba70db2477c0058def10620472005cbe5206a354c00540bf8ce61b6475880172266354c5d382431bea0f3405f88ae818319cc2d58ba7002e44cc6a9825b15de2bd43c38d3310ae0634060845d06861cec28d86d71e6a200c3df82a91426246c28b85150b4e10e46ec80ae818319cc5778d330f0e215c0c68af5002e44cc6a98ba704b616f421a830303ae058c567891f05521ff41d680bf83461a046338fb30a61011e0068003004e00cc45483170422011c54980bf08ee16b455c80c115ae005c5538b7111da0c7c3df827c817f011c54982110006003401989d10db2005c55381af14ca02fc56b81f30bfa08c455c8cb703d21bc40c241e994ca07a435541858db21fd40c1818519ae20cc190827b08fa126426284fd090106164188226817f1b6412d858d19ae2e147e08c0f0e95011e1088003062e22a43fa800d004e00cc5d380bf08ee16b40608047002e0a6436c824b1531011e36c81891d62052c18b88a90fea2a0454284cb16e2305c22087bf046e22bc2e2817d008e360c881857f0afa01d41cc8f4904fe11a205fc6d903123ac418b88a9058606146fa82430e4e07cc0d181a70d023884439841b03620b2c05f8231032f440c1db857f0542065a05fc5fd1b9a22a45288135073202fc06b897709061742165c31711522a641cc80770bbe11ba0c2c2c30db23ac45408a7f011a06bc54281f3149e08c40c282cb0e4d06263c9885705661c0a0c2c5fd0c9221641f28189030a0a347b1813485970c5c45481a31c4201dc1db42c3855e0afe1f784ce855f05c436c8eb1206a1c9c25b809a8423000c18b88a9001a009c0198a8b002e084454f84770b5a0a66476831f1c4209f631a80051cb21824287875e842300340138af51516000c0198017153e06bc52e8df51aa627043fa8ab1015a2b3c0f985fd0462084413e88550c8e04f42d381e923b109f63c886fb027a47642d34211802e2a7c4e08cb70422060a118c5fd1b0619ac0ed83fd051a2062108c1af1382084441982278ac6082468a4211938209ec77281e9840608d20d7c8a9035d07662fe832f06620f620d7c3cb10d2376a060c5970b5a180c4938052817f17f42a780371a1a3a02029c5fd0a95003633980271522000c019867315e62c0402985fd001a2be435e8c1d00bb276c437400d8ce617f455b81430ce61fd457986d91d62052c02e8b630e0a3b943c2852b001a068c34081af01d221cc13e8271083e13e4552400d8ce6273411082ad12fa09ec006405d8ce61fd457986d9139a080c10481af043a0ab406088f50ac601742508d5b106639ec05f85210e0106be339831711521a044398193073208d420d87a105950306339821104122bcc36c89cd04420ab44be85630f3220cc390827a80a719cc57986d91602052c4e68ad500a62be435e8c1d174221bc0da88ca80a719cc56a8af30db23ac40a5825b0fea306455b844104420ab44be890b113a07a4104894d0e0a14ac006d0750f31000e0608053004e00cc0018af514fa083c5fd8afb19ee1e1400b8aa7174e16ac0d7800d15ae07cc2fe830d1ae603a20d7c4770b5a23b4099c30d01d100361078bfb0db2258481b8d530b1a37d4419813d001a25fc5bd87d0800719cc01985ab004e014c0608ba7000604cc5f28a77041e2e6424a8017226606bc8ef81f30bfa07642d68603128e41441d082a1084e143c85f41d98ce600cc2fe8be514ee083c5cc84950db23f243c280172266354c5d38df5115e068c3408c67046214c41848b92835f083c81a8be51aa62e9c2d58cdd001504ce6a98aef14ea1e1c699820f206e0f7c22e813d0b7a07641134003804e000c019400b8db204cc0d7811c8007354c5d385ab1152000c00586d91d6240d414c830d01d21e146c1885516c6215c0be845d04120cec1618182853317f46a981a303aa1a5c39386cf1bea16b2074c8a91c422084411857d05c1) (q (ReplayFast.packedGroup 6 0x1efc33b86e30d5215f435c41e382ba18fc002820f0dee1fd40f189a515262a2c53f8a8110aa21643c283ed07de1d644548e210d4614ac293808d0bd22a0c5428a6720823b543718a4f0d5a3ab20f1c15d000a005c454863f041e1fd4155866b20822164615831507ca38840f1910308da15f47a441a787361a620aec00502ba069c5498a8b07532a040468a84834f069c1a88377841207a404682c486a3005c0d2ca9f1532023454a415d800a083c37b87f5115206944d287ad14fe2a040ae8a83063f1a8c497905305b30fb41f78758834f03c47b341a5800a083c0d3824b1ada0b1416c82270b0e24041ed87571c762304658824301c63a94024855f093e069417342d9915205720d3c0050fea069c00b82ab93520ae454b41a79152083c0aec5970bfa172c5968909096a146400a86e70f3a33ea002c20f000a057410e81a7055610a419783ae855722a43a487df0556076c16c41a79152069c3a486e503ba0aac18f85af0b4a1a9218fc1730c220d6c17b881103f90aae45487490fbe0aac16ccc2b1042208c2bf8ed8855722a42f083fd0d1619c2149c8a9021e376c1e5421d88ee229a0d3c7490dca14bc60f8621034e23b42f087d30f3a1ed20d3c7490dca195c1f1415d800a083c0a2c74905b21e74221814482b72f9c1d44005800a083c02ac6e70f3a0c7c3f1843900aa34ec710859911da16bc072c62d0d490016002804782ba3d9a002c00500c900f64548757062e260c1ed4005800a0394107803d0f5a082411382c503d20f646b684191efe3b7c67a90450d0a35b41258ceb02b60b944608ec302c500f610787f5007a26945418a8b14fe2a1448a8a8120d233ac62584cb1e4632ac46a821d05ca08840b38be711ea255c1f680b90aee215c27782ab092e22541e3403d8fea005c1588c3b0dce1e7487a8d95153e2a5454c8047208a235434284cb0eae042c5f384ab07360ea40ee9143007a035c417834b1f9e16e2072c005041e03943d681a7008d097629786030c760e8405585170bf604946af8122834f1e7437388a90a5e0a4c41d863f0d4a03dc42c831510360f940f187d70d3d039610785d7000a03941048227058a35b4675815b1c76230412e87371962069c203824282b71e744548757062e3fec1ed87bf03aa21c420d815a81cb083c45486f70fea011c3ab8e3b0562005c51b8c3b152a0a4c31f86a510aa0a9c3ac80e519622942149c7570f3a1b9c29786030c760e8431a912d0e3e27dc3be87d9101a3f42023c79d0dce1a842e64005800a011c032c2d1106e005c1ce4047841e001402385ad0fea01941258f670f5a082416281e91ada10641a888c11c763b0c1e28243009215746508d5109ee1a0c29187f70aed03c600b8aa680cb011c2d6820f0fea0ddc71d829301e22a4c5458a7f150a2a045338ceb1e46132c220806481e3005c0788aa6852738ec45484510b5a11dc4768015061e098c1e28425065e22a461582930afe12d41788bb70ba50a4e6ed80750526123a228c5ad08ee15f43048ce7074230ac283856681e322a42d684770fea00143ce863b0956182c63b84510b9e18446af80f08957005c54f8a95153229a45288f230996110402488b686ef083c1a8c757021e16b423b86e707b60d441bb43dd91521a2c7a4846e87b71e7407442ed85b227dc76842b98c86161c64a800885630ae4113429d8c862c740044055863e34ec3be877b0f6a206c150851507fa0152116c79d0dce21bc4398c6708361efc31280e1045a0a74727833707fa0f7213ec7570f3a09f4336833684fb1d5c3ce8bb90cde0412118c32f0df1083e306801283df189417641d9884a0774434839b108d05960ec84250936135c4c540538066014c0234143862e0e647a48d0920d60dfc2348983024e41b202bc4251a31004e001801307aa003c1ce803304620b2c0a181c1106e0cd41f3878710821014107885707ca1bb41ff8425065e2ca41ed829b00f2015c232839703de146c13e807502ca14da0f7c78710ae0fcc2c681ef027a0ac44198be30b4d0ac63c3882f0e05070637684770b5a23b431d81c10029050e0018837066a0e7400780130462050c1f341bd88ee16b431d8f49037a11143b6869d1bfe1802118c003056208c439187f5016a0f52002c5ad0009129e00b88368563000c1b483d5046219ec15840a19152410418a83fb01410ac600183d50b1a0ac2250c36907aa0e7e2c6867b056332641eb4231800620dc1ce80330b5a00143b04053915200cc2fe85ad0c06152c15884d4802700cc001839d066a20dc1ff839f03de004c165848d046210e4132840510ae0f946e3885500a617f43238649027a3f242d380af06361682118c3e7073a20dc0a1d03305a1014e2fe814280270e7c01985fd00060e7445484a105a208c402986ed0fa6004a029c05309433e6c41b439f806617f4001839d066a20dc3c2878707ce22a41cf86ed0fa6005c1688013802603843128037076e2ca4820845b0d9d0e7e0198003073a0cd441b878707ce005c029c05305a10706150839f0a2e070224dc32f1b1e0cc47e344998ce61b02241c6730ad911f6339863688bb19cc32c40f58ce603d222bc673226511163399098886719cc3f644198ce618c2010c6730041104e33986bc81a319cc06843f78ce61582035c67300d50fa63398d8486eb19cc1ba43df8ce6) (ReplayFast.packedGroup 6 0xae4097c3b103ba20543d48e670d4a0ff43ba412d800a2a3400b8aef022b2acc5508fd5084a0b045688677011a065a07dc685083e21ca074c1d70306241c10a91d907d502f600b8aa08173190c59a827480fb21e42da8eef08f213fa03bc4cb1145014e3738425065e362c14d803d0f4e18cc25a850f0a7a151201ec8d70e89001601e8005038e04540298063a08e19841ce4053800a00f40e388a9070601f40ee80331ac2182c4348e3b02a6074c07d87df002a01d42be83150dc61b540318698807b183401e839d000a014c1cb8385080a00141c188a9062e260c1ce88371c42005c168842502de1e8403b405380a600f41ea8005070602e405e8e3b01d20ef41ce83ff106e1fd400b829d00aa0b42074c8a903ba3584305886903a6054c00a80fb0afa475461584bc8173077405e8005070600cc3058e3b061a074c0a9879b01d100f600283830172224c01e8005070602e44548893062e260c0298147150a293c54987ad151626940198a89195a06240a5915f025a19ec34284770b5a1c9c0be8d830c7603a411a8271028504b600287f51502132c220812f1b4902e6094814715261eb40298a851516269400287f5017a04540968195122a2a0c0048f2320d201546558a7f19d60b94478819b1502132c46c905b0b8a058c30b80b904be0fb419291c90785066e0a38a8b00a635fa0cac8a902522a040ca810e825b22a40298147150a2a4c019812d032b19dc33d85ad18ed04b60a38a8b02522a4c029812d1509051e00283890dea02f452e80050dea0e0c01e814682df10941394147800a0e2437a80bd14b61b641c48243070622a437a83171306117445684250f0a388403b40bd91520c5c6e683cb03ba3d2405e857d0eae00cc30591d50daa018c881412d9502043e220824480a7014c1ce8005070605541cb8385080a00f4002838302aa0e741cb8385080a20dc002838302aa00cc0b280170509014e002838302aa224c0878a8b007a2a4c3d689a5000a0e0c0aa88930066014c544816505860a12087c005070622a40aa8893062e260c3fa8389048626740b78757021e051c096895f00a240447068037002a01d4004857d0bc2339a096c757025a14c20b7c00507060554449803302ca11720aec89b0de9051e123870a800b183400240ed89960402050cbef03d101f60e388a903ba0e6c6b0807d012e10bc08c898308d6450c18a819b022e06ba03ec7490dca1f7c00a873f235e15f412a84d91042371461580ed22850016002820f038e0bb2023c1251b5205ba01dccf507ad001600280a100760f54007839f06d100ee050839d106e00ec002820f008e0ef403e811ba00a0e5a03ec3bd0b0e01f441986d70f3a0f4c11984290235011e107803b03ee011a070c20b069d011e2fe8597008d028601d8005041e028454980e115ae16347b38af515722dec46a8c99021619f40a38ac90c86330c33180d703ba0a4c1cd9142828f2bd456b8ab909961fd40ca827d14ca29f4080c101009208f416b873081c302845498f6700760014070842903ee046c564900514c90386050820f000a00ec5498f6701c22b243218587192a0032070c1e3028d028601d800501422a2c1d487ad134a0ee4540815d085207dc08d80e082bb1eb454089a5077205740d380e19506293c2c39053125e1a8c064cc6b0b25028601d80050fea03241bb825101420724070808d135a0a7455440e1936a0ae455d40a1841e10a431581d511521b9c3ce822d0142038464d41c993822b0414e8ace832b22a40ec40c98076001410786f704a2068c31584290d2e07dc08d80c90486092c16288c1044e038c2c38c951d4a191424b88b104c6101a064c20f0c56075445486f70fea37d401282b90dce1e7406480e119a503265548a6d14aa216442a83f101921d62070c57f102203843a2411b8d2e07544548605023634b436781c90afe065423e41f78d2e075445485fd03ee1b3c7b28b2e84c70734158827b11f5011e394804684a300ec10786e71c4209443ce877b01c214243a242519c4222a400a8439061e098c6158076834f22a430281dd04660c3c28e8b9d07ca346c4f3415d8bae22a410781f30bfa1ca40a3866b208230ac18a815d1ad21ac436191030cd215ac354415d9152077434c851d08da005401b844e828f175c0f985fd0e5222a44848b2d1e0e005421c833709c20c3c0a382630a3e0942023c5fd11521b9c3ce828d07b6078c71083d30d96207c1db403b80ca011c0ae8005041e1bdc3fa803b134a1eb453f81a71506190c54086a305b3215416c88588557190c6258bef1e46166c42c41a795162a040468a8503e617f46b9403b82ba075445481a3012e001410786f7034e0c741558017049608241138587058a023476e81e90dae1b8434b89010f3a0ac4121860502361b3c2fc8499015600ec27042b181c63a946858349093e0acc0b181d711f2241c0e6840704290aae00b8209058a02340f4843303e635ca0d3c7f51ada0aac6b681d51152025c10781a50d2e165c2fe86cf0c7e19ac820885918560c541f281a718ba1ae42fc415d82ba01920f1c66b1856410445486e71c421b8c2be917b00290576002820f02ba078c7b387ad04120b1404681e90c7e0ebc1588587192a16dc12180d71d750ebe4548d6d0b2e17f4335904118560f6c3ab8e3b1182207443888731962))) (q (q (ReplayFast.packedGroup 6 0x1e297860312de1172000c04f000a0004003865115162a4c78f8ba110de06d405c80f70765051e3c7876b0ff903de2de843517420ee40018fd50462016c5278a83047e1eec2c38643209e1e3c63585b501b60ba205cc0071516013c3288a931742001478f886f036a000400180b90d0601fe373841b07720cbc0ad805b0f761e1403f40b99742106c0018a8500a70cbc0a386a50b5e067c3164007800e014c041c65115e9014e02980b9000e2b3c33d886f000e013c05c805300020ee43e387c910d62b3c2c68005114a32ac02d4053800e210c00081eb01722b3c1dc8003009e0014197842500a621bc7fa88710d0a016c16a82cf0ffa1e14373807f8fc646fc00a850f02e61d12029c7bf1bb201fc37385991b16066c14d86a4800f02e4000804f00a6000c37b83b901ee37d421a8fe70ca22b5c4e88163027a060c49888e7191a001c53e816f0ee63f741f582910106108c0ac867905ca0bfc11e82e282b327445d68b7b05ca0bfc12040838b1a020c33e81591f2d001e6fa8fe7086a000c32889d103ae241c0c181630b1a1bdc12d816f0ee609ec4338007042a0d2c0588cd082df1ccc33e8bad157103de6fa84351fce1f045d0920d0b7a21bc0da89b502c604f40eb818312620b944778c8d120e1eec11f82dd01ee158c3968215105e1b7c1a3834b09fe05fa029c1eb02de274405c8ad7032e29f40278fe70002000c37b832f084a014c5648875146e407c08a813d00c2060c4a081a31fba1dcc13d83eb0aa22cd48f983490952214c67a905b036600ba0d1c7bf0e66376403f86e70346362c00a829b0e7905be0cb804f017200040018ba10f820ee437b816f035e071c0e4cc151369071e3e0886f036a071c51b8def157620bc1908f230ee623920e3c7c110de06d47f3811f022a058c55d878d1e461eec02d411f8f8221bc0da8931017a108416e919f023d06be7f38a6d134229bc51b901f0ee606ba0cbc1eb009e000c00080b9030a274456b825b1fce1bdc197842500a62b2480f81970ee641a40d7c1d70306241c13d90610dc2154410a834a832f07ac3df8dd900fe04bc2cc819b0c7e198a029c42503d62b5c23b8ab9023a014c26586770f7e3fc20c2cba10f8221bc0da825b1fce0ee437b816f160e241408a891d1262259c05e82a908421a0c0429069048105be3e0886f0cee106c0cb412d88562da205cc0010006013c7ea80b914ba04b48028231158104b67ea8a5d0ca22bd44e0812d1582038c0b78a37022a29d447c8e45080e2ac205cc0011faa000c32883b90dee013c7f380b9030a37d421a81a714ca08c48028ac8834f1f045d0895510de1a0402d823f05ba1cb441786df171e04f448880f701d229320c2c0010286000a0a3c6030a5e061208acfe7203e28dc0b140bd836a24c44b387d5084102e67f38fd5084a0cbc00183991316059424d886d08e62c1c2d1901f146e00940c1827b01721fbc0cf87e28003013c00280bd0ca22a2c5498a7f1e3e2e84437841b083a045454286830ee62a042658c471b6e1cc4370810b000208dc765837e822b000c05e804f1516194454986e7000a3c7c43789a514fe02245d0841d083e175c29785c90a8e22243c291bf0a2e321a05ec13b017a013c32880171fce30ec54c8aa71fea1f045d0886f0d0a016c7b782dd0e5a1cc441784cb1bde090205ec04f022a005c7f38c3b153e29a405e8df5086a058c498815301ef1f045d0886f0d021084054823d023e3ba42758730817b000c00286030a5e07ac373883b017a03da08ac115009e04ec21a80171bea051c0a9c651154d051e61d8fe702c6247400b825b00061bdc3e08ba1055221bc20d8801119e262c2a68473047e03a208ac1150277005c54f41158c0614bc0f58003009e001400b8aa71742106c373898b017b145c1d082ef0d4a1784525837313f5013e0028aef151a013c37a80bd00060ee408a8a5f02762b443288afb1e46054c0028ad115de194457d8f23084a0cbc1dc8a8d028e2b0c8788b1d119218fc0ad819b0b32371c6ec82a307fa40f20cdc8ed032b18ec00a415b87720b3c03f805b1a9904ee0028a8d009e1bd405e8003138a04ec56182b9028714bc694413b800a2a3402786f5000608c405e412d8bfa10da08ac005151a013c37a80bd000627140ee8115025a2b0c15c86e70b520ff41fd8e670fc62022096c00515a22a3437a8003025a182c0ee85a90ca21ca445d8afa825b11dc2d6915913fd04560028a8d1faa02f2040c06f0f520202027c005151a2bbc027838914be04545598017154219447ea8afb15a202340974115800a2a34027838914be2bbc01980170ca2045457d404f84b600144e28a8d15de000c37b8017154204b452f8143160e038c15c8a3703d62bec0b78ad121e22c747918c4b193e18fc0ca804f0996056a027c4a9009e250409d88ff1c89065623984cd082a178c33b810b0d92091c15e416f8a5e0e64212897709361ba428887ef09ae18e42494143800a050c3288afa828700140968a5f151a005c577814315a23c8c0a3815381d61f345894147800a2a8457784770b5a23b455984410c7610e400a811d059e19dc02d887282870014546801702ca2a82096c005151a005c55089c5025207741d8812d15f607ac44b842b001211ac2378ac307f60c2c34d8fa4825b001454680171542000c4e2812d160e) (ReplayFast.packedGroup 6 0x4460268001004e000c0888a93150a05660028a8d1fea269400080f114fe03ec0ab813b150504460268001000a044400b80f1154d054e0029125221243d40b34111800a013430a81290002009c00180f11e1a449453489a91fce2a5409d910921ea045451b8cab11d20eb40b388711ede02a416e826b09da13ac2dc85e30162044209dc4770b5a2d1c4ff412f946e0b32078c39b03ba2fb408b85a909f2376c12a85af1b8a16643f7404d80060014078804d134a2a345498a85149e3fd40978bef0cf602247e082da809b00040268139802e2104553404d81e200040138003025e093c226804d0216005c6098340825f000401381138e9a1b94127844d160610ec026801919f2325c7bc861105dd03c600080270193093c8cb844d1d3614da010d06902cd000e002800100060e0c04286f511262a4c7ea807f004229fa042c001013e064c12780330bfa12342cb8d731e9200544bb886d0616136c835854f20da1ebc35d846881071e3c18088570566397a029c78d0ae621542948ed480070004013809f00a601fc0018a4f134a2a4c5338083011210d453f82311506161c82980c9125d020e4d28a4f004e1bdc2eb808515022a0c024807d03523fdc34385c912ce1f2477e823912063eec10b407d92b221bc43987c71eb6055c02d40038002009c03f8053013e175c041800300fa401456489b114da10d455480491fce37d40c181f511d623f4722855f0272036408980b98d0202967ad887280fb26745328a55002e16f42c38643086a21641f983f100c207d44a788f500fa413a001c0830002009c03f8053013e17f424685971ae63d2400a82cf04ae005c7f38df5017203c4012812f00061a04052412f84622a9a052c43502c6165c2fe86e5000621bc43980f30f7e3d6c06b873f00923b9c05285d10e2229a433582ea81e308c454a40b984622942041c001004e01fc029809f002e020c01280b901e228dc08a88f9025a050c534412d81c606ac20340f391f239144378873026a06c41d640f1800a0004013809f00fe02140a191088173050c54a40858c0600142d6882b1dcd020e03f814314a101fe04f902080a70004013809f0dca00145468e1115f629dc7ea8425065e297c0a19005158617f42468597156635cc00a8257070217bc41585f11f2a1742027c001000a163448b40038b7a10d424340018ca202140008005042208243d6804f04860e2400184131ece21bc43881b500a607a49068ff500fd014e0008f67000a084410487ad009e090c1c4841310e221bc0da80850772020c46080030dee014c4aa805b1ede1eec16e823104ce18f415a82271202069a029cf67082621c420d8052810b000404180050ca209fa041c6510002013c121808503d2020c002821104121eb41c4800308263d9c035886f241a3fd40da807f9ece084403f8208810b020c0028001042208243d6804f048604b42098f6710de21c40da812d1ece21c420d83b907320cbc24d816506f631ec2a38227021608dc02d82e70e6202a427582c48107194400087ad009e090c1c48005042208246b68ca104b6000c37b84131ece21bc6758083001b00340f4408390e2106c0da867704b6262c00f85a3058a020c13c808711ee246c4868e4501e23c2c5af408384962eec444855509de468429585ea809f19440418005000208443d6804f0dea000c10484131ece21bc43881b51faa07a433d8ff500fd020e0028001009e0c6413f404f8ca2020c02780050002104c7b3819303d221bc33d812e81070004002821100661eb4001815d03d2013c1d882090ca23d9c90680b8809f000402786511ecd013e0008d6d032607a400282110412096c006c0770589001e1e485d910dd00060038083000e000454586f5071229740c98acf009e003400b8ff5153e0c0c097400d800e000454586f5071229740c98acf0706013c019800d077202e47fa8302801b001c09d8a8a800f001c000804f0ca200141a18a93001a02145428f1f1a3e139c342868300fe21c2042c42507063f5402982311126257c4c5886d0936161c32185a30b6a1254272400d800e19440278a93000229fc0068a8501e6224c0ee808509ce182c328800506861b9c54984770b5a18ec540838f0812383c2a14085950a26940428a8281e72a1412d80771501021679187651a3d01de2208ceb01e50036003804f0ca22a4c4d280890bae001c32880050686013c54986e71e3e00042c088931a3e21c4675841b083e262c2e485170a8e22243c291be800f000437a8389000e01dc042800d0ca22b5c2c68ab911aa03de0858d8e801b04b40064085800201dc00383890dea013c43580f702a60cbc9068df51fce26d455586e717ca1f041dc886f10e22554340805b1ede18f409e8965010a2c1c0f9883a82a7013c00086f50712001c03b886b01ee00141b8867b0a860fa207bc001084a0e0c0028fd5093605944c580d110da135c289895f0dd2168c24985870c8633ba03bc077002e054a03bc00700020e241c3807706a103c68d082a9100101de00b88ce800f00041c486f503d6001c03b8a65025e01dc000804f104a1b643c388ac80ef000400383890dea013c1c1800500ee061401980b988ee16b46f3819a80ef10940f58fd500a60342003c1eb01e2000402787c1000e02e468f86850d06005c4388a9500ee016a05cc0171531)) (q (ReplayFast.packedGroup 6 0x4ca00ec5fd0b2e175c2d6801d1e0d001600083270bfa165c4c4804f066200bc002900c809f0004112821b208205ea019cd330f0e18fc141402f80020e4c2fe85971ae60c9c1988093006e005433380d50a9e15ec26b845f0b6100763018d73221a18d200cc00105e62f7a00bc001064e3e44721808f1e6d0016319859f0e35000e19c80018032221c00c80030002003c00e83d5005e00140318405089a044c5b9869c800b00bc000801d07aa001400c80c90822056c0788017077900be000801900060e7441b803300c600bc2024033806600140018019070600040ee804f082216a408b84f917da376c12a8dc5095e141408286ef2289013e000883700320e74017c8410ec1007600c8003000200bc03f809f003900be000800300320e0c1ce8837006612347a485f7065e1d8200cc65100310076031840480270fec70040038ca2000400788370032004c372801d009e0f5433d8003077a014c43740178002003c41b867b0dca014c0174003803a0004007804f0006000458983d48007004c00c80170f7e000a027c001002e00740098019009e0e72029c7bf0cb5013e41b8231077a190c2c3807f192a0e5a01ec92f077900760098019002e07040278ddb003a1f8c059843901ca19d200ec04f1bb61ea473386a503b605b40d08775003900660028001001e0f9c1b4801907aa4834000839d000a129c16882cb007a013e2d786e70f4e143c3f18806807b376c01e829b00ad00766768e79003a031c023cd35033500660008019000a0b2c1ce801702860ef441b8fd5023500be437800e804f14bc30186a50e361d4a00cc00100320f540008065001e00141f383690f82483443784770cee109408e4019800200141658369001e17f42cb80170e5200bc2cb85fd000a0f9c3e08019004e4102017c00500020f9c1b48597059617f400b8729001e1f04397802790e2106c04040198b2e17f47738b2d1f0a0cdc67683e11a860a6c5f0401780020192001c425107a229a000c003110e0002001c001000a000c3d68f6700320e0c37a8841010a005c0f48033079e06f200cc005000608447b38019118200bc0f48ff50f5a09fc000824b065e009c11383d9009e32ac078824305320c2407188b1058a318c24b8187026d009e0028003003209fc19782111ece00bc0f48ff50002009c3d6804f043900be00080050006006446087ad04fe009c03f832f084a090c1628049005e089c20382e70396042c6d4838104ae21dc01b84db008e3972017c231004d0066000802700063d9c00bc74d0dca027c1279197089a2c0c0f4889f00321efc34e8cf92232446c0858c1310de1a943dc4003800200bc0018a9302721bd2001c02f0006001400b89a5151a2a14029889300ce00cc541901f02b224bc82980890071019e4498005151a2694000806702b629fc044813a80cf224c3058005151a0774000838315121e1c71d831b03a6252c0a88835175e042c1b78d330c7e215c60983e508ca24e40ca4053950a0004029803315061134581869d09823f0a029c001049e210454280530dca1d342268b030492227c34e8cf92232446c08590411826256a029c5ab0002210453f8005151a26945448089042634ca00bc02f0006001400086f510821174064803300a606f42c68bf5002e0c0a029c001002e0d02026c41f013500be002804d022200bc5498afb14ca274453e80531592045451b88f9025a2ae2029c005005e2bec549800315ae04445328fe7009a29f400b8aa713a2000455c80530382131c6fa8fc102c623e417281cd05fe318c72f80d9067e14e40959016805f04440268003000a00bc4d28a8d150a293c5338a8101060124052853b10b2061c0c5855e805f00bc001804d0222037c00286151bea009403384c7086a3f9c0b1832f009e295c5378aab009202e40a9406795a2297c448858d0cf63f045fa82da805f000c026811101be057c0708fe7004a000401386f7017a0f4403380e9005e0fcc8348def19ba216452a833f02b900be01280a514aa16146258167195604f43e489591ede02a4438802f0cee15c416e878504d602cc27681d51f6e333a052cff50092014c052816302a503a60978aa880cf29345358a6d18ca019c64f8c4b146e20bc23d8d0b03ce03a205ec005004a185452b8abb022a038c51b88f901e6391405e813510e206cc1d640e1800a009400080270dee2b4452f8a7721e22b0c64a8c9f01c6312c635863f084a03840b3816300c2256447c89410cee391409a810b1b5204b425484730d9103861f880e082bf044402680010006070406fc025000a1854786912514d2294454a8fe71fea0124052805302a6058c1f980df10b205760c3855e82a70eb417288711ede1a52052c685014904460268001004e1b94001811102a62a4c542867b10de1efc32d815d1505054e0888003000a054c57d89d115ae163400b84351fce37d403081f5129e23d40b28ac90c86413c8298ccf1dde0cf423c84ff0cf2057a0b2c153000a013400b8aa70002009c0adc60b03ba0e6c2d484f90e520954082415382b60014026811103ba000c000839b02ba3f9c0a9832f17da16a46cb83e50fca376a0a9c0051bea185489289a90cf625640a9415d873607740008027000a182c71d815103a6042c0ae85a906f20414394415d800a304c892415b82220004001800504dd) (ReplayFast.packedGroup 6 0x41d28229167e03fc73387fe8043000c002809b1532027c54b8c4b004224bc01c905280432a6404f8a9720d2312c4d48a9f00422a845d0804f02c6047a010c001152e2a648348021054e1a946ca86770aa60d6a04fca99153e3c8c0d2800115322a7c23b85ad152a4654265844114a2027c55087c117420784398409f80022a7c3fa8c07020229a204dc9a900da2a5c040864320a624bc2c382b70eaa00ba042c0010bba0812040c0050a5e1b9c03ecd55000101b600080050b2e17f44c48be100e6202a032c38f10fd018e196808f224d013e3e081468043000c4d483f510ae1bdc3fa8758800f000423b85ad009d0016010814104121b6400281e91ece35b41258007044e0f6402fc8330d4e1b648af83251956340c675877700bd001e01080051ece0ddc0028021028208247b386d91d6235b467581e901f60ab4125806108261dcc00388330d4e05a2018c471000100860008005072200845728aed153a2b344de8031157e0aac2c28f23052a33ac07d816702ae0a9c1f68ae70d4a215c2a9878500c63cac03a8f490c12339a031c6a50a1e151422c84ba806300140108acd15da2b94060800500422b3454e8aed15ca11dc2d68ceb1e4603ec110896300c601940188ae680cb00042d684771a3e19dc027c0bf0a2e143c66c8b32806300042d5839100ca3cac42a88570a360fbc327402180020e4400280210062270457a8acf009e2b04625858517ea05c414a80fb096e055c5f7887315de19dc454855308e20d6a027c04f159e2704033c0890169013e00085ab138205c40308aef1a661e1c42b83e50f2e1f8429491c68063000c01080050db22e9c0c4804f15ae00c443a8ac90d4e20cc7e68295064a04f429a8b8501ce323419180450a0213342404031800200140278ba70db2019c0368afb0f0e2fec018885680db00041c883271cca2b5c454855309d2360c5328fc116f601b4029c98300a501b600084e914ca1fd456b831714fa03b455c40678b5606240308afb1a661e1c6ad826c80c3000423b85ad0c763d241c883271cca360c795800108ee18cc287865f05020d9a027c6d903122e9c010800517ca052c030804f060a0f34878829502cd013e00086d9031240d4161804f072201744548553062e0c3c18a847100ce0a5445780fb14de000436c9035031204f40f6829e80cf0b0c81a86d90312013c3c28eb102962aec53680fb0e4e0b940be83ef122601d442c850f030215140ff84950f7e3f7402f8f5680c300045d382c3206a1b640c4804f0f0a3ac40a58391064e11dc2d691950c76018c03283cd01a203ec39383ef10b2062c0c38135021604341bf8e8900c246fc287809280cb000423b85ad0c760e4402e8f2b061e143c00a8611017d018e20d8f4910e619dc1834061846e408c60b81df09e900860028457153e26a454c8aa70db206240a5915f00c243d40108a9680c300042a98391064e39946c184e914a203ac23b85ad0c763d24795850f0a8a197c24a817706cd00be001905308fe413a00ec001072200ba002c01d000a089c6b68001028208247b38061082602ec4b4887080c300041c8815504861fd410481410db23ac412582c507be0d1464782030f0a08d44608ed500da081c29387db0aed007600080050bae00745728aed153a26f455f8ceb00c22b9c2718089174221bc20d841f03f24522030c00115ca018c5398ceb137a0e443fa81551152154c52d806510aa24bc42b863f0c96193430183ed0da2018455781cb12ae157c2d9801080cb2b94019905312aa161c026864307de0fb42da852b1649018e0008ceb137a0c9c2eb806315ce02245d08d1f0836107c0fc8c7a80c700041938331072222a418b898300ba005442a892f0c7e14bc31d401d800a007454f8af5158227040b8806314ea01945778d330112251480f864d0b02058c52e8ab105be01240d4807c80cb00044e083910fea055452e804500662ac442a8049094610043268640808b161c321904f0d4e036c022406380c61e1c577831700b9018e001825b10aa215c325864d13021e9200ec0010722001436c8ba7031200745648aa700c61e1c57d803302aa161c3218a650d4e20cc192804480bb00042a988a90722260c02e40638db23f3442a8643009d01763c280539c42209a00ecba70db200145f29035003a014c1618581009e00cc1dd830501a20fa402484a316ca415c03682070fb5014e00086d90722115c54b81551682080c5b28a94803b000481a8ba70db20e441938005076a0cc401b801d058601440278033060a0d5c1f48b6504060a2418886a50e364032027c6d90312215442b8f3f07de1e5c24e813d1cc20c8a019c00111520e443c2802f88e2097200ec0010db20e4422b8a971152154c18b89831c4242f454a4005800a05042fe80191ece0824209805d1835006645480010b2e17f44c48d7300323d24216869312123fbc8078667043e403200cc0010aa60e442cb85fd1312452479580730372403c17a8036800b00142cb85fd00322bd4576803315f600042fe85971ae626240174019800200742fe85971ae600145d38989009e022400c802f15dd0066000804d174e022400c85fd058633ac4aa8a7315ce296c13c88a90aa6246c029841b1e9221c434987bf0e4a1b4a029c001229208dc7f08049155d013e00085970bfa262422b802f9b06)))) (q (q (q (ReplayFast.packedGroup 6 0x2c654a8a97240e2a72012c005110e045c0128113000a03c439180c901c100960028887004902465cf81ba804b0004001811301220c6c08b800501e21c8c19383910caa3cdc06b80fd004a03ac21a80b110aa215c32483e506c6080c11782a707ea02240884091822e044c00280f10e46096c0488101110e03260e480c90112046a048c005022e01260008091064e2fa419880930fce01cc284877f13660a945ef8048822f00040028113022e0c6c193802980021bb41c8865500521d0c5df85f702461f9c6ba411784ca0012089c0f1000a1c8c3fa860d0226045c3c2811d125e02b208ec001022e1e8474b8d8301fe081208bc113000a18343fa80f10e46045c0f2811b016a02b455592051599046e5648fd302622b5a056caa9159202b455d4117800a03cc089811580020e441938e650fa622a4274855310c645743718f37054a01d4047850d0efd044e00081130f423a5c6c180050dda0e4445481db1e5632e421788170e2d044e0008005022a044c3e98327072222a42a981550dc6209c8ae811706c61d9c2238bbe822f289c117877f0402455400a41158fa6380a089c1030009044655c8a7d164e2992081c0010b2e264a080ce2b022503c60788005020604043c2885710aa0f9431f8111063600043768327072219542cc82c906d6197c3b481fc8223000407881010f0a215431f885707ca00141d280910086036408841138006215442b818d15422a5454b8a9d203e128c3d2411180020c9c853842f069904360628454820b24fc0004103800214bc4c980048203010400240f380021f4c0488e0281e30014076c0410166360a020c00107220c9c02087130b8503ae1268afa81d311dc073c9930001038e00083910bda33ca060cac901822a5a070ca971c5624ba06cc0010b32086c13b40c98aae2bea020c00107220c9c3898f49091645248a585f7192e095400a859900820714499401788ee005a060c089158502c6715878701122bb2055c0010dca3e9a04ac8a903aa18440164081862616fa02cc059000101de020848a80db000454b8a990c86414c3578cc2809300041c980a6800b19440024035938a00245614021800203f46448f36800b0004002802104123d9c01a8049082608440368ba110de106c193867b072207a405c9149177e08dc3b382030452120a036c06d0093008401a800501923d9c0548376806b00040108f671ada08240028049042202045d0841b0722007c0f480651d2e202c80682c503b600d4648820300ee090c17d8e5e81030124036c04f0009012600080050042020410485530166027c162880b03d20f640364021800a00840248095009e2b24042d05307ca021204ac001009200840648ac90b0e190c57a8005180e29f43fa89d101522b5c55c8ccf1986132c24b8be716f637a482d867d016204040b54049800202540108afb154e2bd47f489d1000a03045648295203e18640b1818312ca012456b80ab099633d482d81b30dce019439986891d2e12946bb838f05f902ae0108005012a03045648afb154e0a544e88fe9203e060c024893d00ca000437b8e9710164034102822301ae3c9c8f98473095101260008ac907220c9c4e88af50b022ae45328bf3015629f45a088850092080c2398269164e08ec06d83ea815700041c8858117e6180c193822911160cc4375900d0ece031443b85af01560bda060c0010182038204ac0010042001457a8081013e154c0598ad710ea2ae4405806d8b5e176c1ad402181b202540368021000a013c0e4808915de2b441558ac2817b12d437387a7017901962d7807100c903660008095004200141c880d901c610342f08035040a2fcc793859901cb145c32f40e38002001404a80e1901616bc032c6e700ca143c06f8e67237d037e04b860906a60bda06cc0010b5603bc23b85ad0182202c28d84b50ba635bc01280bd0f0a215442b83ed0f2d02f600089cb121e1c7a04ac06d0042001405e80c9000222a419383910aa6025406ac00100e201bc0ed840d0339025600080030aa60e4419388a91856202c04a853f06b619dc43788730f7e106c410871522420d8c06b83bf209e04a43598ac1021e2aa204ac001101630ac0e48c070dee3c4428d87f5012a18fc16c40958002154c1c8835b0a8a14342b28f490c260254020915081930014063c00111520c9c1c885531cca30ac40584b50cce0d5478885d30a8a35bc04785050e3e3d241af846b08d207541704063800212d4259871500c5030600085ad08ee076c20680ff0342174c1958978817b000403680051152154c04080b31856202c2d7835b0cee1824308886f1e9200543df830f05ea0bc417c40b3800222a41c8807103b61784795868b1e910206000855307220c9c23b8e650b5a30ac40584b51e22151444085d280db0014010806d010202cc05c86f7004a0224559831f158502e60c99020816701b400280a98002301c1c8855302aa2fcc0a78b410b462214092879d07b6388438a910309ca0b8200fc0010a5e0e442c08bf3003e10346bb82c6803f000400f880a814b145c081409f8002301c30183910b02154c0a78b4117e6221411586a519ce202c6ff850b05ed007e733801e81370004405806580e61b9c733850f2035007e00080730a5e1b9c2878cfb2036167c00f8f1118e20e82027c001064e0e4473280650073) (ReplayFast.packedGroup 6 0xd5c22b804f00a212143a78ba70bfa0f3428d80d100ce2bd45768ab915f601645b88fe90f8a1f0c15f8fc1090d019e0008007064e024c333800506ae115c0278051090a1d3c5d385fd079a0fa4000800507060f0402c808d00cd016600083270126199c28780bf0d6a044435b8e80809f0004001832704b604a405c80a3071a0f341828929182a016402780758412104c20c83c880b32bd45768ab90e122bea027ce6d01f6021c0ab8ceb15dd00ce027800780020c9c0198005070622a42a9809701d6001c37287490156035403a8c2b0f2a20841ad87dd022e1f7a003c0eb006600141c1809700b2001c029811f039203b405680b1071605c40228a6c800f03ac01980050706025c0948113015a000411383df000a0e0c04b81e90226079419385c30fba026402c8e3b0aa6001c2dc8ccf01ae18fc1ad8313197e3cda07ccb73000d03c64b98872815b00cc39187f50392002405640eb800200cc0028383012e016419380c71cca02d66c18114812f00041938155003202d406d80970fba137434986bf197e168c06180fc80b300041938751049e430418b840f1f0e01646cd88f281b700041938974816b1d4418b843c80a723041c58242806700141c1803300a6090c1c580b51181032e7108d83104d02d60008c0704120b1405a8227062e22a44c18553028222a471088270f0a364a05ac001062e22a44c18553064e024c71087ce80bb000419380930cce16541e08019062e22a44c183dd0d6e0174665875d002901760938c971ef23f5c06582f680a700cc104800507060b147b380b9022602340f4403380ba03ac01987f5000a014c04f80b503ca022c1c58a6f0cf6231205ac05301d600cc002809f00ba1fd4063811f01e202d456740538002154c193805d01d600cc45487f5000a0e0c09484e903ba358406d81fb01aa30ac405807301162bd456b8ab9159203e429f87951e220a94029880f020d014e00085531152014a07ccb370da1036e3fa811b0117022c5608abb155219ec0874061800213a4187831502221a9407c90df06b5017600080eb006600141c185530166044c04f8061005a0174615880b220616bc3df8bd506b50176000855311520c3402e80da80c300141c18113018e018408fca730716296a016c001022602cc19388a9061e0c5408886a500ea00b404a845b002a141c75482f6822700042a988a903ba358408886d10b5e1a9474b831502c1044630488d281e306945d382c281d7000460383170066001402e80f115ea2b5c57680eb00022bd46038aed0aa60c9c1c18e6515722dc418b87ea81e3000418b805d0aa622a442b83e5176a22cc20d88710f7e1c92075cab91b262b2206dc85707ca03c2019c00101b622a40028553003202e404f803301520c34075878500ba208418787d70041027e53e838b14c900ce0008019013e00cc18686030166154c45480050706215442b863f07ca1b44078830f062a114c01080752292141c06f825881e320a4652846881b7000460383170032017406d8af515da3f4c79f40db8002006418b8c0700ba036c075cba710aa24bc3248a97157e0abc56040db80020c9c1988021062e017429788550c7e18ea012c171115d00860008fc70915001e00084e903ba089c0a480d706e9001600388870009001e0038025000a036c0008f67004207a433d897110e5008600084171ece0084859841b10e21efc36640db80020c9c00380050722010463a80e2804300041c88327177e4524199810b046e0fdc6538482800f00947b38d6d000e0844162894501b616f402682e50282092c002802903d219ec5f781ad0042089a014c001064e00a4132831a81b7001401282c5028203a4113801180020c9c1c880410f0a3bb46538f6c800f00140a280251ece00140038227011e0b141ef8587231e0dd435187f50e46004405c80b503d100461ef82c502821fd4125824300a2036c4c688c1116a0042047c00111520e4423880ea800f00947b38005004221cc33b800717de00640f440218002106c193876d072245245df82550216008450180d707ed0096002888701e2023c088878510aa044c012811080f7105c000402580021e140478005004a1b941938391082e150461986a510ae0f9403d8bf301cf1664073411181e2001404780ef008101ee0008391064e0d8c111859904561b942e1811110f601ec38a8507228903be04280c88107000c54a8a690106401a047c08f004a000419387f2811f0004012800501e21244372800101de047425984b5065a023c8208e412221023e00084b51d2e081400084b51d2e12cc19680ff0b8e023c03a8223227a0d8c2318461195d04760008f110e321c7c1aa8c792082174c2e5808f0fe20d741af850d023903be0778000823b1b1c25640f1804a0514002407780020e4403b842f08d503ae07580f0822f0714245407780021d2437287191d2e320425882970fba01dc3ef41138c860322040c00107220c9c32a8599177e452c64b86350c220202088c00107220c9c32a8599036e170c666873881fb00041c8832706fa2efc2fd842f1cb903e600088a9074e05840ee830f062a1a2c2358015038618440a4835b01f2283a078c001064e0e442a9835b0c22182462c40eb8002180c454852f064e0e442a986d103aa1f7c07585f71e56141c2b740eba166212a064c9b10181)) (q (ReplayFast.packedGroup 6 0xc19483f9074e00147708779233a0d9403891ed000e07ac00d8bc1085605e445581d100f2119a003c001074e000c19483f9000a0d948ce8ee100e60d8c01f877923da00247b3800703ba002a003c00100123d9c0018005074e3b8419483f906ca1de48f684b10f6228fc00381dd115211ac28e842904660dda004c001074e000c19483f9000a0d9406b919d1dc201cc1b1803f0ef247b48158009000e07748278ac900170004038800307f20ca41b18e671ee6231c84787bf1c2a119a004c001000a0e9c0018ee106520fe41b2877923da12c406b902b02521fd43d88a3f000e0774454857f0a3a11ac4c384290a0a08cc2a2808b0c7e2b5c6618ac8800f0004002800307f20ca48ce83a71dc20d943bc807306c600fc2cc883a800b0004002860f00050016000800307f2007c000800320562c1c00582c5000a0e9c1fc83b9000e0dd406b836b04060a3c1a240079ece0b140a0800706ae0824209800916e20b4a005c00100060fe4005801f8856225c066400b80020014001902b160e04a400580350c86161c00183b91a6616d44de8aaf093e00bc3c7892e80170004002800320562c1c12d800706ae008c00483cd20d200cc07b905a801300041d383f906521814301802700de004c14d822506220eac21483e1051204fc6e4400780020fe40218850800b000400183a707f2001400d80071ece38ec0ee88a902c214742358429046607a407c8060800f0004001800500361fd481583a707f204a471d81dd1152058428e846b083610a411981c900c2046c0048bef157500160008003074e0fe437f40038ca2000400380050706000c01b800b004a027c0228bf30096017c00f805303920224073405f8002009401b801f000a000c025838300162fcc003804500a6027c0e4808900ca00042cc880b1d2e178410280e51e4d012e0028a51071629a200fc00b000a000c012803700a6001c077801e804b00040058037000600141c18327004a01c40258f67044e01d42e18d9703ba01fc02f81e900da19ec4398b5d19bd01d6003804b1ece002c01280b903d203d433d806480970004005802500e20c9c01b8003000e00141c1804b0b86365c0ee805f01de01b62d786090a0e0bda02fd10d1bfe450a025c00b004a00dc003804b15920214032404b8002002c012803701720c9c00380050706012c0e48065011201b2025c00b004a00dc0948007138a2b0c0048064804b0004193880b00de21ea005c001006e000c00380050706002c04f8053023e012c19380250052218c2cc80451a6618fc31d80c30915011652f838b14ed009600380e1019224bc0b88b770f0e0114004400b800200141c18003004a06dc0038037064e170c0058f6715da2b2457d8787125e0162005c001004a00141c183270b86151c05c8003036e1c8c0948007006e002c1258d6d0282089c10881e9128a03ec02c867b01e2134a02cc0410a2a0144222833b01be1cf2005c001004a00141c183270b86151c05c8129000e00dc0e4805901c20304005800880b300040038003004a00141c183270636195407340518fce14544fd400b857e2514026815705ca2afc005800c804b00dc0018007000a115c01280b9079900961828c150b0a00947b38af514fa2bb457d82950e122fec36c89ef0f0e09845c287f9100500962c280250282017c1044025852a009201bc0010006001c0028383064e399401b880b096a01442448e670239014600380bc806f000c002803700a6027c0038383023e012c391804f01d209343c38d330122215c32486470112020c528404f891a036a025c053226a0e2c0904037800600141c18e3b002300040ee809c801b05c442a82bf0c8e058a001c001001a001c20b90a7083600dc0018f670282089c162802901420042001c001006e003420b8003049e014443e8be9214e00141c18265014e4024025811b0a2a216a025c001000600141c1800d000e00dc20b8265014e429c2178327218a3de4057824f019e072412d81010216106c5f488730cee012c0448066809707245598ae7158643c4568817108021a9c14a89f30eb5000e0008003006e00345f48547214e106c127841704b6001c002812901720e541c68921124624a4461804b00b235b40278f6680b3001c0e48101009e2b5c5768ac915722bec834840108e9013e43887bf0e8e1304027894504f203ec5558acd1e3a2aea027cab315ce3c745614037800200345f4848d009100ce0018aef15ca407c25187870419008e1f48ab8801b096c0038037004608246b68f67001a0842011c0010066008c6bb8e97000e03bc0324037800200cc0118d7708163a5c206888b04520c9c0028383076a0cc489189e31fd61d9c13b803700421c3c4bb836110ee112c224856b020e1b42019c0330047096c003800508ae013c02c8305174e01d41e68585004608247b3814100bf1b6402f402380061614834802515ea2bb457d8bfb0db2008c0c486a70a6500965d38e6d01f6055c577802515cd01d60008305064e096c19880370042151c1ab8051090a168c03a82091ece0504162841301ea0d140358ceb017606d41454075860a12fc5d383e900ce190c2c38089167a2b9a033c0010c7614542f085af021a0bba02cc001000a001c22b804f064e024c333835700a212143a785fd00ea000400383270126199c00283830782) (ReplayFast.packedGroup 5 0x8c1de802b06d1006600c80a90047031c00c4017802e015400c4017802e00643ce86e708ee3e4406184b30a2e02ac80d401d877a161c32180228033007400c8026805719ec01d40278016000c1de85870c860cd4011c003077a2cf41eb40198006007400780190941007600a80178066044c05b80b3115200c46c1801d012a00b40654015806602c402e80168027000c1ff400b800620da003c027011630ac0424005806a166412a80708007001c00280690006007c6fc8cf100e20a8c1298091002a006c3868ced03220282002c005000e000c01b800a800b001c0028003003e08c40098bb90f4e168c6ed805300e20db46e34013805e1b9c03e81990041002e001802f003600140498033084a2ca40f88c9706fd001e0058013000e002c001801b1082008a000c6ed005e007c04e80010336067c35280510871001e01580070282082436c8f6700060ee407a841300d61cac0da85550296016a015c00b1152000c00d8023084a02f2005c00b0ca2001c023806f00063d9c053802b003e02bc03c8667017d029e219867b01e9011e001802b003611dc2d6804711da02bc0ba87ef005e0052037c06f0056000a033c62500ce02ec0138d8280af063c42f4047803e011a011c00500062ca402b8033018a289c011409d80360372034c003003600140198cfe8017000c00f90890dda00144b582a304aa218c44780690016123a044c6ed003e02bc4b540738066025a033c625019a0aec21c80bb004e07ba009c003000a007c00d8089085603140098dc70175001e00180070057006c02b8a270125001e001802f000a01cc5838007003e00ac06c819b02221a940338439002500ae321802b10a900be21382a1014d00ae2c3864300060ee442c85b5056e00ac295802e80e7000c057809d018201cc05d406f800601bc057809d018202ea000c8510001033642e8000819335dc00040c390920002060c109000102fe3a78000817b22cc00040bb837e000205bc553000102c62748000815f1eac00040ad8ef20002055cc790001029e45580008147081400040a18656000204fc7e9000102760a6800081271f840004091816e0002046c2190001022e6b7800081132f04000408790fe0002042c9cb0001020e3b7800080ff10fc00040798126000203acbe9000101ce0e7800080e33ea4000406f8ab20002036cc7500010186806800080bf3a5c000405397e60002025c7670001011620180008087341c000403f9cca000201bcdc3000100d6679800080670e44000402781fe0002012c3270001008e1b58000803f0ca4000401b87f20002005c359000100261148000800f0e9400040058002))) (q (q (ReplayFast.packedGroup 4 0x481c1de4021801220d4871400180120004006c0030016005419a8787001a0ef44978007000600341de833507ae007418d802107aa359431f800700121bb4012803300b23d242e1808080430414004400d802a000c013800f00420f547fa800307aa003c5f780150006002c00982d1001e0cd43c3800d0991009e07480088043040c004401d801201ec001800b0042009c01e80090112000c0058027066a0074004800700520122013c02700020022013c00700121bb402c807480430054005800900061e143c3807f066900263288008802f048c01085a309c900260038003002a00cc00482cb001e0da400b838f0032009c90683d4804f001c00180150016004c1b483bd071e010c2d18d2905a22554011c04d02ad00660198025007e021a00bc003001600e40648287077900260038003002a0b2c004838f011a003c1b48033008616643528d1f0cee0e8c31a83a1014a026a004c00700060b2c004803700ca018200ac00700060f9a003c0191152005c00a8749000e009401980b701060354615869103aa01da00cc073002d0056001800b000e10c41de8b81000e023c00b4007802e00543a480070c3e017c05140158032005c45480150dda1f4c02b80668033006400b80250066025c01f80b4803303cc00bc60d0006005c007801907aa) (ReplayFast.packedGroup 2 0xf547fa800300220ef416880150016004c0114011801200cc0128001008201b4071400d801200cc01280010172036c02980990fce1a4c26e85a301fa3ddc00b87150095001e004800700660094000801d0dda004400c804f10c601b4031811c80030024443800b0006001c000801d06360f5c00683350042)) (q (ReplayFast.packedGroup 1 0x229c0198045084a2ca45f68dc701a605e408c8c96800f0024001801b003e00046fc8cf12112027c0568882800719440018015003a38ec0078007001a) (ReplayFast.packedGroup 0 0x9000e000c00d8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470824 : (runProg 6 (evenMask 217) (s2470824,get4 s2470824 0) p2470824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h64 h91 h96 h100 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470824 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3967,Z840,Z840⟩,Z1512,Z2253⟩,⟨⟨(R u7 Z295 7),(R (R Z3259 u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,(R Z4051 u100 100),Z999,Z999⟩,(R Z1661 u161 161),Z2398⟩,⟨⟨Z468,Z3488,Z468,Z468⟩,⟨Z1176,Z4167,Z1176,Z1176⟩,(R (R Z1876 u5 5) u53 53),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3823,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1374 91) u123 123),(R Z2060 u100 100),(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3987,Z878,Z878⟩,(R (R Z1555 u27 27) u32 32),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u112 (R u96 Z3306 96) 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1045 117),Z4086,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1705,Z2422⟩,⟨⟨Z513,Z3581,Z513,Z513⟩,(R u57 Z1226 57),(R u6 Z1915 6),(R Z2593 u122 122)⟩,⟨⟨Z682,Z3905,Z682,Z682⟩,(R u91 Z1410 91),(R u121 Z2104 121),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z919 u27 27),Z4009,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1578 91),Z2334⟩,⟨⟨(R u1 Z386 1),Z3353,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z4117,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,(R u112 Z2474 112)⟩,⟨⟨Z556,Z3641,Z556,Z556⟩,Z1280,(R u70 Z1950 70),Z2643⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1450 u61 61) u157 157),Z2148,Z2811⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z962,Z4029,Z962,Z962⟩,(R u96 Z1630 96),Z2362⟩,⟨⟨Z434,Z3413,Z434,Z434⟩,⟨(R u7 Z1130 7),Z4138,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1795 u100 100),(R u57 Z2503 57)⟩,⟨⟨(R Z602 u5 5),Z3747,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1316,(R u71 Z1994 71),(R Z2697 u100 100)⟩,⟨⟨(R u1 Z795 1),Z3945,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1479 u125 125),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2889,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3973,Z854,Z854⟩,Z1517,(R u112 Z2261 112)⟩,⟨⟨(R u71 Z301 71),(R u112 Z3293 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4056,Z1003,Z1003⟩,(R u65 Z1676 65),(R Z2406 u48 48)⟩,⟨⟨Z473,Z3500,Z473,Z473⟩,(R u96 Z1191 96),(R u117 Z1881 117),Z2568⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u57 Z2072 57),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2910,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3993,Z886,Z886⟩,(R u96 Z1563 96),Z2306⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u112 (R u96 Z3310 96) 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4102 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2434⟩,⟨⟨Z527,Z3586,Z527,Z527⟩,(R u121 Z1249 121),(R u6 Z1923 6),Z2613⟩,⟨⟨(R u7 Z695 7),Z3911,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1414 96),Z2112,(R u117 Z2786 117)⟩⟩,⟨⟨⟨Z161,(R (R Z3100 u122 122) u123 123),Z161,Z161⟩,⟨Z928,Z4013,Z928,Z928⟩,(R u96 Z1616 96),Z2339⟩,⟨⟨(R u65 Z403 65),Z3373,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1102 70),Z4122,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,(R u112 Z2479 112)⟩,⟨⟨Z574,Z3661,Z574,Z574⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1965 7),Z2674⟩,⟨⟨Z735,Z3933,Z735,Z735⟩,(R (R Z1454 u61 61) u157 157),Z2161,Z2815⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3210 u122 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4034,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 Z1635 96),(R u112 Z2367 112)⟩,⟨⟨Z443,Z3424,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4150,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,(R u121 Z2522 121)⟩,⟨⟨Z612,Z3754,Z612,Z612⟩,(R Z1320 u122 122),(R u71 Z2002 71),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z806 1),Z3951,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,Z2201,(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2895,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3977,Z863,Z863⟩,(R u96 Z1522 96),(R Z2273 u100 100)⟩,⟨⟨(R u71 Z309 71),(R u96 Z3297 96),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1029 u5 5) u53 53),Z4061,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,(R u65 Z1684 65),(R u112 Z2412 112)⟩,⟨⟨(R Z495 u27 27),Z3517,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u96 Z1200 96),Z1889,Z2579⟩,⟨⟨(R u70 Z664 70),Z3897,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 (R u91 Z1402 91) 96),(R u57 Z2080 57),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3997,Z895,Z895⟩,(R u96 (R u91 Z1567 91) 96),Z2317⟩,⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),(R Z4107 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,(R u112 Z2465 112)⟩,⟨⟨(R Z548 u140 140),Z3608,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1935 70),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3917,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1418 96),Z2126,Z2791⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3158,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z935 91),Z4018,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1620 96),(R Z2352 u48 48)⟩,⟨⟨(R u65 Z411 65),Z3380,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z4128,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1768,(R u112 Z2485 112)⟩,⟨⟨Z578,Z3689,Z578,Z578⟩,Z1296,(R u7 Z1973 7),Z2680⟩,⟨⟨(R u96 Z771 96),Z3937,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1462,(R Z2167 u122 122),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z4039,Z981,Z981⟩,(R u96 Z1639 96),Z2372⟩,⟨⟨Z451,Z3443,Z451,Z451⟩,⟨(R u71 Z1152 71),Z4155,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1821 u44 44) u164 164),(R u121 Z2529 121)⟩,⟨⟨Z619,Z3769,Z619,Z619⟩,(R u91 Z1356 91),Z2011,(R u117 Z2736 117)⟩,⟨⟨(R u65 Z821 65),Z3957,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R Z2217 u123 123),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2899,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3981,Z872,Z872⟩,Z1532,Z2289⟩,⟨⟨(R u71 Z313 71),(R u112 Z3302 112),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1037 117),Z4080,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1696,(R u112 Z2416 112)⟩,⟨⟨(R u91 Z506 91),Z3524,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1212,(R Z1900 u69 69),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3901,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 (R u91 Z1406 91) 96),(R u121 Z2096 121),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z4003,Z899,Z899⟩,(R u91 Z1572 91),(R Z2326 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3327,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),(R Z4112 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1742 u100 100),(R u112 Z2470 112)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3632,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1269,(R u70 Z1944 70),Z2632⟩,⟨⟨(R u71 Z717 71),Z3921,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2796⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z4023,Z947,Z947⟩,(R u96 Z1626 96),(R u112 Z2358 112)⟩,⟨⟨Z424,Z3386,Z424,Z424⟩,⟨(R u7 Z1124 7),Z4133,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,(R u57 Z2490 57)⟩,⟨⟨Z593,Z3742,Z593,Z593⟩,Z1306,(R u7 Z1978 7),Z2688⟩,⟨⟨(R u112 Z778 112),Z3941,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1471,Z2181,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3246,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,Z4045,Z988,Z988⟩,(R u1 Z1649 1),Z2393⟩,⟨⟨Z459,Z3470,Z459,Z459⟩,⟨Z1158,Z4163,Z1158,Z1158⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2547⟩,⟨⟨(R Z628 u69 69),Z3813,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1370 91) u123 123),(R Z2036 u48 48),(R u117 Z2745 117)⟩,⟨⟨(R u65 Z832 65),Z3961,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1508 96),(R Z2221 u123 123),Z2863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3968,Z845,Z845⟩,Z1513,(R u112 Z2255 112)⟩,⟨⟨(R u7 Z296 7),(R (R Z3260 u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z4052,Z1000,Z1000⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨Z469,Z3489,Z469,Z469⟩,(R Z1184 u32 32),(R (R Z1878 u5 5) u53 53),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3824,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,Z2064,(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨Z35,Z2907,Z35,Z35⟩,⟨Z880,Z3988,Z880,Z880⟩,(R (R Z1557 u27 27) u32 32),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u112 Z3307 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1048 117),Z4087,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1707,Z2424⟩,⟨⟨(R u91 Z516 91),Z3582,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2594⟩,⟨⟨Z686,Z3906,Z686,Z686⟩,(R u91 Z1411 91),(R u121 Z2106 121),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3097,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z924 u27 27),Z4010,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1579 91),Z2335⟩,⟨⟨(R u65 Z396 65),Z3357,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4119,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,(R u112 Z2476 112)⟩,⟨⟨Z560,Z3642,Z560,Z560⟩,Z1283,(R u70 Z1951 70),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1451 u61 61) u157 157),Z2150,Z2812⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3207 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z4030,Z963,Z963⟩,(R u96 Z1631 96),Z2363⟩,⟨⟨Z437,Z3415,Z437,Z437⟩,⟨(R Z1132 u151 151),Z4139,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1796 u100 100),(R Z2511 u53 53)⟩,⟨⟨Z607,Z3749,Z607,Z607⟩,(R Z1317 u122 122),(R u71 Z1997 71),(R Z2698 u100 100)⟩,⟨⟨(R u1 Z798 1),Z3946,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1480 u125 125),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2890,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3974,Z856,Z856⟩,(R u96 Z1518 96),(R u112 Z2262 112)⟩,⟨⟨(R u71 Z302 71),(R u96 Z3294 96),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,(R u65 Z1679 65),(R u112 Z2409 112)⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,(R u96 Z1194 96),Z1883,Z2570⟩,⟨⟨(R u6 Z651 6),Z3868,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,(R u57 Z2074 57),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2911,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3994,Z889,Z889⟩,(R u96 Z1564 96),Z2309⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3317,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4103 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1717,(R u112 Z2462 112)⟩,⟨⟨Z529,Z3602,Z529,Z529⟩,(R u121 Z1251 121),(R u6 Z1924 6),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3912,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1415,Z2117,(R u117 Z2787 117)⟩⟩,⟨⟨⟨Z162,(R (R Z3101 u122 122) u123 123),Z162,Z162⟩,⟨(R u91 Z929 91),Z4014,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1617 96),Z2346⟩,⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4123,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,(R u112 Z2482 112)⟩,⟨⟨Z575,Z3663,Z575,Z575⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1967 7),Z2675⟩,⟨⟨Z739,Z3934,Z739,Z739⟩,Z1456,(R Z2164 u122 122),Z2823⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3211,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z976 u52 52) u148 148),(R Z4036 u100 100),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u96 Z1636 96),(R u112 Z2368 112)⟩,⟨⟨Z446,Z3425,Z446,Z446⟩,⟨(R u71 Z1146 71),Z4151,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1806,(R u121 Z2523 121)⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,(R Z1321 u122 122),(R u71 Z2003 71),(R u117 Z2730 117)⟩,⟨⟨(R u1 Z808 1),Z3952,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,Z2209,(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2896,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3978,Z866,Z866⟩,(R u96 Z1523 96),Z2276⟩,⟨⟨(R u71 Z310 71),(R u112 Z3298 112),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4062,Z1032,Z1032⟩,Z1687,(R u112 Z2413 112)⟩,⟨⟨(R Z500 u27 27),Z3519,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1202,(R u117 Z1890 117),Z2580⟩,⟨⟨(R u70 Z667 70),Z3898,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1403 91),(R u57 Z2081 57),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3998,Z896,Z896⟩,(R u96 Z1569 96),Z2320⟩,⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),(R Z4109 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,(R u112 Z2466 112)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3610,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1938 70),Z2623⟩,⟨⟨(R u7 Z704 7),Z3918,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1419 96),Z2135,Z2792⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3178,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z937,(R Z4020 u100 100),Z937,Z937⟩,(R u96 Z1621 96),(R Z2355 u48 48)⟩,⟨⟨(R u65 Z412 65),Z3382,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),Z4129,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1769,(R u112 Z2486 112)⟩,⟨⟨Z579,Z3690,Z579,Z579⟩,Z1297,(R u7 Z1974 7),Z2682⟩,⟨⟨(R u112 Z772 112),Z3938,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1465,(R Z2168 u122 122),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z984,Z4041,Z984,Z984⟩,Z1640,Z2374⟩,⟨⟨Z453,Z3445,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4156,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1822 u52 52) u164 164),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z622,Z3773,Z622,Z622⟩,(R u91 Z1359 91),Z2023,(R u117 Z2738 117)⟩,⟨⟨(R u65 Z824 65),Z3958,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2218,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2901,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3982,Z873,Z873⟩,Z1534,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z3303 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1039 117),Z4081,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1698,(R u112 Z2418 112)⟩,⟨⟨Z507,Z3545,Z507,Z507⟩,Z1216,Z1905,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3902,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 (R u91 Z1407 91) 96),(R u121 Z2098 121),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z4004,Z902,Z902⟩,(R u91 Z1573 91),(R Z2327 u125 125)⟩,⟨⟨(R u1 Z382 1),Z3328,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z4113,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u100 100),(R u112 Z2471 112)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3633,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1274,(R u70 Z1946 70),Z2639⟩,⟨⟨(R u71 Z720 71),Z3922,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2797⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z4025,Z951,Z951⟩,(R u96 Z1627 96),(R u112 Z2359 112)⟩,⟨⟨Z425,Z3388,Z425,Z425⟩,⟨(R u7 Z1126 7),Z4134,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨Z596,Z3743,Z596,Z596⟩,Z1307,(R Z1979 u167 167),Z2691⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3942,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,(R Z1476 u125 125),Z2185,Z2837⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3247,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z4046,Z990,Z990⟩,(R u1 Z1650 1),Z2394⟩,⟨⟨Z460,Z3471,Z460,Z460⟩,⟨Z1163,Z4164,Z1163,Z1163⟩,Z1852,Z2548⟩,⟨⟨(R Z630 u69 69),Z3816,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u91 Z1371 91) u123 123),(R u112 Z2039 112),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u65 Z834 65),Z3962,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1509 96),(R Z2222 u123 123),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2887,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3971,Z847,Z847⟩,Z1514,(R u112 Z2256 112)⟩,⟨⟨(R u7 Z297 7),(R Z3261 u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z4053,Z1001,Z1001⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z471,Z3491,Z471,Z471⟩,(R Z1187 u32 32),Z1879,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3825,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R u57 Z2067 57),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2908,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,(R Z3991 u100 100),Z882,Z882⟩,(R u96 (R u91 Z1561 91) 96),Z2303⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z3308 96),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4088,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,Z2425⟩,⟨⟨(R u91 Z519 91),Z3583,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u57 Z1235 57),(R u6 Z1920 6),Z2607⟩,⟨⟨(R u7 Z691 7),Z3907,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1412 96),(R u121 Z2107 121),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3098,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z4011,Z925,Z925⟩,(R u96 Z1614 96),Z2336⟩,⟨⟨(R u65 Z399 65),Z3359,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z4120,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,(R u112 Z2477 112)⟩,⟨⟨Z563,Z3645,Z563,Z563⟩,Z1286,Z1952,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3931,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1452 u61 61) u157 157),Z2154,Z2813⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3208 u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z972 u148 148),Z4031,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1632 96),Z2365⟩,⟨⟨Z440,Z3417,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4147,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1797 u100 100),(R u121 Z2516 121)⟩,⟨⟨Z609,Z3750,Z609,Z609⟩,(R Z1318 u122 122),(R u71 Z1999 71),(R Z2699 u100 100)⟩,⟨⟨(R u1 Z800 1),Z3947,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1481,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2891,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3975,Z858,Z858⟩,(R u96 Z1519 96),Z2265⟩,⟨⟨(R u71 Z303 71),Z3295,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4059,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1681 65),(R u112 Z2410 112)⟩,⟨⟨Z478,Z3505,Z478,Z478⟩,Z1196,(R u117 Z1884 117),Z2571⟩,⟨⟨(R u6 Z653 6),Z3895,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1396 u27 27) u32 32),(R u57 Z2076 57),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3995,Z892,Z892⟩,(R u96 (R u91 Z1565 91) 96),Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3318,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4104 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1718,(R u112 Z2463 112)⟩,⟨⟨Z530,Z3603,Z530,Z530⟩,(R u121 Z1252 121),(R u6 Z1925 6),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),(R Z3915 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1416,Z2122,(R u117 Z2788 117)⟩⟩,⟨⟨⟨Z163,(R (R Z3102 u122 122) u123 123),Z163,Z163⟩,⟨Z931,Z4015,Z931,Z931⟩,(R u96 Z1618 96),Z2348⟩,⟨⟨(R u65 Z408 65),Z3376,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z4125,Z1105,Z1105⟩,Z1760,(R u112 Z2483 112)⟩,⟨⟨Z576,Z3665,Z576,Z576⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1968 7),Z2677⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3935,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1459,Z2165,Z2824⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3231,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4037,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u96 Z1637 96),(R u112 Z2369 112)⟩,⟨⟨Z448,Z3427,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4152,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1812,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z616,Z3757,Z616,Z616⟩,(R u91 Z1353 91),(R u71 Z2004 71),(R u117 Z2732 117)⟩,⟨⟨(R u1 Z811 1),(R Z3955 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,Z2211,(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2897,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3979,Z868,Z868⟩,Z1525,Z2280⟩,⟨⟨(R u71 Z311 71),(R u96 Z3299 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1034 117),(R Z4078 u100 100),(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1693,(R u112 Z2414 112)⟩,⟨⟨(R u91 Z503 91),Z3521,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u96 Z1204 96),(R u117 Z1892 117),Z2583⟩,⟨⟨(R u70 Z668 70),Z3899,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1404 91),(R u57 Z2083 57),(R Z2775 u53 53)⟩⟩,⟨⟨⟨Z88,(R u121 Z2942 121),Z88,Z88⟩,⟨Z897,Z4001,Z897,Z897⟩,(R u96 Z1570 96),(R Z2323 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3323,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),(R Z4110 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,(R u112 Z2467 112)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3611,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 Z1260 121),(R u70 Z1940 70),Z2624⟩,⟨⟨(R u7 Z706 7),Z3919,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1420 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2793⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z939 91),Z4021,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1622 96),(R u112 Z2356 112)⟩,⟨⟨Z417,Z3384,Z417,Z417⟩,⟨(R u7 Z1118 7),Z4130,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1772,(R u112 Z2487 112)⟩,⟨⟨Z580,Z3694,Z580,Z580⟩,Z1300,(R u7 Z1976 7),Z2684⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3939,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1466,(R Z2169 u122 122),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z4042,Z986,Z986⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨Z454,Z3446,Z454,Z454⟩,⟨(R u71 Z1155 71),Z4157,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z625,Z3810,Z625,Z625⟩,(R u91 Z1360 91),(R Z2033 u48 48),(R u117 Z2739 117)⟩,⟨⟨(R u65 Z828 65),Z3959,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1502 u32 32),(R Z2219 u123 123),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2902,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3983,Z875,Z875⟩,Z1549,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z315,(R u112 Z3304 112),Z315,Z315⟩,⟨Z1041,Z4083,Z1041,Z1041⟩,Z1701,Z2419⟩,⟨⟨(R u91 Z510 91),Z3546,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1223 57),(R u6 Z1912 6),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3903,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 (R u91 Z1408 91) 96),(R u121 Z2100 121),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z4007,Z905,Z905⟩,Z1575,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3351,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,(R u112 Z2472 112)⟩,⟨⟨Z554,Z3635,Z554,Z554⟩,Z1275,(R u70 Z1947 70),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1431,Z2145,Z2805⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3198,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z954,Z4026,Z954,Z954⟩,(R u96 Z1628 96),Z2360⟩,⟨⟨Z431,Z3390,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4136,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨Z599,Z3745,Z599,Z599⟩,Z1309,(R u71 Z1991 71),(R Z2694 u100 100)⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3943,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,(R Z1477 u125 125),Z2188,Z2838⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3257,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z992,Z4047,Z992,Z992⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨Z463,Z3472,Z463,Z463⟩,⟨Z1167,Z4165,Z1167,Z1167⟩,Z1863,Z2551⟩,⟨⟨Z633,Z3817,Z633,Z633⟩,(R (R u91 Z1372 91) u123 123),(R u112 Z2045 112),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u65 Z835 65),Z3965,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1510 96),(R u112 Z2250 112),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2888,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3972,Z849,Z849⟩,Z1516,Z2259⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z4054,Z1002,Z1002⟩,(R u65 Z1675 65),(R Z2404 u48 48)⟩,⟨⟨Z472,Z3495,Z472,Z472⟩,(R Z1189 u32 32),Z1880,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),Z3854,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u57 Z2070 57),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2909,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,(R Z3992 u100 100),Z884,Z884⟩,(R u96 Z1562 96),Z2304⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u112 (R u96 Z3309 96) 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4089,Z1057,Z1057⟩,Z1715,Z2427⟩,⟨⟨Z522,Z3585,Z522,Z522⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1921 6),Z2610⟩,⟨⟨(R u7 Z694 7),Z3908,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1413 96),(R u121 Z2109 121),(R u117 Z2785 117)⟩⟩,⟨⟨⟨Z141,(R (R Z3099 u122 122) u123 123),Z141,Z141⟩,⟨(R u91 Z926 91),Z4012,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1615 96),Z2337⟩,⟨⟨(R u65 Z402 65),Z3372,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z4121,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,(R u112 Z2478 112)⟩,⟨⟨Z565,Z3651,Z565,Z565⟩,(R (R Z1291 u58 58) u154 154),Z1958,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3932,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1453 u61 61) u157 157),Z2158,Z2814⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3209 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4032,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1634 96),(R u112 Z2366 112)⟩,⟨⟨Z442,Z3422,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4149,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z610,Z3752,Z610,Z610⟩,(R Z1319 u122 122),(R u71 Z2000 71),(R u117 Z2727 117)⟩,⟨⟨(R u1 Z802 1),Z3948,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,(R (R Z2196 u59 59) u171 171),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2892,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3976,Z860,Z860⟩,(R u96 Z1520 96),(R u112 Z2268 112)⟩,⟨⟨(R u71 Z308 71),(R u112 Z3296 112),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4060,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u65 Z1682 65),(R u112 Z2411 112)⟩,⟨⟨Z481,Z3506,Z481,Z481⟩,(R u96 Z1198 96),(R u117 Z1886 117),Z2573⟩,⟨⟨(R u70 Z661 70),Z3896,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1400 u27 27) u32 32),(R u57 Z2078 57),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3996,Z894,Z894⟩,(R u96 (R u91 Z1566 91) 96),Z2313⟩,⟨⟨Z368,Z3319,Z368,Z368⟩,⟨(R u6 Z1071 6),(R Z4106 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,(R u112 Z2464 112)⟩,⟨⟨Z535,Z3606,Z535,Z535⟩,(R u121 (R u91 Z1255 91) 121),(R Z1926 u166 166),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),(R Z3916 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,Z2124,Z2790⟩⟩,⟨⟨⟨Z164,(R Z3104 u122 122),Z164,Z164⟩,⟨(R u91 Z933 91),Z4016,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1619 96),(R Z2351 u48 48)⟩,⟨⟨(R u65 Z409 65),Z3378,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,Z4126,Z1110,Z1110⟩,Z1763,(R u112 Z2484 112)⟩,⟨⟨Z577,Z3670,Z577,Z577⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1971 7),Z2678⟩,⟨⟨(R u112 Z769 112),Z3936,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1460,(R Z2166 u122 122),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z4038,Z978,Z978⟩,(R u96 Z1638 96),(R u112 Z2371 112)⟩,⟨⟨Z450,Z3441,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4154,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u121 Z2528 121)⟩,⟨⟨Z618,Z3767,Z618,Z618⟩,(R u91 Z1354 91),Z2005,(R u117 Z2733 117)⟩,⟨⟨(R Z814 u145 145),(R Z3956 u100 100),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1491,Z2214,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2898,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z3980,Z870,Z870⟩,Z1526,Z2283⟩,⟨⟨(R u71 Z312 71),(R u112 (R u96 Z3300 96) 112),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4079,Z1035,Z1035⟩,Z1695,(R u112 Z2415 112)⟩,⟨⟨Z504,Z3522,Z504,Z504⟩,(R u96 Z1207 96),(R u117 Z1895 117),Z2586⟩,⟨⟨(R u70 Z670 70),Z3900,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1405 91),(R u121 Z2093 121),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z4002,Z898,Z898⟩,(R u91 Z1571 91),(R Z2325 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3325,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),(R Z4111 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u100 100),(R u112 Z2468 112)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3613,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 Z1261 121),(R u70 Z1941 70),Z2627⟩,⟨⟨(R u71 Z714 71),Z3920,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2794⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z942 91),Z4022,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1624 96),(R u112 Z2357 112)⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4131,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1783,Z2488⟩,⟨⟨Z590,Z3696,Z590,Z590⟩,Z1303,(R u7 Z1977 7),Z2686⟩,⟨⟨(R u96 Z777 96),Z3940,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1468,Z2170,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3245,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z4044,Z987,Z987⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨Z457,Z3469,Z457,Z457⟩,⟨(R u71 Z1156 71),Z4162,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2541⟩,⟨⟨(R Z627 u69 69),Z3811,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1365 91),(R Z2035 u48 48),(R u117 Z2742 117)⟩,⟨⟨(R u65 Z830 65),Z3960,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1505 u32 32),(R Z2220 u123 123),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2904,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3984,Z876,Z876⟩,Z1550,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z3305 96),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1043 117),Z4084,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1704,Z2421⟩,⟨⟨(R u91 Z512 91),Z3550,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1225 57),(R u6 Z1914 6),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3904,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1409 91),(R u121 Z2102 121),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z4008,Z911,Z911⟩,Z1576,Z2329⟩,⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1093 70),Z4116,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u100 100),(R u112 Z2473 112)⟩,⟨⟨Z555,Z3639,Z555,Z555⟩,Z1277,(R u70 Z1949 70),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,Z2147,Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3205 u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z959,Z4028,Z959,Z959⟩,(R u96 Z1629 96),Z2361⟩,⟨⟨Z433,Z3412,Z433,Z433⟩,⟨(R u7 Z1129 7),Z4137,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1794 u100 100),(R u57 Z2502 57)⟩,⟨⟨(R Z601 u5 5),Z3746,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R u71 Z1993 71),(R Z2696 u100 100)⟩,⟨⟨Z792,Z3944,Z792,Z792⟩,(R Z1478 u125 125),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2839⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3258 u123 123) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,Z4049,Z998,Z998⟩,(R u1 Z1656 1),Z2396⟩,⟨⟨Z466,Z3475,Z466,Z466⟩,⟨Z1170,Z4166,Z1170,Z1170⟩,(R (R Z1875 u5 5) u53 53),Z2560⟩,⟨⟨(R u6 Z641 6),Z3818,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u91 Z1373 91) u123 123),(R u112 Z2051 112),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u65 Z837 65),Z3966,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1511 96),Z2252,(R (R Z2882 u52 52) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470824 ok2470824)
