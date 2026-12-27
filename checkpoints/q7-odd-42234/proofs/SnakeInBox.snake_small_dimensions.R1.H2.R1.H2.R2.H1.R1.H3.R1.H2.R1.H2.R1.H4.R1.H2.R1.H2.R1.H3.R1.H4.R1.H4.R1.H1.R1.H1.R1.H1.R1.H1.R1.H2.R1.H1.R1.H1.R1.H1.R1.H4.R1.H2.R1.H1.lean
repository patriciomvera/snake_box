import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 126458065109076) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595545760) (lf 132506789388457)) (node (node (lf 1695879) (lf 3506547) (lf 1695879) (lf 1695879)) (lf 129205167022243) (lf 120410416455883) (lf 1648379043383132206)) (node (node (lf 84023517438318590189256710) (lf 12080021511) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959857203) (lf 118761551593620) (lf 141304224686273)) (node (node (lf 14832345243) (lf 125354526933016) (lf 14832345243) (lf 14832345243)) (lf 68723570860085) (lf 745503) (lf 3195173))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 136354072559706) (lf 6912598055) (lf 6912598055)) (lf 1613893) (lf 15906726059)) (node (node (lf 1812111379) (lf 3473789) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 14027432139) (lf 1153054011597586608)) (node (node (lf 88520954929301) (lf 15435874311) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 119311441764505) (lf 3416479)) (node (node (lf 10805829783) (lf 131952670539816) (lf 10805829783) (lf 10805829783)) (lf 139101174472891) (lf 140751985574048) (lf 3260715))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 1333091880732508168) (lf 138555109113976) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 125908377182403) (lf 68726792429613)) (node (node (lf 46732801122323) (lf 12080685108) (lf 46732801122323) (lf 46732801122323)) (lf 385067) (lf 62127843418185) (lf 141303956185273)) (node (node (lf 50029725442067) (lf 12482723857) (lf 50029725442067) (lf 50029725442067)) (lf 170427658059798) (lf 14832853195) (lf 3244303)) (node (node (lf 12953329817) (lf 12482838586) (lf 12953329817) (lf 12953329817)) (lf 106115691405487) (lf 59930162274341) (lf 3473719))) (node (node (node (lf 1417361) (lf 3539303) (lf 1417361) (lf 1417361)) (lf 8560118009301034123400) (lf 127008023109831) (lf 139104396091565)) (node (node (lf 117110136316053) (lf 15436128358) (lf 117110136316053) (lf 117110136316053)) (lf 91880723694654925561987088) (lf 1744981) (lf 68726792364093)) (node (node (lf 981886983952629915) (lf 15704342545) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 14832853149) (lf 3473689)) (node (node (lf 1351717) (lf 128655746220096) (lf 1351717) (lf 1351717)) (lf 106115691389089) (lf 6913024039) (lf 3473729)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 1080992019110461608)) (node (node (lf 927837191354318982) (lf 3408249) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944578930204834) (lf 1053955576194228418) (lf 7583965233)) (node (node (lf 118208171532435) (lf 12885426183) (lf 118208171532435) (lf 118208171532435)) (lf 417827) (lf 5839151175) (lf 17249018049)) (node (node (lf 12684861589) (lf 136349643374616) (lf 12684861589) (lf 12684861589)) (lf 35738221977629) (lf 17248788697) (lf 3211559))) (node (node (node (lf 565253) (lf 3473751) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 131956697071716) (lf 127005338427555) (lf 127005338427555)) (lf 46734412128323) (lf 68727060930667)) (node (node (lf 3422740499) (lf 57349) (lf 3422740499) (lf 3422740499)) (lf 12684992683) (lf 14027432133) (lf 9445818463007429755056)) (node (node (lf 101715631349909) (lf 16107044871) (lf 101715631349909) (lf 101715631349909)) (lf 101716973625493) (lf 16711885013) (lf 3547567)) (node (node (lf 12819095703) (lf 105565196386356) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 6778806339) (lf 3211569))) (node (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447402149) (lf 1026937276495052932) (lf 139104396091627)) (node (node (lf 46732801187861) (lf 12885991488) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 16174948557) (lf 140754200363192)) (node (node (lf 10404224882845128286226) (lf 589841) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973658265) (lf 51133398294605) (lf 3391763)) (node (node (lf 2885984291) (lf 125356808634426) (lf 2885984291) (lf 2885984291)) (lf 105015844126878) (lf 13134568224772871192612) (lf 3391803))) (node (node (node (lf 1679533) (lf 3342701) (lf 1679533) (lf 1679533)) (lf 58827831894059) (lf 40136939708425) (lf 9298240007368016167084)) (node (node (lf 7822230220957683957892) (lf 16107217008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783085) (lf 51132995510293) (lf 1711436585126035516)) (node (node (lf 4093878299) (lf 16643981329) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 139103053766861) (lf 3195163)) (node (node (lf 29140078370853) (lf 14227767368) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744801) (lf 15571148966) (lf 3490115)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 128657222615126) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6644342851) (lf 1925227)) (node (node (lf 401425) (lf 3506553) (lf 401425) (lf 401425)) (lf 3020251173) (lf 1679437) (lf 132507057856721)) (node (node (lf 18143619768341) (lf 14227767303) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 119311441649815) (lf 3187075)) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 17248788641) (lf 3408169))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 131956831289446) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 68726792478797)) (node (node (lf 10134659219) (lf 1187845) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 15906480325) (lf 203416228479026)) (node (node (lf 119309428072601) (lf 16912449543) (lf 119309428072601) (lf 119309428072601)) (lf 101167217803412) (lf 1117012018962530456) (lf 3178765)) (node (node (lf 35736342732825) (lf 119858847760436) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472861) (lf 6913024035) (lf 3391797))) (node (node (node (lf 368657) (lf 3457381) (lf 368657) (lf 368657)) (lf 128104447402121) (lf 47833655337027) (lf 130307900350669)) (node (node (lf 83418980840616371656237060) (lf 14228168788) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 855780697969082534) (lf 5704933443) (lf 2072811)) (node (node (lf 102815008792731) (lf 14362001425) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184553) (lf 68725718605853) (lf 3227925)) (node (node (lf 3422871587) (lf 136351925076026) (lf 3422871587) (lf 3422871587)) (lf 175926223011872) (lf 128108474179749) (lf 3195197))) (node (node (node (lf 385031) (lf 3441009) (lf 385031) (lf 385031)) (lf 10994736881380318609451) (lf 12101424440460528091144) (lf 7584178279)) (node (node (lf 1677910035) (lf 16912523388) (lf 1677910035) (lf 1677910035)) (lf 132503030833321) (lf 12544200348022960848916) (lf 17249050813)) (node (node (lf 6241394717) (lf 92369177608216) (lf 6241394717) (lf 6241394717)) (lf 855787295844155546) (lf 14832803997) (lf 3178785)) (node (node (lf 88253503491431971867082756) (lf 15435874376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557105825) (lf 15503769766) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 125358956118106) (lf 3154452519) (lf 3154452519)) (lf 13356277955) (lf 59930565173323)) (node (node (lf 1450129) (lf 3375485) (lf 1450129) (lf 1450129)) (lf 4094042157) (lf 7315529805) (lf 141303419314385)) (node (node (lf 1261025489527685140) (lf 14630469639) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661720085) (lf 118761685827734) (lf 3260675)) (node (node (lf 2080595991) (lf 119858042454056) (lf 2080595991) (lf 2080595991)) (lf 95509714816837451367415836) (lf 140752254075088) (lf 3522857))) (node (node (node (lf 319495) (lf 3342685) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 136355146301546) (lf 26940786647049) (lf 26940786647049)) (lf 97926681079912863791333380) (lf 62129722662957)) (node (node (lf 1220629) (lf 10201636888) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 14027448519) (lf 3080313)) (node (node (lf 7969822186296669536392) (lf 11274616849) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 20804157478) (lf 51133398278219) (lf 3293453)) (node (node (lf 12953329823) (lf 131953475846196) (lf 12953329823) (lf 12953329823)) (lf 9298023808194401697964) (lf 1876069) (lf 3522869))) (node (node (node (lf 630813) (lf 3408231) (lf 630813) (lf 630813)) (lf 6789194545579406164104) (lf 12027736542807803314182) (lf 139104396091621)) (node (node (lf 117108525670547) (lf 14630821978) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 5839151123) (lf 1925307)) (node (node (lf 102815008776339) (lf 15301640209) (lf 102815008776339) (lf 102815008776339)) (lf 1116998273120764072) (lf 12839492372788972978204) (lf 3277079)) (node (node (lf 11208532131) (lf 117660629778496) (lf 11208532131) (lf 11208532131)) (lf 106115691421881) (lf 127558718357668) (lf 3350935))) (node (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 50032947060803) (lf 876647)) (node (node (lf 5838675991) (lf 10200743943) (lf 5838675991) (lf 5838675991)) (lf 8855234388183685070992) (lf 121510330671253) (lf 141304224751857)) (node (node (lf 85837127663781805736280084) (lf 10201137176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026781) (lf 139103053717661) (lf 3326241)) (node (node (lf 99517145063587) (lf 16912449608) (lf 99517145063587) (lf 99517145063587)) (lf 141300197695665) (lf 136905372803303) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3490121) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 128657088397396) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933595480224) (lf 136904835899561)) (node (node (lf 1433759) (lf 3539315) (lf 1433759) (lf 1433759)) (lf 837765199746654370) (lf 120410282221763) (lf 1974385)) (node (node (lf 87421443301523) (lf 12080701492) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 120960574849172) (lf 17249050817)) (node (node (lf 10805813397) (lf 126454038577176) (lf 10805813397) (lf 10805813397)) (lf 68723570860077) (lf 712735) (lf 3227941))) (node (node (node (lf 73733) (lf 3359063) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 138553095848026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 42336097181763) (lf 129758144315562)) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (lf 90673421238059478307651620) (lf 13758980293) (lf 1085497268139327664)) (node (node (lf 101715094462613) (lf 15436144742) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674136010772) (lf 16711885015) (lf 3449251)) (node (node (lf 12819112095) (lf 136350717116456) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 1153042465383121056) (lf 3309867))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (lf 1333091880732491784) (lf 125908377247941) (lf 110016382146554406048989228)) (node (node (lf 29139004497941) (lf 12482723845) (lf 29139004497941) (lf 29139004497941)) (lf 385063) (lf 1513254010118275088) (lf 141303956054201)) (node (node (lf 50031738724379) (lf 12483436602) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703145) (lf 14832853147) (lf 3260687)) (node (node (lf 7084274890716363292816) (lf 116560715481146) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405471) (lf 1603340847750594628) (lf 3506487))) (node (node (node (lf 1679505) (lf 3391851) (lf 1679505) (lf 1679505)) (lf 8560118009301034107016) (lf 963883583311200390) (lf 139104127590605)) (node (node (lf 117110136348821) (lf 15704342533) (lf 117110136348821) (lf 117110136348821)) (lf 91882494582086001678942224) (lf 51132995625029) (lf 208915598770268)) (node (node (lf 1286173) (lf 15704662122) (lf 1286173) (lf 1286173)) (lf 1414163272303001642) (lf 121510733455565) (lf 3490073)) (node (node (lf 29139809902627) (lf 131954281152576) (lf 29139809902627) (lf 29139809902627)) (lf 141300197744825) (lf 1612345298024710182) (lf 3522881)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 119861129461846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4765294659) (lf 1117020816129425576)) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 1053962173398221003) (lf 62129722499121)) (node (node (lf 711652314142883974) (lf 12886007872) (lf 711652314142883974) (lf 711652314142883974)) (lf 417811) (lf 5839151127) (lf 17248952513)) (node (node (lf 14832345237) (lf 138548666662936) (lf 14832345237) (lf 14832345237)) (lf 68723839311925) (lf 14832836769) (lf 3227943))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 136354743648356) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530505150531) (lf 68726792478821)) (node (node (lf 5570224147) (lf 1105925) (lf 5570224147) (lf 5570224147)) (lf 15906218155) (lf 14832771277) (lf 811091)) (node (node (lf 119307817394325) (lf 16107233392) (lf 119307817394325) (lf 119307817394325)) (lf 103915996881045) (lf 14564368537) (lf 3383707)) (node (node (lf 855771900802187414) (lf 12080185396) (lf 855771900802187414) (lf 855771900802187414)) (lf 106115557138589) (lf 6778806307) (lf 3244337))) (node (node (node (lf 684626317392527492) (lf 3375461) (lf 684626317392527492) (lf 684626317392527492)) (lf 101716705222823) (lf 8412670172895966150788) (lf 132507057873101)) (node (node (lf 83417800140907063963435012) (lf 589829) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745452199) (lf 1080978823360118928) (lf 140754200232120)) (node (node (lf 10404368998033204142098) (lf 1187912) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 68725718605909) (lf 3490067)) (node (node (lf 3422855203) (lf 126456320278586) (lf 3422855203) (lf 3422855203)) (lf 1581121) (lf 1603340847750348836) (lf 3440955))) (node (node (node (lf 918828892453732484) (lf 3285391) (lf 918828892453732484) (lf 918828892453732484)) (lf 58827831861283) (lf 44535120437257) (lf 8855504637150434525356)) (node (node (lf 7822230220957885309060) (lf 16643981317) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751783081) (lf 1531274456545771588) (lf 1711436585126035516)) (node (node (lf 6241361947) (lf 16644186232) (lf 6241361947) (lf 6241361947)) (lf 1414162721943142426) (lf 139103053766813) (lf 3244315)) (node (node (lf 55528357437477) (lf 14362001480) (lf 55528357437477) (lf 55528357437477)) (lf 106115557171377) (lf 127558852591782) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 7315742819)) (node (node (lf 663569) (lf 3539321) (lf 663569) (lf 663569)) (lf 4094009387) (lf 7315497035) (lf 132507057856689)) (node (node (lf 18143619768329) (lf 14228185172) (lf 18143619768329) (lf 18143619768329)) (lf 33538661834789) (lf 14497276102) (lf 3195139)) (node (node (lf 2214846491) (lf 11274879016) (lf 2214846491) (lf 2214846491)) (lf 68723570810909) (lf 17248755921) (lf 3424553))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 136354877866086) (lf 26940786663461) (lf 26940786663461)) (lf 55531042054213) (lf 68726792478765)) (node (node (lf 10403094675) (lf 1089553) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 15906611405) (lf 2039929)) (node (node (lf 6789122479188201341064) (lf 16912539772) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366241058964) (lf 1794139) (lf 3195149)) (node (node (lf 10625473221738958618640) (lf 125356405981236) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100905971885) (lf 7181459523) (lf 3424565))) (node (node (node (lf 630801) (lf 3506533) (lf 630801) (lf 630801)) (lf 101716705222821) (lf 56629748359235) (lf 130307900350637)) (node (node (lf 99516071190675) (lf 14362001413) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 5704933395) (lf 2072795)) (node (node (lf 120407194837147) (lf 14362484822) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184537) (lf 68725718556749) (lf 3277077)) (node (node (lf 6644097059) (lf 138550948364346) (lf 6644097059) (lf 6644097059)) (lf 1441187618913386528) (lf 130307497435301) (lf 3244349))) (node (node (node (lf 385055) (lf 3457393) (lf 385055) (lf 385055)) (lf 96218878664867) (lf 1477220814650114056) (lf 925803)) (node (node (lf 47830433718291) (lf 1187847) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607917) (lf 1531274456545656852) (lf 16980484317)) (node (node (lf 4093878293) (lf 98966247473176) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 16980353229) (lf 3211553)) (node (node (lf 88255274378863047984037892) (lf 15704342600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197728433) (lf 132506789404901) (lf 3162439)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 126458467762266) (lf 56628003282983) (lf 56628003282983)) (lf 13624713411) (lf 59930565173291)) (node (node (lf 1712273) (lf 3391869) (lf 1712273) (lf 1712273)) (lf 7315267629) (lf 6241755205) (lf 141303419314353)) (node (node (lf 1261021641035644936) (lf 14630838362) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1387141674136125476) (lf 14430027926) (lf 3293443)) (node (node (lf 253979) (lf 125355600674856) (lf 253979) (lf 253979)) (lf 106115557187765) (lf 120960776274080) (lf 3162411))) (node (node (node (lf 581639) (lf 3162463) (lf 581639) (lf 581639)) (node (lf 1333091880732508196) (lf 138554169589866) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 97926681115943859833552900) (lf 68727060930637)) (node (node (lf 15944596496403) (lf 11274616837) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 13893198023) (lf 3080313)) (node (node (lf 7969822190145161576584) (lf 11275477032) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 20804157462) (lf 51133398278171) (lf 3326221)) (node (node (lf 106113677893785) (lf 136351522422836) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697948) (lf 59930162520133) (lf 3359031))) (node (node (node (lf 630829) (lf 3424615) (lf 630829) (lf 630829)) (lf 8560118009301034123428) (lf 12027736550504384708614) (lf 132507057823949)) (node (node (lf 117110136283283) (lf 15301640197) (lf 117110136283283) (lf 117110136283283)) (lf 62125695672361) (lf 6107586627) (lf 1794235)) (node (node (lf 120407194820755) (lf 15302008932) (lf 120407194820755) (lf 120407194820755)) (lf 1116998273120764056) (lf 14832853205) (lf 3375385)) (node (node (lf 11476967587) (lf 119859653066816) (lf 11476967587) (lf 11476967587)) (lf 106115691421857) (lf 129757741613220) (lf 3375425))) (node (node (node (lf 1695889) (lf 3391859) (lf 1695889) (lf 1695889)) (lf 102816082649251) (lf 58829979607107) (lf 7181492271)) (node (node (lf 2080563219) (lf 10201653272) (lf 2080563219) (lf 2080563219)) (lf 8855301943827497320592) (lf 120960776315076) (lf 17249050873)) (node (node (lf 10805813403) (lf 116558433779736) (lf 10805813403) (lf 10805813403)) (lf 68723839311931) (lf 9298154428528259072156) (lf 3391779)) (node (node (lf 125905424130211) (lf 117661971955796) (lf 125905424130211) (lf 125905424130211)) (lf 141300197695649) (lf 132506789404841) (lf 3375433))))) (node (node (node (node (node (lf 286727) (lf 3539273) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 131955623329876) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933327044768) (lf 136905372803241)) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (lf 1053937981860438178) (lf 129206375243971) (lf 7584194641)) (node (node (lf 118207768879251) (lf 12482723847) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 990910679573102740) (lf 17249018097)) (node (node (lf 12684894365) (lf 128653061865496) (lf 12684894365) (lf 12684894365)) (lf 68723570860061) (lf 192420575363102) (lf 3309861))) (node (node (node (lf 172037) (lf 3408215) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 126459138850916) (lf 127004935774371) (lf 127004935774371)) (lf 46734143692867) (lf 1941613)) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (lf 11879686315) (lf 14832738507) (lf 1153054011597390000)) (node (node (lf 119307280507017) (lf 15704342535) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447589) (lf 14564384921) (lf 3482023)) (node (node (lf 10671579287) (lf 138549740404776) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 6913040483) (lf 3457325))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 954875284410613892) (lf 110016824881924623630434348)) (node (node (lf 46731190542357) (lf 12483338298) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 1513271052884082704) (lf 136904835801273)) (node (node (lf 50031738740763) (lf 12885426193) (lf 50031738740763) (lf 50031738740763)) (lf 106115288703129) (lf 120960977551514) (lf 3293455)) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (lf 105565935583406) (lf 1603340847750594596) (lf 3522871))) (node (node (node (lf 1417373) (lf 3195245) (lf 1417373) (lf 1417373)) (lf 1400875) (lf 1035941177349128326) (lf 139104127590573)) (node (node (lf 6641530511650192507012) (lf 15704563818) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91882494649641645491191824) (lf 51132995624981) (lf 208915598770236)) (node (node (lf 2214830107) (lf 16107044881) (lf 2214830107) (lf 2214830107)) (lf 1414163272303001626) (lf 139103053766869) (lf 3522841)) (node (node (lf 55528088969251) (lf 136352327729216) (lf 55528088969251) (lf 55528088969251)) (lf 106115691323553) (lf 128108608413863) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 125358687682646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033730115) (lf 1117024664621465768)) (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (lf 1417261) (lf 1053962173263995074) (lf 1657386792527724592)) (node (node (lf 963857191810515078) (lf 589831) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959840803) (lf 5839052823) (lf 1157563659344281792)) (node (node (lf 14832607389) (lf 98967321215016) (lf 14832607389) (lf 14832607389)) (lf 68723839311917) (lf 17248788689) (lf 3309863))) (node (node (node (lf 1220741) (lf 3539287) (lf 1220741) (lf 1220741)) (node (lf 1035923583082487942) (lf 138553766936676) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55531042021443) (lf 59930565189709)) (node (node (lf 3422773267) (lf 1089543) (lf 3422773267) (lf 3422773267)) (lf 11879686309) (lf 15906513101) (lf 811059)) (node (node (lf 119307280490633) (lf 16643981319) (lf 119307280490633) (lf 119307280490633)) (lf 103366442524836) (lf 136903762026649) (lf 3178761)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 7181492323) (lf 3309873))) (node (node (node (lf 756683911430455428) (lf 3391845) (lf 756683911430455428) (lf 756683911430455428)) (lf 128104984289447) (lf 1026937276964839556) (lf 132507057873069)) (node (node (lf 83418980732527781374738436) (lf 1089608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226795) (lf 5839167571) (lf 136904768684216)) (node (node (lf 10404369013426501156891) (lf 14227767313) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614280857) (lf 51133398294557) (lf 3522835)) (node (node (lf 6644080675) (lf 128655343566906) (lf 6644080675) (lf 6644080675)) (lf 35738221944865) (lf 130307766132933) (lf 3522875))) (node (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (lf 10994520702001000833058) (lf 1477224663142154308) (lf 9298240007368015970476)) (node (node (lf 1237015) (lf 16644087928) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 1531274456545771540) (lf 1711436585126035516)) (node (node (lf 2214830101) (lf 16912449553) (lf 2214830101) (lf 2214830101)) (lf 12819325099) (lf 14832804045) (lf 3277083)) (node (node (lf 55528894308389) (lf 14630469704) (lf 55528894308389) (lf 55528894308389)) (lf 106115557171361) (lf 127558852591782) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 136353804124246) (lf 2751782947) (lf 2751782947)) (lf 6644392003) (lf 7315742795)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (lf 7315234859) (lf 5436448837) (lf 141303419347153)) (node (node (lf 18143619751945) (lf 14362001415) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834773) (lf 14497276054) (lf 3219847)) (node (node (lf 2214846487) (lf 116559507521576) (lf 2214846487) (lf 2214846487)) (lf 95507501207548606221221916) (lf 14564335777) (lf 3457321))) (node (node (node (lf 73735) (lf 3195229) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 138553901154406) (lf 22542605918217) (lf 22542605918217)) (lf 55531042086981) (lf 68727060930661)) (node (node (lf 10403111059) (lf 1187973) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 8707854109071898132676) (lf 3080313)) (node (node (lf 7969714099905612644488) (lf 10200743953) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 6241869907) (lf 3244301)) (node (node (lf 10625612834976808796176) (lf 126455917625396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139100905971869) (lf 7181459491) (lf 3473717))) (node (node (node (lf 630789) (lf 3539301) (lf 630789) (lf 630789)) (lf 128104984289445) (lf 56630687899719) (lf 139104127639757)) (node (node (lf 117108257235091) (lf 14362386518) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 6107619411) (lf 2072763)) (node (node (lf 102814874558611) (lf 14630469649) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 68725718556701) (lf 3162391)) (node (node (lf 6644129827) (lf 12885491776) (lf 6644129827) (lf 6644129827)) (lf 175926222913568) (lf 129757943210180) (lf 3277117))) (node (node (node (lf 1215997190170869766) (lf 3482023) (lf 1215997190170869766) (lf 1215997190170869766)) (lf 102816082665643) (lf 1477224663142154248) (lf 925799)) (node (node (lf 2080579607) (lf 1105937) (lf 2080579607) (lf 2080579607)) (lf 132504104607913) (lf 121510599237829) (lf 16980484285)) (node (node (lf 6241361941) (lf 102264782405656) (lf 6241361941) (lf 6241361941)) (lf 35738222026805) (lf 16980353181) (lf 3244321)) (node (node (lf 88255274414894044026257412) (lf 16107044936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 141300197728417) (lf 136904835916005) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 128657491050586) (lf 6912548903) (lf 6912548903)) (lf 13624729795) (lf 7181459499)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (lf 4094009381) (lf 7315497029) (lf 132506789224625)) (node (node (lf 1261025489527685128) (lf 15301640199) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136125460) (lf 14564384981) (lf 3326211)) (node (node (lf 253975) (lf 126455112319016) (lf 253975) (lf 253975)) (lf 106115557187757) (lf 140752254075040) (lf 3195179))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (node (lf 10920688686960707141640) (lf 136355548954736) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 117111747289283) (lf 68727060930605)) (node (node (lf 29138736029715) (lf 11275378728) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 114363102478534) (lf 3080313)) (node (node (lf 7969822190145161560200) (lf 12080021521) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170427658059798) (lf 6107586587) (lf 3162383)) (node (node (lf 10805813401) (lf 138550545711156) (lf 10805813401) (lf 10805813401)) (lf 9298023808194401632412) (lf 59930162520101) (lf 3408183))) (node (node (node (lf 9887797121271134814212) (lf 3457383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560081976655523119240) (lf 127007486173379) (lf 132507057823917)) (node (node (lf 99516339658901) (lf 15301910628) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 6107586579) (lf 138554170359994)) (node (node (lf 837756402579759250) (lf 15435874321) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424494424216) (lf 14832853197) (lf 3408153)) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (lf 141300197744829) (lf 1062977070777794724) (lf 3408193))) (node (node (node (lf 1302663) (lf 3424627) (lf 1302663) (lf 1302663)) (lf 129204361715875) (lf 1486246156249423938) (lf 876591)) (node (node (lf 5838659603) (lf 11274616839) (lf 5838659603) (lf 5838659603)) (lf 8855301943827497287824) (lf 990910679573102740) (lf 141304224751809)) (node (node (lf 10537361557) (lf 117657945423896) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 745559) (lf 3457315)) (node (node (lf 99517413499043) (lf 119860995244116) (lf 99517413499043) (lf 99517413499043)) (lf 7121298999747529801888) (lf 136904835915945) (lf 3408201))))) (node (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 136353669906516) (lf 125906229469349) (lf 125906229469349)) (lf 9445602263833815416992) (lf 1117024664621465828)) (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (lf 1053944579064430763) (lf 981897982156300482) (lf 7584194609)) (node (node (lf 118208171548823) (lf 12483354682) (lf 118208171548823) (lf 118208171548823)) (lf 483379) (lf 1761367) (lf 141303956250817)) (node (node (lf 14832378013) (lf 131951596797976) (lf 14832378013) (lf 14832378013)) (lf 35738221977645) (lf 14832836817) (lf 3162407))) (node (node (node (lf 303109) (lf 3424599) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 128658162139236) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715075) (lf 62129722712165)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (lf 11611234469) (lf 15906480331) (lf 1153054011328954544)) (node (node (lf 88520954912905) (lf 15704580202) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447573) (lf 136903762043033) (lf 3514795)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 7181475939) (lf 3178801))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 40134926082057) (lf 40134926082057)) (lf 101716168335525) (lf 1026932878448541828) (lf 132507057873125)) (node (node (lf 46732801155093) (lf 12885426181) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 16174948559) (lf 140754200363224)) (node (node (lf 50031738707987) (lf 12886089792) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184565) (lf 1810525) (lf 3326223)) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (lf 105565935583390) (lf 1603336999258325028) (lf 3359035))) (node (node (node (lf 1679517) (lf 3309933) (lf 1679517) (lf 1679517)) (lf 58827831877675) (lf 44535120453701) (lf 9298240007368016167116)) (node (node (lf 7822122132367603810436) (lf 16107044869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494649641645356941328) (lf 46734814781461) (lf 208915598639164)) (node (node (lf 1946378261) (lf 16107315312) (lf 1946378261) (lf 1946378261)) (lf 1414163272302936090) (lf 121510733455517) (lf 3162395)) (node (node (lf 55528894275619) (lf 138551351017536) (lf 55528894275619) (lf 55528894275619)) (lf 141300197744817) (lf 15571148998) (lf 3359043)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5570601027) (lf 1117024664621449384)) (node (node (lf 270353) (lf 3473785) (lf 270353) (lf 270353)) (lf 3288703019) (lf 1053962173398212802) (lf 141303419347177)) (node (node (lf 1253401) (lf 1105992) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 1540278906820018198) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 102265856147496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311901) (lf 14832771233) (lf 3375401))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (node (lf 1035923583015338118) (lf 128658296356966) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734412161093) (lf 59930565189677)) (node (node (lf 82814444134824463330082835) (lf 139269) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685025453) (lf 14832738501) (lf 679987)) (node (node (lf 119309428007061) (lf 16644104312) (lf 119309428007061) (lf 119309428007061)) (lf 103366442524820) (lf 16711884953) (lf 3211529)) (node (node (lf 35736342749209) (lf 117659824472116) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 6913024067) (lf 3375413))) (node (node (node (lf 237585) (lf 3424613) (lf 237585) (lf 237585)) (lf 128105521160359) (lf 1630279) (lf 139104127639781)) (node (node (lf 83418980840616371454885892) (lf 14227767301) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226791) (lf 6107603027) (lf 1153058409375531192)) (node (node (lf 87421711769747) (lf 14228267092) (lf 87421711769747) (lf 87421711769747)) (lf 106115288604825) (lf 68725718605901) (lf 3178773)) (node (node (lf 2886000675) (lf 131953878499386) (lf 2886000675) (lf 2886000675)) (lf 175926223011888) (lf 130307766132901) (lf 3178813))) (node (node (node (lf 385041) (lf 3342703) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 12101424440460528091144) (lf 9298226494919463764140)) (node (node (lf 17044108140563) (lf 16912449541) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766697) (lf 1531270608053633044) (lf 17249050845)) (node (node (lf 4093911069) (lf 16912621692) (lf 4093911069) (lf 4093911069)) (lf 12819325083) (lf 16980353237) (lf 3490077)) (node (node (lf 55528894341157) (lf 15301640264) (lf 55528894341157) (lf 55528894341157)) (lf 141300197728441) (lf 127558852591782) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 138552827412566) (lf 56627600613411) (lf 56627600613411)) (lf 97322144410151951708749891) (lf 7315742763)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (lf 3288703013) (lf 6241787981) (lf 132507057660081)) (node (node (lf 10330320810210796666888) (lf 14362402902) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 29140480991253) (lf 118761685827734) (lf 3227907)) (node (node (lf 270367) (lf 117659019165736) (lf 270367) (lf 270367)) (lf 95509714830349899919622172) (lf 17248755873) (lf 3506473))) (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 131957099724906) (lf 26940786663433) (lf 26940786663433)) (lf 97926090784102505085681668) (lf 62129722662989)) (node (node (lf 84672462880915) (lf 10200743941) (lf 84672462880915) (lf 84672462880915)) (lf 15906349229) (lf 14027448523) (lf 3080313)) (node (node (lf 7969822190145161576596) (lf 10201735192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3422871575) (lf 6241869851) (lf 3260685)) (node (node (lf 10805829785) (lf 128654940913716) (lf 10805829785) (lf 10805829785)) (lf 7084401006900703232156) (lf 106993846205060452603936802) (lf 3506485))) (node (node (node (lf 368669) (lf 3359079) (lf 368669) (lf 368669)) (lf 128105521160357) (lf 56630687883331) (lf 139104127639725)) (node (node (lf 99516339626131) (lf 14630469637) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446959) (lf 5839151171) (lf 1925339)) (node (node (lf 120407060603027) (lf 14630920282) (lf 120407060603027) (lf 120407060603027)) (lf 864792845361676440) (lf 12839352759550854397980) (lf 3227927)) (node (node (lf 87650737709102135901454371) (lf 116561118134336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441187618913386528) (lf 129757943210148) (lf 3309885))) (node (node (node (lf 1302673) (lf 3506545) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 1477224663142137864) (lf 925743)) (node (node (lf 47830836387863) (lf 1187975) (lf 47830836387863) (lf 47830836387863)) (lf 7084346957107568115856) (lf 119311307415701) (lf 1153060608667254972)) (node (node (lf 6241624093) (lf 105563317338136) (lf 6241624093) (lf 6241624093)) (lf 35738222026797) (lf 139103053717709) (lf 3277089)) (node (node (lf 95119098552483) (lf 16643981384) (lf 95119098552483) (lf 95119098552483)) (lf 106115288670369) (lf 128108608659625) (lf 3227975)))) (node (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912532515) (lf 131956025983066) (lf 6912532515) (lf 6912532515)) (lf 111063963566275) (lf 13355929156955920744490)) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 7315628109) (lf 1153054011597586640)) (node (node (lf 1261025489527668744) (lf 15301927012) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387137825643986964) (lf 136903762043093) (lf 3350935)) (node (node (lf 10805829787) (lf 128654135607336) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 140752254009504) (lf 3244331))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (node (lf 1333088032240467976) (lf 138554572243056) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 125907840311491) (lf 68726792429645)) (node (node (lf 46730922074131) (lf 12080021509) (lf 46730922074131) (lf 46730922074131)) (lf 401455) (lf 1712209) (lf 141303956185305)) (node (node (lf 1269787) (lf 12080783412) (lf 1269787) (lf 1269787)) (lf 20804059158) (lf 12765561280206010400794) (lf 3211535)) (node (node (lf 12953329821) (lf 105565599039546) (lf 12953329821) (lf 12953329821)) (lf 9298010295745849426076) (lf 55531981545509) (lf 3424567))) (node (node (node (lf 1286289) (lf 3506535) (lf 1286289) (lf 1286289)) (lf 8560118005452542083208) (lf 127008023044291) (lf 139104396091597)) (node (node (lf 117108525703317) (lf 15435874309) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446953) (lf 102157552558725185994768402) (lf 2072701)) (node (node (lf 981871590655615122) (lf 15436226662) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120665752) (lf 16980353243) (lf 3424537)) (node (node (lf 93469629776035) (lf 126456722931776) (lf 93469629776035) (lf 93469629776035)) (lf 106115691389105) (lf 1892455) (lf 3440961))) (node (node (node (lf 1433735) (lf 3473779) (lf 1433735) (lf 1433735)) (lf 129205167055019) (lf 1486246157188956235) (lf 843823)) (node (node (lf 5838725143) (lf 11275395112) (lf 5838725143) (lf 5838725143)) (lf 434227) (lf 120960776315028) (lf 17249050865)) (node (node (lf 12684861595) (lf 119856968712216) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 6107619359) (lf 3178789)) (node (node (lf 125905692565667) (lf 125358553464916) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933595545776) (lf 136905372803301) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179a5d5c1530a892ea62578444974f117c2f34ba5895e112a5c8c047023d15ae0d081a9080515a62b58568953f0eb41974a9b85da0f223d8cb8b0f611e565c887931176232c54d88d3004e008c35e888f0e4a1e54014880108e6113c54f88df172a08fa5d1c5210a2d2e66070852b026d2e463c98b9117312e860e08136972322a445b8a9b11a61e4c5c98b910f2622a445b834901da22c40108b93119e038409b84ff0a02061c257806b04060cc254dc8a9116e14943c980ed1536145a5cfcae709dd2a6e465844f15352e7659986b4953700a40118a9a973721d44004a9b88e62a6c4004b9996fe22fa5cbc6250ba92e5610985f097272b9c5914b918a56233a5c7c8e30c56236a54fc02900462a7a5c6c2130bdd2d5610985e8965b0d343654b21869a1b223c9c8eb16421e4a42bc72b10ae178a3c9c8a9116e1e4c45f8b8d11a6200c013802506a60d5446388bb05fe0c7c3d887b70e421c9c3c8881f165a1b1c2968b54971b22a445b85270d9622a445b85270f2622fc013802506a60d5446388bb05fe0c7c3d887210f221b1c596c02700462cb2590c8eb0f2622fc38486fb0e0a231c4778b2111cd2e2e44e879096e7009c0118b8c904f223441347938f26231c5b98b8b16912e3610e823e971722a429788b69713229c4114b7396e61e4e3c988a9116e2b161a688038a5e1b2a3c9c7931712009c0118705158a239c45d82df1006090a5c4c8a9116e2e1e1a6852f0d992cb6596823e8f27234c45488b7069a149c365879316e52e1616f82428f27234c45488b7069a149c36587930d992dae2fc85ff165f2e1446f4793915222dc29380ed116222ac013802300422b1445d8b2f11ce0b7c12187930e461f7c1ea804d035a04ea597c02700462cbc2fc85ff047e237c5b588da958b17f456248a981f222a25c2cb5f11b52e0e1038b818c02175a3e8c8970fa12dde1da83b316ed2dfe013802505fe2b7a5bec2070c02191c2eb4af586862bd25bbc65f00d520ee44a883a96df0e6c19648af86860bd41fe48a996de03d407688eb11a600a401286b9110e222439587210f7620645bb851d119e13bc54e86af115e22a419c858505861d1e421871f80ea1c7c3a34b6f81f22dba5bdc38106c9200e465802900461e5c39388030a1a11ca5bcc6af09dd2dde28a88d296eb10642324b738e12231a5b8c2ff063d2dbe469852311a62db6076851496d72d4c5af4b698cb601aa3ccc7290f312d9e32386a296cb22343c94b6396b61b9a5b0cad7150d2d7e014802715752d7632d86a8967f197c59f4b5b94961eca5acca4b10352d5e2d285e2958b2b1446f4b559646233a5a9cb410f212d465a3875c969f0b3c0444b4d8bf21b1a5a5cb470fb92d261a386ca968f22743d84b458a461b2a5a1c7fd168322744264b3f8cc201aa59eca570f1d2cee08f8b3991222cde4228762966b1eec45387da96671c8c4454767912a1d9a598c88b111a1f7a597c5f90c0a237c10e88ba8e7f01d40a5873f0ed3225c3b44b2d804e008c10e824311be0b7c2fc88e696570bd42024b21804e00941c583230f622c843d94b298e7e19dc03a4b278f2a0f3c39287e0964b21742f14b238052009458e4b218e421c8c3ee889f079e1a1c3724b1f888601aa58ec4cd09dd2c6e1bd86e696331c943ca4b178d621ebc4538878962b10f427d46658cca01aa589c5fd16230d443644b0f91122c3644e889a9617148c584c7090d8d2c1e28f86cc960b147c3654a9d8052009454e4b038bea1b32580c7bb0e561e3c11f4aff868e1b22567c5fd159d2bf652b87ae95f72aac11f4ab7956e1e5257cc33915ef2acc3dd4af585ea101a579c51d0a292bc654b831a95df0dd41b14aed8e7e19fc03a47b98e521ee2575c35105ea0982574c523151d2b9e40c8ae58e422b8e44486b895c30ebc0354adf8d76222444e87b1063d2b76393881e95b71bf43654ad98df61b2a56bc4ef15ab214443a881c95a7207c568c8450f6d2b3e2918ac8959b1ff4565c89d10312b261a586cc958f29bc3da4ac58e0a19d44734ac3889e17b2560c63511b52afe53b86ba957b222c4468870957716942e34ab990022ade43a888e956b14a43634ab38e562a623c5c8850f152ac61b187c78e561f1a557c301155b009c012831e95572a6c3ca4aa9954a1e5a553c5f50d8d2a96393880295470d1c38386c88fef22143fb4aa18b5a1ac254fc45508e52a7626784ee95371c9444786ba9533221c35d4a978d7629d653a87b0952b133c4674a938a462a462fc8a8f8e0a1b1a3d0c86b0f412a36180838106352a2e17f821d063e178c3d78a89914e215a543c4330b8d2a162d285c49507110c27b833307560ea40354a81899e1ac253fc51f0a2929f62ec85d7096219740354a7b8bb2175c258844494f3229c3c74a77909a29d644e888894e71f0442ec87510b9088610f822114a329440054a71911e170c537c72510a129b607c833a94d7087419c4a698e421ec418e4a678e4220642764a5d801607bc52e45698ad201aa399c73f0e2b017438a873294cb089c1684a638e220304530c70f0015297e0058a5d80ba1c3c52dc8950e6129664438a57914e1eea32bc6570caa01aa52ac63514a70e2c3724a5180ea1c4c44b873e949f1cfc03a4a4d8dc6292e391889e949321e44538886948f036c2804a4583f20cc2521c0e10a01) (q (ReplayFast.packedGroup 6 0x1c3c13689630b4e026c04b852f0a5224dc4a5894f018e13342198a87127e213c42887230e4a227c40e84eb0a8e167c36186fb065e306c4b74bf386e60c6a5f8c6bf04da258c2d3809b012e14a44a5894f099a10cc54388510e4a207460984ea97d319cc4b34be5899a13aa5efcafd0675292e136896312962fc42d384cd08662d82524cabf150d222e1a586c88fc71334276472b8d62292435d470f92c61c3c312862b0c4e25bc4b3809b01321bfc352470f8e1e25ac13689630b4e1ca655f85c48e232f442198ad68e1f2f244b187110e1e18943138bfe8e1f02e413689630b4e1c3a390c7290fc51c4605c826d12c6169c4b7862b0e1f14a44a5894f099a10cc56b85c884db258c0f0826d0e421d74387896b11161cac49d81ed127e0cc405c852312a614bc388893691171c3c4b5826d0e421ef4445893f069a24dc5258943060e0cec07c8bc98a46254a525c70f12d609b439087bd111624fc1a68937069624ec36286c30eba0784525895301f2307c05c833317e6258c5e485a706e60e9c4b785c315cb1c9c6014a4b8e1e148c4b5488b8d8a078404c809503da24ec12e82130ec70bfc19c4731860e0cea395c099012a098c30285fd12ce19c44af47279496213a387cae504db258c2d3884d113609b449d81ed127e3024608872706e60c9c3878947075a25bc31585c3183a1baa387c96310f6226c136893b181625ac5ef8c110e4e1cac49b81ed127e0dcc35d888f0e4a200444587230fbe07940f5884d0b4e300c4b783a712862fa41e885a711e622c404581b11296011c387472b86e61aec44587230fbe221c39587bb03da24fc2d38c05068a251c1b981e117ca1abc19c8233079d1c9e136893b181207b449f81e10e4e24dc07083328e4f09b449d81ed127e07841998c0b12d62f7c136893b0d762244393876301721c4607c8c1e8e1f3094005870f0e221cc402e862d184f10c42e14c25884e11442394c2389ae298260fc11b008e252a608cc0917be302c4b5826d127607840f6893f182224dc35d88910e4e1d8c4a58047066202e407c811a982303841984be989b22fa2604cbdf04da24ec0f6893f103207844a78c1117ee3022608c96303c22134136893b03da24fc6058bdf0b4e21ec4a784cd182225bc2838be50a6130464a785a71821306e1b98c0297d30c3c3584be5825e2fa41994bdf92a6149442689630b4e2f944a78bdf12de30463158c1a97bf2134136893b03da07ac0f2895317be2f944a78937127e20644b185a7183e0c9c4a58bd1086618943138c1112ce151c610c6ff0ded307e605826d127607840f6895317be24fc19983ad06bd30762a384210a05306610e85e297bf21344b185a717be25bc315851d1831306e5e8894a9833252c5e8894e982b13442698a5e97bf09b449d884d1032258c28e81ed127e07842d3894f180e30545ef8966982f169c31684350b85305604d80970dfe252c21984f31827151c2cf4c118b4e170c27984eb0c5a3042605c84d12c6169c5f98c0a982313446004c0f823a30363dd88a70eb5302e2e186250c56189c4b78bff97fe259a604c4cd09de301e05c83309793026c04c86250c4e2f22602c96f180718ac3724c0191e622c404580bf018a297a5ffc09b01321be43524be9874e250c18386b084db21ec0f089630b4e23cc4588099012a022c5f4895f04da25ac2fe825d04c6084c361835106960d544a3893f126e079c0f782ff17ea259c3138bff1802254c07c86b1067a103c26c87bb00161cac387875b12961c4452d843117b5300628f894b0866253a5ffc84d0b852fd604d80990d4d09b65f4895f109a07844b18099012a09b45fa825d0426258c2dc884d17ea2ff44b3809b0132018c03086b9110e1cac3dd8339060e250c35186d50cdd2ff62d386270b852fd62d385fb0b86189c4b3426d97d2258c5fa826d12cd2fee28784690235296e0d880c302311c4e44b87128e671ccc03a4467889e143a136c6b511221c9c3b1888b0e4621c4443872b10461eec2e0823110c621342d388f31162252c5e88431129e14ac28e893712a603e452d833d0d5e0bfc287826d08ce0a5c3464a5b81f223cc458808b038e2fe4287846708d21a3408d811d052e0afc0b6822300ba296c3c34bf98d5e0cea5fac1e117d2257c04c80950bf6097413182130d7a221c448872b0e4e1eec411876317ea2fde219894a84db072c183830b03e21dfc388870f0f36002c206826d0c3d2fd64a788f3116214ac28e894b126e254c21380f9067a1abc0e5830b05fe143c005893f08d21c3c1a1811b023a1c444a381b10e9e033a5f9c94b08662fc6294894e97df0bfc19d4bed8c4a1a925f5c0c306392c760638b1c97d319e44b14be786ea0f425f2c51d12a52f8e30286a697c30c041ba831a97bf252c5eec62717a12f6e398805c97b30e2c5ebcbc30dcd2936526888a97ab13345e9c0c709d92f4621985c284db0b041364bcf818e2f3656b85c294c31c445304bcb949a206a5e3cbc711212f263548966978f2b742764bc58dc62f0e572889a97830e2c3734bbf818e0c725dec4331777170c5dcca4d109d2ede21985c315aa13aa5dac0750d021d14420886c900f2b1c2e2444b912a201a1ddc41b0946112a1dcc3bb00ca0ee25aec4c916b92b861d88ae0976712b425485d4976308a42f44baf837e15d42ce4bad88c2) (ReplayFast.packedGroup 6 0xbd46718913129e234420181bf03722994500867919a129962fd86a719961a84263806b01120aac5324ce78c9619340354ce582ea1b9a39ec73d00e9338e669870b1409338614f831a887711d423b840b0875337e1c986e699bb0b0c19c4cdb81860e4c18e4cd982ea0c7239cc05d10821ce266bc37319ab2f0c3724cd38ce6334636c8a02999f18a43724ccd8b2a1aa2665c6a1095a1a9a664c3510e121b242fe8605198f2804662c6751409330e29386ca998306fc20147138e26002a3f7c8850fdd32fe15e8338997b02e418e47ed912e1fb265dc0f912f532e644e889b0dc932de36a8a08996b081c5b74cb38c0a1b22658c6030d9132be1b986e4995b13544fe4b698c4a1a32334c65d16d1199e33380690cd11fce44a87f2995717142e585a9086d32a618383648cd7019c032866a878f06a453f43c5878e020c1e24ca78af215dc0354ca58ae615d40354ca380ce01a41db4ca186620cb40c480e6993f27341bd89e094f729ec01885d8976f16945db4c9d860e0ce264dc6051115326643d86b0992f07ec2eb4c95959a11ca5a7c041169d324e01680310a013246267870e991f147c27f4a8188662a042e18a6f10fd32360f68c851859322e2d285a7145d32265a9823e8e7b225439e4c85958e0c6a638c41b09112dde46e8b7713652fde01680310a051bbe136896b12b61bcc37785470ab6253c2668bf715cd2fd6180831a97e313ac56a85c684db1efc1364be98c561b8a40cc2df0d1909b663f896f0de609b44af809b012e151c4a78bf10b4214bc49b894b10322fa25f1c82910a303e4287481992be133422a881912b6026c04c85ff0d4d206604d8099086613ac40c881d113a21d43fe885108e631c4023896717c624ea5f8c70504da257c5f4c67512cd208e45388230a1d2d9e04d809916cd09b613686d70ddd213e31a884e9037223440d484f886615965e584ea84db1bcc377854712c609b42fa85f912b6259c4a585a70c4e213c2b2894f099a2eda427c6270b4e25bc37785470dc6227c446884f0b8610cc5f44bc98a1a11d2136c26d0d8e1c145e44be98ab6253a5e4cbe912c509b63798bc90b122fd413648f7911a213a136c06300c21efc33685e70de6141c47b807b08c610642ea826d12b52f262fa8bf112b51d7e446875e8de732143798bc912d5321e3838b48990b1bcc4b586ef0136025c2d0870512ce320e3398c6299030bfc63c8bc098fb0e2c0638bc1113e223440d87b3063a1abc2764c67913e1ffe44687fe8de7254c3df896f18ce259c2a386f317db1adc04d80991112227444d8bed0dc51bce4b78c6712ce026c04c854718fa31fc4a785890a2a03b44a586b91112221c44e88a71032226c3dd86e30676189435786a309d617cc3794c7f8ab61bba63ec95f0dde19e46314c7b8db6250a63cc89f18ef304419d47c58fca1f1263ac0c709e531ce00d845f0216146a638c5a50c6a2f42637c6350dc531ae21984f298cf1efc4b786ef0a8e1ad4444889d11363114631c6d712c51efe2af86ee8de710cc4ad46ef8136025c02f80630de61efc2bd86ef0b411efe2b787be98bb07b418f4c1f90ba20a23dfc95718ca026c379809700c616844b787bf12b622d447b8547183e25ac382870914fe259c4a385130c6a1b8c44d889d0fba19d44af845f18ba111c4a1850106f602c41e7801f05be24ec2fe8c61844a17a262ec6d9188f19cc4b14c1f8de61efc4ad896f0a8e026c04b85a10d6e29344448967113a1c2c44d89470dc62c6c3158c628f7f1bcc62e805f00c615ec4b78c670136025c2d085470f7e25ac60f8c61127d307e2a38c1f0a2614546358419188e1402635c8f700f6119260fc96b0136025c2d0896f0a261454227894b18de24fc60f85f30bee1c34635893a98df026c04b85a118c32f0c5e08c3f128e250c3858c6112cd307e4b7896b0136026460f86b71112227444d86e30c4a1a8a60fc96b013202543868c6b12760d0c60f4c6b98d6025c04a8c470a0204f435b8421126e2006447804710ea2002635c3450d6e311c49b888f0a02011c43a84211003200423947bf8136025c2d087050e1229fc4a3896718d6250c3df8c61988a31823dfc0ed0f7e259a636c5f50bd131ae0768b1b0f7f227c44687bf0cea257c2fa8c698bd2084c19f4c6792ae31962be895298c7258c36c894298c31b644b14c5d8dde317262fc45f0a2531763798c5b8136025c2d0487390ea21ca628c6fb0d8d1bce02f80630b1231444a9851d0de615ea62cc20715a317dc2ec481f903e2b4418e46f38136026436886f312c61a945f44c5788662b9e57384ea98ab189c6274c5394ae205a628c57d12ad313e2d385c48e831d0403a4c4d88aa143a625cbc3188931262f985d4988f01dc47b80e101b6042a622c6290dc5310e3ee83d097172e2c44d4c418c4a175a61fc3810dcd29e6358823f14f221e2526c6b70c6a293261ec37317ad30ee45287b9063530e6070813c986f0bfc18d4c2f817230ba61ac0db066530ce1af833098630d64070835e985f10842804c2d83da2a12615c1ed0b8d30a62938b2c983f081c1314c1d8c4a170a60dc0c7063d304644687be90b7223442d4c0b83da0c6c5638a869813031c5e3cbc70d75301641588450f852ffe1b986e6956707b41914a4b85be0902392cab310451c8e5c488868e1f10cc275426d9496))) (q (ReplayFast.packedGroup 6 0x13aa6a2c4d109a629826a1c9dd0bea277a6a0c0c712e134fe0768a7e9a7b137438b4d3b8b8e293c24e87149a73191402e88689a6f102c22d4d358a3e1b1a699c95d12421cca698c1ed185f2d045a385c7185e0c7a697c5b30437136c3f441d7860216b43f484dd09b6085c33d87410e2e09ac0f181d6842f086c10b8a509a5b148427d4d2b83c22f82694c5d90baa0ad41054d279346343c51e4d1d9a3a13fa692c4fb0dee110c5704d2386fa07a418d4d218cea286a68fc4dd09b60514528444b88fa112c5ed4d1d89f602e42e6831d1a370dcc37b4d19884207842ec4d17897e11b268ac01d03b229ea689c455135534462ff85d69a1f0b7c1e74d0d86a61b3a685c4bf0d3d34262fa85e69a0f110420f4d058b8a293c3168714854717e4364426783d60ddc16c82670545340e0a38a5e9a0314b467a4cff8ea21cd267ec49f17b5255e4ab8017002600544174cfb85be223267cc7c5067133de18087e899eb0d4c36542a38c5e0a8a3abc7570e8111661098240801700ec22c800b0ff133ce21a84ea912f0dd444b4c9986f60f3a499cb0f180524be07183ab065d24ae0238242924f19a403584430bb5248e11485f0923f010c01f85169237322c48bc62b0b85244e2d385c2812b244c51b862b1451013604a804c922718a431a8a26921f03e44bf490b8a02062c27d48a78032229a483cc3f0dc618d44d949038c1e17a247fc3810c6a22ac47dcb5b0dc923d6033815c91e3010c02085f0912b076c44a48ab83da2a32453c0db113b0cc419782b30419225e18081ed06352256153820a911b0c1c10e8339110b2cd41e7488383d62a1200fc8e9003d220646a888290ff2344440487d919221fa43cc8f110f921d6476887890d7239443a4865919a21aa424c8c110c9211e45c8848908b2384423484191ba211241ac8bd108120c64628834905f236441847d9916620ba01ec02b007900ce4568032813300843ec4089858a0262026c02b0099012e015804a8093023401a8048802f005c0444015802a0222009c0130111007e495801e9107245c00f48819226007a43fc90b003d21f6499801e90f324bc00f4875924e007a435c90f003d2196481801e909323ec00f48479246007a422c91f003d210647f801e906b241c00f48319236007a417c8f5003d01fe03f801e80fb01f400f40438086007a020c041003d00f601e801e806700cc00f47d99156007a040c081003d00fe01f801e80bb1f6402e400b8fb2002a3bcc7d90ef101d642080748e37210438d473790d61cda38ec86b0e391c6643587188b6f22142db4717910a1c5a3c1c8850f051d5e44287568ea322143a8482b912e219240ac8971069202644b88088f3b225c3ce4781912e1e023cdc8950f351e1e44a87868eab22543aa477b911a1dea3f4c89d19311d1644e8744815f227405747e7913a20c23e4c89d0f911dbe453876e8e93229c3a447e5914e20ba3a1c7e50e851f363f287cc8ecb1f943b24417908a105a0bcc84502f11cee422873a8f4b211441542a390ea0a8a0ebc87503ad1ac644186b08efb2204358477b90fa1ac23b7c8790d611d3643f86b08b6f211c2db474b909216da26fc81509bd105e3f484168e931f9c20b42a38f4a0a8a0ebc77d03ad1d163bd81d682f31dbc0bc40af8e9202ba3a1c74d015d1cee3a580ae80eb1d1403a47378e8601d202ec73b00b91cd639a805c8e3b1cdc02e400b8e3a002a38dc71b00151c6638c800a8e2f1c5c0054cf18b4e2a02541c0311505088601c822098e7005c6394b778cb22dda677c60316212ebe3818bae820300dc08042e581220b92171c09105c50b9e04882e6836b023c0da41b3811e06ca066c0250199033e01280ce85c3024417041f5804e07d20f8c02703e107ce01381f2844700e4111445b8076116a22cc03b08b110e60148438886f00a421b44c38126130a024c0230091034601280d0898b024c26240cb804a032a671c34716dd026604c8ce2996b0d0c65a4b678be62d9a5bac04316e92ea60188ba8974b00c45d244638086118a232c04308c911260188448809b00f402644cb8136132a072c02d01c9039e01680e681d300b407442f981320be217bc09905ed0bf604c82fc8387025c0e1404b807a012a085c03f021508b6020822c84570104115410d807e0432222c031088903ae01680ea85f7026417d4211805e0842117c041045d111e0188446889b00c4226420f805e083a106c02f0419082e017820a98e3128c63843bb80620eea2f7c6030d99119e19f833b04261abc23385ee99c70a9417d489b8ce6280a3ddc89b1226253c1e083c30112338c3dd8cd305ea17ec676c4c70d4d2a8623085f090f7167c2cc81c10a61213644e887b15411eee6638a0119c6226c489894f07820f0c04484c719da281c677834f068625ec4d682ff05ea28044a688cf12221a9c35286b713d218043128889110e27fc44e88a70b4a21343dd85c306720cec213819d01e20882677c913129e226c1e083c30112131c17a8cef129e234433c86a519ce280a677c39f037e101a676c351196506ee0dd840699a7334c5024ac384262b0a675c31b0f6722343d94ce98afa27f2431c89d10c532de26a89fa94cb13242cf489b996e334c50282f51992281c35c8889113a226c671894f11a229941b9839f073a1b94035862509921a92532ccd3140a) (q (ReplayFast.packedGroup 6 0x7b418f80b912ca239c49486d3143e39d45028d91150e1524531c5a90b56298a0ebce63142627d435b8889168e348c5658891111e259447389290da21b4c51b8a1f0b02075c5188d530a4a14744c38a0517d619f47324d538da6287c3688a3712ca239c49483010a2a144c07684611cf22814267873b1aa61fa273cc56f09f6166422184ca9cef28fc4f38e591662384a39dc4cf060203040a3873a91b31b4c46c4e758ade13fa739c03b006e143a738c243047e0af41724e638afa398a737c05d1025298e1808d231ada0c7c5318bda9cdb10d431b8d5a9cd71b445134e6989aa398e3698a1e9bef0c046fb870d1a4f398c734892d12d2349c4f24e698d6e224c3908e130ce6399e36889e09ccb1cdc527883f0b0a133c38a842f0a9213aa731c301147a24a4473896513c60dd435b8889168e1f246918be1063a0d941b181e3033602840b382c100ea1cdc52787130f461db41378d2f029537de18083cb0e0624c44b68a3f1cb227e4444888f110e22445a387c91736295c59b8d231c72398419d8c9d042a0674161867300ea1d5c3d180a71bed398651f857d144619cc36b8a3a9c7323bc4b6893117d62f2450b86771c7228240638b91032e1cdc3bb81b49c73011c28e85130a2a113c0768475023a13040cb8e3897932fac02385830cee1cdc52787771c2a06d42608bc90239349e69383751c631f7c3ee87b30f92348c5fa83651c620d8a72fc9d7112e27fa72ec9db1cb7225c50c4d2793ca0dd46934e598d72290272bc5f90d9939561c286e69ca70b6c3464e518706393e31e86e48f031e04023892b01e211cc0fa84270e25393615f82c30481392e14f86e49c93090411f829705c9391e31986e49c8b17d42eb4e43843a3272720c4fb1957106c25184468fdb1fb438a81eb195538fe26784ea9c7b02e42814e3b813e040271cce15149d38de29084fe9c6b381c0d94dcf83aa373a6eec3010a8e14dc647836501723772719c7b3063936f60f68dbd1b4138c60f1819b058238be52786731bf538b658687bc9b7f0b843464db9860222643e3836305820d9444f87b31c4601d439b8a4f0f461db46df84d31b3a052c0f18db89c5711142ed4b5b96b630fa714cb5b0639389e5a38d969c3b18f431a8e1d0e2938965868d969c47009401383209c4319dc13787a30e721b5c4b04e1f97121fea70ec8db0bea237a70dc5270d99385e0238e169c3336743f44d9b8bea366a70bcd6108ea109422d4e1597d6348c38a4e1386ea343a708c6470ba9383e3cd826e9c1b17cc32c85d69c1728e42d38a2a98bb02e462e4e09808e11ca703c7370eed38160be80b301c9380e3e487dc9a6f11d469b84769c03087435b8a59193937fe5358a1a9bfb0c046fe473f86020c741b283630182066c39f4dfd86fe33626fdc79d04dd37e622784749bef09bc1b54df583c60c7a5f5c30106fe2faa6f9c3830dca0a541b14df19bca32a26f7c641110537b61b18367061e052a57cc21d15f137ae1838d969bd324fc0098017002a21226f3c8890f9214dc1b24de58332029c0a54de3808e04726f0c7690295377e1808381187e1b9424f8ab1106e05ac0ba83651bbb0c746edc7b30f951ec61808381187e1b9424f87b1106e05c40ba8cdb16a2047a41bc5570e3a20da3d8c1e91a460a6c3d882429bb3005441a4dd7802a21d25efc79317be2ab2558c301156133fe67f80cc9bab1c9c3724dd38cf228ca6e8c0b9191d373e30d826e9b9b009401188a90235372e3db8b37023537265fa8d231b8f078c52f4dc5888213ea6e1c3011a460c7438e80a10eda052a6e0ca971a4536fe180889f11321ecc3bd87c706ca0d8c0ea861d04de015c0f4814b1b7b03041904db786020e0439b873d0eda36dc61f86e50aa615545ed8ab19a460a5455887ae9b6f0c0444f88990f661f1c6db83649b7718741374db981920c826dbc3011ada0c74060814a9b6b134c06084ec9b6721743a64db18b4a302a214c73d0852293a6d7c5a7136d36b64dc8675136936ae4db8673137136a633989b69b4f031408f4da5886611ca6d1c5a5150d10a65ed84290e2536862d585a90e25367e1ba83010f5e1edc5a387c715ba1f741b2836307a20f3c0cd82c102ca0b6439e8a4f0e3e1dc45ed8769108606cc0a58585018e13643f1849b09dd367626884d30e25366e684845f14f536660ee82829b2f1ef45b6833a9b2b10cc2774d93811a02441214d91886613ac3558a869b1f0afc161823a882310443f44d8d89e6351421a8bda9b17134c0608bc68853134421484ea9b132ccc3e54757867633743ab81009b0f35d41374d859422330c4c24d838866172a6c0c67513bd350e4ee8d430bfe19d44f14d7f91ba193c32c88e50ce623a26beca291af719cc5134d7993c219cc4f14d778b4e2842661c353198535d62688d738b661dea6b8cb4b063935be07c89709adb0c041bf8d6b81920c72020c017002601026b4c04704810da63b4879d04de0da4050814a9acf1e745274d658c8e357a6b1c6530bb5358602384769abf17cc2eb4d3b83da1694616867f1a7534162d3867d1a0935760f68a9717e9356e0f685ca9ab328fc6abc67514691cfe160873e9aab10cc4d54d538b0234bc2da87130cfa293a6a8c54919e5348e1808d229a9f0c7c273c6ab09ce171a6a6c675143d352e5cd87609a932b1c18f4d479036) (ReplayFast.packedGroup 6 0x239c4948d7315630e041808ab1113e22643d987c7151a0c74691836306ca078c060819b05821d0403a87170f46361a558c381060230fc37285530aaa2ac439c871510ce372432188ab0f5e1f1c1b1836503360b045274dc98602372c3d98d75063a03046e44dcb8f96319a6b9ca0512ca239c49483810602372c44f88990f661f1c546831d1a460d8c1b281e3017202840cd82c10e8201d438b8e830f46287c137853d1ae5372e502896511ce0e0461f8ddf0afa37745094b51811e24d44a68b5112911e4e01280230f262ab46e588b69b8318d4346442383aa370471784231bf625a449688eb07020c042be8e5d142a227c292851d0f6626245df8a06884737ec4b4892d11d60e041808e39113e22643d987c71c422a3418e83650cee281c0f1819b0846293a71ccdfb12d224b447583810602377c71087af177e36dc4c485830a4a28525a8c0c7177e2d445c84e2f9b8237ec4b4892d11d60e041808e390b02397444f88990f661f1c5468d2306c619dc0f18e2e9cbb160461f8e510a9e1544594c715165138e66e08dfb12d224b447583810602288471c889f11321ecc710831d140e02e47414e399b8237ec4b4892d11d60e041808ddf1b6e388e0cd819d06ca31dc3e54db78cee36da710c38106021f1c1b28677033636da6fdc38106021adc4448b0d168e1f2461f86e51ca2388c18d8dfd0c7618a40f1836306ca379c0cd8dc31c4225526e0c381060228f447389651aba1ae46e08889161a2d1c3e48c3f0dca37f424f873910ce190c633c61706c5108e3a08969125a23ac1c0852b13ee262405e8e150e2e18ec26084230dca319c6b04df78f9a22926c2caa908e107560ea8df69acf13bc68ecadd0ef9298e0e0859c911b12a42654369899a26520eac1d7060236140ea893112da28fc4f3837514c5075618081d5111a14bc29485230da60da44ec89fb12fa0dd47098b4b177d317625b84ca911b0754369888d0f6a2d1c53787dd1c2631744ee8c551ccd317637d8dfa911b0da437d8301111a160468e8c5d1cbe133c6b38375112e384c18e8bbf123a25643ef80c118221d5a6b3c301155a25144848e8913b931761808c5d06ea0c7405c8e7498bb277462e8e749a3b160469186fb06022a9c68e8d9f099e37ec1ba8e1317ea1f7c3ee81e30ef61f241b186770c3a19d4137892112ba359a6fdcaa71b01367e33a8a009a3b1bec55383011a3a19d45074d1d8df6347469a488d9cba2a9c69043698602160c2be89db123225541ba8e130fbe1f743d987c917ea0c7469183650cee078c0b38a4f0ce60da20eac3011252239c4b289e306ea075429785290a46261c5028a13177e15f46cf41d593c60dd44b2892906021b4c50f8581111a1ebc5a387c70fba0d8c1b283cf0a7a0b0416c876f149e18740ea8dfa911b1bec363837512ca239c4948301112e2fd418e8a2903c62a9c68e8a31140a133c060888d043a0b5464e8a4f0f7a1c4c2d787e89b0b0f2c3848d85147e3a0471c8a2d03da39ec50b87090602330c4c58e911c4e0c7a748c0b9018e28242898c8f0a0215b4747c419088d39ee2be8a230b061c241e58e811c7228b4477896d12620c0474787af14ae0cec33b8e7a9d1f07b4477896d12620c0418f80b91d0628242668e889d07156c27f4e8191de25b4498852f0a52148c4c58a09142e27e406385830cee293c39b87771d021edc56e8b3717aa2e440b881b49d03031c6b68e15036a13042178b911a97352c6b04e39954e355a6c2cd851c7136560638d949b0b361429186d11cef3a043398a109b0b0c0473b8e810ce636143d78a57067603b43688515142136163688d848e8f1d1c2c24e7b949e142c07e8da10edd39de3688e630afa19cc5088b0b0cea17d45174e638ce639ea71cce390a46398c5094e698b4e302a71cc6d1146e38e451481ed0b4e1c2418086cb06a6261c73b87af168e1dbc7348d97142539de180831f0172031c73a8a049c731c243688a370d8e17d433c8a309a3b15bc68e4d858e12289c6c281ed063e02e40638e75140531560f68c549c632b4c27741d783ae37de4d089a50da2349e339899e83af075c73b83011a4d298e7188e1283af37dc18083cb03ae298c72c89f91112223c4438891168e2e6c52b8b371c72262c73081c1142e14942ce85a109560cec26580ed09721462531ca631d053a2659481ed0602348c6b6831f0e2a03047368da11d0b29bc3a64e838da22ebe3398a3894c73a0433986b7111e2c645d78e7f11122d1c7428a630d6e22245a38e85111e2c647468e7f0cee348c1808aad159639ec2c08e831d113a3601a8039123a3a2e0f6823e9d131adc4478b191cfe22245a38d2306022ab45a089ff12223574527837f0e2a18dc2188d5a9d0f031c5c84a6386022d1c5568b41121a27bc4f481ed1cda0c7c2738a630fd13a16180856f1cd607b418f80b90da213fc28e8a10975f1adc33b8889168e348c5658673175e0c0455686d11cf627cc492896114061604741cd6d1cc92ebe2b78baf1a4b025c04d859e975f1b4450888e50a3a34945d786658cc61992740c6730afa39ea73fcd9303da256273ec6d1143939ee36886d3143934962b78d249cf310bc2364d53805a00c4468856f0a09075e1808a3d147e27d435b888916822b2c5a38e631426075c51481ed063e354c292851d130e031c5024d538602)))) (q (q (ReplayFast.packedGroup 6 0x14ac6a941d78022003c006887903ae21fc2b78bf683af0034007801110f221d478f8849060e00c401780c715ee0ce40eb8adf11ba19646af85dd108a180476641d78022003c0068875109200c4017801f0cea38640eb88e115a2237256fcadf042622cc456802b0022003c010800d005e071c0f781ed117a0bd412e85fb0d7623344228889086616945a08acb168e13bc27985c31ada351467e4e19818e0c1c45988ad00421ae44448887168e295c18f833b0672071c0ce8cdd01e2293c6d08e1891b3003400780111d8e236443c4ecf8a3e324a46cc00f001a0044462830711b23b3c7958ebe9d9f003c00680111e3e212437e86d111ca1b1c767867910893cae291857d11a9377e1a98dde91b33c6c26788d89e370044007800d10fe14a46a94ec7918a3b1c4608f2b1e3623b2795cec711820c1c45988ad0d7222244438b33161a1f2452b833b067233740ce80750f463caa796c5530dc53cae1838df3005a0044007800d005e0cc4199834306e620d43728363042a372c1374ec78022003c0068ec710ea0e0418388b3115a008466a86b911122c345a387c9187e37cc6f38dfd093e1cfc41b4ec787020c1c008800f001a3b1c29185290a5e235446888471e5303e4769c0c71d453b1e38483070022003c0068ed306a220d4002830716120e04018802d0022003c0068ec69da70e04018802d0022003c00686cf1da63b1e763850110fd3b4e008800f001a3b4c00f4ddf805a00ac6ef4f278a5e377a1ecc33107b20cca792c7c506793b5676a87c29e43133c7904f238e3a1f541ca4f21818e399a78dc02d005e3c6a78fc02d005e3c761d683329e370d1c1984f19899e13b278bc3d502de0f3a78ac495092e2f92789cf1107a205c40b687e29e2305dc0b987e29aff23746bf85da9e1f133c6044f0d87023352761c031005e3b0a785c29f0e653c265868f030dc53c1e274831e9e0b2a1c4324f0395961fa42dd84ea9e031ae443a4eff8432293a77ec1c1080d3bee015802f1de93be60f687289def06a40994ef585ea098a779c5231de31c245a44eef8b4a087464e87bd0f822d0458c8b9b0b86090423b862505a612fc3524eed8b5216ac5304eeb84be098c16382fa9dd32b2c6cb4ee78a461b1a718c433150e0c7c3558e30903f207c2794ee58a4e3b8e1aa86ca990b32146ad4ee18d5613ba76fc5a90b56297a76ec59f0d7e166a47dc8fb06393b1e2ff8ec711b93b6e006802d005604f476cc139036e0432769ced303a93b5e22a877d1dab1e944284ed38bfa19d44224ed18d16090a767c011001e00342fa85f90bfa237400f8e8510692fc621981ed17e13b3610e88349d9718d400f4ec995a613aa763c011001e00342fc8605108a20d46d888cc9d8b10d42168a5e9d87189431a85db11b93b063b788989d7f1b4c4174ebd8a3a13fa627c1ef189d3aee329865100d53ae610e85af067a03f438b4eb781c20cba75ac06700ca19ba759c3730665307e2878c1f0bc53ac610e80f908aa2144416c82d1d5f1f1419f445788ae29421dac3b3076a01aa756cea50675314e19e8c5309dd3aae44f86e49d5313340638ea7903e13ba752c7e90f793a8e19d8a6994d21ef2750c2070bad3a7e1c581ed1d3531e617f8c7914a53a162d38e8518a91fb626187ed101d3a761c781b107ad3a6e47b87b31d33171474bc6ad0635112e74285c2882b1f9c3f4853f082a1864249844a9d2b16ac181877a94bb079c52e4e9387223a4632086e49d1316ac18187e89d03295c3b7833b067216bc0788e7b81ea0882733c3810a96397e18e8ad309d939761a28b6e9c7b0694085445189ae11442874e39817a0c1418e4e2f87161ecc47b83230636030c05e86ad060617142e3863f0c82109c52f4b1f89fe14040c68b1e9c47173c2e884b49c4315bc2cc4dfb802a005c01f4ddf838204f26eec02d006214126e4c4c70b31370e2218c489b7b024c0468477129136e62108e3c9b6f15f45064bdf8992168a5a8c2f308052ac605880e488470bcc35241d583aa001421189a094eb1e4c1b147ff818e1ec635c8a750639108e47e893907020c0433b8673133e108c44f88990f661f1c1b18365033601d43d18a8d0f270724148826e884723f445d89391cba1b5c4cc41cd839a07ca002c1d50602108c3598ab10ffe14bc29485230f260c041c08b510f62001444f88990f661f1c5df836511f225f40cd857d1b7100161c08301187e00142a587af177e23e44be85831b6d1ec6180838116a224443d88bdf1b0d31066de8a4e97bf0e041808b0d0f9230fc3728e511cba0d9431d8bc982d620da3ffcc4107020c045e487ff17be00143d78dc2800b30fc2aa8e510aa61ce43d183810dca18a42a583010f8e38841b18677000a09ba6e1c7ff187e15547288bdf0aa61c7441f83810a960c0418e84e51c46370c6db858506ca00ec01b87cb104e143a3ffcbdf18821ffa5efc6b306022f7a6c3c7dd1c25310647f838112b219d44ae8aa70bea1c244a28e130fbe1f743d98b0d151a1b940f08c408fff0e0418087ff1793227c44c87b318221f1c5468d2306c60d9433b81e3033619cc13787a300ea00dc19d47ff870230fc6ef857d1cba24446ee89148f630c041c08b5112f624444fd89e90afa011c3d8889f0ebe1ecc3ff8bc89ae71c246804ab19252239c4b28d730a522ac45024d7392ca) (q (ReplayFast.packedGroup 6 0x1f745868bc0882b075c464800d001e0044415887907162fdc45c84151102149417f88b3115a00b40158adf067603b409a81ad07a21f7c3d9831d1e5e027c3ab4adf871622cc45680210f7a30445868b470fbe294c5e0831b1b8e0f4414f8ad1893e05c4472c2bf032e1cca436c6b1043a33e2415cbf711722b440068011001e1054440852505fe1b44369851511ca20bc07684cf1d5a169c018802f1afd10566718011001e00345fb88b9082a141c2978edb06aa20d462988d1099a0bfc0eb88c915be21e42c1882b10da0ce2415c8b3115a293c415838b00421ef46088b0d168e1fa43ef8a530dce0c6c3098c411b8e1a1c14f85530c8521b6008800f001a2fdc45c85071db60d5441a821d11c2085410988b3115a075c464858300ea21b4527838b05fe00b401580210676324c07e81350e2606b41e887df0fba1ecc6ba8b0d19fa1a0452985e90c7638726efc7b318221c8418d83390466371a671c011001e00345fb88b9082a141c2978edb06aa20d417f81d711920b5410c833918221f7c67183ce9b8f0e2c1e74d6b83d2371a67ec3891ad532fe35c8b3107a110565fb8c5311a20044007800d10ea0bfc0eb88c9116622b435c8889110e224c5658a570e420cec78980ff082a0f441e781b3197e381a20ac1d711921ae4443800d001e00444448b0d168e295c56588930e423c4c17f833b01fe10540eb88c905fe22cc45680210716294c5e0831b19ba154c7854c9385fe03b419d4c5397ee22e42958c9297f717f43664bf799fa0034008800f03ae232417f8bfb10ea314c43c8ddf10fe151c5fb4c53801a004400781d711922fec43a8cfd0a8e314c17f8011001e00343ff8ebe99fb0044007800d17f621d467e88d1018e3bec41784cf178d3bee006800f0022075c46482ff17f621d467e88d11bbe1b4c43c4ddf87161ffa67ec011001e0034018802d19fa20bc2ad850299fb0044007800d0afa220428e8c9297f70bfc008800f001a33f446a80f917f63c6c6ef87b710c9377e0eb8ce311912fee67e88d501f20bfc0eb88c90022003c00688790716377c29488d1119a1ede06384cd1d520c743d787b717122cdc5fd4ddf83ae2324006800f002221e467e88d501f2377c2a38c809da718141ab4ddf83ae23241c58cfd11aa03e417f8031005a141476988d09aa7295c19d4cfd8a46324c46880c705fe075c4648ce31c4e0c72671c011001e00341c5841586ea105443c4c5386ea105636a883083af0044007800d03ae105467e4849900e0c7a20ac00f001a004420a88ed109221fc018802d0a521402424c00f001a004401781d7082a23b4671884905fe314c46e8d53108e031c4668ddf0c0617d441a8845008e08747998e318236303419e4ddf89c200440178a7a9aa710546ef88ec98a7003c0068011005e075c20a88ed19c6212417f8d5310aa1ee4629883503da0c7c0638e3098a70044007800d06a23c1400f867511c2314c7184d53882a23b46a98e319172377e2978dde9aa7003c0068011005e075c20a88ed19c6212417f80c71aa62384629883510ca36360f68e3098a7031c17f88b3115a00ac008800f0042003401783510bfa097c77d8213003e18d447d839307223cd418f81e718a61b8c44f881b1b1a13b2629c8b3115a00842a98bdb0e123514367852311aa233407c843318a53cd6008800f001a1ebc52b833d1e6703b407c88811e63148c28a4d538cea23a46a988bd06a23c163028efa9aa71694008800f001a07b4782441583ae00b4017841511820e6c199441583ae0044007800d1aa620d420a88dd0daa21e417f88b3115a00c4008800f0042003401786b71112221c5868a571e5e10dc47085d90be6176c00f86251d9a1b8c37285470726337452787150aa63afe5fb887e886f1adc4438a5705fe29aa20ac011001e003467e81ed05fe0d841e588b300421adc444888f110e224c5a08b0d168e2c6452b8e93063e0c6c1c98f2b0e2a2f6c39a87a90ece1fbc7978415018e02f40a48ebf0d563be42e38635081e10dc4958cbf05c93cbe0ce833a9e5718fc6ad8f1f89361b8a20ac1ed05fe1adc4448b4706360e4c18f83610ece3c7c20a84fd8142052220ac6b711122c34749802105fe2d1c18d839311661b8c31f87350ea20c7c5a0841509ce3c0a20ac8b9116600c40168011001e0084006887f019a14ac0528415105e156c27e4f1f83da0bfc35b8889168e0c6c008800f001a1b8477c85a70db221aa75fc2ff115a00843f48e890b52298407880bd0e85354e75f854717ee354c75f81d70022003c00688d10a961b6c4174ecd8722393a763c0f506751c8e35c87230a1d3afe6a98011001e003476382f50e163afc4324ec780620044007800d005e007c52688dd0d6e222458686e30c4a176a75fc031005e3afc46e86010bb13afe17f88b30022003c010800d0d6e2224447888716822c345a38b9b14ae1b9c3718e930726189431f8bdb0d4a1a8425f85fb108a16943f48ebf063e079c2e0846d115a00842298a6101560cea75fc5a514ae0bfc4568021014a0c642e3842714c2087c19c4e19806200bc30085dc9aa7075c006800f002233f636a887891b30e5c3eac71d0fa9075e4628ec711b2075c45c8011001e003443a887915ee0704183802d00560cec07681350a4a235456fc011001e00342be8ebe95a30034008800f10fe) (ReplayFast.packedGroup 6 0x346524ce7801a339a650c00d19412cfe0068b3e95c300345704569801a15a253ec00d14f901ae006806a8caf003432b4f058962111a780c4470a053bee25184869dc305fc0ae4283854e0a0a759c00d1d653b6e1d683e103060cba767c6d507913b0e106832c9d7f0bfc5784eb38cea23c44224e19865e0ccc1a5820c9b3b073c11146ed87161bb252ec435085a297210bcddd1106363c10b4883950a220c6ce4217842e293c11d829b0e29381e0cb81189bbb07ac6cec1e514bd36360f38303063d335e2668b77818e23225adc6050d9d2b5e3028a8e91d32d6c54648e1901e23762628d6091ab1904468c38d0dc923262198ad710e923061c381ef064522f62a38bc09173047411b83d4916b10cc7044415808e1052459c39301860c8a456c54b15cd21d60f68d8d0d5a2a1a42dc4270b52171a345c4c70d3d1056229847283af13342874031818e33e2017c3cf005b1b94015cb0d0fb900860dc859a802307440e3831a801f0af41e7400d916a00b4008800f001a00bc20a88c111aa21d434588e9005623741998373004222f470c862516ee335443c4021802200340078031108a1054460802d005e0ccc1b988d510ea075c46488b3115a008435e88871126295c39083cf07a20b6416a821d067e06546ee88b902e2127c39940318056237434588e9006200bc2f985d8874f3014287402b8022003c006802b10c90a5e18584d30fd100ae0eb88c90022003c00688d510ea1ae4449872119ae0f3c4448b410d160e9c45c82bd0056216c21885cb0b86071c11985a504460b8c3c587aa80570044007800d11aa21d466b83a71172084c0eb88c90d72224c39083cf05a622245a0868b11d200ac017829705b22a1445e88e10bf6097242dc1d711920044007800d11aa21d435c88930e42335c1e783a711720af41e8888916821a2c45980211b3a05c438a87a910b60b8c46882331b0522e6008800f001a235443a86b9110e295c20a88c1193a20c466a88b8874f0044007800d11aa21d40eb88c90d72224c3908cd707a20f3c4438a5711122d0420a88b3115a008414d83a702e2127c39a8bdb0f06381c19f8339032a1ab418583090e2e109c2e381f105aa1cf2703c8b3074e127c01081d711920044007800d11aa21d435c88930e42335c1e7829b07a205c438a880f0f52223c5cd868b057a216c17188d1046e10cc462c4c508ed0e9e0eb88c90022003c00688d510ea1ae4449872119ae0f3c14d83d1110e295c4478b9b082a2304016802f1bba367421884990c7e11dc43c8237074e22f419888c506920c1c423811306753676008800f001a235443a8cd71bba075c46486b911261c841e883cf1b3a216c43f4ddd8022003c00688d510ea1ae44438a5711122c3420a88c1193a20c437388b9874e21e242dc8b3004222e438a87a9005a00bc20a88c106621a2c46a885b03ae0af417182310a560d7a45cc85b03ae23240d8852b11713676008800f001a235443a81d711921ae4449872119ae0f444438a5711122b2c5a088b3115a008421984f309d605b435784d309a2139c39a8339038e1c5a66bc415118200b40178eb28d170044007800d11aa21d43458879082a2304016802f06663b0c66b48cd99ae0cca345c011001e003446a887503ae232442d8415118200c4016802f074e0cc419988c50d7a0dcc1838889111e221c4498b4115962e6c52b872106760f3c1e882df117a0d2442380f90222044c440851d11a2233433a88e118b2237421988ed0d1611da671c42514bd23b62198ee117a12356008800d001e216c46a852311012356008800d001e1054460802d005e0cc41a68847069620d442d86c50d8622cc4568031004203e42c1852911a2233402385d911ba10cc46a833f0676085410c830b0e821c5c6128e1f08a1235602387bd0f821f0c5658b9b166e2f946b0811d0a8e12fc0d6859e88cf3044413846690b700340078011082a230446a830710620e9c43c802d005e0cc4199837310b6007c4768ec30dc923b60eb88c9082a230444f88a516661c8435c83cf11da0b7c1a588bc90b71054460802d005e0ccc1b981d711920034007801111aa0c1c41883a710f20c2418586ad116622b40108d9d0dce227c452885b16661c8435c83d1079e23b415f81970e0a2d346718a4f108a1c4c2f184531199367620a88c1001a003c00888d5060e20c41d388790a8e3774468854b105e0044006800f060e1b6c41843a7805a00bc1d383329aff03e419f48d5882a23040eb88c9005a0044007800d005e35fc3de87c118221f145a08acb10ba1f7c44986b911da0cc4199834b069a0dcc41a884707a20f3c16a82df05b206bc0d888e919c61c145a688451c0e23742d285e31b3a235443f4d9d916622b40108a4f0e2a10d455d85c303ca127c6ce84ea9c0f00c401785ff0bb12356008800d001e2d344228ecf11aa11544324d7f8022003c0068e070fbe2ccc780833b01da1054460802d0022003c006802f06620d346bf4e1d8a961b9a703c33b01da105446081d7119200b40158011001e0034017833306e60f440d681351aff211c07c8515110133e6267854b09d9338e20a88c103ae23240168011001e0034017833106660d2c1b98835079e087416f88e1152223a2649c3870636314e14b83ce8e8703043a14c418a4214025fbc5fb0bd12b7e3c181f29057))) (q (q (ReplayFast.packedGroup 6 0x2d9c3df896f11e6022c45886b511122c345944b678f7e25bc2a98b670dc6227c40d805f0136025c62d86f392a61bcc292859a98b71efc4b784cd18f6252a5b3c7bf12de154c136894700be18ec24e89670e16316c297852512d6254c1dac4cd15cd09b63df896f00be318c2928953129613341368889161a258c5658c7b0769258e1c7895f8aaa1b9a1dac26d11261c8402f87bf12de0ed408788f3011622c477f895f0e3a1cf43bb81b3057e0f52136c26d0d7225aa4afc38d11e6022c4448b0d0dca1cf432086330c7a256c4b1896716ce19fc4af4eff80be09b44b583b50f7e25bc087808b11621dc45ed81b3071a1ae466a889305363b4639083d698f7154c21784ea98c709b44b5809b012e1bbc379859a84db025c02f852f04da026c2cd43b580be160c4a986f30a4a3dd216bc2d707692d6605c80ed026922e62fa86c880bf017c45c8c5b0a0e138429888b90136025c136859e9173017c49b87bf12de01e403b807b16b215542a5855312ae318c4b587090e0a251c4b38a69127e22e41bd8c7a917303e4479808b116222e458686e50c4a18d431e895b0e2a3b44750893b05be0f3c3ef8c11067e160c77f48b981f21d743de87dd067e0f3c00782dd0cea22e2534c0c707160bfc5348a6c9173022c47988b106760c2439c878d0e2a293c19f81af1172088a7c9c38d0c7a3352641c0c70645318e359805f0a0e13846314c0184020cca5acc05f0a0e13845ac89670e0a320a5acc94b180201dc03c807b16b2255c02f84cd126e1efc4b786b5109e25ac4ad8709128e3b447cc86e3113e206c5b284eb17aa108449f85d9040e078449d8b85808e2e12768c26d0d7e3dd2600c05f099a24dc28387bf12de1384444888f15962c3458c8b9b09d62f543718421127e189431a895b0bb617540f082071276252c600845512be17d4641c96b18c714c43774c01808e3b4423a4b598afa017e04d809712a61bcc02f896b0a46166a031cb5919f1017e49b805f12b61efc4b7807900ee01ec4a584330d7a22245a08acb161a018c6008957188f152c71f4c018f7e25bc3158c6280c710cc5e888ed0dca1b8c2e585a90b56154c14e8c0080bf24dc62380631296017c385896712963e6c03b807900f6320c4ab405f926e017c03b807900f6018c7cd8957128e1efc4b786b911222cdc4448b0d159623cc04588b10db61b5c4a1896316360dec33e855519aa18cc7c98e649f371efc4b784cf0a961ae45e38889111e221c0638acb161a2c6449f84eb1c3a1b8c210842f084a0a842ed8c0103c2081c49d8047047e074c0e8876e988f1bcc692405f8de6026c04b805f0b3d01865e18e1c80bf0dcc3df896f00f201dc030805f00f6311c35c8889161a38744ab8f9912ce1c2c36d83bc9f3318a46314c4786e61efc66a896e80c71bcc04d80970b3e18943df896f00f201dc03d806312ce1c2c4a38cd50d720dec4448943161a1b8c2a586db12ad018e312806100c61efc3418c470cd93e5e1bd86e4988f311c35a4f95871a0f3a7c9c19d032e046408e80b9018e011c49f893b040e0cca623c889161a1efc4b7807900ee01ec371854b0dae255a3dfc7bf0dfe259c3688c468f7f026c04b87bf0b3d3e462f885e7049e183a7c7c6270e513e3619880b119412de63ff80c716f13e2e14d83ce9f131ad453b85c69f0f06bc1e84f858c5617127c1c54f0dc533965a38b0d072633941914bbb8c6a2eea2b2c6290ac93e062a586e29eff00ac1e84f7d8172047a7bdca7717a13de63f48f778f7a29b26fac3031be93dc6184821506713db622785e6972f10842ea46ef9ef6253c7b686b9099a01e403b807b11122b2c586857d1eea255c2a386ef0abe13ac4b78421172e1b8a7b6cf711eda253c63f84fa9edb3db44af8f770be6259c4a588f3011601e403b88b100f6133435a888915962c342be85831eea255c2a3855f15ce25bc2178b298dce1b8c1508f1116513dc62108f791ef63dc44a74f7b98fe3dd27bcc07900ee01ec26684d5129e255c2ad8f749eef1bbc7bac09b012e166a7b9c13b027a02c40864f718136025c7b7c59b0a8e2b9a7b6c07700f201ec2be8957012e026c2cd855b129e13342af896f0a8e160c479808b11621ad4573888915962c3427686e30dce05cc24e82a11ed71c545764f6981c213fa7b3c5c70d5a0c7a7b2c2f50d41201e0f68807112d3d8e33c89cc9ec31c841e74f5f83162ea400d80e69c070c1c1e78e0306c53d66198832d03123d627aec32d07470e8c1d2806a9eb70cc419685d70bb206242588f59856e01aa7abc5fd15913d5637186e70c760e145ed4f538a3e13ea7a8c4b3031a01aa69ec4db1a7905ee2a286db033e05ec0ae4f4f858e1a8a7a6c4cf0e553d2e37b85030ba60cca7a4c8f70f663d1e74b85c69e8b17ec7a1c2270bd1309e31f8c269e831c0417a86a89e7f065c15f8a4e9e7b00a401385ca9e77017443486429e7316f474b4f378352042a79ac6b714ee2ff25cacb950671211e49b8015002e004c4234f338ce226da78dcf0b06720cec10e80f913053c2e5078e4313890ed616e8732801b00341da4dfb801a37ea332c00d0cc93aee0068eba963f003458f4041801a0102493c00d124d01fe006807e80fb003403e403f801a00fa040c00d0101247e006891e8087003402148f1801a23c2653c00d194d19a60068668994b) (ReplayFast.packedGroup 6 0x40f63c18734a0773d844525039835e1cca81bc45f08c2004c0214881802e004c00a8880a06b01ac22184faa067019c0c184cb0b35328665080e700ca083259cc0470d7a2ce408d4afb808e2bea818c2ad05f140be25c8462a05b14ac7f284fea0572c3c58d502986620cbc44e8e232041165e02681390b2e04ca5d0c34f17413c5633e873c9cf33c5473c4f418bf63d02813c4cd0e45409606e832ea047152c29f469b8d361a3c15c502187560ea40354fd181be01aa007c38b001e0f3c18d8c930466088c7e881f295a30e2c3ef889f1b8e0f445298bc105362b4280fc3cf16960c6a80ec51f0a25406e154828686cf0dac1b3830d061e0e141c18a5ea0332c3458d5017912e169458b48e586f62c6c7cb83d1079e153c2a88f8b11c9379e4448b0d07020c046f38c3e927f19dc4448b0d1ca2160439e8a4f127e3d5280ac5510e6509f613e8014a02716b439550118d321672807c679141d40360e1859aa0170e7c1ce806a98630cb46188332a01311542be89ec9f170a847c54c53853a314a7a8c7c91951017e02f8f509ebb017c7ae4f5b80be3d6a006c05f0019199602f86649d77017c75d4b1f80be2c7a493c05f124d005602f80148027017c009401780be005a653c05f194d19a602f8668994b017c6524ce780be339a59fc05f167d2b8602f8ae08ad3017c2b44a8380be2a0a53ec05f14f9012e02f804a80d7017c035465780be195a803c2a11e454016266872aa00707bc54282a1063540062be8a228ac7017c2b3856300d53ffe0c28eb69f0b169c7c24ffd8566083a7fdc05f009609627fcc2b50665375e02f80171bad3fde02f8ca70cd93d6602f82071d4217642588f589feb2a2452b8c191fe71ab419e44ab8b3a168425584ca9c1f383c35b43a380be0e8a7f8c2b7056a0cd27f7c02b1f2d3fb606e8345065d376602f80171bb13fae28a8fe98162042a644cc8915753f9e10e85a503da171c4258a5706713f9602f856d0ae201aa7f1c05f002a004c00b883096b70d443838b5a9fc312ec20e84869fbf17f42f44fa7834a3e9a34ac59d0d2a166a7eec461098e12f27edc18303853f6631489b69faf17cc2f44fd5886611b27e9c70b1ec93f463c3877e85bb0e3416e83ce9f9f07042d04e0f91261c844438a5711121f24586837b060e2c6c7cb8e51193a0d941b1849f02d618a45ed800f039e383a27ec53f033613f27e6c5a70e553f2e17984069f93017c350869f05e613246528ae10ded3f1e084807c9f8b18946854341860e0d027e1c4cd109d040e081807c9f83132c2cc4fbf837216727dec675137102b60568148992b011c64a4fbb844a097a7dcc5230a253ede33c89b69f6b17e42f449178b4e245a7d9c307134d3ec676086e29f5f273c7d6c67513953eae4e481ed131d3ea64e7863513913e9e05a815c9bf7017c0098dfa9f4b16942e14f3393723ccc4da4fa3820e1452790c05f002a005c00988788083017c020478191521e025cac3071729001611880049ccf133c733491b8c22246a627c62f189d1e0601b87808fdb024c3f64bbd8b4a2ef26eec0271bb929760138a5c88af00ec22b4e678602399a6e1c3011e4134ce46f8d328827196c6e1400b8826002a5eec5a717b9373e28e8e74852b0a546e74d9985963662141c1db050538f605a8e3c908b017c00a8013002e211243ec05f002a004c00b887c9f43017c0098017002a23c25a7c05f169d010600a80409f3f082c2ed4f9d8eca20827cdc1e1084217727ccc38b186d3e3e0f08ebe9eeb00640724f258036057277fc5ff15453a461c088fa9a4b0dec6874cbf81c232be1a4833098ff0e043724c6586860cb2631c29d053208ea62dc463003a08aa5b3cf2510c12ca63838d0c960308e423b496f83da356c3eacac717e90e663ea839892d713cc4b3c0b90669256e1c58e9f1d55254e5a08b471d31253e17f833c929703d408e49478b56071c2e249438b4e3e3a49bc3831d2123ce14e873291632c0419e47bf85fe29b2377c01b01c909b614d82a107ad025e14c82e2811718ac2d38c030b8a0dcc0f0832c80ef18e45ed405f9296025c4b588f30f7e25bc03b894306f6017c4a7808b1162251c3778952813705c41e84097812e09b404d805f129e14a42cd46ef8dde14ac65f8cd50d7224dc0d8888911262c343908b1b0afa0f3c24f829b106d01ee1c5807985fe0c7203bc07900ee01ec36d895718ca251e136805f129e026c04b894691e709b402f894f0136025c4798953128f14742cd493f8aa2153c38a48f3927e251c38589670e1225ac35a88871712295c02f894f11e6022c377852b126e160c33b8a4f11e622c407c845106760c241858712927f09b4692493b8c4a32ba379c047149509b602f8c7f129d017e136805f0136025c26686f284db017c631852f12d61ad44448acb00be318c297896b0a4a254c3df896f04da251c4a586b511122c345b38b290a8e155462d89671dfe1ad44478b1910e622245868b4111e6022c45885830cee293c38a8ecd0c7a394449f86e512860dcc14c829d0d1a360c4ad8cb5065e24ec05c84ef08d6090a77fc8f3011601e403b88b100f60d146f485830cee3b343994c5b84da251c02f8c630a5e1494270809b17db1c2c43d4b2980be318c297896b0a4a254c13689470f7e25bc2c18b2912ce1c2c5f64b2980be14bc4b5852512a6)) (q (ReplayFast.packedGroup 6 0x422a892d0850b86448448d86e119522732891c1ed13792e962ad8ba49b13272451589dd1366435c6c486b4a24343ec3738be9193d447e88e86750ce628ba88eca31223719e451b51198bfe111a092c6db024915965038a39147a28542b28a40a20b278431489e2a1e3267c4f98d61130935de6bb8a0c9e6f285c4de87bf1315049636b81249e67274461f89ba87b3158403543bb9412133450b4125a1e217441dd84af0a8e1084882801b083211043698f37024a17d430183d91f72439c88090e517ca206c44f8f33223243d44e64565899a159288ad00f142144368858a02824b1b4c2e884af0a8e10841ec91150c1a4434289851b03520f14850810b07922d3c092834f05920962886cdd31786440c8869119987e445e4dc8c45136d44562a384210bee444c28d81a921422d3c2f85113a15a440c87281d5076a26b21ecd10907b20f1279bd1050776006c36990f1088210642e884af0a8e108430085f30bfe15841e283d92226144c28d85251e6d444e6e98bc3220643f461f8fb687b30f64810911181ce0d14196510f940e274451c8a15146626ec2668be50b5a0c0468e510d94120ed450b510b8cf22802884c18b031a0cca850c085214144161dd855b2209441e4e280f912e944165d483baa207270c84b8ae687c30f841f185a0a203270c0ea89aca1ff0e041bd89a8a1fb274c51a8a411c02269287dc9c91636277287cd021065d43c61dd855b21e143de2578446a1e30eec257844ca1971bf466150c785e6432a854c3070895428e5048a17076a29021eec3a306650f6e39e863b17b50eee36b86db0775003e008800e87771b4c1e290a9077643c422183db0bfe0f2404384cb0a521c2486386ca87b70eec2e883c521e2110c8518441215243dc1e4807f010e132c63882c9059a15140ab806b05720f6c1ee859ea1ef0eec87883c50ba217cc87b4c35a04230d287bd0a90792021c638908b0a8a13dc09f83d916f543864f9899f145e28448708984a1eb19e44e583010702372c63f50f1878a0eec2e890f10bfe17d430190f4a1c7427426690e2a1eb42a41e4808718e2151485283d921e73ccc0ea8671939a272c33889cea1e30eec1e290a90792021c63885d10a8a42941ec904f18e2151409f8b7b9ba61ae444487c91f6e0bfc7b18b7b21193d8e7b189caa09f17cc2fb90ed0a8a04fc873904f0d6a22243e48dab213e43be4e68673139d43b6251841b0889413e4e88a39147a26ec1808629209d43ae7d385449e173c2c4cb50e9a0420cca873c9d303aa26f2872c9c503aa26ba871c6291421438622a8e08a1bf373445b50dd939a18a44e750dba12e27144e089cb131e3ac44ba50a9810a31c485450d99ba61adc4448b330f9242dc7db90d7118624144a08ad113a5435e180837506c92abe55788c2a16f278433c89de87771b6c36983ba9f573eac4d34b4396863582845d0b70a893ede7db89b48777422c1dd83c8a1ab273c74889b8a16f429427f508b810a42da1ddc3bb010e020c1678c710a8a429427f908b0a52147430390d38be2434620c8462a1170eec04190a509fe0b2416784e1084214cc1e2852921561c2c2548595088e006c20c815d0be2058c0bf860b15ea42146e986b51112223c5a08b0d173636f4841908b0b86009c14f908d123618fc4e689b7106e30fa83fd07d05fe433c83f8095209d433e4e689c913a23cd44e750cd8026007a1ddc6db0776069c47a43bb87761512865c7010d49431e1f190c6a14b02cc85250c985fe413a863c3e10b45431604a86e4a18728cc33a8a3c91eb1124226801b11e94306254844ca17f05ec2cd50bd80ce01a41de50a38db6428a85dc9dd071626ca859c1fd0571428e85190b7002a0b345a790b30ba2077a85cc679147142de0d385450dae31c2859c6d7216542d616f89dca167428c6388083003a0064223806702ba1512858c095145a28ec3138a3ea15f1ae4856c9a313a200144dd50ab8e161a92854c1a70a89429e33a89cea14b05f40ae50a3810a1b6c850c08707912ff65168bfd147d427e1808b7a97fb2ff451d496f870225ba074c1390276060c074509d940a1334509509b940616b45005099947e28ec3388a34a12f271426689c2a12b19d451f509382ba019c2225091a10a171c48d89b703da267a847c3451d6d423651d86791469422e84290831f12374e6e98a38a1131ad45195087945a28d44d289bd1fcf0bfc7f350859916289c2d68a24a107289c33c8a24975f29bc44786b5175d42062d38f88a0ff41fc520507da0fa26ea83fca3f14763cd4516507d937226dc79a89b2a0f712a42225079892e20da83bc221067141d6265859b091205ea839ca350a96286a838c455099a11b4552877ca0df019c03483bea0db04f42f7804c9f9f1c2c7e7506b840e0d0c19a4bdf8e162f7a834c4a9095e168a833c6350e51419628180b90f61418e5f284eb099e282a812c06b20424092830c1f91f75417e3008f58a0bb0c3c3b7505b844a411282cc5e70be217dc11550578bee41560fd8a7aa0a714847b44c4181c23102828c5f70bd1340e0a18d02a09f0e0463f904d9bee0d92072c50112160392825c2eb04b1399e06389bf1cce279a824c45f0085411e1c583d0a08b17dc2f6504388be17c2820c2c90d493e3668385d11f1940fe62982d90485369e0d88da685ef1a9c34f82b105ed) (ReplayFast.packedGroup 6 0x77a891d1231349453e3398a3e97272e4c467514d8716333a897c39b211d44a64ee862b13c1449e4f98a11130a267c07c8b38825f0ccc097832c95cb2b9448d50f18cf22842870c679140542fe4e4898f1fce272a806ca3f174b19cc51d444983aa26ca098c131089214a40958ba51956111c25491269c571c241a886ca88931124095c6d3025519c640d84ee825704ac2ad86708d7f07546d64671825604c435f86710dae14a427f87091ae612de70285450b3212dc63846718d7e04c430185f50bfe1b5c846867103aa43fc4dc89b5131a33ec4d446bf8256110c09885d10d7e0d1c810832c8d7f04ac09885d10d7e38ac2ff8443201a42be26580852115403627f80db217d1afe09885d102561b5c6388085096e1afc715c4f70d8a0cc235fc4ff1ed2038c806412b826217440928e2b0dae04ac30185f50bfe43ca095c06900ce43b45d486030bfe17448788347065a0cc485786bf21c2034c095840505f20b1416381df00fd42be85790eba1d61452857c04d215e438687080e6a1e3019c85e9029066643860598544a15f0d1c59683f51ee6454c09d50938a5e3bc283aca25133a277c44b89b4a0571c9c2e1502986660cb41a680e6826304c42ad8ba89fb740ac35a491793ae0ed44ec43fb8dce43fc4d38bc1137d0a2687f9143134d056e37386e3193e18a44e78b1b13c504c636989170dae056c09885f30c020fec21082891ba63f6c55c901b8d7222245998b0d211a317451790f51369317633c8c5c9fb71ad444788871736295c8708f630cf2283c7d3c983186b03e439843fb922e04c42f986d707f61084876844500ce124461a4c5d939a38044cf4c358a8a04fc7d385150a4a374c35d8889111e221c4488b0d0f922e6c52b8b371b7a3d8c84690df22510fee36b8917026217cc22284a921da0fec5f68545027e43621fdc91702621114254815b17da111487685d1217a0fea619c69d08092ae62958f68849f05c41eb413182b61b5c48b812502620a2412743ed8d6a2ae46b042898a3a422c63884bb0a25093e09885d1088a0fb412782888c1b272c63f89b485131834222806900ce43b42a290a51f4e424c28d80190bca40dc14482d1229e0cc41f5833287db12a403390ed07d90fee895854487db1c342a285990a4a44ba098c3ed049e04c20cfd02118c904c609885d1229e110c61a8a832042422c0cf9075096e166c1fd832c87db093c2e8860d088a12a487681310a8a42948498019209e0fb481483450a61165e05c8332826317441278130833f166462e908a826304c422191510842067c6198596833f12fc26584b7211614ac0cf86b498671c342cc84f70a5630ca098c4450952454438681310b2f42bc873887716f622242cb8629161a26fc52989a6826316642cf8531025604c41984fd99fb616727a8c9870c5226125bdc9cf03aa26e243bc9cd03aa26da05ac0b5007d165e87f81d519aa3f644dc424d954a21da0cfc88f173643c433989f5134235844c3415b8dae245c2e88125010a020c638824d0be618042cb8443045a056c38581b904a2067c2ce869d204214ac1ae840482b7245c12686010be61b5c0428c710ba2165c2a28083045a04fc0ad807d03be406c6188b7a8b2f02146388083088a01a4143822d03be01f40ad854484a31c2c5d5424d8dae245c126824f8bee447a126c6d7024a245c126824f0ba2021422184cb00422a0c8a7424f922e049436b824d010a31c422184cb229909360428c710106174421085970bee111403484a9050e45340428465037200842a2813f02b6069403e81df0a36093c12682510a6204cc1fe80b906e6374c35a915511123d4484b51558d6a2e7c4448f511385454e0d285448b2f021463880830ba21084222806909520a1c17c914d0c1a06e40108bab0a8a04fc0ad81a500fa077c2f2851b0a62454435a85971112425c3e481d519520dcc1fe83451b55454651c86731479165e35a88890f92165c8a7cdab03aa43ba2cbc3450b2e0cb405c8373173e32a44e1514d8e1a2eae8a68544833f15145d5815b033e01ac03e8403054a077a8a6c19f0b3d452e06f902c9b0336044f151499bfa20da8a3c2df1c054516816835ea2870e2c4df5141955a22fa89fc85d183144f60638b9ea16b40f40f84fa1973e05d45734923a16a266a478cfa1124623c289dc0b1007d44e650b8a09137a2c744c5513783ee077a89ac15b00f944ce31a8c7ea263080c1964baf945628e451e8baf122544be386859f033e070a1f7c4cd08950fb61988333217a0fbc1f685a2a25b145c058891e922f1b5c48b512ba14a0cca7d9c2ff1f65245e36989169db30bb485548a7827a229c76c4917a1ee10846558447089215140338491095204fc7d3912715e614ac89589171096214c5378a570f8e2a9444788a11b7a1ad4475912913a144ae4e98a41142e262c892c3070d6a29645364917a24a28ac48b8a38a24b1ad4444888f110e224458687c91736295c59b8dbd21be44a489289c8a2530c1c65487311e5e37cc1c28cdd006e1cca892c9171399201e40385fb1b13374c35a888916822c343e49083224a4232615c6791475201e1af832f1856222435a89d1145628e44d18a4113ca26ec2d3862b100d30ae5a0912b2252362451d89a5137a169c615512b939227347d585a70b8d44a63e490ff1951449e2a2859b033e))))) (q (q (q (ReplayFast.packedGroup 6 0x391c035817b0c56022c1a18e0682f7224c3908889161a273449b817b05a60bd44f08c9f079d05ee28180e101724424118868316f207e412b832b10d6120c25a817b0d32101c4b542f191122d0409286db161a2ccc3418533051a0bc40cf914921ea3eda8a4ca2f139a26dc4448b0d187e3c7c4718961168e13848a4419f80d20a344448b0d04062de4315819f1c0f3d8c7cb90b696f327cc517888f10ba08c4844855b0096140c27d80b90a3a284422a8b57042609641a1896b91261c844488b371112258449288e3145e27844c28f1f22ce067470341f18dae31748418c5d0dae45ac36d86b5211a421411886831112223c8868b4115962c345cd8b79062222245868b41221a4214118896b1f0a300c5f4829d03e125ae4448b41221a42144f98a4917a2078414f896a96f345f48c089f3136e2f447498b78a30318ac5e8867913e125ae1889085046222244b5910d03e322245a081f122ff2f44890c9f117ff19e44f941f18aaa22245a0912b0f9218ac370896111c628bc4f989cd17b61cd433f8a870f361e0c3c981f1061a0d8a4b5cb0d15962fa45ff912113e6280c1a1843312d52de6315863f0dc2258447189f3140610cc2aa8b790e2a1cbc4078049118945f65a08acb161a2fa437389f3140626dc5438433063213ca4b3c1e112cd45ee3858af4a2f3012423b4efd869e3bf28bbc0d3195d45d64e58b1b13bd45ce38581b915e945c60628118a2df1ecc568516d9bde1c9c46a516b98ba182a859c279216545a6047809107a937660098dd89cab155472a51678cfe293c39e87150f4e0b8c78b5165893e170a8aec55d0969455e449872111122c341c7809b0dcd3c7e5868b410c7e3c7c7d24f95807600e42f142d985b23e5260ec49d0dc5257e1c9895e824b108460e81249e23155478886e6a25710d431f85c2a2272d04586808a87430e8437b511183da3e1262ecc5d20371b5c6e94c5d8256180434186d30db61b5c2dc8c5d2035443e264806aa0371b4c36d86d72035317662e908ca213036c2814199860e435c19d8199014e0882881c5550aa62f6a879c0dd0669391e0718e46a1b303b439844958e3e204c24a50d387020c041b14eb98b623ae24a5c197129543060878100892b11cc23a8495098942e60d88732a113156c55c4c5d8d6a0c44444888716662c343e48a571ec6456c62e895d124227c451783071e5e0ce46f98f15042a1dfc0fa90891b961b92844ca2f110e24844ae830722b6295c7978f150f4e19f444487c9161a37cc46f888f16320dec1c282e521722f6c49590890aa6260c2a38ab9140142e64ae892111be28bc31883071e5e428e78a8bdaa113222458686e32119409617682d09f1b30443b14ee185fe29cc19c4e478ac6140a6ebcb0d199d0fd62cc83f50b3536261a2902498e7004c6eb4c4b899a31321ecc55d07b12ff62928fce84930f0412449178722391a2b2c20907b9150639e87a705c9113629281c1202110de4b0892511c62b4451d43e1946a269452084371379057626383e08263057425781250262156c770413182ba157c092815d095e1b5c36d854102622ff400d84af0a8e10842e885f30bee110422691130aca442448b9021222243a2226c4190a26146c2f985f70a8e113429284410bee174420c84af1ebe3e34874835e889b42b48738b7b189621da128c5130a4a31ca092c25102ba12bc092844c825f27941c589ba824b04940ae84af04a23624095c6d7223d04960ae855f0dae447c36b82510db604ac2e8815d024a10842a3812f218212bc2b0806b21120dcc81090a3113e2ccc35a910ea1130bcc38584030b1e108a097c4af00361064289812f0ac216242c3842300d52d462b0858b0b122d44035412fa11204bc8465089913e2ccc35a90b9211104be2a383fb17fe4424199812f01cd428e37390a2922f245c85150c1a146374c48bd1031fb6245a857c58f080541fe10e8994a09f26dc5e089e09f233c6c4ce4ee18bea11326c4c5ff08992ff62ad844c91eb27044c98e4313e109462ad815da2ae006c20d815d0dae23d45fe86db0a8a05ec76e84a90996430404285d10bea180c12890f297fb23d420d86db003605ec21e8baf8a5242bc2cd48f588361b6c2a285ff175e23d4860870517552ebe20d801b02f614a48084807900e244c4db48079226356c4cf469b93e6267c50889b71406335c4c2424985da100a0aed15702ba106c2a2813f0da61b5c36d841908421a6c30786070be209247c890b1175e1ad44448b41161a2ff43728373065a41fa34dc41b003a1b5c36d854500361064220911f0d36020c82c469b8ba20944369904e84a33b84895415da2ae006c20d817b0d36007436b86db083204940ae80850106454c28d82510bf608ac86942518a8a04fc36984211b1209442548806a02340442cd48078a8a1b4c6e9813f22ce0dcc810915d173a42343e58cd5213e420c31589cc82bb151409f86d30db605ec2108ee1214a057447a916700ca40b4403469b824a455c00d801d08361b5c36d85d1087e17cc3698545027e05ec86c808302a60a2c0358dd30d360dcc35a88890f9232a47b1469b85721a6c8b250d9827e3b848529167066643628b3c70b0806459634e859ea2c7127c3725161935a07b44ca515f8716302a8aec9b3137a2b944db515b933a456633c899ea2af1b6c098515584ee) (q (ReplayFast.packedGroup 6 0x3c2c8e0c3550d9d457e7d987050d8e14bc36b915f137e275c4bb89d5135243fc8e0515f9f66457c4e191d7934e473e5348974a2bf43fc8e784cd22be30d43de8b47109a2efc4db515f92e622dc47c8935130a457c56851cf919e253448889ad12f603e463b51cb855a1aa28d8c20114f5457e2d6877a8f6f1edc8af8523146a12dc5479094a2bf1edc5048a3513a612dc84a8a17145a28d438289f9060e3f123dbc7b702553aa61a686cc98ef0c1c63b4d0d8e1214bc6864ccd860e0e047544c8ba36228925e4c52f239d23d61bd8301233d1ede25b870523ae2f2447a834706a20d4c5858fb31916272450689b3130227bc07c83810f6d322e7d98c8b22be169466689eb135e472c4cb4ccd999a476247ac705096e3b9c47a51878b4216640c3916f8342070a8afd097134e263c4ba8ed596ee2702645ca0f136a26744c184cd16ee27c247ad1d7179223d44e589c9212e26fc2d28c8b069a0d544d38fb3131e457c4e04c8b938a272c4ba89c1086611547588851131e20941a58acb163a269a47ad1d7179223d45128a0f060e13346458a6d13060d341aa916e99171ef43f486d7191523d68eb8bc911ea236c48e895913ba0c1c76a834d06aa26cc4cd8e431ddf30445684ed5941a13344f7898108aa3b5453648f5a3ae2f242d288f513b20dec8c3834d06aa3bbc4f55187860e27641bd891512a2234c382897d13d610cc8cf8691135e0d2c4cb48f58b4a2f2438284b7099a461c1a683551f661fa43de8fc511e9461e38284b723ba0c1c666c4cd0b4a3de25e4ca0117920d1c1a886d7230d2f264e18705096e1b1c291852f0a662f22107c2f504c2098c0ec8ffd041e101c15a8ccca3bb0c1c8ec51db8b4a1ef43e087e910ba135c26c8b570b0608828ecc9791f8a25f28ebc4b723ab1c1436451d3935e133485e4bc99402233c4a689ff13ae25ec4f489fb0b4a0dec1838a6d0f7a2d0458687c9184e2c6c6f98bc906c947463bd8ad098ef31dc568519f818e38ce7198ad0a17b0c1c7bc40b381660cbc19890bd233d41c6159806a9f8b13342d2874d14de10cc8388fc50b8502ce059817d01cd473e1aa86cca39b169421991c6a3970e0460551c9973611da25bc6d3096d471e68e84eaa38b0b7c80f4edf81823b7a442c8850ec5470e30181d4824b04948db51c181f21eda25bc4b7025546fe21989f4a37b10cc22551bb859e08ba8c8d191131546e609891b78ab614a427d51b588aa133410e882ca19b005486651b3869a14bc06e81bd20d90abe15682af066546c633a8a28a15310cc85451818026460225bc6d7096d45be4da895d1242237c4e589df22de41d2453c0e1069a14b445351a9985e2162416c85101f220b2777c997135e0c046054c338e0a18140268353038214bc09d85a11ee606a46194db383da2d863b7884b150d2b96219869092df10cc197832d017207845b0436986d2265a25bc08b0e0a12da348c0471ddd12de04584b70ab614a42cc84fb0d2204c225bc4b7011617fc4b789cb144a28bc50089f1146a277c219837b15c925be04585ff0c0a25bc7dc844f210a19e44e68a73133d25be6d990f0896f022c30285ff096e46a48d889cb133a28945178a01141e27c451a862b1de610cc4b789b4a36346a404585ff096e181487885231de614540768c2b2106461c8d88bff086642428d8c84b14ae1cc47b151879386280c4ff8995135a18ac8c351af8036042a8d4c08b0bfe12dc3028507235112de2ad85291ae613fc77884b709f546a68d48db3a10a43845ff8f630cf2133422a8db3133d46b64e989f9231a26928d4d085139628bc8d48a34a3570ab41598402a35328945008a0f13e218ac219830707dd469e26490209b670c1c6d98c189fe303247f84ea381fa0304751504d860e0dec8268f96a34b08242ed51a39462390c4d051a1945e390c4cf519f856605fc0355165893645928cec9b30b4a26d2155c9e306ea26e2143c2ab050d466e4e4837b13b9466687d91978dc61b9c7d4863506f6278a765c013002a3b2c42050f9868643e28cac2ef07f9464e4e78f9713c546465048a1717aa26f28c7ce431465463622a8a739c8629cc60c518b938641fc64e51899bd20e047f15187860e0e046465185860e1fa28c1c95d0d1e25228c0c015002e210219bc5e3066e1dba8bec94b008e0b8a8bcc1bf0b3d45ae87f86e4a2cf041401f4ff18182297262ec2cb03ba08ba303c0df1d05158e7f885628ab3017441c855885030a040ef408b8116317430351498306061419750f58cea284a066c0a5019941766a2905d14c142962e38ac7186d406e180876e90db0c1c4364e478cc20ebc37b4e07a0160f042014d4f96822d1c6a787e8982b00640734bab8686080c12c408b8da6022a5bcc94d086636f2397c72f22f125ae18b8b9e8d330dd41e7468f812602344a8845508e9183661386ab18f50bc618b84ee83e30bd41a1870b20420ffa045c08b203505ee27984eb01923052045cc5d0dae420c36b908d03e21b5c62e916b0d6a42144448b41161a049404586250d1e1a4c34886e30a8e05ec33784a70a8a1b6c2818bab214905ee4448b0d0c4a1b94341817b05e21b6c30642f18db6067e4db8381139905ee36d819e811722245a08125161a14cc36d82f1011605ec315860d8cf218320bdc889161a273449b91488117158c4448b0d1682) (ReplayFast.packedGroup 6 0x8042ed528f947e26e41c089cea51b28ec2d38a2ca51726dc4dc8ccf13790b161628282a51308246b144d989b21fa2943ce5100560b72531c52b14c54a160268132a5070ff44de528183fe175a53bc6b514ee3e92913d021244d49fe51689bd1df22692919d24118e217543369232a4fb173409843fd93a6435c4f342e9873a0ba41fe527b947228ac3158a40a4f3089c8285277883a179a914c9e7134a28b44e989bd05be07b41ba8301203d38a61c592288ddb0e2c37682ff1c5149d62969224a4e702e42a384fea353169417f8c1903da46a2938c5a524d549be06a85008ac714b47b480e1069a158c296834d148604c4366526d86f632e665c87bc9dc714b47714b3586762cd4823526b96ce1abc7585075a0ea272a934cb6708aa1aac4284b6788aa087407c8b671831499e53d8d29041601a422251cf934e270c8e789bea4cb19cc5088fc313e53286650889ca4c732744e7526198222fba8f5cbb1002946d68f591b4a4bf18946af50bb8dc61b9c31a90baa4bb14bc912525b858e17a292cc2cb0bd1495e4dc8a05213a4956514898713422ddc4fa525388c23ee2928c43303da264a927c8f70b920c5c3bd52479f0a491a926c9f50ce627ca925cb4f0bd1492623185e6807f005c00a803e910b0b7c44252479b0627ca922c2ff1365490e3558bbaa48312ec2f3523f8e0a18147c841218242166a91ec8f7122548ee26386a705e60f941ec859e8d371a6c5135239998219a2107c7050c0a083c7c8804a99af285c5048a2d13f226f44d28cd7131546d64238dd92302220443291b519ae37a2095c6db025547ae1a981c123d548de0c18406a46b012c1315233a4561754253806aa1eb43d4507523185fe2efa917c635177948b60cb83d0a457176415a85d4a4530bfc902522784120cca912c3550bdd3f8e8da8fe310ca3764423884515ca4602911c8e3124a2584399522191b624744ac8732807f010c01f851aa43f26f417f89bd1836262a659c3510e0e32ca90eca351b4628b290dc605241948663578b76a42f18ac4db51df85fe0e2c6cb8b0d168e1fa48ef86e6a42b031c08f521385fe467a8d1d1a3139d4846721899aa41f0d3470d520d86aa386a905c603069647a2904c047240f031c71852059c521b9a901cd1d17a548061858716a3ff226c502466d80ce019433651fd80ca082453e51f9869a47e28fdc60323b947e61d18f5d065e082406e806aa3ef176c09885d6a3eb17fc70851e585fe47948e851f3a0fe1d8a8f8c03b006e00e460f51d185fe47428f7c0ff01fa29428f6d021080d47ae2978f72a3d3081c662825f84c6097c163822e8e9f1d3c06551e78e160bb432386a0a3cb178419c51e38c0a47028f0c3570d9d083e1a8820f16b546d600980172369477e272831c90cb004c00b801510c932c61aa8cb0a36b005443f51ad819213b28cfc38b233d3d567288f549e530bfc7944fed87563fb2811c4cf20451d0e1828742a0ef0cec07f80fd20ed220e79e88828fdb3cf43f64baf8ab62eba107c70b041d3cfe0488f3ea12316e48484c33986634322a0c0910a81094622f825096a315745a85033831640ca7fac21d1fe93b2e00b8ecaa1c713848715057803a415a7e4c70b1f913a461808e908e87134c3a146078a56181a5d5c2ef1755431e33090c69fef14742894f5f89663fda723c7011c8d3bee27c8f5e8837106c77d405f856e017a8c6c08f01220f5a89fc64f0bad43fe84287e8a1b727ec61a897a82571b4c0954f5b863a406c3d74cbb886627023dbca2713e6302c4cf4437997627ea095c4b7086e148c363870502550fce1f98262886f12dc21b87b71a271c2457f4c23938628044fd897b13d2265483f80f908aa0d0441687c10d5644fa26cc4d9184533161008f5a8f6f10dc3db84b70a663ecc6868cc513a623bc4b68a09142e26f44c580f90e623ca43de837d06fe2b2c5ea913909361562662c4b71a1a1c247d986d7198a27ec4e289af12fa0e04063831d0f5e295c6778f0a998b12dc6868fb3198a272c84b89cd12ea21347bb4cc5896e34347d9910d198a26d44c183811e51331625b8d0d221a13347d98cc5136e25cc42680f9104a344c2874cc58702133425b8d0d0e123ca44c285ad109a21644bc845519de30644b844378f6e12dc6628a351412285c2668437212a285c51a8705164227e44c591dd1d62269221bccc51ab21c1466289bd142e282451a84b70dae279c4e98375099a28ec21b85ad131646b47c8c52f238133163db8cc5025612dc38286d71642477486d91dd1f22277c4eb89d912ee27548da89909f2347748c68c111e1643fc1838f90a3bb081c1a58f5aa1ff43fc8c691d9982230d28c6c37b0fbe227c1e78f9705a6457e31286a0a1ff26144bc89710b5a46327dec0c710361ecc58e8d19064533168af87b71f66476466288c31282272c4829097137e47744d34cc59b0212dc7de8cc521e93ef687f8fb311be24844ae8a01136a23d40ea898318ee2b44297835501da1ecc61b831d03c202e42eb8137037a3aea662cfbd198a13347d9867511ce24a44b291dd95a230443bd85e10ec547668af911e886f0c045df87af0f661dbc2d68436a2bf12dc3828fb323b2457c4e588df1242257450089df136a43fc8cf89830a5e1b1a8eccfb313f627144698951122a27644d790ff233e2b444be8c110a5e))) (q (q (ReplayFast.packedGroup 6 0x32828dac8450b4a087400b8015002611545ab885f0f4a15f4417812b1a02211c5b386af10a146260208017002a004c01e8aeb01d22a8c6f44dfb8a5204aa575c60515d503a61888015002e4c540749319002a005c0098311007a16e48da40e990ca005400b8013262a21fc8c486db12ae133c6ec8311007a37ec98d884116ee211c1a9852701d14c6e2ff8b0a980b087417f80f924d230144a753159bb20bfc3838017002a004c98b8d011102211c43285290d8e2d342ff8845108216945b3518985fe0c443838015002e004c98a93171a02220442387bf0f7a2d1c2be882f0da63c848c4831d017240a298ac015002e004c4189315002a005c009887f1bb20bfc1888845025608744ab8339099e1ef467b85a5263346042ff9266a62f147c48f5315802a005c0099309808601042fc85eca60b0bfc719488587162212981c4d70b661fa296fc4a9095e167a96ecb3f01c6373a921c3731c39408e921884e9fdf3fbc64c41c38b3216840c381c29cf70bfc52b876f17de0ce426e84db1cf518665868acb099e387437184eb054205cc24e8bdb0e3a01743a987f110d2186481180cb062a4b7496f87e8a04700240518f090871186656584cf09d612743f38433084a190c96e80cb014602843f4861920454b7656584eb093a36d496e8a60a6030024050847d204549f693e91b68e4f1b8c3938d5a9d573a6c75550a99a12117c2fa8d9b03b2091c93350298a523a0a70fcb0d1bd509a61348362877f0de41df4e19a002285a413c4190bcd1bd637c86f70cc22cfc32f80e30a06386400e84468cdf0b541ea43a7814e1d5a157c82d0bf21c145908ae90d8e1b242949315003600742f3844f055e19bc36a86d30da232b498483a70c4a198437a8e1901724c04982857d141a27ac6bb90a88cdf17e4574870511164c5400e85e7089e1b1c2948b21105a2a8c33785e9042608ac92d86a10c4a1b5c36c8cad1c3e0e9c41393132606227c3e187a520523e5c4ec50298a1e3e04487466f905a1c142fc888b0d8e14a498a801d055e006c2f4822b24b6332c350866f1d6a0adc8144e1f93f2262c4d28a09142e4c2c02388511c3e11ca157d3150bf21c14445801d0d9220b4194820d055e0ad435053158bf21c144458aa315d2179c231902f010e0bda968c9d9099a4ac2656ccad25a227ea989cc9d220e0cfa988ca19144618ac50e530f921e282a986ccf909de4c2e4fc843314594c0650c89fd143a4c044f65309a6120ccc00684c90d3d4c2619380e703161bda982c9c913822734980c5a70e2120b67aa87050bf220b410091fb176200745518a7b1a6a40bc17b4cada5a232b2416c7050bf21b1c29485f90bd24c042fc888b1eaa2c843638ba70d9210642ec85d50cd2058c32c8625064a0ca42278aa3042608ac15d92ff0b0e16540c7813f260a1b6c4168a1713f6254448a88d313b2265c4f58a0b1f02227c452858110361c8416c8e64905b15f44fe897f25a220b2983c9e70a96275a982d2d9104e1f2c9818c9d19521f0c3d293050a1e03e44bb837b13154c1626689d7209a282296cd2d9142d4c0e4ba89c5212e20b2413cc11104e32744ba89c5212e2142980c5f923f62a4c3828f55205e4bfc11585e8a5ff496c35352fd888a1752374c37b0dd14bee1d28370a5f33e7408f50f7a1ee140297bc60515914bd64d58e911381450e53f8b75010a3fa25f3c2ff17cd23ee748914311f54bb637d92eca5e71f7c6088d3f067535c69758fe897cf0dd46b88be6a4df147c93752f18a8e3d4a977d13100d54bb628f8d350d963b8c30185fd069649be0588a7f0a3e49bc975c08516ea4072937cfe9021613fc00d8577088d02c628080e5016229fa31bc52d24dd01de31b8076a5d314a462852e783b217a2972c1ed0c6a3a6a971c45314a14b8617f8f4ca5bf3bb42d98642a5bb3a24181864325b716d43f44e33871638ca96cc9c5209a276296bc44508c613dc75e52d5a482122285cc3cf07a20b5485c52d3975601aa968c4cf099a282a967c22705d60982966c305017a0c7a965cb411f0a079c6278b0d0b4e2fa4601916506260e4c3f487351a7a20da52fc0a302e6297a7ffc0e3069a14b47ff813ca593041482485f0807f1454083803e94bb2974277482b87160b7c41583ce9bbf0e2c5e08ad11bbe2292963ceef14d94b164e88e91137506560ca833aa5874a8c50352b193ba25dc18392b0a37b28242fa90b1251a28b48de89f8a19b005c86652c18a8e40620c9c5f71d4105960c981651c694afe4ba9231134d4af631886330e6921ae00b8013002a21aa796c63b1e594aee0d983d4a5732d5419c52b78c4a335295ac7b3186d4ace2fe888aa56327644f08a6d0b4e3a921d3c9fb138610dc1d390daa20719743514f558be6179a01fc013007d394672891031ea907760ee822aa55f087412052ad8b4e4a9a955c7350e2e03f419d42a7854e0a12954c20706920cb2953c2ff2009075e01d803703ae2452813c03b006e409c48a529fa53e2732950d2a113c14a962198b9ea54727dc2198a2aa54327545ee89dca53f27045ee89c8a53b29f4102806a880b45a416b871506ee0f3a1dfc3770e2906161ff84052016408415b8185077d4a6e1ba8d5ca53327d45e88a28a52f0bcc3505295823a24d2094c40302520ffa73fc93d1cfe24e2949d21113913fe602f8ff8a523) (ReplayFast.packedGroup 6 0x31ce4a289090bf617cc35b899113ba22243158b41161a1b8c2e28c270aa23772595cac3137e1b540a180ed0d5e1adc4438a5716aa0cf2561c6af12ae27644a28909118e1ae444788871736295c64e87311e5e337410980ed01561d5c3a0851b089e275456185e90bf6264410a80470e2e103c2394ac382861b4485b49578afa276c36d89bf12ae2a64521ca570a161cc24abc57d123f276c36d89bf060e1b5c4f08ae30cf21fa44ef85a713ba23ce2f986b9110e295c95c40e588ca2dd400d80e491e319645c148d983b208aa440c0e1197e080c816487f81c214ac73a487d899e33c44b784330e9a1dec316862f06e6471c53787cb06c6153454381c9216921ae1838a570682178410f8d3d0edd21965b687308287279c4ef86b710d622244ed8b0d0f9221944ee8f1f0cfe251448488c7216e1b642c089bf0e7a0c1c49b8bdb070a050c1b2486b8dae42da432c67913c21b6436889bf13ce0c1c33a86b713c62be46f3864713222e0c4d4484783ce001c6c6831b02e633fa422c0370072253a420c5f90bfa0752418c34f165520be389814706c91bd619386f48fb32c645cd8a4b158611ca1ebc68707ad115e2918c5085f7276c72d899885ef15f44d740e9962e0c7204ccc110ef616949494043896213ea020c43312f1007e2a986310dc5005e7968714802b0c7c18d817305422362009c013002e005400f8845008623c2019c0470929007e0748c73003e376435e888714ae223c42e8015002e004c3ec8099006608747b8833f06721ab418585e3033a19fc527871308a6219201ec2b105f5007e00a801700260bdc01e887d003e3c8402088450cfe211c44388930e42295c44487c9161a005c00a80130fb20264019882f10620c1c1bd88e51e5e0f441b2874708ae0592417c82f0db221aa22bcb8914ae29b407c86af06160c2422b850e905f19cc33c90cd0082211200fc01f108a19e4650401f802e00540098041003e1b44339886a854b0a9412e403d802a005c009803d1102247c28e887f10ca03a463988f3108a20bc86682f504621f6404c86b511122d045658b471486022c30089571082133c2d28bd108661fa454392e1053e13ac7d083090a9242d26dfcbd70a8e2f7a479c82f219a010600a80170026010c0208db0905f005c00a80131d6500f600a80170026010c0208865007a15f441788471112223c43986d31e42160c8228b0d15962d0400a80170026010c0208db1079608c40748c731d961b9400b80150026210400f8a4d02ee1f640198677149e1cf440a87a711e6155c02d84c11b7d23ce0748c731d961b9400b80150026210400f8a4d02ee133463d88f29b6317ec2f548f3802e005400988410fb20264019801f1d9619dc37288f31b05211e07486b518e500f66d8884501d231cc00b8015002600f4020808b0d6a221c52b8675219a0bd41308343069e37a43df88469487005c00a8013007a0104130825d06860d3c0f08de9108e20d617f8c1a81d3004c00a801701d20bde759801e842f0c0480b40e990ca005c00a801301d2211c10b923f1069085e10b80e9108e14b40098015002e4c5c440804305ee46047aa884508aa17fc10e8ee114e6306441888610f8a1d8c6f48a43088647e2770c21d08aa005c00a80130fb2026401986ab0d5a16c42d685af067221ac3e087c30c8e2c643d285d70a1e07846c791ee81d3005400b801300860bdc8c08f55108a085c98b888101d2376443cd26b0d563ac217bc013002a005c10b931711020bdc42380e91bb249c4984884481d3005c00a801301d221e43698db18afa255a074c605042e03a443e8017002a004c3ec809900661c1429486cf069637a4575c2ff258d0bde38282170a5a2d3442285a50026005400b82170a5a247c4408b4d108a11547718b2d1bb237a410e8ee11831085e00a8017002621fc17b85f90256255c2678aeb108221142d286051bb203a410b88790daa21b44184217899e21f42d28433002e005400987d9013200cc2a58bb709d6473431f8817103a206c1858a8914de2c6444f8c1912c61604229821685ef1c1417b8db1193637a26d8c017002a004c575884110fe36c442282ff1f8a46d26d8c015002e004c02180410bd90bde00b80150026010c17b882f0bce04aa17bc015002e004c43f84cf15d6376417b88790daa20c46d88de9055e2c847f14db1860e03a443e8017002a004c575884110fe2ddc1ba88471b6214bc5a6884485ef005400b801310fe133c57588411bb203a443e84330a9613ac40e882114de1ee417b8de903da0e2c7a342f7903a2e6c00b801500262bac4208dd910fe10cc0748b21108e358425f82f695d7005400b801300863d542ff884515d637a48ee8dd9231247d443585ad0e0a2c84423926b236b2ba44405189802e17fc22284a909623b26382869e95d7005400b801300863d5409589570bfe21fc074831115d6151c2a588790df2196436a86f719464bf2575c015002e004c43f80431eaa04ac4ab84cf108a17fc57588790cb23b2417f8b97238d3b262d68ca18da221aa575c015002e004c43f80431eaa04ac4ab84cf108a17fc074887d07162bac2d68a7b10d607848fa8c3708423b22575c0e910fa005c00a80130fb2026401991d081d3010400b8015002600f45758dd90e0e03a46f48347055e46242ff8865108246d44408c29262e)) (q (ReplayFast.packedGroup 6 0x49c43698cad0da21b54129869b261225cc4bd898112e225e493685a71b654c2612986d3195a49c459586d10d361b547d992fd94da1ef43f485a70afa2862595cb2b135d3b564e48ed5131d49c63698cad0df21b4436a8253055e326c84292ef25fa27144e4898f138249c44e552fd860e42f43f487bd1e154bbe4c2867913054afe4c78301131902de05b807ca5634afc4e15293a56226fa6d7cdaf136549b618089c316ee25d277acef5141d45e66db8a1881333ecc3d9809920e9094e2ff86f90d8e49b42ff86590bae0ab42ea86f90a5245e4364825304161a7c00e907aa4db19642ff86f90d4140ee16386a09f8326ac5ee89ac89570dec81d41878956019c0c38fc0a4cf07043858406a46f267c315899a9f9711042ed43af994a0ebc7e54fed83821c041a283ad080e3fb41798b3f194a47a28fcc5b10fd207442f14041808225ea8f7cd27134130862b78c20a1e70d2487951e9875a477638186f69f231bec7c851b5a566012c3848eeaa36338f491983d90a893bae1a582070326098c1588eeaa313148c3664eeb840e3baa8c0c01d23611a4e1d68b3f0d2648dc19751798cb217fc8fe9148a2e71b4487051498dfe329434f86f70992003289bc8d90bd111766948d0924ce11748685109869a14bc58150f988323422593c2df06f62c9c5c24d118c8e3442866c603009647a217cc401080e0b2417c50678bfa4832824d02f0d4d106e08e811f013e033a162c69f0d42131c20d82c50c4541162d285ab0445005e3ef889f05ba258c00b503585ee26c280bc90f18f2276a215c71308561c5280ac3071d4a3272641c38b1905063606f818d09fd4006296834d01c204e27f1c46120393f162fe86050da2447a6abcbfb0df6355a7d3c9f50cea27c27afc8f710361dec543831709e13d1e2948de709fe371406cc0d900f93bd62be8a1a905f19dc1b2819b105e293a031c0631f01338e2678cf909d631ec06280bf19c53b2e4448b0d1e3e1b94373867f0c8240522d7c70b22f10a9636b8fe10c45086e2d7821a83ef07dc1529136948f111c523807c9d6701a413b83a306e1379e7f2903498cb004c54fc5150342166a4a1c4ff1ff23d7a43ec5d70baa0824221806a8cd7038c2b884fe8caf19cc4c246558bee3d6212acf3d11b5039e1e1801281af1c0c073834301ae0eb419682551df9039e07383ad18c9039e1d683430daa091206bc3ad00be0d0c31280e7153e0cb406b8657167e1b5432a42458cd621f412283fe90fb068c850924a8cd7101c122c2450bd1039e1d68343065e1c0c1d6805f01ce060c368887d15ea17dc335487d875a0d0c368832f1eb2039c335914915e919563698655040e07841a1823110fa1ad44448b411afa1ca42e585a713e610cc501487d862225a44758a2b1472288450389d113ee169c183887c8cab17f4759405f8686189404084b1094e12b42598c592212017c32f8655075a0cb475b81f900fa107c025845d2092250c9678de700253ace37e8afe9bcf1c0c0dc859e92870d0c1d6832d03c217f43698943141a28546bb87289287379c2be8a19143a0fce4a18a1e80bf020425884b3221231641a1805f044a07e40ef807f0c42199a03fc5fb05ea096a02fc07f06e602042588c59094e0d0c03e841f00be4124070832b00960fcc75985fb1de93ace31286670dae3aca1f9c3430bfa0fcc57f4eb39bce1ad44448b0d0dca3862497c57d142d01fe04084b118b2129c1a1832f065a3adc06d81e103f201f420f892f089e41242fd85fd0cce1b6436b8de70d6a221c75980391dc601fc2be90011e8e2864355906680ff25444698a171d96271203ec07d00fd24be04084b1096613ec2948081096231641a18eb7094e0cbc06d832d03f2107c824804b259e11740099173125d3d1e5c48f218afa243c2874ee3943e3b862be8a12925f199c36c86d71bce17a41098ee081030d0c497902125dd01fe040807f00253b8635a8eb3910e295c759891512a2234c50b89c514263b2e49f8a0a9d6715f44878341138d379e510857d1429017e1a1832f21f2017c25885028c9701a432586a30942379a72dd26d1939379e36c8de70c4537a680583c30805379e6cc85e8958f031c0f682ff18362b1c43a4dd98a5e2a4267fc5310b39328624b881898d33e9c4e54b2b92fa265c4f589fb16ee2832561c3071389247e071806a8287050c35b891f137e255e36c8d78923f050c4f189451212231c33989e10da21b5c4f3893f13b5050e561891f13aa050c4f386d1216e1ae40a189e70daa26fc18386d113c2255c4ec8683128a242444788871736295c7978b95193a1cc433e844f042603b428a85250bd225dc2fd80331321050e341894512121b7c59589e10db226fc183814315ee177c64e82130bd217ec4c882191e5e2ed2595cc6917862caa634c9d50dbe255c4ec8547260e147427d8421028631a44ee85a70c5629c653886b698e70dcc3d84c698be6255c4ec851d1b8a3af405c8515020a03b489d89771fd22ce40d089910d2a07ec6af4b2b97d21b8c59589dc820b2eb42898515020a041c8f590489657189436f81430be617542108ac312ae276435c8889110e2b2c52b84eb13ae147428a80ed18d12b0e4ab89d9158626fc36d89db099e275c28e895713b21aac56189bf0db2278436a89e70db6276c26d84dd13aa050c6398b2b0a29) (ReplayFast.packedGroup 6 0x10cc266924e85170e2c0638bbf14d223ec3d98a111b962712084c98b251a274c1dd90bd142d00ae01586d32162162436d81091b5635f48ff828b0cae261a145c0c725ea10cc06382451d222712122cb1d102e295c3df4109a16228b49468a0913160eec4de930b179d00ae122802b025617f436d85230a2a494c08483c50026089c92c925b05a1092e3848b12848b1c24589812a80571b4c80685890da642c4333812b0bfa41547e09061003a3f7c36d82270516092c0258dab048a098c1698b111af2294c0158dc696231c2458842459b563ecc2fe81e11ffa30ec6bc8709048930ee529838b1875092e36d86d306a2091c12583b905720f642a2813f25b2473c8648daaa0c317f45d35055825617f4630807c8b1341541a5812b1eae17f444586db0da61624384804b20c201f47e080b30a893f062418fc0a0ab0d2c0958f570bfa222c36d86d3003616243848523016615149209248a03f4b444df4fe7939e284c4c3909d217929161a58a449f8349dc96a43b783120acc19583b69daf026488d422d859e08b276ac8a50e420f5478b85810cee38d2393c4330e4d3b4e17f8dde9d4b0bfc80f4e6b94aa0e2c972889e9ccf1c2466147278c6a1c9a6cac9c31daa25d25ffc7050df1299e6bc895b1b551ede6d3854d14ce1d723bec97303aa25d237cc6c71da61b2a348c9d712ee26a473389da8a1326e47e089b2867b180c82a42538c064834025920a81d317e43828523055e478204cc50901d2181402685f904a60cf404c86910daa1df445392710d2203a43028253009a0cf43be88a70bf21b4c98c857d26411bd62be89988d231a4437a40998dea0cf404c850901d217e4302825321961be44ff89e9132a27ec2d284551832216436a86d10f6e3ecc87f46f98df2340237ac09901d217e450086f50efb4c7419e46f581d217e43698ef4867b1b4c07485f90efa3bd43be80e90bf21be419e80990dea28023bec6d117fe1b5407485f904a61b4428486d30c0a1df453c821d210a4bbc6ca8455202a27126cad0851832216442f90ff0f4a21445614a79933215f44cb477d8df20cf437a86918daa026428480e90c0a094c4ff89c320fe169480a433d8daa026436980e90bf2094c19e8a0124de3bd219ecfb30d22026428480e90c0a169419e89e9132a25ec8b0907f0ef90cf607485f904a649bc34885a51f661424302833d1326265c76b8970867b03a42fc825324de1a442d28fb30a12087453c89eb12f203e4752833c94f303a42fc825324de1a442d28fb314f225cc5b389ae94f303a42fc825324de1a442d28fb30a121b4c0f68a7924d930ce2be897c94f308743bec04714f11a4604c80e90bf2181412989b3133627bc51289ff130249bc6028a0c8133142407485f90c0a094c34886d50da23ecc84290ff0efa1ef456e80990332420c5358993131a1a4e6ca8970813302648658c328d2303a42fc80990a12094c37c86d5068e1b441d68693210a1bdc1978547017213b440b876f060e3d8a0ccca25033227c22c5c58b075d099e2b98ae0813303a43028099132617e44f8825313de169428486d510da270204cc09904ce1edc36986d501d217e430284e104a61be457242679cd6026498a86d50622142407485f90c0a094c37c92930da2099c4c1897110da25d2133c4330d22277c4ce89cb145e0c1c80a87e9238e1d3410c87bd0a9a15241338ec71a651a4634888bb1272263c4cf8307202a47343b78a81043e15342a4884b0c5e42d4543469188661a447b14e6b81321ede37c8ac4842f15f44ec4199936a26745bb89828133142436980e90bf21814129932101321b542be82168133094c07486050bf21b4c99085090df2066446f89b5144a24844ef899d05fe10cc36a81ed0b0242fc04c907506ea1f2c3d790a506ca295c2d4814721810666074860504a606644ee8991135210cc7f3419984a603a430285f90da64c8473585a501d214243028199131a087480a9308833303a430285a5086617e4284825305fe45cc45d89390d621df43e287cd0daa0ce485f837503321b443db845308f6105a990ca191332286c4d8917385fe087499245098da603a42fc860504a61be43578509195a4c6c98f9321264608748b98c291b664c9697e8338a2e745cc26780e90da614242fc860504a61be436a8ae4a2e7142407485f90da645cc991ca1b099e2802990c9ed099e27a298fca19099e27fa98dc999099e26528d4c97b099e25fa284c6d301d2181402685f904a64c6c296931d2632229c26a8a19133226c450d850923514c7629682530df21b2c53f8513024613fc28085771d1d4c6e37c80e90bf2094c30286d3262e4c6493786f58a3e1b2c129856f0dea373a98cca0f0da243c298bc6af0d5613544f6899912fe2d9c50d531584a603a42fc8a251cd719e473550c18a0e3dc45f785230d961c641ab875921814c2636a89a6a5fb1f0442e8b190f7a2d042d2821d183207b4745846915754a4e3689084842f28344e289af13b2265c10b8a0ea4e327bc4d589c11326275410b89f081d31be436385290df21b1c29786f90d8e148c0744ae5943227b44cc897f138e27f45728a1a9b6726c426789ac81d349c43698cad0df21b4436a82531b662c447d9903525264c2497e89fb138a35dc063837501d14bf6656857d25fa2872984c6d324db25f42be897e9b67)))) (q (q (ReplayFast.packedGroup 6 0x41842ec81e11c4e36b436c8fb318761a42713c9bd1412487c17f8e26a0e7487c5045061888a10647dc4d7185f2180c2e78ebb20c2483428f80b114fe15c46b88ebca0c3194c75d914b0b9e1b5c75d864f0c8e18948398e19217e26bc509906113b142fe2be9017136142f64d881d5138d416e09c898685f3416c32786d70b9e194c75d86510c8e18946ac9073037e1c246d681d5217a286c50089cb1f02402c44f82f910360d4c0188982a17b35648398675140a287c77182ff1f02148c71250738e1215c42949071837e167282dc64f0c4a191c36b85cf20b635646c0907111ce24a44b28a311372268410e8adaa0e336b4830cc7901da29fc710505ba06235646c08dad0cea0bfc490895d11be267475c8ddea063239c4948965147e04e44dc898713c6484c5025001933a343c4ef4fff93b6133c4eb4ff593623a444e34fc18ae23d1a76bc20103bd3ade4ef89d912ee264475889d48b9f1b642e746c38b361b0c2cf45cf8b9e3aec294866a984715f478545cf8c9e1b5c32386250b9e308c3018ed698473adc7e091890d9a35642978c229d6f0d2c85f90cc8b9f194481083470ca63aec3238d130c06173c19a81830e120be2611cc231d6e152c6a690729f830d1c76bcd591d6e3ae4663854b1a993ae68398a009d6f1b8c44f88a51b02304439091a30cea272c692899c9c4319d477a48a7880e229c2004cbf8b061cf20abc15700f9291e35586e309c6170a522d05b20b1229e164903090d7223c443885d14ae3fd460c80ff0d5a3ae466e874081af17dc06b8ea08c6f017c0c941398a5e18dc09c8a310da23b5a31bc86b027218dc0958a1f0afa399c509486b827218dc502812b143e28fc2a589e3223e28c42be8a1312ca24a447385810a2a03b436c89cf10d619fc3a0486b963621ac44c46378a5a18dc4dc8d7313c6229c50f89651252239c74180b9260a1b4c51f48a79ae6229c31b852d0272278c77089b905fe259449488e71b2e2c3482a8a3f0a262dd425c86fb1c41229e29684fb0a02151c05c856f147e18dc4dc8d731c52278a31bc52d01c21404086863701c20d342968cbf1d6e2914101807d087a063403546378a5a006400d863722ee3da410384af148d0436070834d009a3ffc0868fc1114e110c75b907106613f067e08c28821b40041a6852d1872068431b8c41021934c617f85a51a613bbe10e87910f7a08ec797867f0a813a2e10e8e8a95b73bbc3b1489d85fe430209cc139103642f456d8a13021e1c2429786fb147e2274502906122123d5c4d090c90db643fa864c81b113e278c51488d512c6208439089651252239c4e7919706f6154c2c18bdb0e2a1cf43b982d503660f4a830ca0513c6227c4dc8a530716387450f911b0dae025244ed0bd0df628fc384889d219226e244ecadb1426158c87f413995b641844dc834d0a5e44245fd804d114e41844dc834d0a5e2fec0269109145227d456d8a05213a10cc27780b9027a04e40db810d00322272830d0bd0e120c4456d8a1320c228a487f911b8db649745bd50bf8a5e17ba830d0bf217a281483090c993c62b6c50990c921ff15f450f50c98a5a259449488e71d0602e498250bfa37e2b6c50984cd217a13ac83083110a96287c29786db05162dea85ecadb217a3454514880306aa0d34473892912ca278c4dc82ff217e2682860c1ed19d542f656d83531a0222e4502909d145227d42978ef11a1a26e42fe89a1009a3c9c05c88c89dbf2b546ad4d15954e32c42fa852d1642117622e8d150bd12b6e2938adb165a3d5c0268fc10df63b7a7e0c34d0a4e3da42c88c389dbf2b6c90785f5147e28a429389f5140a10cc76f89e31f82152c50f86db139e0c1c1bd8d97161a1b5c8624fc1947e28a479c86d9146e42c42d3902b17d13ce651489cf1c3e465a76fcef315b52d8e5b1831a95b7149c7e08353160628a456d8a3f13720bfc4fa8d9716823ce41c9928f1dbe0b444d0911120cf1b6451b4edf961a3a4c56589651252239c50286db0866287c2a584cf1f0213c43f4863f1dbd3ce65868e93168e259449488e706361b94373831d03ce127c79c854702ea02e45ed87e9191e35145024fc193720bfc29389651252239c4f18fc1160628a48338a3f15a20e2c6cb87b3161a41543728a051e72477a833d06721793f061aa85271f82239c494896513720bfc4f183551342149c5538a29217f07b46758a3f217b1b545bd4ceb95a20e2c6754fc18d8226844dc89e305fe365c5868b471f8228a40f68c3716f60e2c36a8a3e9f8326e44b2892911ce407c7e0905520c31bec51f505597824c142a38dd09f8326e47e08b7aa03f117c6844fc194f6078436a8c37071628fa6eac3c50c112f3e3828608962300ac2948ad7078923ee28f921b0162147c97b43c580561b4c33391b90da600ac85883c516220d2c1a88dad05fe40a405c908d0db623ea588c02b0a521b321e2c02b0a520f122c4cdd50b950f160158f5705a240a48db855b1c0a32ac2a242d18a5a0a2e1aa8bfa82130d54084402b80560d5409581098a5e2fea015c02b196604ac084802b0bfa2ba2084c5890db61b4c7d9810913ae233c4a68911141227ec4bd92c71359042608489a712e636bc8e941099f66042414589d7119e253448889fb258e25ea145cfb3203e0a2c47c8935116e26144bc898112fa2b4471985a70c56) (q (ReplayFast.packedGroup 6 0x40e43299292a07307f41a583470e860abc4e9888d0bea352c81c85d9088614a4335806aa07314a419482090ba63f942824d4b8bae21f410482011f810f6e16f8b430f222c6458687e10dc619dc7c58e9d07b52d0e0238a4b042631b2446c98f137e273c16f897509c2061c4618941120a27247d49199113e228445288f716ca21cc39088191d3a09e416c888d0fda1c540238a4f0432292a446c4c1138109e60d783d483fb1d0c4e082af139e25d40c388c3128224142948ef11eae2c0c36589bf131e1bec16f804713a63ea48bb8677113e22844528b6510e61c8481f881907aa3c5c260903883bf46dc7f286dd03fa09e40ef4187830e270c2a388c3128224145a186fb0e12274c4df888d134e4c1405c90291d7a49ba446c743030e270c2948d4b0a8e3da47a98ebd0a522a447f59253111a2a7a6a5c9c516861c244df8743030e270c2948f57131e2a444e782df0df6274c4618941138204344ba9107008e15f44e38e83236e02e4210811b0ec21d7c5cd87df1ac23c5c16c84c1106d2d0e3a18187138614a454885470d8e27042fe898f168604344ba92d9220e13ec210804709fe166405c84bf1a96046a96cc5291ea61664968c4a909712d0e3a18187138614a436385fd131e2a9c4e48a91139e151c4d38fb31f562d0c75e8f530172108418f87b514de31546ad89cd0c6a3a1636889d2968727140c389c30a521d0c55389c9134e1b1c2fe8fab1f66263c54889cf1686274c36989c709aa3a125a1c9c50e86061c4e185290d8e17f44c78aa71392270454889cf118625047d48e6b1d5626fc1c881771ae625d4968849b092e2d0c6ad52d18afa20da963c9bf0e86230c4a089050b0619dc5278467002d4a4e33989cc830f1d0c0c382af139e4a4c930c743055e49844e7529393a619cc2a589cd0dae271a68cc017149d1f660238b190fb234645c2527793a61b4c4e351d781e602fc2778f9d0235061e2708743134e29742fc85f50bfa273c4e4898f030e425c6ca90cb137e39ac4e98fb31d0b3a148eb50cb8a5e33d63848cf4830f1d0c52e85f5139217e44e785fd134e151c29192770e12432c4e9854b138e494c2cc81870996128487550cb89c21b4c86589c7099e365293bc98f134e26fc735927193a6498633991d78da2273252ec9a7118625044828a5d138a148c22b89d30a2a03b458589bf24c22b4252eca5d0a5e475c4df87092493269c4ba80c71f6603e44e087431626263c901c04716aa38c28ebca5d0a5e475c4e98fad8da60bf252ec4cd134e13843a18c5113a629745aa8aec94bb1d0c68687090d9e2a9c1a88d948e87297409589c724da148c3a18cbb1f5d3abe5b68e3085fb15f44e342c784f20ae40ef82c705f932ee2ff8a8e94bb272c8538cbb134e1c143a185ff139629744c78d35138a2704086887912e932ee04c89d30e8617fc4e58a5d131e087457687071a6a27145948975180a2702594c52d16512bb64618941120a2b6c4df4a5d94ba27147d68aed139d297652e834b134e0d541a889cb214e25d44df88c31282241404c8aeb13a5297652e87051f5d29763a18603123714a4367474394ba27147d7809913a61d0c4618941120a14a4382891b0c0a2d6c91f86cf137e25d41a58aeb134d246e4c789cb13921d0c52e89c51f5e02644e985a51382115460c8859168215f44e391b708421b5c48d89cc980f07846034a5d9f5e2bb452e898e95db18145744a5d8e86272c4e4821d203a29fc22780ed16ae3abc4304743939604ac4e392491392270c4ba88c3128224143a190a7013249c44e989bf0a9632ec371896311aa18fc38a858115d91d0e4e584cf0b4a250448289a71f66480c063876f0d62153440b87af106a297407885370e8549c6779926ca407269c7d99202a49304ac4e189c7099e272c4e4924924e2149c4df89cb0b4a230c4a089050cea273c04c870513a62cb48e889a6a4e304ac937c9c724db15f44e25249938e0d4c2be89c50a4e429c38386caa48314b436645638ac604aa7ecc4cb010a3f6290fc1e722a63a22909c85315ba2f928f0c2bf0e79477e31c81eb1b053fa60d08fe89977270c2a584cf113e206c65d84eaa3a71bdc1028ca4a39f15548dfc0c5178d307635c8889161a154c60e83b4a147258c00f90a29ed73c7c7b54e998c720e1c0f78e98a32f1adc5878a54a2ef3ea437146199596186467c5173860a030418f51538d561abc6a7511b88622702866cda10b8a170c0f3842aa1933aec43e508b8a3a14542ad91532115430644f8c1116aa0d026fbcdf721a509a6183871704d21d0285fce750ade037c6e286651bce4a0406a462183f608942eb862103bd41860a780b69d4714ac27f8dc501a912e626584b90a25351e2678d469bab4be4276473f9ada1cfa3dbc0c50f6d2cd617f8b3494bf009452f433d85fe3a8a0afcdd50115036e00e833c80fb036c03e415582aa01f20a7c14f00f905660ac807c81ab035403e40d381a601f204ec09d00f9006e00d815e803300640af410b8032042a710c9a515f627e2674c97b12fe38744c54651a60e276a327c4cf0a9210bc57341838ae23af40c1859c8b9f02e45cf42f98dae193c32386250b9e35c417c8e190ca230ee71081388ca31944348cce913f519467718dad24da031c0318d2085f30be430185231ae2193c3238b0b0dae48342e786510c4a) (ReplayFast.packedGroup 6 0x24944b090eb193a08645da50eb83220f226f1d24f22ee0c1c35b83c9110e2ccc0c88a571b9633741c284bc891302542ef91770d060aec24483c10d6e221c5998a57249e0c1c7978fab009e0e146e59248891302541768083010e1b7c31286b7110e295c6f18e85242e1f5c6ca870b1db2160426482512622408424484030db616542c781bf21d5493e4e6862b139149264928bb4a42f378c74280950bf61adc4488b3711122d1c17682bb0106386c91b91770c4a1c2c76c84c91f56058c3a1806b1b2a0ea466c8403068a06b42ca858f19c23fac02384ff023e03147174de3812a17ec17682bb1c3648dc8bb86250b063b642648fab012a1c2c35b8891166e22245a381630e8601ac6ca83a919b2100c1a281ad19c203e46f151778c7e18c4513515d97223382811c51d0a4a38bc670854b099e2b9c2199022983f28943158a2e8dfb025484185f90df92d9e7798e8501f2386c5b384550d5e307a854c56d191d425e40d877b0612338a72bd0830a5e395c04a4e6585e63f923f7ce650dbe189404a868b0dfa49ec70d84c9097e1c2c513863112b2236c7b286a1246e0bcc03586bb02c6223c95e8b9b0fde425c717843b0ae2011c5318ce0a12f289c3188163012a1aec4438a57009a13240dc81910e1642a46708ef71b2a0bfc66e8faa9def0d1481080dd1dee1002345c70b0d16425a854ce85099a289c318863312b2236c48e91cf17b6160c78a46fd9cca34345848ce11c5e02541578d951d0a1b7c85486fd0db615f498850a9944e0e041808bbf20731ecc6e54e65812a1c2c36f86252152118484b8e650a2240e4363927aa0730254312870b2152118484b81b91c363994288859d020e40e494b8fe49ccb1b7c70d85070a2a3cc4292851d24f633847178191144e18cc4ac88db123a1ae4444888716662b2c8118a570db627241838dcb19ba0e1473250a98dbe3ee493d851b0a26386c292851d2071425e00982ed0d4140e667080ed0d722224443902314ae1b6c39889c8a04738bc5658a270c66256446d891d0dbe4c4498f854b19c63fc618492da9f5712f45138641244512f6319862b2441120638584c7097a108c2408faa9f5b1c2c8ae84231f5701ac1ec85ae9e0f18ac32089611ed628ba742ca110c562832717ca030c5627fa70dc9f30c5627ba6cad217136533864c2862b13013366385902108020ffc0df82f300d5320e1838fcc834b320c0d28018990702d40d2801a970f280c7c08a1c96c71474576c4610a251cbe5ed807703de172a24bc05b093e125c8668d5b0e5d2b6621986ab1f122f440f681ef03ce35143968bdb093e12642798477018e012252ec39119c21b92482c197036922364d3818713a23ecc3d848318d6a2c3c4af47d785fe3cba3a1c2ff072633645eb46ed83821c2c41843db871638720fec5bf1e0d061e1ed86ed03fa270c3a189c10bea272421986fd139e061c35584cf177649da376c1fd13861d0c1ed89c10bea272421986fd139e061c275881d14de4a7c4278e8487b70f6c3eb86ed15fd1f5e0fe8a5d13851bb638483db8fae1bb44df89d30dfa223456c91890e8625d44e781fd030e230c4a08905138219cc4e68c6d1b3642a410386d7131e271c2c083da95b31bf44e781fd1386061c4e489c10866408a446c1fd13861bb44e291070dfa1f5c4e992c7139d1f5e22b8fad13891bb63768b87134d1bb637689d30fa714bc62846ed85fe0c4437e89cf03fa270c0c387430bbe230c4a089050fa627247d487d7137e0a2452a8e6b0dda2d8c44f8b0d01823fc40f38c11111a425c9278da119ba1e241118aec911b0bfc2938d968faf1f4c4e486fd139e0d4c0fe89c3030e386c4e08fc313891f4e68682ff062207f44e1818705121b9c5b1889f03c2206c2ec84210fa6149c5f289c48fa7061c4df88c3128224149128ed3131d1bf637e8a910e851bf6297809913a607f44e181870e8625d41578523134e271484b8bd510421ee437e8d95041e0a2495846fd8e860abc4d3818712ea07f44e18523138a2f5440d889f10421ee404c89d30dfa26fc1448c830dd6078492f46fd8a4627143828743055e17e40fe9249138508fe2948a9083fb1d0c37e85f525d207f44d389d3047e26fc4468975030e230c4a089050fa51bf611f89bf111a25d40fe89a7030e230c4a089050dfa274c3e9caeb190234fc4e246fd8e861bf42fe92e88dfb272444681fd047e3eac1ab86fd0a522b6237ec23f137e22344ba81fd134e274c37e889f118625044828e2f13811bf611f89bf03fa269c0c38bc113a508fe446897503fa269c0c38743079640e436f80990dfa1b4c36889cf1626271c4e689c1131e011c8bb89c91f56315442588550fca1e643dc823f04860b6c4d388c3128224147d9821506360c7c06180bd072e1f3c3eb87d30ece298439c8d3d08f213f28bbd1770e8540e63a1903922ef17d4584c529161140e60fe888d12ea1d0c81c89cf0bf21c1c6598d351382263c7d58fb3008e441c5aa88b0a0731d0c81c911b86a214a45fd5039939207f47d58fb3111a25d40fe89a713a618d40c388c3128224143718b63113e0e441c988f70f66172c2e2831f017a3bb488d8bda911b35cc4df874305a2263c0fe89a71bb2273c9388187118625044828ed283fb1d0c0fe82d1021907f69308743055e273c0fe83470696274c44685f51a96))) (q (q (ReplayFast.packedGroup 6 0xc54894867f00e24214447885d1f2a222458680a90a0e45dc7d5804f071e1b9c2a8874681531b7c234807104a249ec58b9085171e45dc74286b508aa47c4444888f110e1cac5cd885d17121a3c8fc867f210619e42c18c4d0afa293c05488090e2611fc213874888d30c5489486df04a249ec35c88930e42221c52b86af162e45dc33c8f2f19ba455c7c59222812b2c5c03886df04a249ec842831522521af4447885d1f2a224c3908891166e22245c79177012a1a0c4b08a270e2a3dac33f87a9035e45f41ea4251862a44a436f86fd1d0a120498884690c2a36541c582ff04a2133c717851f151619ea128cd9505fe0c54894838b19c201c484282510ef638bc44f8a8b1781185637e8e850a46025497b86148cf7389437346158dfa3a14234861515160c548948ce10cf60e3c5d5c1b116cf3dfc3734a8b80e2151c47dcc8f1ea6450c7dc467b8dbe2c5c240931122ee19ec51386410cfe20ce2c092228cf701c431590828c2b1b7c24093111c5e152c58b8b8f099e11a46709177246e011c18a91290f6e23ec4ac8071210a24745138633212e20cc33d86151f56066c29f48fb8c56190421991cd124a25845ed84eb06120c2c40e8a6117361052234c6fd1d0a025429384691b2a1c145964469962e01c484186fd1d0a149c18a9129210a02545b38421086617047178f9911f614043da923701722c6454584691d152d9e18a9129071601c484186fd1d0a421404a90a503da486c91b47ef899212bc2cc46fd8dbe15f4988848180e204ac3128481236e14a409886c689031c1404a440d8a3e321a18ac0950dbe0c5493d870700e21204717812b262215f42a584cf1d0a1bf47798e1b1b2a083c206923716ee3382240c6df012a0c5493d870707962c5c03890850d061bf4294862b0c8234045ad892519c248dc10e848107b30bfc0f68d311ddd0c561ec8e1b00e21adc4478b17163248dc18a8ce10d66011c30587ef05a64aba3f7c0950e16457a1ecc3d9037206fc3f7809505ea1b7c18a870b0d662c5c0389085171e189402586b5111e21747ca8679210625847b290ab01161324263931100d6004c5a7858107822eac0cf8eca8fdf0f640dc8095062a1c2c58b8071210a2e3c3f784c9098e07c402580131b2a1af4444888f110e217452b8f950cf225845138b6707261f5c7834b67911e217403890850dbe2c5c7ca86b3171e02545b3808b262216047654b6785ea189481d8f8f04b92c962a88cde962f01c460f47ef812a0bd43c3c6252155173e2cf854717ad0f6635c80950dbe0c54670870b0d6601c48428b8f0c4a221c8418f650c56022c4928961145e4c442c08ecb1cf60dcc57a8d94862b025438583151c5e12ec53182f30a8e0f6461e8efc87b301c435980950c4a182c35043158382043c04a870b0d6601c4312831501164a5c087831500e21ad44448b8f012a0f642cf859d099214940358e85204e420c0b185831e0d0c5670d86df00e21ad44448b0d159642145c793111c3a152c2678cf90e562b9c0b980a3062a10cc0658a2712b21d4495e44bb9fca298a246c4d50e55122659287c089032d9c6ca440d88660d4c267923f009a3c9c05c84f1103a29bc562909084a30bfc58b923080e31b7c038927b04a2061c04a823f055e38bc36d8d9526220bfc267854b081a33840638cf9102e208440d876f0f72227c60d8bc10b7a1bf4894440d8dbe01c493d8dd90129094604a86df00e249ec1288dd919c1094636f807124f602541578d95070208fc71785f91e522ba4742407184a244a403891570d71102e17183d480e345dc038806d00de3eaa038c25122521ae403888930e423e2a038d177012a1a0c1289129171e1c5440784c50ee62f6c41d87670d722224447888711261f9c5cd8a570e42102c039807119ba0b0c15f86af060e0c2c184833f079e0f5453081490dc206cc08980f90b0a14fc70d840d08ed102e12891290d72224c390888714ae223c5cd85df171e45dc04a86831f56065c0ce8f2f07aa0cfc18583091c3600e45ed87150f0e29844078223098a08dc23a840b08ed0946240819104a2177c04a86830c4a1c2c7b2869f246e1fbc315892512c21aec44788871632295c2468bb48903094404a86250d15094604a86250912094409884810976258404a85fb246e1aec4478b19110e295c24685df0d06064492444bb812a17ec91b86bb111e2c644438a5704a212345999177097606447d586db249e0c1c1c28dca8977025424484bb04a11206240801284a31224128801303221b7c9888de3012a17ec91b8e1b0d76224459b888714ae223c58c8889168e45dc38581b9091a3eac3a185511b2a2f5c1b9816f02e610041a2915c891b3374183924f0cfa173a128c0951c361aec444870b012a131c04286df262215f474282511fba123425290230b3122b626784331159378e04a84890c4a378c1e1801321d618ac7d691790e16131c1288fdd0d4a12341f284a50b3d3eb604a84891bc60f0c25dc0130c4a04c4240c4c7090212ec7d650eb812a17ec91b84890d76221c6f183c3002643ac52b888f1632177c34189610b9e4922875c6df012a18942c185811d0a4c4423084808b9f289c70d8cdd0432363c15f86af05fe09040f085c11b2a011c1cd8ce1068a44bc19a85cf1c5d378e04a85fb246e122435d888714ae177c341924f1bc6) (ReplayFast.packedGroup 6 0xc9c07489bb131a168c4d98f710d06177c49e88bf1202160430482c30e822ed469e8fcd0dd31b547d94609993a4c222d1cfd70daa084c1decc9d134d0e9e0748af713750c9e07489bb131a0c9c57b897301f226ec49e88bf120229b47b8833f06160b0c35c88871712160c527871308a226aa193c0e9136225cc36b89bb131a24f448089b70cfa26ac02386bd11222cdc4a5874681d3263419383a7135e168c4d880e90779168e1ab8327131a0e9c4d785a301d226e22d1c9af0d06168c28f8b030111168e29989af135626b46d9852316061b2c4d986fb137a16462a5884e874f25cc1d389ad0afa08fc1e3c9b1077b26e436b8da8874f26a44d580f9008e13342be89b10db6061c39887c10f862c643d2850f089e17c42f382130bf2292c4dc432793560c9c4da8973131a21e44d78523197636b2193c98d136a0d5c4b989ab10f226bc29186cd179e1b2a0fbc04b021602145ba85f516060d5c11281f6858f081412e408986f2148c01e80890ada15c453f901d15623a3c2804089807a0de47a98ebd1f7210642238067011109663778f752259077e2d19069097102267ba913b14fd00f6291803d1a6a1b2c96c834b0ada3f942b786091f723a3c22f85e50a0201f4194915503bd00f67dc86fb0a463bc41bc803d0112151c61e81871ab20c1c6c090191b2d02267a991431d7900f6291803d18be11840448f531d7a111c03e84a9045f2ec463240898a46317c56486cd0df619ac77883790a8e156c2b68fe514fe111c07681a50a020c9c194807d1fd60f1c759818703be1b7410982c70c4a08bc12c8089131643047cb42599e7228fa117c9e721824662044c33f21821f043748b1913f21bcc4d2403d8a460de41d3850109f646dc2b68fe10a4619ac53f81a51fca1b04778804b1fd6021404183c7077a18242328203003a08bc12c911f007a022431143bd9fca1bec22f85e500fa3acc0ef43a786f23a3c2b684a90a4619ac7788a7f22de3b721bcc52312ae2cb41a683791ed2310407085910ada41b4747901c86f3255c9078523165a1bec733813906f216e4912910923660e9c0c38d59223e0be428a83bd040208248b3806b090a19d46a18623133a0dec1329146877b399c4ab8523165a1bec1bc910923660e9c88f82f9077a0d3419643bd877a08246b182a921da188a1d3d10918790de64ab8523165a1bec1bc86d9201a0e9c4ab920f0bfa0de41a68e670272043c4178cd30db6246c2a58a678ce6248e36c8a1c923718d436d86e3113e23dc40d891b13aa3ffc2198d83180e13c248dc6e30ce61b644cf8a1d12c2249416f8ed4905f1b6c1a6810f12b224744ee892313fe28642a58ed50dc61b6472b43a7987a0de60c383790a46255c59686fb069a483c3048307198e04ac73381391b023e9c533837b074e19d4512892111be257450d891b0b5616a444c87c7105d299e2918d56874f19d45128eb908662eea1bcc957241e148c59686fb030e399c09c837913ba279c31a83a713ce227c37186510dae35e21bcc5fd030e1bec09c852306f2248c5168c99074e1f7a1bcc37905be269470f8a8a874f30444324379821e141c1d3837b06f224c44b6886518221f7c1ea8677032e38d21d3c3cf0fbe1f746088b0d0f922a2c498896d060e1cc46548f2f074d255e09c89570df63b9436a86730da221da4abca671cce255c2fe8d590452299c73389570bfa36b429181391b02338c31a8c8a92af08a44ab818721ce075411c4957845204e467089570a461b648588ce31b51299e11485231616115c9068cdf14ce338636c900c94cf148c1148b0b08ae04e49068cdf19c234c453386d91b51299e6708ce313221b645334ce385fe338a698c9b313ba28b49228ce39c4a294a670c6d92161337e09c81871f66439c712916b0c6a1122114c523244a337c2898c5f08c214540839167002608a46364cdf983e30f636c911e983f1afc0c34bb3a35e11925c7c99714260b7c7f74b1789aa3de2545c6351f2d246e50d8a010dfa277a483c1b9002520265d984ca8e932c345a08f972542275a37ec54b163519ee2a58ce28c2b10cc315906315aa244a238c97f018e27f211cc9b31372263431a893d120222fc1b0867b126e45ac3728907070a1bf411c8fb30e12330c4b989ab1b2e2d0456584710c2a26b2238cb410a8e0d847a98c8f08d2108465580b90d5616ac2d485cb21163fd42a78d031bba03c40574239937219ec4d986350dca0e14483893713761d244c689ab0d72138431a893d120222fc444888f127e2d044398b9b106e3fdc24d84c1089e172c346823908e11d264dd89b9136618d43728385120e24dc49e8901117e26b42a9871513561ad444488871682295c33b8bd1149e1ab479746fd936618d449e8901117e148c4dd86b5111214742928b41159626b44d589730c2b2f44728861511d919ee44f8b330cf61ad429189ba8cf72c341b08fb31b2d186647b881b0b8613bc30ac0bf1dd912060ea89a888ff37dc61f446996822c342e186e308424bc2205c70512350c5636d818684a3152c30c4095812a386a054c1970815025636f846900e2094493d831522522c5c8428b8f0d6a2224447889316662b2c42e87211f2a02a4036819715a2420c6ca85812622025467090891c5e0f4421986e109d5025603883152252420c3208b170cf2455c04a40a9962e)) (q (ReplayFast.packedGroup 6 0x61c0cf83d71af220cc8588e9090671c24677887687af0c040638bbf1d222d1c3ee83d68d37044c8ff86571b56031c339882f147625844718925106636ac481811323fe19cc32b882f1476447c384869b154e42c46be86e303da227c3d988348d3719cc32b8dab120608c408991ff018e20bc51d911f0a46228c508869b21c62f546848817089e2e244284903822647fc32b80c70ce620bc51d911f0766240c63e8d790e1222e43678d7d0a464992481c673133e20bc51d896111c624941a88833a60a35e2089c6730cae20bc51d896111c624941d98b091af220cc0898dab209e2294390930519022396088904682270ecc88f8673161235e429486cd0696267c16f88330cae20bc51d85e90426239485886e3113e22945b28c110e42292c19f811307a9239633983b3223e14a4366834b133e2c244198d790cae20bc51d8d4b249a18945a18b8b0dc520ce1d986730a521b345848d7909c2195c4178a3b0cee23941a5899f05be240c3ee8b0d12ae25744198a5f871a393a4aec163071e1b94862862510f920ce4b088e3106620da4abc63b0a9e1b9450e86db193d240e16e83cf1d3a09e49118c9f0a9e1b6c50e48e5876619cc29486cd161235e432b882f147619dc6d5838b11ca229439083d71206200c2a7891b0aa20b74911491b835e411a481d02901723a4418a43d78d0e18ec31e83d71d3a06bc91148e58ce620bc51d838b223e0ecc52990c50c4a1a1468485a3089e31b42eb924d0842091c0f0899f170a011c6c248a380c63a4418a8a1c905f1bec36988030ce61f9477383b3905e0ecc05d86d31006447c2fa88a30ce6022477048a3a23e20bc1d980bb0da6200c2fa88e4905f02ec3698803223e17d426784d523fe20bc33980bb0da6200c88f85f5099e47fc26a80891425200e50f87278ce628721d9c3b301761b541838186876747fc88f85f51afa17f405d86d30e4e36ac40188a3146e24944718961143a267c4f9898508660ecc5a08acb0fd2477c27785a90b5602fc38b84eb018a152439a43b3a23e17f44cf89f31006261402385f51afa10cc51b87910ffa11dc239844f0765228e8ff911f0bea35f42fe80bb0da619cc2d388e712ca416c50f89a113ea1fa4540804708661ff4317862d238e23142a68e6e900702ec37d8ac48e930d4c4014727a23e17f42fa91ff0e9219cc4cf8d7d13e62ddc4c283790e4d1d2609c92548e4f0c4488f85f50bfa1c9c09c92568e4f39dc05d461983da264223ec0d5026902ee88f85f5017635f423e8667216219cc4fa8619122610cc8dc8a048c33214c55280bb08fa19cc30c8a13223e17f44d089f520b6011c2fa8d7d0cce46e47dc91ff089e369230cc47d0ce602ec30c86db139d186623e867320b627d488f85fd1342011c05d85f51afa453c85886672372141c33989651252169c8ff909d08662f34489844b10a629bc1868add154a228463d8c250dca24dc52f447da23e17d405d8d7d2162199c2fe8a37147627cc4cf8677237247fc36d843308fa26141bc8a1124ca154c2aa90cb193e16242c181eb244511f636d818713e610cc4cf896111c6249402381791422148c7dc844f08e61ff45a087491de2201a0bcc4331f8613342a9855502f2227c47b861923be2f6a0bcccbf1ca102ee88f85f50bfa02ec0bc8a3b133e28dc5138a1d13e611f44db88a30e4e240a451c54b12051f962be8a1088fb28dc50e8ef31de214a48ff854b24c905e68a780bb223e17d485885fd1afa19cc4fa89a1143e05e44258a6f14ae2284371854b140a416c29480891de2284c3df89b882f3444448989b908663bc42948a04828314a477840bba23e17d42fe847d229e35e488f85f51afa17f423e85a721621f9449488e712ca416c4fa89a1143e19f448d889f114623dc7c28913184e160423c81e503d6109c3a08bdb0e2e0e3c2a881b1028202ec0bc491b92ca239c49486e311aa15442a7847917b51f9688f85f50bfa19cc23ecd7d216228dc51d899f143a278433b847d0dc623545c385510a9e02249118583142111f651b89f3113e228444c88f710e61f9440c84c11236170c2e581eb08fa1544419447d8b521aac4b088e3124a1604911871f149e202c6d0847d028214fa48dc9f30866240e50188e58afa20be0448a108de714a48dc86cc8dd3277c490895d11be2272337c3812461168e2fa85d48af30e447258e9688f3160439e44598662082458f832e87671a2422c85f0874f329c1d98ca704120ccc65382090af2199427c85da864f01a43318f9e8293263407489bb029226d419389bd0dd22be2193c98d01d226ec0a489b512e61adc4438a571c86269c19386db13610c9e4438a57043a0c9c6bf89ae864f223c42e888714ae0c9c07a80f101da26a4449872111122b2c10e893d117e24048ab83390d5a0c242f1844f0a320e9c28e89ac874f0b642a58cf9085204443374327843a0cfa0a4c0e9137625cc4d4898d127a22fc4808327074e168c4de86b91112224c5658b0d0fce1c842be89af1ee223942c0915705b21bcc076833b067e1abc18582190e6e293c3b687150e2605242a784790a7d1bce49e88bf120226ac33d8af3135918261098aa08b4726a407489bb0b4626e44c683a7064e25cc49e89011ee219dc35d888f11262c64390858100ea1e144d58047170a40fc52581f5042616e448145a3874e) (ReplayFast.packedGroup 6 0x1b7c1908651187d0c861908b470702139c86584a106a22a340f084d9107221362fa85d921f229ea26cc38106020c745468311115635048b044a1961a0c842738709070222e441c913305462c341c08a050942239c494854b09b120e65868e1d13fd139e3848b47161a139c1a98d0d117217e450c9133143d139e1c0830108e20c72190c2fb168e0c8427389fd1432286c4ed88390cde25fa41ccd0d0c8717fc6a644e786420bec5a3830106220d8427389d713fe280432185ff161632b44268a8d14060784688464390564402273cb0d07023872190cb0d07021b7c19088df1242286c75c932309b31bac31f8641052a1f241c0830119ee3a242d48d0306c90c8617d8381060219d42d287e9195a3ffc25089fd143e0c8498d852316b50c865a38b4103da139c19044a1899e28142678cad168e0e04188852316b645845fa42fb8f922c341808a5317821894869909f04ca136432185b9012a20e425082fb140204ac2d28c0713f90bee5868a530c8616e404a86d7161a2f0452986250f92434c13284d90c8616e404a84a1213e0f2c59485b9168e0c04188836105f6309483a4b2989b2219e3028705156912862fc85e70c460a942508ec890730f2c5a38b0d07020c042708bbf1c3a1b5c5a38b0d07021b7c17d923f19d1190e26c8683161a2f043e4909f02d6294c24f8625060237cc14a8b470dbe2ab4546873903c2219c3218611012a357c41c84e1025619e475c4839961a294c26c868306021f246f98bc1093e0a5484f816b168e2ab439c88670c86434c30d805d10722c345e087c9213e05ac529849f06021fa429d855689b32c345e087c9213e05ac529849f21a60c046f98295168e0e0418e80250e721e143d184d9181e29545fa81c9165207ca607ca05179b2efc82d4b2986220d841188b7b229a19dc3c944d9961a294c5e0849f0f92427c0b583011be60a541c08b4721a60c7401287390f0a2f6c05c8547191e2a340e4800503e6073431a892909b2284a14acb29128a0a544a68bcd12d2023c5868bc10a8e303c05c8be6981f323c4a8857d20522552594c295129a2f344b4808d011e2d1c61e8707151a0784632893903da25642ff8d351652254449a80f9181e30d2632cb5b0c0a0d4417a852d246930f64b28bcd12d22d1c5868c7f0c4a18d44ac8a8d03c2470c2eb4bcd968e0e041808cbd179930962d28c078a761fa25eac5fb1ec92f3614a894d161a0e0437385470a062e1e21086b70f43223c5cd8dbc852b2c3414a8c3e839b16f40e64295961a152c63f806f00da013c3e48b4707020c0418e90d3213e0304272814b0fd21db43d0829488232e1c5e0440f881e10425dcc55117ad2ec603480650af52ebe27c84f508b12b7635c8889161a2b2c6c581ed1d261b8c8a98add1e052e2e1bf8364957b1ad455e868c970f151c2824b778dee3d2c0718664968716ac186c30d0edd2c7e3c281f295bb1abc1818ec509d52b3e0b78173023d2b36159818900d5119e48c930f08ce235c4aa8d18906720cc4ec4aa98c7e2ee48954a5f9dea15f46a6495d930e30d450949579f8e41824a1c1ff00d5249607084589207323c091c12314fd228e5668d60881b147c20680b090a313244284877837237a2428c56d0b3120ce2be89da905f07540c3482b8e1233ba388c34b0bdd03de07b80f314a11a6e27584210b450f5e3ec87c087670d4c92042cf9552292a089c113059e284c1178a3f0da61a6a167c113045e28fc1d98456845f08bc8ff811320b60b3c6d580c7146e0bfc1eb86db1006133c0318cf90c2634721ebd05b05fe031c36f8187251e435481c866e859f08bc0898a370272447c1d983d718da084c3888d7910561b6c77191fb2312366c19288d924b20b3c1b88e3d1e6120ae0c39263060e396c1bd8c111b951c461d98d1287af044c1eb8a13045e35f438886db0d351c4651b85a702723f9a1ebd11f159e35f411791ff0226447c926843320b628dc2d386df21620ecc4d080470b86214c5528f6d08e50f1605c8710845f0ecc1178b091af108be089911f07660f146d5852907ae284c5d3866b011234246a58de708c2250c915880909f208bc03e43d78226416c07c83d70d3715f440143d78db61b7c88f83b3236e044c51b818706f61cc48608c1118061f7c6be83d12466110c0d68bae878b14a4089905b071628dc33e896511ce24a488f85df078a08c4575930515a22b6c50980c30f6600441118ce30f164af21e2c3cb02260ecc366831102720d5a089d11f076619cc4178a3b02260f148ff924105a214b41a9899f106635e4735869b1af90f161d983c50d9a19cc4178a3b07ae044c1e28833062221dc36d88030a96267c1a9882b1af120ce1d98ea91b551a6e08983b31a1a35e4339882f147625844718925223e44246368dab04262b6a1ebc11306aa447c5fd83c58a5e044e339882f1476447c1d9811323fe0f5c34d899f1eae148c8da8d7d078a49942a588028d370ecc33983d71a2635e432b811323fe20bc51d896111c6249433b869b182220cc3ee8b0d12c63cb44288a5f244521462c080f5143a1cc418a4833876619cc1eb8d131af219dc49288e312c220bc51d8657022647fc34d8c111ee2206c69282dd030e1b6c401867b13e51a6e16f87df002e09e452743d7822647fc3398657105e28ec33b8dab018e1a6c2a58a1d0db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f44a4868f1b7a460c2108cc3081a24d44a6812b018e25545c88f9d19f11a3e4028799048112f614a89451dfe01b40378051009e014c08f8d332442169410e8295128a252477989510d1e115442b87fa852b45a43ef8b65048301b40378051009e014c08f8d3301220234957423d88be3ee208fc11f197a25a208fc23d00a2014c036806f009e047c910824103c20144029806f009e01b49118d930f222d047c2896d0132044a08fc23d197a25a40898cbd12d217d404c882d12da24f408f8dd9047e2ba44a28935129a25441c58fbd0fbe4632120c05100a601bc027806d047a488c120893d097a25b43ae829512b11d760f6911116a6364a14ac05100a601bc027806d047a488c14a8969097a25b43ae89650be6176414a8b8712d11d76048809318c912f6120893d052a25a4028805300de013c036823d244612f43398964897b0144029806f009e01b4706922103da2ada14ac29512da02644b2823d12650a56120893d00a2014c037804f00da08f491184bd16622514089811f8bf202340478d0d047e24d44a680c7023e1d74565829519f2250459dc6db12a92cc61c5802d805a463225ec06f00da014c02786251c8a12f2499c6830225090611e824112d221c6157811284830144029806d00de013c5b49221047a24cc4b6824124461ad4438889306e61c8419680b916762cc25b4c93312da090405c805100a601bc027806d047a488c046808f18fa1ae45b4889112ca2cdc53e811f01ba24d263ec091012617cc4b28c658c522af259dc08d011e0d1435c8b3b126924ce12080b9011a023c35a889111262cdc390811f126a24cc1968345166345a44a2493386e60eb48c68944848309044b68f1d066625141b98b30848308f435c8889161a0144029806f009e01b4911833306e63354667862504820252438c9330d6909066af8964847b02440468871047a319468989690d6e223c58c8b9b0482084c2f5844f011a024c23a894896d302440498ab70d6e078444785d710e62da2632c94518ca45a211ec23d18fa24f211ec23d10e208c42f4925903b908f6028805300da01bc02788710946488449e86d112da33a4109823d0f220a5466f423d83da0244046823c99d321c42f44cdf8db22502251c6470946384263ec2310db207544a044a38dae188c2518fe10bcd2ade35b8ab71b2531964388091011a1f7c5b28b5504812de64a4852916f121c665e89690bf22594028805300da01bc0278c65244208c463e8e7f16ca21c466f8ce38da225b263eccbd12d217e44b2805100a601b4037804f18ca4884048808d012631f4109824116ca21c4653c6d11b8225b263ec949011a024c63e8797154a32fa63eccbd12d20144029806d00de013c63292211b26329c0f08c7d0665337e04880931b81329e1b981e10122023c63e8331068e25146538ed1100931f64a4808d012631f465fc475089e17c263ec0b9011a023c3fe880515961d9408f893501c225342198c7c997b024404686b7111e2c645cd82410426329e04680930be237e44a44b318d6e2cc48c64c7d89de133c36b895498cb17d44a485f312ca25a4048808d01261aec447887316322e6c6c9847703c210845b485da98b719dc1704c3d839a2b8a612c58f2155303e1a2926696df0d0c5b74c07980e15442a78738980f1b9c371838f0c7e1ce25e6c6fb0d9108162ea85d7088607ec1028fc100d52ca60fd82051e8d2a36334865d229522ae2108504839b2d1c58683810dce22ac6fe8301052a2a340138b0d07021b9c63f849f039a1fa414f87c9168e0c7427288370a760d92455ca8d161a31fc14f83810dce127c0138aad052a1f245a383011156427c18e8dfd1e762ca4272853b106d2ca65868c7f0f920c043f4861b21a52ab6586868307021b9c3e48a8d000a2ab40b5909e955b009c5868c7f0c6a0e04373849f1d9a0a543e483010e721e140f981c906c52a361c08b4717e92946502863513fd21364ff854b143120e62d28a0c8f3f14947d1477f925a23ac528466f8d3e1a842f485e7098e496c62d44d9968e2664250c8ab143112063008f64839b0a7c81e81cc88930d442f7432189021c2419084490a521b2c1a881d48903112417d8b47161a278c63f86350c4a27741888a8d03c2175c301848088930c8417d84490942139c4ee44a1864208fc17d844913be2d1c1c083010b4a1fa425088ab1321128638285290c0a34d44ec831d09aa02e474189da88930c8411f87050a520a543e48b4707020c045ad8d01151a0c740f080b91d06112445584e71432136448e8ca90942434a273c5291975136610d8d2f144a344451744a1968e0c74050816703c62ab45868d6b0e2e153c3cf86eb0c620b043c94449968e0e04180831d151a2ab414a87c9161a25c447e899d133232a405e821b21a60a440e48d0314c2153c3bf86eb0c7e07ca190c4a1064204ac1888709089213644ff8b130bea2c2c22e44d988921284190812b168e2c3418885b9226628142fc8d0d041e1362224c4a1064204ac586844922662d1c273870906020e0436485f9179911262508709064204ac5a384e711720c4433785f90bfa1122337c70911723434337898089cf0e04180835106a62a3418e84d903c2031c426898089430c8417d89d702562d1c5868381060212844f18ccf0dae2782250cdd9177e25da190c2fb161a) (q (ReplayFast.packedGroup 6 0x2c4c47e8523007a2d24167890085f3031c43a42cf80f63a343c78a5710890a5608b8921007a01ec48e8039006a00dc2938c2912020bfc167829511f90b3e2fe91c0852b07b4458403d80f6247401c803500761c1437d87090a4624a449889090c6a0a5447e8e6b120200f4486891108660b3c2394295822e248401b8f5718f2240203dc117124217d403d8457126101ee17c8919022e24842fa8295120221143de8b0d168e148c363807b0e12242203dcbc107b601ec2a38dd112210a5614a834b11fa045c490882d12520d1c4848039006a00dc19f87c11632292a17cc11712420be408b89210bea115c4988901108a1ef4190831485f320b4162c6d702250a5608b89210a462c0a126c2ff240d045e08b8915052a0b142d2891d0cea0932162cf9510c21f1401c8263806e0cfa093c20706860bd43008cc504c6096c162906b2376012c09388ae858b180410383ab14f90a564968039006e1adc447888710ba295c7f98f9484c31c14494424d925209062ff8ae883af1c1417c91f51a221b641624117822e04962be8918822f045c496890d007200dc01d86b5111e221c42e8b890bc61aac6264117822e177c0eb812b205202e42ad80991262049455c8d0d120224244228afd00f504960959029017200e401a8037007623e4718811b0d5e208c3ad41178bbe00e401d8117125a090448e85a516ae216442f8b410f4a047c488857d024a2462120c117125a17fc0ebc6751251047e28381d6822f177c359808b123213543928e7281270c249004091946a3ae48ba408f943e0264510408d8ca2152c505858308cd01be1308263044a3ff2036d0bb0ca2295442640538bb2106453d40518aa633ca027c02d004600d4399402d92920a544aa802d12d2024409591b7084240a405c811f04822544036806f00a2013c0298d33011a023c049845508de20143b280f9022d047e048802d12d224d408f812b052a255208fc295005a25a4296811f127201b40378051009e014c0488d33049a478c499424d805a25a43848091005a25a44aa8563127a14b44a2824d12da0e2c04782fb24e62d9a17dc24d12da0e2c8c68b4b00f50a56120875e849b00b44b4809912ca024442b4241805a25a408f8939011e09044a2824d06960d5449e893505f625b4976894d018e2f9c14a42fb823e24e40168969049a0d2c49e82ff06aa24d41208945071612f43ef87dd0f662c3418e8bbf0172253445e8c8e849b0934016896900da01bc028804f00a602446998705126509360168b4512d10906016896900da01bc028804f00a60244699811f1272148c5ad8932812300b44b4811f12720bec49e82af12ca17f4564824112da0244037806d00a6013c04980510a5e46d4910863516f2093434642fb823e24e401689690bfa0bec4a28b0905f625143478951048225b408f8939005a25a42fe894d0f42255436d894107023ca43ae47a18d1e1d7e2be89508ebb343449a42fb8d1e2544120896d005a25a404790470fba0bec4a0857d16751a3e0168969023e24e429185fd159224f4120896d011e14540768b0b166a2512120c11f127200b44b485fd179a047c49c802d12d20244046808f06960d541a8893d126a251417f83d50fbe1d7c6088a6d12a24bb4347402d80a2014c036806f009e00b4910811f1272023404786b71112221c448889316822c3452b8b370e421d744b28b532446169c1209169128a0bd436d86d512aa25b404a8c0317d2170c7c083730a8e1c2c77e84210f422532120c241042625825a9c6b7110e295c12082130db2258664e89408ebb0144029806d00de013c01692210d6e223c439809101261a34313863519c62582016c02d12ca01b40378051009e014c3ae811f12722d4c35b888f173617dc5cb8dbc96a7189401689650122024c55e402d823e24e40488b53129a31f44a28b870c4a196432d866912da00b47f7838b128224f410380e307b92e1e63e8945023e24e43008b871d4224f263ecb53129a047c49c86010e160bd45ae8c6512da09041098c7d0c4a19a40df86b919aa221c1b98a5722f61d8c49e4c7d8e16047c7b2893898cb19645708c2096a72d4c35c4b878482084c8b48f8d0fbd2d4e08f89390c020904109808d011e221c4488a57166e2d4c4a282f50e162d7464e8941196a402c49e8efd242a24d25b4c2f50cb22d7457091d30bad090608f8939012201bc0368053009e024c028824116d217ec2fb896524421adc339888f12c221cc6534b698bd209025a9c8930e4245a2598c1cd1b2d2ade2b68bde848301b40378051009e014c6998b310cea259435e888f1736224c3908891166e2adc08f893900de01b4029804f00a245a44a2870b0cf225847b2864704812cc6036806f00a2013c0298d330cea259435e888f1736224459b8ab7023e24e430082418482488255bc9490a0e023404986b9111e2e6c65f9182955714ac85f4959874e140c221800d06651e862818f7d126909064a88949011a023c049824108ea253422785130a42146c07692948cc7198c8f442418d6a10cc3d0411f823e25a45558240852b1b544a0411f80da01bc028804f00a6047c699829512da0264499c67512c9215e036806f00a2013c029875c852b0a544b2806d00de01440278053023e1d7633a8d328d1f48544a644bd8716463214ac295128a1c1c08f808f097a) (ReplayFast.packedGroup 6 0x117c683433181c20d2410383308a23110c2884ab18a2a40cc55842c795ee482a158c2b1058d2cd60329103055a29f257bc2071eae0d2c62c84f706612bce3a8868e92b305941e845e581c6469403542b5a1b2145a106c2b5003a08322eec51d142d150e08991508a23196c2ee445991be19e4471436f83f22dba1b6c49b050d0b3614e828782ee1d020d3c0950dc5058631986310ac5053e230845f029e01f40718af704020b342ec85db0106179475d8ed706da0a1a0a7c46108be2bcc0d3924b0bea17dc0a791670a221164280835f08861744874414f88be2bcc0d380b706de053c28181810a8605820a7caf308c2117c221814f12b1069e7e381a7016d2bce23082cd03522bca57bc07d09ee0b340d48514859b004c5a782cd1dad2566035820906660f744ac82a9056e47dc15286dc82ff459c28a414f816e05fc0a783330ba2492a575c2011cb9143e19b850e95bb1c5c399483998d2283a416c839141d1bd61188cad0dea234c50589af12fa152c17f80c709da20b440b46f58afa1bd44f68eb112fd2b6e0b780c51ba92b6642b8c1111612b4639b8562959310cc54385c3053e2452527ca69149d2986467897b123226b242cc859161a258c52fc581109b1c942b146198c3240d218ac84d0629186617f8cad0b4a1dbc4258b5f0d2222f430c8a8685fb0bf4512440b8c0a0d2c205485f8b4a4c5c22a8c1910be1e947904a4f8afa26c24b6c09912d238642be88d7125226c24b4c8d3142e24a44d7409394be43d201ac035012500b60168c068eff00b43bf4965805a3cea4b0c035005a2b724aac035005a2b6224bc035005a125a4a8c02d20f1094601a802d04a103de01a802d01ed1cbe016872e82f300b401a817888f300d4016847887b300d41ec4269806a00b4134494d805a00d48664949805a00d48f04945806a3bba4a0c02d006a3daa44ec02d006a227249fc035005a2b6a49ec02d006a33aa435c035005a21aa49cc035005a428a49ac035005a41521dfc02d077d01de0168076885700b401a842a908f00b44234017805a005a499c02d006a35aa498c035005a4b8a33dc035005a19ea496c035005a3b12494c035005a4c12490c035005a38ca48fc035005a42e248ec02d006a4b2a00ac02d002900ce01a802d00652466016803515d5059601a802d02c9245601690b4922300d401692aa880b00d4202490d805a3942484c02d2579240601691da91fb00b483b48f9805a34e247ac035005a467a465c035005a31da45ec02d006a4742458c035005a479216bc035005a0b5a457c035005a23d2442c03520b915660168558910700b47914541806a15023a3c02d006a1d1a24ac02d006a12520bdc02d006a05ea436c02d006a2ed21b3c02d006a0d9a430c035005a340a42bc02d006a2b42422c0351dd920de01a802d1e2920b60168e80905300b47074823805a00d449f4805805a401a1ccc02d07311fbe01a8d3c8fa700d479f47a1806a00b46ee4799805a00d4441478f806a35123afc02d1c291d7601680351a091d6e01a8da08e7f00b401a873e8eaf00b401a8d3a8e8300b441b4429806a00b4214473d806a00b43ab471b806a1c6a38cc0350e311c4e01a87128e7300d40168d1e8e2f00d438b4737806a298239ac035005a293a399c035005a1d02392c02d006a1cf238fc035005a1c7a38ec035005a1cda03ac035005a01d238ac02d0e391ba6016873880bb00b402e468f805a1cd2328c02d0e29158e0168bda844300b411044bd8bfe119e334887c88af00b401a88d3135e265c4ec8ed3142d0f6e0168035135627e446589931da6275218ac02d006a26cc92288db13ba266c6ef8a2c85fb26d44ce82fb8dd228d2038c071178909361268a2a859f2034462424d946616941268a32852b3f9448f8f0084c3098427d42639fca3af2130c7ef088d09364e8886d1345049618389d0823f00b401a87c9060e1cc466e8f2f0eae01d405580a70f461fa4654836b052636ea08bca1f0a96281203dca570e620bf201ec36306d605a46f2403b8a8e47a201cc0d9029e063a01bcaf7067d00d601a892d0d6e00e44438a5704c500d6486811f00f6045c490803b11f20b4447e8039006a00dc6b98909007a44244808a4b167a253a01ec03d1262047c01d88f900f6045c4908d7312120b4447e824d123900f601e89150da60492126ce6b021a240201dc07b007a245401a8037007615f448c91b72052108405c8473100a1d9408d411f80f6045c490823f125101ee01e8915006a00ec488811f00f6247208fc11f11f2045c49085f5049a3434484424d823e23e401e81171242345413081171242047c47c824d120217d401c852f0fa64894498888511f9093608b8921023e442447c411f807a245448884cd006a00ec08f8909052a24742198473049a1fea14ac911007a245408b89210bea0a546898900823f043c025803d122a2444266811712420f2c08f891d0bea0a54480882d1dd624a447e87d9105239ca14ac4cd006a00dc063811b0eb609365c48e72823f00f448a8911006a00ec03dc43308e61fec5c4811e807b045c4908039006a00ec03d891d121a0b3c484824d11fa00f4488843308e620143cc8a4b152624a201ec117124200f403d851f169a0222126c29511f2045c490803d007200d401b92b30bfa240469a824d12210b3e08b8921007a))) (q (q (ReplayFast.packedGroup 6 0x217a1a5c6830df61f541a581410b111f560968a190c6a189c73e8a228df7097c04690bc8b13097c0c3808d133204b450c89db0ce6287436888a686971a0c250825f030e02340968a1913fa42f44f684330faa25fc562834d21261bec4ed8a2306f616244b3834a8fab19dc43c87d4914f288c445c37b005d1f563ea8a0a90f3097c0468683217a061c4cc8ef313b60b7c7f7811310ef1b4451147d5825a28644fe89ed04be061c046899911ae05e426ccaa31445128612f8187011a26640968a1911ae21dc38487d51446128456281411de625fc4fe8a0b13da136450f86350cee05e226cc12d10ee12840a08709158a097c04682af15c912863ea8a2310ee097c0c3808d133204b450c89b103da136418087bd10f2287c25087b514de222c4bf88a713fa0be44f648a7811a266411f8dfe911704b450c8d731a1a27f42fc89ed1b46286a250c7d51446097c0c3808d133204b4250487984be061c046868303a91f5643b837304be061c0468999025a2864359808f075a1b444d88a1d03da1f5462a48778d662c84046899913b6097c0c38373025a286451183b9005e287c3828671855e2b1450d86710b4a29cc438c44f1f71217e0f682ff063632345a386411289215685584c7099221dc00947618bf21a8212fc6d904bd00be31a82df005d19c6505808d133204b450c82af1436217c4f6434b93fa04b450c8a23158a1c1450f83790c6a27b465686e5086619c444f425f84be26c450e867910e2286a12fc6d5025a4c4450e8a23011a266450c911114de228412f8a5313b5097e0968a190daa288c04689990ce6287c88888550f720914125c679143509160468999025a28640f6823f0bf227b44fe8d0d12fe486460d408d849617f4046834b13fa04b450c86fb18a23e44291888b12fe27b450589b108660912125ca1b114e023643c8a1b0496288c4808a1f0696097c43c8a1b0bfa27f449a89b10ec23d5c2918677011924d64ed8879143617f45e48901143e04b450c8a230696295444f87b3071627f4918897e920321e450d834b144627f409682af247e26c44bf89010a46282c1078a6913b5240643c8a1b055e26c491f87050bfa288c5ad8b7913b521e61a58a2313fa235c33a8a1f0c0a1c1491f888b12fe26c406389011416148c5ad8878920327b41a589fd144604b450c8675143e48fc4bf87050c0a222c4d888d70866083c58e89db1036215a1a5c34b12fe0b442058a1b0c0a353243cc92913b50d2e087812d143214a41a587050df61c2450f8a2313b618d433a8a1b1eae26c480b8c7901ea143e33b8746869714a40968a1911ae1b2c36389ed069618142fe89b10112286c17f8a0b14da1154480425f90f2287c12f85fd1a41097e28789fd04be2ad243cc50f13fa097c3028ab484bf1c1412f440b86aa490212fc25f0df6288a12fca1f025a102c4d8850f13fa286446b86351a9a286c16885fd12fe097c45287211612276c49488e518f1102e28789fd08160d2c28789fd143e14a443c450f8a1e25fc91f8a1f0a5e0d5443cc67517f6286a3b0d23f143e14bc7ab8d208a1f143c4d8834b0ec2288c7e28bcc8ec327b428789b10ec2287c3828c9a8ec31d840968a190a463f0c50547618a1e26c40968a1925ee3d5c50f922f1435143e063812d14321acc4f68c6b103a29bc2878a23011e190e5ee8e7c8a1f206c44f825f19662f044ed425f825a28646378a1e825b143c12f870913b5036e06d82070e2221e4025812d195d149e1098fd684bf143c12f8705143d097e293825f1446235c33a8a1b0bea44242f489b1042624fa12fc50f04be1c146908a1e84bf097c4cc850f0e0a287c16f897f0a4e288c46b85f50c8627f44f680470fb21d843f088a11b4e3cb413c82d90d9319dc42646438a522c0c2fa825f0a1e1c141e5835710060b1e33590c884bf0f2c30182c701b6190c4d8834b040e1b240258879055e097a43cc2070c060d2c775825e8d93190c4d8852f0e21190e92e82c70a4e288c46b847112510b1e93a804b0a4e288c32182c71361190e4bf88d705fe2464505851f1c4a24d2293c6fb0a1f190c50d88a70c86286c293897f0a1e276c5118aa7143e17fc3648b7913620d2c4cc8b87141621e44f64b87954e287c2ff8ee696f325fc46b89191252282c69a8470954f3484321c52712fe143c4ed85f511722a9c3218a0b0a5227b44fe8cad16f2288c52782af0696179c50f8999089e1f645f14b798d662c860478aa38da21c9a321c523154d149e32185271435190e65889990a1e276c46b821d114e288c49f89b10c862c82453c6b30cea023a293caa70a4e3452287cb79143e17fc364835312fe2a8c4d8850f143633bc4cc86b313da229c6028d3514152de62878d20914f2de44538a1a96f327b45108cef0e922de4779897f133232b47588a0a96f326c44f68a2119de26644bf8b79180a282a5bcca2113da25fc6778999008e26c42388523043a0bfc75748a79442143e67785f511722bfc1a989b105fe25fc2fa899916122c2c4f68471261e480a09ac6af15122e242874103836e040c09a44a38be6128a2c9c5930b2a229a193c06708860c9c7ba850296df25242b14b5795c247725a9d2dd18412d367f18225044e004c7e38a7e8fe301743f844af895e3a3c7dc4b4b86f6380a5a4c52d069a24925a2cfe50a052cf603e84fe9677) (ReplayFast.packedGroup 6 0x1ecc8bc857d12fa265c43cc1ed1069210e2a586df0ff715f422b47f185fe365a3ecc029004a13c221cc7f108711e5e96780128ef326ac06389788d37189434d4761912a0dc20a5c14b0df71da439a46cf818e0942366c5a507160e444c882ff03da1fa44a24693899e2b2c5868c7b0dc61b9c15086058cf225922fec59909523f622c4c69313250f5e291897c86a708ec0fb428b8676303408d4241905617d4584845c84770264368811283ef08ec297823b0a4638641208a0913160a2c4d2823b0a460eec0fb89f9142e3ac451a8a2d158e18144de428b847607dc1208523125e288c36b802a84770f5c2c4823b0516269211dc58903ee0904504930b145a23bc2fe82ff03da0d4c36d808d0d9a279c11d8a3f05be19dc7528e190b020e1c1c48d970e6a2d04736865084771c142fc85e9042607dc51681ed05fe0ce43de87c116822c646ad823b0c4a0b4c3b046cd99ea0f5a1a9c5fd0b120f5c0c386cd13ce0d4c0c3870910821b3a366c1f7145a07b41208a0926160dd444b8f490f5e1f7c52b8e13193a28fc1098fb48bfb16241eb8241137a0d3415786cd0bfa288c37d837907751bee12086db030e0c1c15786d72379102e20581b28bfb14cc1eb89bd0b120abc1bc8e188b130f5c2c489a5146a48fc84a4589848228240fb83d7261608c484381f7069a2cb45e786cc87af07dc1208a09261627e4516898b07ae279c2fe8a350256169404684cf0b120c2c37d8047043a32243bc87b70f4215242758bb7103a12648e44779882a114c3fd8a8918311bee0fb824114124c2c4c585fd0df626f44d292f71ab116260fb824114124c2c4fc86fb025602342678a2d146a169447785890fd247343b780c50f7a1524425833914d6087c56446fb8482282406382ff0b1117f64c583d713ce27e41208a0903ee4c2c51688ef0bbe17f44de82af1eae28fc80689a50c0a023416584cf008e1edc183857d0cee160426787350e4a1ccc03b87f7150216a43ad845b017e1bea302c2af0dae40322fec98b07ae279c4fc8241141207dc5168ac7018e26942fe86050a661b6c0c38a8f06ea28fc794867717ce06bc3a3460583ee0904504898b05fe031c985808d1c32133c77484ee87af38ac1eb4589848228240fb8a2d146a04ac2d2808d099e359a1ebc9f903ee28b41208a09134a2b1c77889bc84830f5c4fc82410a3e2a3c3028589134a1de418389d30db24232206c4af08191de62c48a35043a27e412081f7145a169419c87c11f7221742278c18848307dc5168589146a1694120898b142e1de493589a48ef3219c1eb4589847e0f5e0fb808907ad14b62be808c88171c743bb43d79cc2285a1d9c05d1025090612082d1081618146ac4241848204344d28a35043a07dc51689bd0ec64bf44fc4241821a09042fc900d0db2439a165c6d913a50906920834d0a5a1b1c1d982410e0a28fa120c1f70d06338491441f783ee285c12084e71cc109063ec898b0ef21b6c0c382cb147e27e40fb8a170f2e17d412089e70b1230d41eb89a48fb31de436d82cb0f2e4424297922521cd0b2e3cb8dd913160abc4de8a090482279c0fb8a1705961de23cbca3518561b5c3bcc1f71c3109060fb8e19048209e693e8b08848307dc50b89f9141204ac36d85f51056344c68689a5137a17a44c58fb3042603e490441f7848207dc5048a3f13f223bc1bc8523131635642fa8c5f161629ec4f381e10ef2269402382df0fb22e143e087e10f2e2a9442191810bce02747b88279089e19dc39a8473084a1c4a421c5230bea2c2c62f8a7b03c21de43eac35716051de63888e268df7325427741f783ee1bec58441f783ee1bee2fa8d5883ef1bec1bc8b070a3e29fc80e810b010a068440486c31fca48ac94081f709f23fe237dd01d14fe28fc28f8d5918be3f1c89d90371d7a49642b685710ce628ec75d82a48b13262c5048a1713ce16244de8e1905973ca436d8375030d077616581dc8ce31e7439a458995ee036a250c0c101922b42208cf97209a227c29e877a86971ba43d642f98d1e1fbc3f4425f87160c8c74b80b90b8e1084208423784be023451086b911261c844438a57032e08dc1ea83d10dc2067419f833b0426087411986ad14361ca47eb8a18846f023451086b911261c8416c88d711122c344b18b3310ae06740cb82f90e2a1d4c2b186b911261c841ea8891166e221c52b8f71067e0cec3c7823706162f1c08e80ca85f3023451086b9110e295c4448b0d1596154c371849d17f213aa12fc08d14421ae44448b0d12c6224c390888f1736235c2c28747108620f416a867f0ef21fdc16c83d500ba06cc2a986e313da126470b4245871a09b466a407b93fa023451089ed0866023c4438889159607041a28a0b195a418c5cf854701724a1443d80ed098e132403d902119b20924073408f811a1ad4510408d84be061c0468999025a286435988d70696023c511824513b60be44d881ed060224f217cc08d0696287c382825f030e26640968671143109161a58a1f094204b450c858913fa09144d88ef3068e0abc6568a1b13da16944b74245869616244fe8a1f011a26640968a190df6286c2fc82451a1a1ed44f6897f14de0be237dc25f030e1acc1a5808f14460e040468999025a28641e5885e8b130f2c359808f1446287c12f8187011a26640968a19047e050450d89b10702)) (q (ReplayFast.packedGroup 6 0x234015804101b6447c36c81870dfa0dec45286750e424002027c4e10056460402080db022631b411580870db243440c385a30afa18945c789d8808300ac27082af025602340208cbb0bfe148c0eb857d21e23bd2020c4e100560abc095808d0e0a2b1464d804f15fe0d1c6438ef303321894020889f1c3a0dcc0bc832f01223b0a0bcc2f3054642aa048c3730e0a30540df818b080e1a7476e404f809e00ac157852309c204ac046854b099e1c145628c9b02f21b640c38eb71636227c2be8c111e15013e107802b055e070c26380130322024447b8315009e1b64842917f2105013e270802b055e04ac04687050386083c263801303221b1c25f804f062a3e045868deb030d0c5604a86d9030e00ac15783150cfe0afc1608b4b13bd0c5604a8611012200ac3828c9b055e1a0c38f886f0d023044270812b011a133c0c392110b4a0c1c3bd409180560abc270812b011a152c36f889f1f0238740d382a10db2061c04890fb06f60e1431f867f118e2132027c02b055e1384095808d0e0a2b1464d8199009e19fc77a41c380560abc38286c709c204ac046854b099e2b1464d81c302f20664020889f0db238740c3837b1d6d070e0e185a103421452107c4e100560abc095808d0e0a2b1464d820f068e321c77982ed05461a9431281988547165426491ec841f020c043802b055e1c14562820f0a463ee45d98514841f083c0158705158a1384157812b0576020c0468c9b0332013c15184bf0385013e01582af0e0a1384095808d0a962b14020889f1c3a0a848bc863f047210cc831881d173620cc23b89630b02013a151c02b055e1c14270812b011a2b143628041113e38741b99179099e08e44b7857d105908e62be89ea808302342a584cf09c223dc40d8b6b09da13ac8bc80410b76190405f80c50ef60c24496420f89c200ac157812b011a152c2678705158a326c0bc81990c4a1a8416986d9030e3adc2558b1a8333152c26784e11f02018c44f88f7103613ac8bc8041085a10d421980bf018a264c3cc89f082f302548909083176e185451741658026131c5fe40bb83da3642036c433122500ae01587090e9200ac38484e100da02ec1a88b130d9604ac291808d01d315f487a40bb80da00ac22e86df01d207540c386db10f62c2c36c80ba81d3138407484cd1b6626bc36d8239030d03a64b989ab137226cc31a898d117e1384427854b011a1b6c0c382390cee05e4595406d80da02342a584cf08ba00ac10780e9113e23dc40d87b3054605940cc8bd31301066626785a50b1206640f68a91106a15f41eb41658a96133c3ec89b3135625cc4c685ab02ca3642151c54b099e206c3ec88f70ef6491417f8309135625cc4c68a8702cb07ac33d40e988ba00ac1e5820f00da03a41b0808d0a96133c34187091f02387431282a10546059418a88bf136626ac4b9898d0c7e011c56d8882862b069c308895f062a0bfc3b786b11096205c3e28f2f0b1206645af8756862b236c9228965093a471a151c06d011a3e0470e82a10c4a11742a581a70c22133c015820f0d061c240b2919d0332257c2d285b111b627bc4c0899b12ca19ec24e84991145059654885f90a4619ba074c08d0a96133c34181871f6603a461f86e71f0222fc4d989ab12e626341c283830c7e10cc02386e9238e3c243d685bd0f2239c2074cfb3030e227c608877b193a084c2f08fb5033101b622e84e10056083c36f812b0db61c242fc8a910a461b5c15185e70bd219bc75a806d003a1074115808325fe3c942c3854480db148c3848463205e412491d83eb07ee2d44361402b805601b438285ef00da1c1434180e908ba1b7c270852f1bb2478c09582fd062a02342d284cf0a961b3437383db113e10cc7af406d81d21174036852f06f2059436d808d10860d545fd809282cb1174074806d06f214bc270882f06aa2fec095809280db1b7c270903100da04ac36d81871f660c843de833907a60752036c6df09c202340368897161a148c3f840e988ba1b7c27089b3135626a430c90311b5a18d40b280e90dea061c36d808d1b66164237ace5b07a7084c7ef416588ba26cc36f84e10c3240c431a89a9135622fc0878379135e40d47e186db0aaa154c0c3828922d6413445286770b06059439082d707a518664d489ab08ba26cc45f84e10e0a1bd42978dd923c604ac4da919d131a02348b6867f0c32152c554885910e2306237ac705005617be37c8523112e1b5c046402b805617bc1178dd91f6d17be117802b0a5e117404a86df09c21c146ec91e3025642148908315011a0bfc540402b88ba13842f78897011a04ac36d802b030e05241ab81d5108247522f7c52317fe08ba22ec45d0a4632ec2f7911f08ba148c37a882b125e02342a586d907f63ecc71245ef88ba148c27086f5120217ba37ac45d0a4632ec1bc86f504821f5237ac45d0a4632ec60f86d9045d1176270892f011a251422e89350de92516415925d112d24d6497852c8deb02342a586df132e115c3848749141e138437a492f89c204ac120892f0db6061c2fa845d15d20de40ea80e888bb17d422e42418bea2c2c120492f89c204ac1628705054624062fa90511a12091c02940179036005c33b88a78b021cd244bc533112e26a44d78a4f12e5225e619854b018e38a410b487b811a152c771887b113e1b8c31a8db690f7) (ReplayFast.packedGroup 6 0x1a4e4e3830106ea22245a3831d11261c843e48583079e0f4486b816d0fa602846f046818e321dda337c5b10e2d10a650d8889168e2c3417f8a5d011a28844438a5705fe33743eb8889161a257c56584e111ae19bc10f873508ee362c214466f91ae0234510888714ae0bfc66e87d711122c344af8acb129e186627087250e6a1c742b184770eb230743718d8b093a31d40804615811a28845e185531636271c00f89228c0f10b42df80350edd008e31a808d14422d045868a471596078446b8c7b0dca10cc4768bd106e60a742758fa101720c642d585a9136224543d08335004602fc4ed834512fd17be07f833a8b77307442645a385fe1ae46a988868b2328245038bd913ad161e14283708aeb1ae49624285a4b20a122b4c3431eb114be0fd85f71f75060e28e8182891b169c246440d881a23ea261c4270b8510e62da82688013196470685f304124522000c009000210e2255ca950fdd11de23b854f0a96233c328447791ae27f42a9865088e32b7c347445d8fae1c920d1c4c709921c2c0f8902115ea068c0df8b4f25a5115e4bf847113fa27b4264843516ae151c35c82ff111227b44fe8acb168e31ac60d8a1903c22e0221ac6250c92196450e8a190b4e3dec35d441d91261c841edc5630ca225243b992ba806f087401b40238d6e0b7c447889310e62c64390802307d6093c1e782dd07aa1b8432888190ee6203c261819707b5093e1c7824e87d718ec65040238046009c12143db8d6e223c58c8889161a0b7c0d983db058635a21edc6850dca1c941c6856287b32224556882313610f5e4bf89c7186a0c1c1aacec70e8d0bee1aa82fb14650d5654b823107ae289418883cb20ea0d5436a8a3486ab127c35b8889168e2d040f688df0716190418d8e9706460c0c18285c702ea1a3c38b842713e10bee1aa8a250796026417d43d786aa28940f683d71d36227c1ed8b4711121b9435e83d887b707b474b8ef912b60f66519809914690f5e1c58375146a1b544e5435586aa28c451986b911261c8488f8d0f07161b4451a43558796024e049835285c30b841a3c0750f5908be33280df0a0106ee1a781ba8117447c04c87011ba60d1c2a3822f0116099c0e08315064a32941d7915b051a0d148908fb70d760bfc1aa43d3a18e32921aac4591112221c52b8a6b1402286c7a68acb0d56426c27584ed081e10bc25085b50b6228ba1a3d11f03821c04532911f0132374c3808ae116ae189432c9083210a3fb47db83251df2456a192c2f51df90c560e0856f0a562adc7238fd109fd0a8e4438a571112327410a811e845f447c2ba8b3e81171c0404592970ad1070e385860105ea48e47b2412d8126277c08b8529025a26440e1868309ce277442f839107b1070e0498d80825b024c08b852915ae3602049c093022e14a438286cb06222ffc09681c30a8e240a0e1cbc1161a1fc2096c117045e024c188852917fe04b404682a30dbe070c2a387fa838714a41888199004a25b2096c5290e0a1b1c8dc860719cd024e151812d022e14a404481c30ab6024a151c1170a522b5c117812d01121b5c049422f825a045c294822f15ae2c440448092845f08bc096809514a6227c47b9083185a4562117c12d012a294c44f8a25045e3a7c4ce422f822e14a4188822f247e2ffa11cc08921e904b608b84e7025a08bc107c6031ae208120ebc3211b0d04b608b84e703aa061c36d811709ce14a418886df025a070c2a38bc1161a15f43f8845683870e2c17f8199004e239c8e288ba833324a405c84fe822f005c4eb88cf025628040cc81c3022e41fc49f411783ae19d408b41d78c060c4400b923f15d229844fd41c38332005c500812b13fa275c46789ff0b4a14d445e4199802e280409589d7198e2f044528721113e304400b88cf23e622c46408e29247e23948d440db8a4602462be89fa809f30d44c04041936e031c4c2402b806a204200bc02b002e0d1c384804f11723bcc02090f509c200ac00b83470e12013c45c812b0a59013e00b8041009e28a404886d71af502460158ef322f1013e01580171de601040cc808d0a96013c44f881b20c610cc11c404f9f0218d477040178082036c0158041002e0de4291804f0122227c45088a510362d944398721038626040eb8f571915075e51489dd13de152c26787d91336011c5c28a4b038e0b7433d41c38a96133c02081c313aa213c4f141c3808200ac267854b03863d5c3ec81d712f227d44c9863505be206474e8c47086a130c40782dd0ca1075e2a58c9083871c3c7d340918a96010402781a70db2466200bc04f0122005c0ccc0410589062e4ec8a0d1116265a00bc4e1011a32b42a5852d13b228344f588d30c6a10cc7c08bbb113e19dc2c086ad0b5616a400b8c110e661c5c278809f813e0cea048c04f0082138409c8a291dc61b6c7f385a70dae28da027c02b012217d427086df0082460468480530412442402785232312407c929832503160234267854b03321b640c383071b2e2b2c586869b1f01066636f86dd0a2a38f47e39037249649641b8418b8a4617d436b91b10a29013e020804f01b7023436b822e809f02442fa804f1a1102462708041025602441bc8c3a812301046c080410056138406d812b011a152c26785b9012226844c389f511ce28c402387b70d261ef48d181798db24472048c4e10256)))) (q (q (ReplayFast.packedGroup 6 0x1c2c03d89b1011a28842f9868b0d3e1a8426482f300d630f44e381510ec2357a1e9c583106d0bbe0468a2102ce288c05d827f143e1c2c16682350cd206fc20186970c4a304c5e2423582ce288c50c89ed05de08d450e42ef80f626c40b38a23059f023c44481cd0c110b360b38a2304fe287c03d89b1059a132480589c7039a222404742cd86e60b3431281671446023466a8a20859b0dcc13f8a1f02ce288c385808d14421a941f885ce82cf02ec13f8a1f0e16059c57085730992197c2cf83f10d49059e3858167059a2cfc34b8cc0859b13243858fc916ae1a7485741678e160f4c0b386f684ff1c9c1668876817701ec4d8808d144202ec511827f059e287c26380e705dd0b3e05d8a23059b01ec46b8683011e0f64164c2cd138d09fe16780bb04fe287c164808e859f023451080bb144601ec4d888d707c60fa43858a1f0cea023c444888707b22c345a38a57138e3b3433988030cee0bfc7978bef06721ccc39a874701da084c3c5890f01fa142c3f481d30eb616dc111840904624a143a180b90b760c7c4fe81e105020352164ca2300f626c44438a570cee0bfc7978bef0e8e243c0e0859f07be16842958bb084ff023451080bb144609fc03d89b1215618945e286b70a8e221c52b859f05fe3cbc5f78cdd0382243c3a340bb84fe02ec5518a1f21560f4c0b3c5af167d02ee0468a2100f626c416482ff01ce271c05d837315c2132450f87b10d6e222444387c914ae32a4797867717de059c37d8de4817701ec4d882ff0e06023451088d707ca0b3c50f80bb13da13843688c65062a308450e8a1912fe189459f85a702c61aec4448887168233dc52b8913189e2fbc5368431084e017407884de87cb15cc25686f6817727f403d89b105fe1c0c0468a2113da10d47e486f70a8e1aec444888716822b2c52b80bb143629ac4cc832508ad02ee2f985fb143202ec4cc42cf8d06132a073c3c101cd0b2626382ce84ff09fc1648a1f1cc60234510827f0592287c25f82d300f626c446b8a2305fe1adc444888f110e2c345a3887314ae3b343a1868d0cee3cbc31d884c85930b2403d89b1011a2884263869d0d2e004c7e483c314460bbe61e89c6859f2a8c50f427f84fe287c26c827f143e0f941f3807b13620b3c17783df85fe023451088d70cee167c7f286b913fa22244438acb161a295c766895f17de3cbc30c42cfa17a0b3636c880284ff0bd44cc82f307ca0f7c1f3808d144201ec4d888d70b42167c2c585471fca288c4fe86b911122c34371895f0c4a258434f8a190be610a211ac5a7011a288435b8889168228646138b0d11ae287404a81a718060b347c2414d85ea0d0c1ff407b84fe0b3c50f870b046a023451083110796235c35b8889111e221c4488b0d17362cdc03d8663181e25fc1eb8361029a12fc4f6804b0346266402383ed08ea113c2cb862510aa09240d68595023a03b428c930e8b2f1adc4478b1911122c345e286e5093605dc441829d0e9105360468a21046a1adc44382cf143e22245868663181e0f5c1b0897f111e2c6438583cb0d4e42ac3128bc50dca053450c85f30c8e286c33c8a1c829b05dc5a0831111ae1d5c0f0829d11060e548b287cf0d561ab42d585a90ece1cdc0a680f10b2e02ba3abc17711ae2a142e58a1b093617ec44189ed13321d2614c892a8cc70dcc81086e509921e1a03dc08d14421adc443888f16320b3c50f870b11ae0b4c17a82ed133227b43a4866314161d5c4bf83450df201ec50c87991436402443547998be646041158fd68eaf0234510810f125603e41eb81e116720e6c2cb4749859e287c17a804d13da266417682f305a6023451086b7111e2c6438584c70d3a1324009806b03723bdc4bf8d69042608742f48a1a8cc70b3c50f850713da0bd44cc82d3011a288435b888f163209fc5fe897f1ad208643a343f38c7e194213fc08d144208d41678a1f033a064435b888714ae3cbc398833f0d5a271c109866307e6004c1e0827f2049198e0468a210d6e22245868b4111ae287433c8a1b1fae27b450c8095034e3e148b28c03059b2f4416643f3859e287c2c18a0b098e2ff44bf8087033a1cc44e3839b067e1c2c1f98a1b043a266417a917b10aa06fc67346098db2271a1f9c58301ea282c304833e859f0b3c0468a21046a1adc4438a5711122c3446b8361060e1cc41eb8f2f01da0d140e08b990dea27f2167ca67138d06560ca81b4846b288c3688a1d0ce6288c1f986d1143a198c50c85a7075a287c7f6897f065a0d0c4cc874903ca287c36a89c7011a288446b8c830d6e2224447888716822e6c52b8c35193a282c11a8b5313fa27b43c78c1708660b3a3a4c08d0e9228821f9ca230cc6078450c86d1143a023451083f303c21b4450e86631432169c1d6808d14423fb43a4c6d512fe271c54c8a57186a282c5a989fd149227b2331c08d14421b543a482090cc6019c6c487188e931b541d6808d14420cb41a2871987ae2a62331c06b194a198a1ebc9c714ae0f5c1838cdc8dfb2c5459e46f9838214ac55b8c39204245ec02646f58cee1c944864023911218d40118b411b051b362a384b48d8b0bd493346c3928e0c2419c469382e6220a160c37506c2052c1e883cf032e0afc38e883f011e1a4c2c2414b86ea0c043ef87dd0f661f2418e836321ae0b040cd80a102ce052a34dc7a705c5) (q (ReplayFast.packedGroup 6 0x267a153c529003a061c335830702720d4c119837b0d66343c67d92f3141e17d4864854284670a9c1198022854f278c09c8529003a061c93e81d5135219ac86482538ce62782119c01d06a61b7c299857d13b208a436e4139811204e44ec818b8afa0b1401141398272022400e818706a60dec0c580230afa265c0178a0c831700740c3835302720dec04485290dbe3a0c05c86d7012a199c74886f304660d340c54139811204e41294277893e247a129c01d030e0d4c4f1837b11ce284c4ae87bd18222c343e487df1f2e46641e783d10b0615f424f8171023d062e0c5827704a625c44cd8c351c5a2a2a13bc97713ba30d431a8cb884a700bc692898123b21f7a119c98d135200bc4d9422d86a604b46d6422983b6148c0448379045219ac6f380690972432494485f514fe23ec8c386c1175d08a600e818706a60754144898d135626a43be89b9008e0b7c1e787df16ca292c1098c6d1b59076e3828b0510ce139c11f801d030e0d4c29183071b2e048c58685471f72113c8ba801d030e0c1c58d90fb1322169410e848914d5048e28f84ff024623ea0d2c57d083905f60ed82a6803b1b6c011801d0db20f8c08bc57d222904365138b491309042e01a868e803b0f8c36c801d2106042c36c810d07c6456c08b81a513be28bc33e8099003a0bf422c81f702fa147c04a908508d21ef43ee8d971ee20b641858a7f203a03b419f822914de22843718547191e3d4c7b49142845317142e1823307aa3c5c0cb83d8834b042c36c810d07c6456c0be801d013207dc04a9085043a11a43de8d3f067d045e0be810d0e0e045a0bec6d9021a02640fb801707c6443208bc10d003a0f8c661840c821b08ec1f181f7002e331c00e808882170074085851f15ae0222085c3e307ce1eec1a98523022e26b497b8cc6803b00741f186d906a6005c886401d82160074220810d169249d41148d28821b147c08584410a02242c36c86ef097a044a085c3e3034a05f4129810d14fe042c0428465203905f60d2851f07c605f40588a7f25d6042a0bec1a507ca07fc8aa827702fa0f8c93a822d06e20adc2eb82298bfe08a21f2c3e50a3e379a1f2c1a507c6147c032890b14fe4bac085835781be098a0d2c51f14fe44ec27f857114fe44ec854806b0aca29fc8b381a506ae17fc1f24357960e2c241ab41a58a3e0f8c36c92ed089207dc0968fb682fb05f436d81a514fd0f8e36c83e3047e044a20ec6db00450fa606c895687c70f8c1f3c01706a50f9636c811287c70f8c5498cd287c71b6c34843d988561cd2021c4b300850f5e4b489d882fb05f40c08c8e86db08fc04442ef83c61c4a160c025004e0c8a051c18713a1027e051809e851f1d543928e3b05860cfa08fc7d3079a1da4328828f1bd9001e183811f000e1cf2141c6ab0b7e2e7a13fc26f007902a61828716811f367401e408d82e62f1a03dc63307063352011c07b13b6008c4d882c1011e271a011c023011a2662047c6d90e4e02a2046c08d144201ec4ed80a90d6e224c39082df04fe141c287819707a9008e0548d2104fe023c27089ed0506288c0118a1918b217dc0c984b1059f2e9c222402381520234510808f00461ad2141c9ed0506286404780a9011a288435a88891682190a141c0a90d06081c2fb913f100509fe05484d9015201ec4ed808d1442023c50586b911261c8416e8889161a160c33b827e846f0a0c6af40a9943e0234510808f0d72221c52b80a914461b5436889c7143a0c1c64e86790cfa3cbc1098a1b0e8e3f5c80285a7143102a603d89db011a288404786b911261c844438a5711122c3427088d712c60b3c1c680a90a0e160c60e827f083a0b0c6bf40a980f6276c0468a21011e138450f86b911122c34449872112c60b3c1c688d7046e18542b1865110761ea42c2807301510b3e1e886e5079e1b9c7c584770fa50b3628e8de68593126424e83ec849724c42f1408f811a2884047807b13b6235c12589b10d6e2ccc42b84d884970234510808f0d0601ec4ed88d7049620a4164424b811a28844fe8a2310fe1af444386d507ad023e0468a2100f6276c4fe808f14461b544e382c1136221fc38c408f80f6276c4fe8a1f06da0b3c0478889161a455c5a0888f1736221c52b88d71666215c4d882ef07b21b8c1c68373059a287c03d808d11ae16e41ef80e300d61244209824b12c90f7e199832f040e45121ecc07b13b60e341b989fd1fca27b446b86e1050e2544248849b00d6038c75e8333141607842e5846d1432113c22a850d14360cfc2f98b8c85df01ec4ed88d705de222444983df161a1c847c586e4859f0234510807b13b6235c4e382cf060e0dec35b888907be2c343e48df286db01ec4ed83d906f60db44e343d987b20a340468a2100f6276c46b86b907bf22248ab8b0d22c61d021b6c08d00f6276c1b689fc87b3023403d89db13fa0b3c177836d86e60e2c4d8836d059b1b64166436d80ca19a41048b8318610bbe0468bd714410b3e0468a2100f6276c7ed89c6859b02345108a1900f6276c35b888916822c3446a8a1911ae287404a81a718060db4489427f811a288450588d712c616ea007c38b127e0bfc007423596da04620e1c70b14ca2d5a0b3c7311d8e03c411040bb85fe337203dc07b1362059c51180bb059e287205dc2ef049602ec13f8a1f059a08d40e181671446) (ReplayFast.packedGroup 6 0x6e299801a891714cc24544878a66121a247c533091d008e89a802282af055c011450f8ace008a0a9c1530045120e241802289db158401144e78abe008a26fc55d004513662ad8022897b1b4c01141138d5a044a24bc49b092d000e0018846866f2a2419b44b79df617f2259cf3d129912be3858cec895b134c8eb44a19c4208b2244c521020911de20c92d688eb49fc11644698bc224fa22bc6012539112601284a081ef22a407b4437804e24ca1d7c703075d10d6014892c8857009c48a4429868a1be21e0c5f70c410ba61e082e8881b2e4c12643eb96fe09321f3c41920f5050e0a1824087cb151401143e3853e23e200bc0171ba50f8600b8e5887bf005c2ba43d9802e0f7a1d3c0170b21049600b812486f3005c3bf436d802e382a1afc01719fd0d7600b92c486b7005c9614359802e4a8a1a9c01724f50d4600b918e869b005c1f0412f802e04ba190c01717d90bf600b90c285a3005c87e42c7802e433a162c0171e650abe00b8c30854f005c8564279802e41f213bc01706bd097600b89a2849b005c4754241802e279211fc017147108f600b835a8477005c1ac4239802e0d72119c017147908b600b8a408453005c4fb420f802e2852102c0170a6107de00b8a0683b7005c4dd41c7802e26220c5c0171465061e00b8a2a82bf005c3074141802e182a09ccb4109f610847d2413184ba0d3c02540ad8a7e066c056412d80fa43dc59e412b802e29044e98a2d25362692091c0170499044e2d485ab1221043600b8a41147628b451f8a0926163cd206dd03720b102c627584ed018a24b204cc0170e1a17f2049c3071d5900be7208622803b0e9c5bb4017805e005c0a08098802f00bc04c8093003a061c1a98ef32126005c4fd897b01622654183843706761f0c3d292690afa280401182af140a19cc36b8a0281630d4c00b8cc9005d026600e835301b6005c04c802f0e1202c458991008133036c04c81f7002e00bc05885f91a1a25ec00e8187135a07343de810d186a27ea086ca930161036e058802f223602c411f801d16f6007406d882f1319036e11d80db003a061c0fb88ff021a26bc33989b7022315f40eb40db81b626cc00e882e821b036c1b680b081b702c4120802e816302c409580db09ce036c0178707021a0444363410d816204ac088855b021904466fd80b0821b02c4095802f01b61c1c68086d309fe13ec0988f050dae3ad437740db81b61b5c05840db816204ac017827902be2c22058c10d07ce036c0588a0081b7148c058811106a61b7c34180da82230f9c00e818706a626b41c0802f0796281465d8b5b13fe217c4ca40b18a4600bc384801d030e2c146808d3502460d44058856d095e110488c86be821b0434384802e821b008c17b83e7004615f400e818706a607343de802f13f614a436583511e15024e04983e713d1036e0fb8017198d024e04989eb0a3e00bc00e818706a63bcc7d98b311355024e017801d030e0d4c6b9814112f23ecc4d581cd1eed02263ef8f1707aa1604205402f86a6005c3598089005e024c4d680db055e3d5c291854302131b5c34840db86a6005c095802301b60d4c00b8ad7198d024e0178353002e022446789d701260434084897a821b0d4c00e818706421f743de837b07a21cc40888928805f00740c38353002e02244eb8995005e26b404983210fba384c502810d1bb225ea086c353002e022400e818713ae265401789ad06421f747098a0513d20dec1e782d507a220941808093119e246c54989fb127a248439981e3017a04442288716805f02241a98017132a00740c389d706f6233c188810d13d2044c4bd8047025a281401782df250e2c9c1e787df0fba1f845b28b0d10e6292c58d8ccf07d6071c50181f50dae1e1401185510dd104b60448353002e26544eb810d022625ec291801d030e0dec46782af197604ac50089ff0046462c10e916d1822396c3ef863f0b02247a089c3790e0a2b12086c353002e02244ca808906a6005c00e818713ae0dec0868ac50e0a28140178cfb13fe4424500410d860e27ec4eb837b119e436c4bd87bd18222c343e487df1f2e2c6c6f9858304ed022600e818706a614a4044823f09ce1c1443386c70d9604341a681db02261ef46088b41161a1f7c25b802322f23bd42be8581126e16944cb89d911a627ac4be8c2706f6247a089c01d030e0c1c78d87311ade3c2a086c52901121c143638353047e04b4433801d1f6e08a425b9034811314a400e818706a604340c581130112180c93a8fb302724bcc6cb832113523264169804b041e08f41028b4d056209747f28b28841f04340c5811306a600740c3852901123ecc93a81391b2e0c841448b0d0dbe083c9454089821a062c089822d05a2022409cc353003a0a2436f818713b2234c4d7897d07ae0c8446581111885044e2948f570e2208e2086c01d030e044c0ea810d16f619cc4db86d70a590436089823302720a9c086905b13ea011c82d8529003a061c18390ff01f23a0c05c828a854f141c29482a7058e47ba153d27d14f1043600e818706a60dec2dc8d0f0fbe304461a86730afa04340ebc6d70045044e0898529003a061c1a98b7b03ae265c4c683210fe1075e00e818706a608cc0eb89af0ce608a44db4113854e284c1148112854f14a400e8187060e0d4c119837b054e265c1148d971bae))) (q (q (ReplayFast.packedGroup 6 0x238c31287030daa2d5c37b89cd09220dcc33389850db62a5c5fa8beb07c51b6e2b7862516ae024c33389850daa273418087030dee0dcc24884bd0f62419405c80c30886373c5138677142218e42bf92228daf01045cf46d3810a3faa2bdc1f7176e08a2273c67903163294330856f0dfe139c2f98c490af60f9c2f344e78daa0494273856f03ee133c3088093030e0db4365c76f109601b411446c78bb63bec19946678aee1c0c0e086668d83024c11f8229030e07dc1ad921300d91afe1cd837100321072158c0e3032617dc62c8443088201ac03e822505611af62a58bcb0a511ace26f84ed20420bcc3268c25080d09ae135836a8d3f075c049469d8e16137c837835301cd1a462fd8fd28ccf14ac83484fa8cc7044410746438a4a00fa12dc41d014507ee0fd822504b5189e2be820f02ff1494305817e8c4319dc39a461b8ade14ac27d844316ad18662c187348c2f170c2e585ab053a10aa0ddc2f5167e1c040dd4615899e075a307c6d901450ec636c89a683770ec40dd435786ae379a1cec39d073e379a305c52518bd18261d88b3f04ce070a301c07d0cd63b5c1398de68bff1c5c40845f9899e12f22f1c5471e32139a011c02302b214822c5c3e7189115ee2f991cb1abd0c3618688848ac31634350450188ca2dd47e5850104121bba276c4df09da01aa2afc5f30d150d4e263859e819f08e420040b38b6602ca049c093083a024c06786d504590b3e0dc868a819f033c2af870b012a08fc1268625002e17cc34586a10d3e064417984c9106e01ac0b18160819f033c0fb854b047e157c04a84cf049a1894120801718921084081816112c60e3c44f8b67103605b427841698c021c2c17a81b916ba37a2081c67d08f1024e081822d06a6150c0498125014608fc31282cf002e17cc34586130322093435887cd0c2e0dac1b18169106e0582167c10306a6024c2a180cf03ee1894266820f059e005a21fd02109922ff2167c70b0be6312434581b925be0b3a0a9c15307c9040e09280a3019e07dc11f8103030e0db425e84cf0d621f34317862d049a185c1b5836302d205141acc8370ac5040e31280930a86005c2f98fc8816716d42244093847e164404981db014608fc0598353045a16e40e687dd045a090412688570cf21ecc00740b3897a028c120809303b60dd409280cf03ee08fc26780b3031616b408140b3819e07dc26780a30482024c0ed8375024a08fc05981038ef6372a059c0a30482024c0ed8375024a08fc1b6861b1c1a0d8c0f092b50f95024e0518125019e07dc11f862501260d4c0c3836d0ac21bfc25e84cf0ef61dbc3e5884b102e319c1b986f70a8e02cc0f0858a8167133c19980b906b1024e31280930a86357c00b4093847e164411f857b045208fc06781f70146049410382090012040c120822d06f618c4319825d0402093405980d30126083c8b385250a29024e266809301da02dc09f8ca90f961f2440d8c111aea1f747b88f131221040e1168625189217cc126843f174e01ac1078163099a058404980ff106d024e3098092816718946248421040e002411685f304ba082405180cf03ee08fc12681c7008e02cc204843f174e01ac1078163099a03e42568161012616d439b40b3801209dc0598c4921da2ea429083e4819f08fc126862509c208a42f181030a8613d411685f90622005c20985f31abe064c2cb887d23fa080412e807d02c6027413183d9205a242410783a3038e1d4407c8125008e033c14545f9847e18942f181030a8613d411682410bf2076a2fec421189117e617f824d0c4a24f40f08d5f0af513d661086d5097a173c73a83b71c1a15ea081c5e30c4a040c2af822d0ade2d5c25e84430b9e13ea081c6250bc6040c62480168207178c312844318ca08b4081851d0a56083c0e384f52016408405181db039a1ef461a44f58a56071c28e820f09ee110c11484f51abe43a40c581db180a17e412e44f58a3a083c27a84f7088617441fa82f300d606fc0c785d10d1615f40a943f58e161a82081c5e30c4a0fd408180168bf31c2c24041038886110438585f30d1606e42fc85711fca13e422b887d05e64a040268407020608e22fcc68b03721c2c2ce45f591b217aa1fac5e30bea110c810870b09b213fc1fa8a63098e381463883e48beb110c632822d2042076c80580a3039a1ef42be8865041d178e312835306da15842b78c210daa12f409285e1062a2d5c0e384c9162e083c28e83f48bc312f4610856f0b9e0ad427d45cf8a3a165215ac6d50ade1bfc27f80b9056a214400642b581460dcc0ed8ca300f214c422387af09aa106452b82b5041d16fe1978333040e09da098c5f3104e175203fc2f5026201fa2d0c601192d021e2f985d51abe021c86885e6810f021c89b4597888217522cac57d041d1646339823286b30d6427843a18e020e822c5ca87045115ee33c818a80f301e40ed45758fde1a3a2b9c36306d60efc0a287348acf284c5088629142d158611f82330c4e061a250c4a11315157e11f86290465157604a8f968ab703f43894545899e3b0470e4137869e101c0c481368a672d3c7eb453186023d6a24bc4d909f5015602a849685cf316c17340038606000a056c6af015904d6356813483fb1ab40fe452d88aa21aa294c4cf2619148e93c8a448a4314cc36e451f8a6615ea00cc5330031) (ReplayFast.packedGroup 6 0x1ab417f85c31aaa26b2079c0471722046c0da80f30d01060e2b780090e06039428e84fb03be110c0c1866516ad077e2b780e50a3a13ec6e780090e061b44384911f0a3a077c38647118c4a346a0efc1c103bd1c365b1851d15611c2607286d1223e14742b7800923d2111e02184fb18be111a30dca29146e169c53840118012186c2958011155509c610f82710e8919be10d866f0fd11c1e2248283063d1c160f78387186d1bfe44488870fd2169422c46fb94ae0b1a1dfcf2f0e8d0c5e5a083bf189e2b2c2d3921f0f1e1fa4182843509de0c5c840439987320f42317c5a70c5e07ac2e243bf982e0efa37cc62f18a61712379c029004a009c7b388be8de30fac45f46a59646234a07dc0fb0e4918765658b4111da2f4404f86ab0d5a1d6c3c484048bdf0c041ba8a7517c10c362178425061a158a2ebcc17189e35b43c7856285e30c1421a82f10b8d16663128b3f0b86058c21a457383da133c2d386bb1f9a2224181830516822b2c62785c7076610d21dfcc4f0ac50ece267854d235909ae30e836284d303141d9401d898a385a006c4cf0d7616044448acb08321aec4438b4311261c844448b410b4e19f441b872b0e661cd41878717077e10b41e78fa112260a6c2b140098da209ac00e823f0ae6005c00681f70dfe196427384bd099e1bdc1b986d5014609041268e0d001207840ed8bf50f5e1f1c80d8253195216d42d9814704d115ce135800d0daa049425e823f03ee061c0498cf1045109ae368826a88b3295c2c082c684d7050c00e85ef0cb2166413584bd0daa141c00685730d72222422c8b470c02175c7b18d2b1f6d15ce00e85ef0b3209ac25e86d50a0e003447886b708b32224443857314ae1ab42c0833b067233747b18459000e074c39991a101e216cc38b45ef84d6421436a800d097a1ae42b9c889221a133c8c28f6284d71b5400e826b00123ecc47944ab94ae149c19c426b897a00340a186830d72177c444888711261f2452b87210b0209ac356833b19ba1e5443685a70c3a27fc4e489ef0c9e15ca135c26b099e1fa418389cd13822724461867d0866193c52487351f42314c328426b8f92280c4e1867d060e1ccc3f484ab0a7a09aa2ccc6d10d4a00742cc86d5001a1ae44448887168e1f2488690b71ec61bc408b85ef1f6d1bc652b86d511e2308c25e46a5803a166436a85f30d4a12f2377c54908911a9635c888714ae15f456192b88cc3280c2d389fe8bdf0dd439f45ed93ae27844ee89d9255a26a22ccc00d097a1b542cc45cd8afa283a2ccc57d13f6283450889c50b23133c64145778aee0cb2136c1b304d9025e1ea809707a115de1018ca48ab7074c111450d99fa2b4c78944f58b521122265c677011112e65a08acb0fd20bc45434419899e3542202c3390fd24ae4822823102bd0ede3ad8620803b1b4400e42d78bde0b1e66e886c84f31ab417f830922ca2b2200ec00d0daa09e44f98a37139a280c11f86b5110e278433b88930e42295c4478b9b11122b2c4718731060e3cbc39a82d7058e001c21783bf00390b5e789850d1cf21012163c6770e8e1cd4267864f1f42101215ac75b0e550aae2a691be84f31b5413c8673055627d433e850704661ad4444888f110e2e6c52b911f139e498c1838f2f172a084c003844f20a200cc8f742ab801a284c84e82330cfa1ae4444888714ae18644e788e7060e0cec7f893030ab509e6339800d0466239c4fa8a0514521ad421985a711122d0413c8c170c5e19f425e84cf08f23e842b14279a532281212bc56f09f6209c78241198bee318205ec0bd01e20462054c3030151094e0a290d6845f0c043f7886117161a3a090c71b0e9500462e6822e801b0044295856f02421b4425e800d047e15f41078e371a5a037c59f8c2109ea0db415a400d824200442b782571c6e037c59f8c210daa00341db837301721b447d982531c1a1ec47db4253801a1b542b78e3701be2cfc6108ca31a5a111c1298419134e2e8c07686b714b21cc212bc1210022003425e852b0ade0bdc27f82538daa00347d980b901be2cfc6398c20824312dc36880110ade1b5400680e51a5a108471b80b904a6110c295911f16c6132c090851484a73ecc13c82c70f620dd412982aa81cb1b4412b401185ae1b4436a80e5002209862ca84bc81cb1bfc2b7800d1b9e147442882610cb21bdc0c48acd0b32096470684c701c9098628e856f09f61bfc13084190a2500460068fb30d7222244438b4714ae450425e857d186616044d789d91422271405d8bef0ec634bc1ba873301e2004438b44b78da2150a16bc6d1097a1b740068dcf0a3a447c5b18ab0801b21fc006401d879e0f440d782d6801b1b4400e800d06e6164425b86ff0cbe13240a186b711261c841e782d30d4912de00e800d0aee095c6e7851d09f61bc425b42578dba12f2123cabf0b9500762b786d1097212f4123801d0dfe1b72123c4b915721b5425e85910dba308459f865f0cc2038c14a832f0a060ccc20c8277048e095c2f686b9110e295c2be90f110711b762be8a110ce6284a25cd0531b9e147427d84b90a26106422384a90db912e628e84fb1b9e2d4c22184b90dbb2a7c7f546db8fde1cca2f0c6fd00d51646368823f0b221b6c1b684bd0b9e19ac59f85e08db71b4411f85910cb213d2333c1c10a562ada16bc1b105ad0f8e2b786df0126)) (q (ReplayFast.packedGroup 6 0x1b440f6831f0f6a29bc6ad85c70b4e0f8a07dc2b5015603bc25e86d10daa03ec4cb899f257e123207dc0090ade1c0c0f682bd0d561abc07d8ae2857b035c0f680090e0615bc36a86d1057a27342d386b711122d045a385c70b8a108431285030dee02e41b98ab2857b07b425e8009062a1a0c36883cb06021adc7e68889111e26144f98b47163224ac57d8d23057a28442bf8540856b02ac077800901ae0c5425e86d10daa22fc4c689b7134e25cc7d986bb01ea3f32077c6d101de035c0c381f703b60db406b80930e4d03be368871101de12f2134c5a70d7622245a08b47243e175c67b40fb96822d1c15a85c681df02ac077899b133e2634285899481df03bc4d98a27248a27fc07d86d51391046e07380130372100207dc8db13de3d342da85b30d7622244438acb168e0c6c52b83b31a4610bc64e87310d1e158c10c80fb0e2d03be36a8fb301de280c4db89cd03da133c35b888915962d1c90f8cf70832348c27a831e81df3ecc004811b038202ac077857304d2270a066c1ed0b4e2d045a3862f0b8e2fd418f843106fe2bcc066426983da1adc7e68889110e077c5a38a570a4a0c7c398804d16b1046e13486d5023509a650189b7130a2a5c43c411b8d0603bc2b9811b12f503be4d68591134d000618080c7099e302435d854d0a9222244488acb168e34bc59b84ef1a460c7c3af84370ee61cec00080ef036a3a1a08dc6b71112223c5a08acb168e2e6c31786f3023626b44d584cf182e10cc02388c504d213ba08dc6b711122d04317888f16322d1c2d38009079607b42b982e50b8e27a45f5843102350b9635b8889168218bc4478b19168e169c00483cb0dbe15cc0f685c713d2171457d892b0862109c15e82e5002a02a43d540f5910e295c18383390676086410a80f50db50da62fe899c826304c45d48c488637133c5658b471fe234bc27784eb1a461bba130c36903da454a08dc6e9008e1eb473840ab8e7e0c6c36a873f07de012c248811b0da209847d983a111a628444e28d7712fa1aec44488870fd2295c64e87311d8e084c05584bd1a5e08845fb8a0e8923002438083ad15ea053476d81a303722cfc8208ece87df002438081c10c120c92130c11b04c10e862be84bc84af061c0fb835b07dd046e39f825702360c6e00487010c022da212bc0090e020eb41a1814d15ea3b6c59f85770ded06ee004837315c20c6c24881e70ae9046e12b873f0376046c2b7851d1b9e13ec28986d316e906ee00481c103760d3c29283af17be2d5a08dc2570e7e00243688017210a12f435d8889110e2d0452b8b2f0bc6133c1d087e90c4a046c92245e38f76280c500897b13863ecc697816706710e865658009099e1fa49228fb30742151c2f184eb08661de212bc73f0bf600242fc856f0a3a095c7a084c916ad17e639f874d001217ec32485f90dae233c4d687bb13fe280c4bd82ff13861aec444888716822d1c52b8c4f17d63b1c64e821300fe07843ae46d78e7e1d342fc86490dae236c5138981248a26cc36a89c9097a1cfc00484cf08e311c42fd86b1202a1ee43a24471846216d423846d78bf21cfc3a6864904621b5c25e474d801206ec348474b81ce100a3a4c5fb102e208452b87b9193a1d1641a82130e8911c626786bb181222242a68549168e20d4918829d08e11b5e26786d70e921d2c38489aa8e97133c35d843311122d045658ff1182e2a7427592e10a9a2b223a4d2e1136d1b5e2d389f308661b5a2fcc73f0c92061c0fb835b06da002439f86490126076c17f86d5014617e42fd874d202a29bc10985c90e8b078403f464980121c043248bd48e7f1b4439ec0d70a851c9e17f8229150212f2388c1f7047e024c0c381db05fe08a467884bc8c0f11040ab45b7842a2b422adc7330fde1d1a28dc1e7185d11ce35b888714ae1f5c17f867711122d1c5658b4108320ecc2678606811f19d464e8731060e023a1f5ca2713e6010447643979392270c5e889c083a7169c29887110895035e36880d7223d060e4e69013139502be18384cf028e03c405f80ae81cb1ccc39a87170ca215246da40d781ca177c2ad84bd0daa1b440c180d705fe074c1f586b91112221c5658a571136133c1d985810fd20e5c33b87330f1600121cbc2ff099e1fa45a389cd1a5e16d466e839683a7273c4fa86bb111e221c5cd8a570a3632744d0821320a1035e2ad80e50da212f40c187271b52035c267889a81af156c07286d10a0e12f436a85b901ae160494986770e66349c35a888714ae223c5cd88890bbe19cc1838c9d05462e544f9872b03a6011c22785b7081e11ca393c4bd0daa273c4dc89f501ae268435d888f110e2e6c52b851b8e6203b464e82190b02146c28a844f0a4a00cc4c340d781ae0022340c72709dd156e3688680872f1cd43e883970e250016002855b19391cbe4b9898d116a26aa393c72f0182211238cc1770ab11a06340911e8e130bfc395439780120f2c36f80c122e60c7414e83968c0f1cac39a87250e661d6c397860722e51a066be81830daa12f434086b51112221c52b889b099e12f42c092930cee1ccc3c5830708091a065148a370306281425e84cf0daa320c4e742b5856a1712332c9ad099a26ba2e0c4b91111142e2d392e0856b18942e08bf30ded077e2678cb681fb1ae4443867714ae3cbc39887470c4203f428582b48237) (ReplayFast.packedGroup 6 0x7b4464885b0891060e2c185ba81f703ec089c85713b103ee52b8c1d0b06194405d873480ab0024045800b021e285c51683bb05fe27e498586bb076a22244478b4115962d1c74487e9173613bc2d480c90182015422481ef1d2e0a842e5408b801226f445f80110016043c341811280230044005810f0d06022c0c1809501f6236c35c8f0d11122724128841c81f7002c008808b030614940dd80fa83a71ae437881c384a222220c1c0090a4a28ec0c181bb8bf604120c1c009145a23bc4d282690ae610744e9408b81160254008818311b6289c5068c1d19aa0e441c983d30ac5060e0458011001603ec04a8cd506e60e2c2f6834f0d8903ee04a86bb11122d049239251100d022e0048011251a0eec0048a2d261627e42e086ba80231ad44448b410021002e004800b049a08b40c381db03ee071c063808b045224a4563824104ba1c2c5ea86250db20d72045c0090016071c0fb809303b608b406386bd083a0d72005c0090016022c46789ff12f6282417f89e90d7222245998b41161a2d1c0e688571d26336c4e189d70f7626548b08f2b259a2bec42d85b681eb1b644e4408b8116002c34180f501f622dc089c6bb1112042612881d681f7031c35c8889159633e40eb40f58012262c06386bb11122b2c29481d681170024005808b11b628b451380950d723354444888707220e4c5868a57003e1f5c1ac408b8016022c04a86f10d723354444839316822b2c18b83ea811700244778a3b251a262c17f80c70e56133c4fc86bb11122d045658b47182e313c63587192461002e004800b0d0626f44d989ad0d722224447888716822b2c5cd8a57002226ac306808b0bf617a410986d90779022e4d5843312e622fc28385df131a1cbc46e844f101a203c2f887f30426116c57d84d103d63e843284011935600244d989bd012a36bc5e8400b8012002c116818703b607dc0e3820f14d2090438580110116097417a85fb17aa1a9c673835b098e06fc0558ccd014502ae1cf874a81172b1c114401185fe07dc10784cd038e0db47bc400b8bbe002c084801101ea002400880ab0de21ae44448887161a2d1c52b895f1d2603ec063808b05fe20d41eb8283200903ee4be8c1d01f5022e38586b911122c34749895f110e295c5658b410de2022c5ea862511da1b8c4f5855301f7044c95340ab80120eec004898b018e002495289f88023177c00582f703ad002e004800b0022233c4ff8a030cc225ec50489fb0c563be44ca8f0d138624643dd85ec802302ac04a8cd50de21ae41c8839311122c340d385530ac6004407ac981141a03be07c85a2802300444c292ad12f9004635c8889168e2b2c0638d8d0f1e13bc0fe80108157002494683bb0e11002e00489bd117e26cc6d789b7135a25cc4d786650156025407c8c1d239e0f2c66a86b9200a1c8c444830706160c245a0886311062f44149800b0c3d035e42b89be8157002435c8891166e437c4448b0d137a26a44d989b7135a26bc46a85831271022e0048cd710621ad44488b3721be223c58c8889161a2b2c13085891d26014459581ed0ac6160c6c78724807700244de80631359004639591cf06060c1421a40098e7e002400883ad007619648f48ca505e6082460786c68023002401d86d101160044632873c802300ec04580110ade02ac193408b8da21cf4004803b0da202ac045823f002e139c70685f31c8e4b9c105408b81ae03bc01d86590262022a077c00901ae070401d86590385022e00486d10115035e36a8fb3097a1b44055823901f603bc06b89c3099e060a06bc0090e0600ec32c80ab047203ec37b83730daa3ecc25e86d101ea267c4c6899512e2133c06380d681f700ec32c80090e061b541338ca5075e0bcc0dc858f07fe41041e440f580121c0c01d86d51f66196425e86d10b720f2c37b837301de3edc07a8a03008228bc18e8afd1c8503d688584cf2026260c46f800081df002401d865916ae132438186f70be61aa41f881c281af14c475385ad06d102be2648320807700ec25b80ef097a1b4401d823f06da024c0c386d501ea07dc09284cf0d9500ee07784bd00121b4405580d70daa3fb407a803b144e27fc4e489811336133c46d83070d7622244438ff1015e34bc52b8717193a3b1c10c873281eb00241d680ab0ade30847238b3f0cbe038c14a820d066500ee36886d5097a02ac01d899f132a16444c7403b81de035c00486d10daa3fb425e80f5139a270c46189750b4e133c35b888916822b2c3178ff1052e02c42cc803a81eb03bc06b80090da23fb425e80fb0a8e329414686b701ea1adc444888711222b2c5a18b3721be320c5018985015e02c207dc0ef01ae00247f684bd23d21adc07d80f5899e233c07a897a81f703bc06b8009167e058c31286d11fda12f435b888916822b2c1838fcd0fd2280c4c285a913e6106405787a11b0503be07786d101f6076c0c3836d0ade1b540518301015609740f686d1012612f40dd84d5041e3af405c884883770c04358901b0f72212c18f8db90b9103ee00480ef0ade02ac06b831501f6266c4c081bb0a3a13ec21089ef0a261aec2278800837703ec6db84bc81f702ac077800901ae0c5425e86d10e0615bc36a82b501f63af428e80b909f63ecc21082bd133e22ec4c7897103a62b8c2d38b41168e170c6278beb0c4a06ec37b42bd8012))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc0a488d50b022d8c8ab864313560aec43687250b4e309c2b140d1801226cc4c686b7111e2c644448b0d168222fc4de800b09c20f2c0688bc50dca151c2a78551135615f44d7851d03fa0a3414e89370c5e318c14c82110b96269c4db821312560a04210904312e6035428241fd83fa220a068c0091366263435b89bd00160254320863f01a22f5c00483cb117e26f427089ab0afa0a541c283b0852b20140fec0510545034600483cb131a22fc4de84e10dc2154434789ab0ea215f402880d105461b644464051808e01420bdca4d0c6a1adc4448b0d0dca05dc2a7817b0ac619dc23c417b8d6e223c58c887311122d0414e82db0b961a34121846b0fd904260bb85c522ca0a743a0405191222cdc328868f0ee61d44482841a808b19dc9168734801701140c381f7001608cc08487bd001208b431a81db049a0bfc797867701921cd40bd889f11ee206c0fe86510966134c02841fd872207bc74d417b9d263cb43284109801201140c3822d001608cc0fb81db049a2c3479686350dc6257c5a08a47168e2b2c0bd81fd0d01022e3678888808b04240458045136600244ee8a2d11b609e635b82699666215a022c00b011601146d686b711122ccc5a08b2f01ee099c8cb8d8084cf215c4f1404584ce0114004808b04ce177c00588ef147e279c35b8889110e2d045a3921f14ae3a6433b82ff0ec61f5c67e872500ea158c3c68e6d0445099e00489bd001626e431a88bf0d6e22244438a570cee18744d540f780123562045c009001603dc516808b106228a435a888711122c347668f2d14ae19dc3eb922084c3075c04a40f78016022c0228009021a03dc0eb41bb8cee060a07bc0090d7222245658a9d08e628fa045c00900160f2c4de88bf136626e431a89ab0d6a10cc52688890aa615545a08acb161a1f242848bd111da360c37285ab0b520a7430b856311061e843cd8677014209bc1b340458d7222245658b47161a3a4c0228b410de6022a022c6ad0089022e04586b8808b1aac2d585a900a21c1a005c045030e002c0fb81db04520d6c17f800903161694116824d0d0603dc26984d10376099c0f3871704d207bc13085530d1d09a61c98555103d099e6a48a8683770024341824d045a03dc26884e5177a190431f8449243e087c3de833881ef169425c91cd03761dbc2258d670ffa154c425864101822a1c0f380f684c3134c3c784350ac613cc56a912a841b154c55440c987261554064920483870e440f78eaa83770e4c2aa80c91cbd05ee5a08acb161a487c3f48e9312be0bc2022c045021327fc00488cf135a282435a8889039a270c48e8cd081f71f5c4a040f780ba158c4098737098a109c229846c80df1ad44448b0d1d261c243578583128201261c98bd702ea1ec2022c00900161a0c022804911b628b451286b5110e295c037850701ee004433f87d70e8d03de0048a2d0d6a22240e689c91596031c294841c80df002451689ef0d6a2ccc51288db141a01bc42b89dc80df002451684cd0d6a2224447885d08aa47e403789810afa07344e4870b038203dc37683250d3a402a07bc8db0d6a14b44cd40c586e6046a037c6b5099a221c5c48c4b227a109433f80f680931a0c0058045018a012435a85a511122d04597806e8093237c4f884330d6a012444486ab0b5616a45a08acb161a4a943068e9308910316004868311de27e49858a350b4a012635a8a491112223c0f681e703de2d0456584b917361abc4aa878f00b21cb4406817b118a05dc3ff804881172224037d21f0d6a22245868e93168220c489585630f1e1cac182843512d63e22022c00900161a0c4de88bf0d6a3edc4448045021e0422022c009136a26ac8ce89bd0d6a221c52b8889159626cc2198a770c4a292414f88bf12e60114118806f0d5e3b1c4a08555018a31aa037c6b511122d0462b87e9239e09e2022c973135605244c681410e16342c1f6401183861ad2005c01103ee076c005804506b60bfc0374055801208b4126805480df149403781bb04b901be004822903b6061c116806f0c2a03ec0f688c916c216ac2d4820c80df00240c381db03da1494116823f06da39a46a78513025e1ff45fe844f1a2d0116004801103ee083c26681db030e08b4126800b04520d6c17f808b04ba0114120892110ae22f449e881b1d2a16a40f780510891011600485fb03b60bfc116870b05ea0d3c3768325095e1a9c073806f097e028c02281cd0f7a1ff419c846f0426113c6d8408b80120d6c11481f7099a061c11688c9011616ac2d480fb041b112431f8edf00a103ee0f6864107223212045c0090452061c0fb84cd045a2fc460586e104ad015644e8240802300240088a09135a27fc46786b91112223c4438b3316822c340e68b1914ae3a4c4e18055132a45847958ce51b1e11742b140558012282446787bb10ae275a008c08b00160154008820d0d76222407d810f0d06074c0eb40fb80122d1c5658b41145a27e4985921f01f508362fd8c6102fd03ee00489a5224621d46ad8a871b22216c74b849f0542112202ac08b00aa03ec5068c1d254e160c35c8889110e2b2c5868b4714ae3c442bc80bb244103ee02a808b00161bc435c8889161a257c7498b33110e03ec385820d064a2f541b992b6841b1ae44448b0d12be3a4c4438a5715962d04130921f00a202ec0c1899713d6) (q (ReplayFast.packedGroup 6 0x126c4038d7c802b002433b88ef07960bfc7978ebf16e21cd40b98651002a394a178c09d04460b960eb80cc859300244fc429b8012279c2f789d28447088c04e802d0536027411182bb005a1adc4448b0d1d9a2c944438a5711b6158c92286771e5e1c9215dc63b0a9e2f1214dc6b711122c347668b25110e295c5a08635149a3cf42a782818ca21f5c31042238012027435b80cd110e002c2be8a170bba0b2c068ca5710c903360048ba481770024516829b0059027605d809d01a2033206bc6b90de2222459981cd01ad034620e828903ae0342066c02d013a02ec0668231083a016a095c0091e6d016e00489e711de274c180837502961a6491683d1057e25243d382e300ae016c6498ddb023d033604e802d057602ec04e802d00161384066812b0d6e2f144448b41161a3cf45298e930dca264479582868257002c27086410c7e10741448fb317ae1ec402480250e810336004802d13ce107409540bb813a00b406680bb1452002451681fd1e1a0a0205dc0cd013a00b411180bb058f1adc44481cd057b10744e742238176002c0fe85fb09c21adc5e28889110e2d045868a571e7a3a4c3728109050e1ab424d824703c201fc10983388177002451f86910c4a1adc44488871682295c05d87d705fe08c42ef8339128e088c03a878c819b027401680cd05770024516829b987a0a0620e89c8819b027401680cd013a089620e8b7a819b002c27086b711122c3406682610dc61adc4448b0d1d262d045a386f3044a3354143843103ae201a112c6b7111224740eb89f2819b002435b888916822d1c3798887111e2c641e589a5224627e442d822504ce262c250892b259a03344a38d5b12a61c5c21882990d1d099e38584d914c50336495829b05920332112cebf02e62dc2068c09519a90276068809d1452002c2be82951419027635c809d01a200b44448b33044a0a0447382668503002c14082958a3a17ec62f85e71e86318481b8fc70a290a065a38b410de6044e2be8112844b027401680d111122c347498b25039a2d1c5a0800b09c21bcc48e822520ce273a112c00b05ea1c2c0fe86e30dca153c1b98651044a2d8c28e85810a2a1cd42b582bb002508962be8a1104231b644e2409d81a200b40058211052a1adc00489e7147e2224443889114ae2cdc2be8a17001216045a38b410bf6147462f81050a2a262c0768a5b057a02ec39a84b3060a13749668e39013a1fa40f08375044a4a3414089d2857b2d1c5a08387058d0a5635b80d1005a08440058009110e295c05d87d711122d0417f8a3f11de1a4414a8fe50c9a4a342e287e903ce1b6a14ac0090afa285c2ee844684230344016800b042200244f38a3f0bf61adc444888f11222d1c5cd8b370e0a15f450b85dd13f2144c0828515089e262c0768a5b057a127424c846c842300240fe8a3e81a30024016800b01a228b4108829513ba2f0c529429580120f2c4cd8a29145a236c35b8c3d178a222444788911392153c2a88b0d16322cdc3728373072227bc37486510f5a1dcc482857d141a2d8c14a8981008e2e4418c8e70852b1c2c0e082490c8508460048a2d012a03d661e80f481a300b400580d104220a52163c28d03de23047f28e97017222ac2e4421189c21adc4448b41039a3cf448e8211131e1b644cf4211978a154435b888916823cf42a78b0d1d2619444438a57111e2c640f68d8f04210a5600480d108ea1adc35586ad0b4e1bfa068c02d01a21adc4448b41168e1bcc35b888714ae0a52068c00901a200b447789a52246279c35b812b1112224c1b08b41168e1f9c39082e5058e00247c589e685cb016424e849f0926171c7b386ab0b5616a427e853f0ed6028438b42c78d6e224c3908889168e0af41c48ab302da0f4215ec0090b0223bc1ac88f881a300b400586b71112221c5a08b4714ae1bcc068829581760a5215ac6d9131d0a5632086b711122c34592863f0ca2221c52b82118fae1cd2068c0090d6e22245a08b470de6448c00486b711122d1c5b88ebf02e60a844438a570fae02ec4d2888f16320f2c2ef80cd0c5a21b2066c009168e2d0427088f90dd21a3c2d387ad1ce227e442d804701520054066876e805b00244de88bf13660344118802d0d060f1c0a4ca4d0c6a1adc4448b0d0dca05dc33b854f14be1adc443867714ae18d414e87290d5a3cbc399878b208a0ce2016c02d0291074620e89a6805b26e406882311366002c1088009135222fc4de85df0d6e22244438b0d14ae235417b802d0a3a1e3428a80ed067e0cec16181d10445084606885fb046226cc17a821100120f2c45f89bd0bbe1adc5e288890a9e15445a08b0d0e161b9414a828d053a24dc7c289a7136e192c353806b098e02ae0df80aa852b1adc4438a5711122d0432888830f120c1c64e8cdd0d86088a108c0d103fb17ec3128fd281a300244d988bf137a002c270898d0d6e22244478b0d10e6034431a8a4d02f61b940bb81fd11aa254440c41fd801226f4526898d0d6e222458686350dca22fc0bd88870cee295c3e48b4102ee18d408486ad0b4e16ac79787350ed21e743e888150aae016c1378395007a1cc2068c0d10293052400489bd13661adc4448b0d0dca2f145a088bf0016138408481d71b5d052600482611379035679782c681a300244d986b711122c345a088bf137a177c00580d11352) (ReplayFast.packedGroup 6 0x19fc49f892915b224f410f80a503de066426d87ef0e6e1eac1718dc70fba2c343728b250c7e158a0ccc51d09b2066205ec3711c0a3af2011c2ff0bf60bd411681cd0f7a0ce419d8a6d042603b40e3807f0a56199c77e8acd1741000e02c8003041e008c2be805901260db412d81db045a0c0463f889f1132290c3bd40238006016433140038006016411f800b00b213840ed824d030e08b448e851d0fe1000e005851d00b2061c00186d90466076c11680a31c3e44ca001c003001601640ed818703ae183c116824d0702008c755818b03da0a5412e40238b4a0c041c08c7f1d56227c44c867f03de079c47b877b0f8e008c8b2822e8007002c02c81db030e08b412686350466075c001829504ba183c0f681cd11d21e442a880f50b02363c39a40038016016411681870c6a08cc0eb863f0c8218940ed824d09c2062c2d28365058a0bfc33f80bd113e1ecc608877b09ba136c797872506f2158c0f388b3000502f63858361031618440c3822d049a2c9405e81c7027212ec0a082f307e902f62b1867f05fe169422380bd0f7a10da162c1db045a093405182c5060223a444f889903ce1dec3e3822f89b608ba1b2c187031608b4126855101ea0d92223c6b10f8a10de763872486cb19fc453402386023ec439c83648013002401144318012128220cc0090a410ff6004851e87e700242b3410d8012043204cc00901310f8600483e0874f00241d343f1801217721f7c00920190fae004914e87c7002484a43d7801241ca1e9c009260d0ef600485288777002498543b980120eea0c2c00903090ed6004928c8763002490e43af80120ff21d6c00925050e86004866c871300248c8434d80120d321c3c00921610b4600482d086d3002489c43678012439a1aec00921310d2e00488ee864f002451d422d801208b218dc00913cd0c6600489bc862f00244c5431380122822181c009147d0bee0048a3485f3002450b42cb80120ee215ac00914590a6e00489a484e300244e940f58c820fca02cc059013a03d484142219c7a145207ac00900b228b407a89b281f7088419c40bd85fe169434786e90fde1e8c0f38270815b1f5c699406f8cf20a6a02cc09d001601640378dad015a138435b888916822cbc48e81cd1f5e19d483340ad89c21adc4448b41165e24740e68faf0db228ba037c05900de027405680bd0d6e22245a08b2f0d6e2224341823101f6026c4d4816f839a10744df409b8d6e19fc4448f1f0b4a2d04586823511261c8404d819722ae0d2c04b409b92820e3c04d8bd681f71adc44385a50cfe222478f8b41161a08d452b831501f626a205ec0ad00b202744da89df11be09e2056c0bd015a01bc02c809d00161adc4448b41165e075c2d286b711122d045868235110e295c0b780fb964a03ea0b7c25f0d6e224459b8889134e15f409c89af12e605bc10842358c821b9414e85c482df14742a88bd702e605bc11a425f8d6e222412f8287870a2ee212fcb0d126e08462c08940817b02b435b888903ae016404e89b500de002c0e689cb0272260c5868b251d262d1c46f83cb0d6e224459b89f10afa283c28e821104be1b8c2a787150ac61ddc42289050179097e31f85bd0ac64b3442242119682237c61382110d1d093e28e8ce70ae206fc34a421191be0bfc3f4851b0fdd04e638583250cce402a056c059012a002c108851d015a2f1435b854702722222108c059012a0274842800b09c202b45e286b711122d045868b2f150a4594372829d050e3edc2be891d142102b602c809d0016138446f89b5145e1adc48e888880b3002404e89bd00120b9c6ac800913f2075c00486830c2228d42d286b7110e19fc52b8889168e2d0402c8a850b8e216c24e87d7001223bc38f873310d202a4108405980121a0c30887e7168228d42d288ef03ce1f5c38e8733049e1db43f78059086245943f48cf7015a124c2e1424f801207bc0f38b41146a1694477871f0e6621a43f786450fd2130c0544211a006191205dc1410d1501be04e80bb05960c0c35b888900de073436c8fae80df027435b8889161a2d0459788930e420734005821105f201bc15a851d161a07345a38b4103da097c36c89be80df19fc3418b0d1d26093c0f682fb0a5633944a0806f13b2246c4be406f8b4a01ba127cb0d1d26265c4c8858317822504392869b049d0bee5a38b0d168207b455d825f084227642be849685f3277c4ce82fb1781084635b8889161a3a4c5a08b2f09c21c2c10883170b4a3c7c18c81410d1618946738bc5150a1b940b1874103ce0c4c17c43198a3a2c347498191037225042ce8b2509b10c5e35b8889039a1b644e542118d6e22240e6811104210c0e165830307610c5623c8563060b0e3c5dc4303813a26d435b8887131a295c72142f1a52e01aa165c0bb013a002c27082cb012a421435b8ef9111222ec48e899e859702747db40bb8012027451a85a50d6e11d44448b41168e0b9c6ac80090c2228d44d29123157612744de86830596002447780bb1a4623e2173c0092119088e1808aee81770dfc6ae409d813a088c05d409d84460c0c11882f1013a00b400584e1232e18d452686b71112223c4438b41161a21cc52b82551d9a1b941c989510d1a19dc173845d0f4d0c0e1788223013a00b40eb80090d6e22245868ecd16821a0c00584e1216243140d38255050e))) (q (q (ReplayFast.packedGroup 6 0x269c06b89ad0a9626ac3278bc50cf22f5c1c1838512c9035e4da81b90e16000c2be86b7135e221c28e8a57156e16742b88e4308ae263203cc06f0796064402280030b7201e418080d7187a0d2c17d8313099e0b242be86bb1e9a0be444485b115960ecc079879f062d03ce35d8891166e22245a380c7227a306c18e842f053a194437487730f0a06d474381f281af06e43858c3d05f615f41f88ab70b3a15c422b80c99c020a6a03cc68304e201e413889cb03721c2c042800324da1adc28e88890b3a2c342a385711fca1b9c33482f306e603cc2b585010a3101be022800300de08b412681db0316028c18081cd07021f7406b82cb048203242c081f70afa248449e9047079e314c00b820f017207840b682d31292158c32382630572153c132847e81af000c0ed822d039a1ef4180818b0512180406b428994d60972129c1f7045a370c0e340d78386005a037c0450006035c037831882973f9417985710cd21a82037c2fb0d6e22245a387c90cfe052c03785810ce1052e17d86b7110e295c138814b03860b9a06bc0d70a8e000c12989b5134e2f1435b8fdb0c4a221c4d48a570e1612041b2425381ae151c022825317860fea129cc3d04a5099e2b88a7c84a71c2c2a380030d06272c03c856d0ae23f945eb866905e60dcc0798c2508ae08be11c840681e71c2c77e898f1f662be206bc04501ae0bdc07982198afa0be2079cc3d24d9035e02280030b721a0c06b80f3117e0c644da89a703db26a435b8fdb1112224c8ab854f025f2c3439083f51f2d03ce06b804501e60d2c17d831b04e20c0435b88890f920eb4129867f0a7a051c337873281e7035c0228683020a0a240228ebd01723ecc18e92050f5e1ee43e385370a6a427c35889cb118611a44df40d7808a000c2dc86830e1603cc45f8319136a269c4d586b711122c3406b89ad0c9e3e0470e8383070a181206bc51d1d7a13ec6e28dc916ea110c24380d71f6d03ce022800301e60bec1388301025e0c4c35d8f4d110e16b452b83270386052e30081ec825f1c2c28e8ebd09f637146e48b750886121c06b82e681e7011434180f3020b30f403cc8c300f2270a079c70b0006147475e84fb1b8a372405c8b750886121c06b8f6306020e043d840d78c8e188c13e912c808b107402240a5841e02941204045808a028c022822f045a076c0e687bd0892000a022c41d008902ce11c83fe808b08bc00185b90d06011445f8319134e02cc07989a90512035c27086b919aa22244499157161a1c841fd8f8b01ff127c3a040d7935e0c6445f89ad183a1ae466a88891126455c5658b0d0e42035c7c5896481e726bc4d38003046e26dc079912512e5035e18c807b135e22fc06b89ac81e726bc18c88bf04ce26b435c807b11122b2c58680d79e22160c060c67d0b7502ce00185f30a0e01cc4b986b9110e295c02dcfb319ba0d52022c22f0bbe000c3418045018202cc1a5831b05f209c402d83750b060c040a5869907a20b544a487d310da1dc406b83170d7222245a3930317ea38e417740d785f2043c06b81b30a1a0c4a06bc41309b214ac54684ff1abe3a8c06f8942818308bc02280030be601cc0598317063609c41ba83010ffe1ec418980b909b23af2059c22f008a035a039c5250209011600183cb046e04bc022834b05f209c4193807306260ee416480b3062e030414d87491e520e241b4837f06fa10bc2ac40c1818e0c0435d8889112230245a39303166e37f46fa858301e502ce0228003025e0be411b827100e60c4c16483b906020c9c1a5829105361aec444888715962d1c9818cf714ae35b469185b50166156421784ef01821cc464e871301fe086439a40b38fc62f9421780b2852309c41808003046e0c9c17c834b0e1617cc2dc8231064a0dcc19e82910f7a0ce4398821301fe01fc0f08bf50f5e1f1c80d85b308710a461808b470f924c0c7f88bf506c61c6c1488b1e80e71aec133831705f2221c52b8c34808b2b8c22e812f000608dc5658b0d039a0114352895f139a271400f89170ac6060c039883688bb2b8c133812f039a1ae44438a5708a7441c5f7412f825e09c4001844b8d76221c52b84498a4e3272097cae30e16112c2298449161a2d1c00f891712be2abc2b186b9110e295c0974453808a2b8a225c4d914c6147475e8c5f0a2a167489d81bf1ee911262838003046e0c9c22389cc846f17cc251864723ce08da13cc8df05f609e44ef4447839a1ef4180840b9e5e33743a340c9845a07343ee83810602093412080c9115e48b420583d0886f26fc4618278881719fc20543f59f1618121b2ce4313190cee36c8016858b2a342d08ea2845f08bc0c5867903ae08fa117c1e703df0bec33c81d7064d07b6721829a83cf075c35c841d1f6e22240e68f628387191c3454199811604be3eb8836811705847c1856280f3152c26786b901162f1a02ac4a3112a3592020c6790081011618981cd1385002e46189cb138a263c29689c0800701640ed8187045a000c120812f001608cc31a8a550386227c45288f70f663044390804500f2027c823816d0965002e00180590482076c0c3800b00aa09742fd824d045a2d5449f40a59232071a005c059000609040ed822d049a062c005820f05fe2b6442b84d7182223f2005c059031608b40c381db000604bc341800b048208b4126805505fe) (ReplayFast.packedGroup 6 0x8dc385804517aa189466a819f106e022c6198a6d00f62712033c1b90e16104c2958055064a063422b4055810617cc89b852b00f100ee38580030062104c000803b00aa019c80580870cd215c40df822f00ff1a5c2d7406780aa000c018803b0472000401880450006019c35c859480cf1c2c2f98889110e2c3452b812b0d16189433486e5037e0dcc2008a9b080d015600180310002011438584130be60bd422b8bd50d4e15c40df8625098e004c05582270d2a3ecc2f5807f08ee078428180b900aa019a011c0a30046083a033c3df07c101564448b47063e0bda01dc52b03821c2c7e784bb00f2131c29991aa8003000c018804500020154062803b0be62e9c04185e911b229ea01dc003006201140008055018a031c01d86f1045a076c12081c703ee0bfc47a403b800600c4022800100aa031406385f30096035c11e852f00ce189433481510d72221c52b8ba70bd23f1c05b821301721d8c01d40678be62e9c63081591f8e02dc0758067088a312206bc003006201140008055018a031c2f980d703b6094c05140d78d72221c52b85e904263ecc19c40c78be61494083817f0a32014c0ec8fd6818b000c2f98bad0026179c8f58ba71e8a496c00185f3018a196c2228d28818b000c037c5f30b161a8a02ac5f3175a104c28e8c5f00de020c3218515009608f40d481a11f8e14bc02a807902fa07fc7f2826300d610640c480bc80f317cc6af82670d2901be2f9851d18be2eb4009924b23d63d1402a841900de01e4334865d01b2098a03cc5f324b2496c7a285e92076357c351820b0566163405e406f8be61222000c003006217cc5d680450e1601bc03c808301ae00040fb81c7045a076c2a58dc3018e028c67c81691036015444f8093047203143754001808a000401840d7822a03ca000c00300de0f2c2dc8683000222fc18c89ab135a152c26786b9178e2f5c444888702e62b2c586825109d631ec371880505420c3433d85b512c9000600180790372020c037870b0be62eb400080e702d2035c5d38055091e08e408d8373073e402c26492df01f619a436640fb97ae0c4c78783168003000c03c806f079616e43418237020a0d2c1388313064e03ec08a83170252000414d4129899e0c0423841158cb6020c2f9860b02fe11142ec85e918c2236207dc00300f21a0c2f9806f020a0c4c2678271060203cc18b8ae3018e2b2c5a384ef1f36306a079c1b90e161494098859c80f301bc38585f3175a004c2f391eb25fe3d141f38d2880df1c2c2f98bad082601bc009924b0bd20bb47a2903b151a08e40c2406f8a3a1c2c2f981b90b3a14547f28267035246aa018c06f06760114018807904320bdc2e682170d7222440798b371b9a09a2079c38b1112224c5868b470e422c945e08a530582160433f84790a9e1dc41368562816712741c6896480f301bc03c86d91f6d01e6018827900f200c4037834d0d6e22245a38b330db202cc1c582c110ad02ce33c89e080f300c413c8031008a000c03c86b71112221c4498b4714ae1c8433f858108f21dc43d380b3062e16041a58bef05fe03c410d80fa81670c6c1188683021e02cc189809705fe33f40d94079800616e4341807901e61ae4444888f1122224c5868b4717362cdc39090df026e25ec4eb89e9074e246c1c58a530cfe153c39283150fd62034122829f098a0c8c08a843a81e7000c28e8143071618045eb8cd50a8e18946e284ff09f6325c06c844308ad01e60018683021e02cc0e98b9d00f102ce162856d0ae2115a03cc9d7119e215a018c06f008a00c417b8319117e0f2c1b089ab0d6e222458680790786010406b80f280f30c644d586b711122c3445f83cb06c201e405980f3935a25cc2678e1d1f02193c054d1cf100900c6022803100de1b6408b4031879601bc02280030b7200c40c881690786010406b80f3062e0d2c164829b06261ae406384cf11122244604913d168e2cdc2a684251bea02a474340f3800605a40dc870b0b721a0c35c8889111e22445868b9b166e2c9486f813714024384308812901e6304a09bcacb0d9e33e2094c9e9132a25ec5eb8bc50722259424e84991ac103ce1e181b90e161324067d00b019d035e0dc870b0a4a041c5fe859d035613240c083fc808306e4385851d156e16747328de8806301bc0188040815306d407980a90ee9010636c82e6806301bc022807901661ae44448acb0082260c0188a0080831b6435c8889159643840208cf881671c2c29281c102ca0bb41248e0706e636fa03cc70b000614741ce8079016615c47f2866905e6035c612822e81af1c2c0e092670492100c0ae8012816714741ce870b1b9213fc00980e705da04a405940798a3a1c2c300813905ea052c6e48dc509fe02ac232825880df01143418079045a09340ed818b01460c040e683810f7a1f740378241127a19fc1e78c5308f21e9c1a882e280df01e405181db00de0114001859503721c2c11681cd0f7a0c040c580d704a614945fe81070512167426482f5026e0ff206bc1b90e16062c28e8ab70b3a15c4535845704b901e603c806f0322011406b816d06960c6417d831b06021adc4448b470f92086c5f08223075e19fc0e4814715b905b606b8079008a000c2dc868302da22fc0f689b482db30f406bc07904e210dc4d3407980de011400185b90d0601e445f8319136a)) (q (ReplayFast.packedGroup 6 0x1417c857d0069001600080190606001414d86b7110e295c4448b4715960c641a582ff0fae19dc0188313006a133c00a831707ae44f40f481e30766103c072401580020064181800505361adc44386770632295c3eb80350e6a00c418984cf111e2c644398889168e2b2c0ea834b03821494164864f0766194416d81e9002a090c25f846b1edd00d600c8001000a10741b340058076027400c800106060c642ef82ff006a0be401f83130d7240142c1888714ae19dc03a878d000a0694138403f80320be42be801900761ad44438a5700b604aa01ac019063200ec0008303013a0bfc1a582c90d6e22244438acb168e295c3eb867700620c4c01a83b30c9e1cd4328803f062e0f5c14e87fe806b006400083030d6e221c33b831914ae1f5c28387468063000400c86b7110e147406882710db20fba00cc035006200640008049117e26e44d78973131a26ac02ac6b911222cdc4478b1911122c34032804700aa2b3c373817102ea2e4202ac0550b061b22024c0350062006400083cb0d7222244438891161a2d1c52b8b3721be012436c80671d9a020c3eb86770e861cd4328924d00aa195a033c00114261efc4c340498d72224459b90df11122c3400081d516f643944c7897513823b342c180550c4219441c980c30dce05c45c84035803200d417b8035008a00d400c80011dc100d600c8001006a22fc4dc89af0d6e222458686770b061c9402489ad121a0742024c001006a26e400c89af0d6e221c01d809d1112160c33b87350f3a1da452b87c90a56136427f8ea301be07146f3828d083a00044dc8fb3134e19cc13f8730806b00c400c80350d6e22245868b471d9a009433b87430092107400090e503064402024c0010d6e22245a38743110e19dc52b87d7004a2c34766888f1736075429584d909fe13ec05c842116e210744c789c10e6a194431d84c116022af201ac03100020892018c0190062012400089b9135e25cc35c88871712295c45f86770b0603e439989ab08a200d453640498062006411883cb0092019c36c80838d72221c33b8a570fae22245868ecd168e1bc43a18083050218ec26082e11579020e000924c80cf1ae44438a57187a114a024c001142603bc4c34031803200c44d7857d000200c44dc8019135e1ad444386770b061c743b687330f16295c44487c90462023c0e8403180320124022804900760274018805b89b2046475140498002284c2be8001058d006e78881828033006c00c805b009222fc4b98083131a1adc444888f11222c3458c8b370cee26ac0238065129601fc2a88066810725cc45f803b013a0f2c35c888910460aec58689a7010602a43dd4083807617dc000851d16c60e7436c8809222e151c04140498092016a041c03b0a3a2d8c0738021017a49640094067959e2f5a032c63d05b61b9414e892a80b7006435c888714ae141c0328973083a016a032c03b0032029400d86b911122c34766888714ae2d1c37880310fae1d0c033897b132a27a4310865100ab18ec2608bc509360fb2018c6f10d7222240e6888714ae2c3402a80310f7501564e180318fae019a00cc01b007602741e5803100aa22fc35b82bb1112208c58689a7003226b4267854b1f023874046880480ab00c4024c045003500665b1801901ce0122022c6b71112221c5868b4714ae3b3459280250cee1f5c03f403fa0ae05fa018c525021e00ec04e85070a26145422f846122ce00fc02286b70062263415181d08063000401d809d0a4a144c22f851522ce118401f80450d6e22245a38025110e295c58681c10062006c20e87d700ce4402022c34f0bee0bac0fd40318a4a136469692d10b35006e00089b911ce0bfc055801b130e00c4502851d010a273c35c8889110e2c3452b804500aa419a00dc001015600ec04e810f015a2dec06280198a4a07045b18357073a0134073803f00ca09d404183710032006c05a847c815b14940878001015626e401d809d069e2bb405680c583a62812056c52503820d5c042803f05d2273a055c0011372141c22382bc8153133c70e80a91f01029600084d90e1a3af2042c2ff166101fe15d884c809314941ce807e807700ec00080f68077000401d8dac804b00940138b70807700ec0f3808505fe1adc15d80491112221c5868a571d9a19dc05640858cea00ea03fc51d03820d3c8ca835680cf019c3104031899e00c2033cecd1e5a257c328403b800226e40bc803a808b0e44372829f15e100ee61e89ce804728bc4718a1113e6267c29686ba8003000402285950046000402282190076043c34181d3012101565928198807715f40ef820f05f226bc4be89fb0063152c60440238002000c01880450046019c11d8055009a00ea033c023000600c42098001008a115c2b882c500ab1bc402a822d014a076a02ac6f10d6e221c5998a5705ee044c095403b807606dc02a403b882617cc2958f73037a19a453e806b25020ab459a85611d45008e018800308261c2c01d81b900ce008c0b483c3019d008e02280010b2a000c01880010076019c01182390d72221c52b812b0372020c042870b082617cc03c85710156189466a837300fe101a055c5f30b2e357c23185f480f319a41784023800600c4000803b00ce0644385841308ae058c03c802303b501e600086b9110e295c0958889161a1bc47d980030062) (ReplayFast.packedGroup 6 0x26c04e840d1caa075c2c1802300f6030204dc0010e16136404d8669011e4a441008443124e2a0c81082f3057209cc05284c71f7e004a052c70b0845023e04d808f0cd20294007c001088611042e8800e814b000426c85db0a06179403e84c90906388a04dc00109b206fc1d580e3031e140c6008606811f119c000401d8706158c41b8964800f141c00586b71112221c5868a57011e026c2c0801d060e33743988007223e331c3928733115203c430884cf121a19bc436401d8002026c04786b7110e295c4478b9b11122c345658507001600142dc8683024e027472a854b1c3a3e0426783830fb22b9c008849d12ca194433c87f5101e27c400e899c813b462c500409b8d6e221c28380670015001e4438a57000e2222047c00b0a3a1adc0688886811b000428e866b1bce01a41d482090e1619a41798fcb0572317487486030bca29f427c8dc9120e4042024c51d09b2371427f85130da6119200dc00303ea39c2005c00500361adc4e590a70002049c005401b91860f2c35b888915962c3400d89c30092152c70e8f81099e0a8402d849d15cd012600289cb214e000435b8891166e223c58c89cb07961a0c093898f138219e44e6804912ea011c33f8085843a252c1a38e48803700044e580050a3a19ac6f390a7000201a41d482090cd20bcc7b18fcb2166003e03e90e8800b0014007821903dd003e00d800f144a27744e488db00b319d435b8fdb1112224c8ab8b0d0e423e5c33c8f8b008b127c4b24043938a26fc4e189630305006e002801b05f609c415a82f90b4a00d618386b71112221c52187e8805b0e0c375401b800200140078a25139228341838af90cea266c51482f50e1644944c084291dfa40842be801589be02ba007c005001e17340078015000a169435b888916822b2c5868b2f046a19fc12f801a801f0054002800f11be272c5078a010b060c1c35c900501fa221c2d386fa801f005400285a50d6e22244438b4115962c343e48b2f046a19fc007801b938a006c4e14015800a00542e68005002a1adc4448b41165e097c93640158002001426c8ab9002a272c50791251305005626c85a50d6e22244438b41161a1f245978235002a003e033858312820e1400786e6802b000455c8005220e27145c48a5713821154228813511f9001600a804300b2001451289dd1392236c02240058086016400a8005006a237c01689de806b010c02c80050a0e1adc44488871682295c5978034800b272c46189bf000a1adc8b680371112455c0ce894080b3141c02c8a251392236c35b8889110e295c01ac03500cd016600a850700b2237c4e58a010d7222244438acb161a020c49b802510460942041c9cb00cf0c1c52b840a80b3141c33a86b71112223c4438b411e3e2e6c52b8b2f0cfe016412f8307077d01660018b410b4a2c3411a8b2f15960f2c00a8faf13860a5c02d8059178a1b942aa888280b7000c70e869319f1016600080950c4a16944e08433149201244ba804b00b2263c17a81a3215501660f284150bfe2372024c0010e1607041a285250d661672022c9ff0cea1adc7ed88891126455c2a9812e805b28041bd86b71fb6222444991570aa62c343908937245a2dbc1e74025899e152c67c8b43017e02c200ac025002a0bec0648270802b009435b888916822cbc4438a570f922c342838045002a012401a802d22ea0dec29b8ca8808b009435b888916822cbc4438a570a0e016402288230b0200d44ce82a3060e32743988cdd10da085407887351a5e1c4a022c0010796223c58c888916823ebc4e5898f1392011434184290cfe08746f7819112ea15046b489c080b322245a080158a3a136427d8421002901264448b41165e272c4c789c9137e3c7c33f8def06290116000851d0cd63ebc4e58679139a339c05d4025804a010e17d82b50b4a09c41a585070d6e22244438a570cfe0c1c64e8f2f0fd2087c2ad403f8002080c0fc8fe50bc100ee00082f50a3a07c42648043215500b646389df04be2772012c6b7110e14740168024806b16041838c9d000e086c0b3402d8a3a0342012c00104623ebc4e588c313921a0c04d89bf08520bd401284fb0a8e3f945e283a90c4a30948bd402580021adc4448b4105ea0d0c2d284211f4a171c312809503c23fec6558c5d0c4500560eb801480330afc3a34015812a42142e19082801f05ac65440059f5e272c46189c90d06026a001c3110003000400c8233000a09040ed824d045a00542ef800305fe24a442b85b90f66304400787dd161a294c5e08ecd0cee3cbc31d81751099006600c8001000a26e44d48319117e1adc44987210cee00b44c682df004a26bc2c1871d0eee26ac02a9157257500960028019135200044dc802d131a0b7c35b867711261c8418c88bf0a0e455c16e83d5032e0092016c001003200b417b83c6805b005400c8001000a00b42fb89b913521adc33b88930e420c6445f850722ae0b7493c852318c240dc0c8802580fe1d1a00cc0150032000418180590d6e221c52b87630ce6084c19390510db20d9a00cc01900b216e400a85df0d6e22244498b470e42009400740318cee01fa00cc0050002278c02280050d6e05bc4444015800200ec17e4005800a000400a86d90a8500560018015000200140ed82a7014608b40e687bd0bee2d5464e4015800a000417e40058032)))) (q (q (ReplayFast.packedGroup 6 0x3c35b888916822c341e58007012a095405680c91af9013e0408000803b003c00e804f15c602545a08b0d0dca327c038837b13aa277403689d680e327242d38396809f003c20c801d001e025435c8cd51112327c5a08b0d034e09548cd84e101550076067800f000a01c400e804f0a960242027c0cf003a003c06f86b711122d041e58b0d000e02543728383070a0dcc12a888714ae00140388547009a1a0c2ef80c700ce160c05a804f003e0d6205ac0010e160d1460781c105da0bcc1a98401002606a4099832101ba443a00ec00f0796037c35b88891682025412a8005019e01c434180eb016a035400e40b5801e0f2c35b8889161a2d040038507016903be3858ba725aa132425382cf0b3d03ae0388547089a01ca06fc001000a17ec1a1800f012a33541b9870b0d8a45ec0a6804b037242843cb40cf819e03660078418819f1a0c056c00f012a1aec4448b4104aa221c52b8b0d09c20f2c66a800706e6033c027c00f012a2f1400285df018e02d4056804e819f423c00040b58d6e019c44340ad8d6e22245a080ab8b4e0422003c09504aa069c3728177139a27242d39165000d003e055800f03ae1adc4448b0d2332151c2a58099004a2d0477080bf1046033c00786b711122c340eb80ab2332151c2a58099004a3b8411880b48133233c0564025800214748298ebd013213ea007c1d7001e1a0c06f400f83ae02ac35b8889161a0364075800f11261c844438acb0d06184400285df01de43ec58d8937118e275c012825081df16041e986e1079e0afc43640eb9382270c45689c881b3001434181d70c22177c35b888714ae14742c0886d0a2a0b0c076833e815702ac06c86b7110e295c0eb861101ca1adc4448b41018202fe5608254816b1adc05a88230afa234a05ac8c302922722055c0d90d6e222458681d7015603ac05f40ab8156036435b888714ae075c30884e101ca1adc05a80cf918627240bd898e8157036435b8889161a2d0411880ab019e03ae35b888714ae075c30880e5016b221c52b80b48157036435b888714ae00140eb861101ca03a42a38a4d178a236c05540e980021474335803f16c60d0c82984fb00964b440108013044e412a072c0050bbe031c4e740d981b21a0c0eb80df8c221adc4438a57000a177c063926c81b3075c341800501b2184435b8889110e2b2c52b80df099e152c07286b7110e295c34185df018d03964e0870f1391037e00285df018e270a06ac00311122c342a585510a9e27a44e189ff01aa265206cc00101b2339c32680e304c503665e180d881af000406b80df0ada408206cc00501b21b9c1b980df8002147406b8fe505e642cc62f812c81b300142a380d780020a5428e8b631d7a13ec655862303ba17c48218e8f00fa12a4010827c81ab24dc02840cf9f52000c37186e502ee273c4e089c313923cb4219861681930c1c07e40c7860e0352056c0ad138503161c181770ce6280c0dd8a10818728a4502909d146e186c7e68b43061e10d2060c82324d902fe4e18fa91f0102f64438a571dc249b405ac8230f2a1cc2057d125130d02b64118a048157208c7d440a9a3fa0002052c4ed02a5027638581b906bd026e0018e1d0a961b8c15084cf137e258c5e3871500ba1d4c40593010195020e35b8b0f218901e64e78fdb13c5016647380111409012646189cf13863cb402d4045a0be0002016cb0d1596152c2678ff10cf618cc016401d802225ea007cbc51f2e0f4a003c003139208d44414005800e0bec1f18001000e00141688b7d05cd001e003800f003a237c4e58a3110461ada00ec045000f003c003801d1396277c183837b009228bc35c8cd51666372a024c6830c22116454c401d801e00140248079003a00042dc8b7d0d6e016444788bb16322dca03ccf630002230c007800516fa1adc4c789c1110e2be401b86ad0d5e0c2418583370cfe160449840498002001c00289bf060e2be44c88b7d216d007635c88891126455c58687211f2e2c6c33c85810cfe3e2c24f9222801f003c0038d81003a237c4e58829146101160038d81000a16e433a89cf11ce0162007c00f000e00744e589df140201145178049141e1ae460e85830cfa455c03d8d3280930074283808315310116000801d13960c1c0078a01000e1a0c00285b90c222df44ce804514ae0b5c041404593be272c46f88990fb645d472a8f9705b2011200ec1d7000e00142dc8679139a27844718058801f000426c8ab9000a012435c888714ae1384341800f16fa20e433c90f11ec644944c2400f800e1ae44488b3721be224c3908889161a00142dc800f1396277c4ce91751f2e455c16c80fe801f1ae44488b3721be223c5cd801d0cfe01644ec899112ee27542c1800e803b263c4ba89c1138a160c33f800f808e115424a4007800e03dc000800704e20bec00281270191002e00081c1068a149409d4007800e002c07481d7223e002e0008007001600142dc8683024e026c00781df0d7222244438acb161a295c01c8581013a152c72a8f811c3a13ac24e801c80731a94467400f8002001403c81bf0756038c2b88c010a06110400780390386106203cc0010e1619a40528443204201e4035800f05e642cc20c40a5800219a494885db04123f940358503099201f425a84850831026e0008005024e001c00586b71112221c5868a5700ce) (q (ReplayFast.packedGroup 6 0x36000843f0d89001e000819300be0302002c00704e20014006830300360b9410c86b7000619dc2c0871f0ff21c743bb87530e6a0c1c164888f110e22444498b3316322e6c52b8b370e4232743988b950426113c828829b009a0854016831b05be022468783770f0100b600180ed0a0e0d2c2ef83cb00160c5c02380f11c1234dc3898689084a1e0402b80dc8037001c006830304e20d2c00282b50d6e222444387c914ae19dc1838673193a1cc4797871d00ea1ccc3b6878d0f46006c202853d0fde073c1b5401b860e00f40e7826f0526015c6f8400d800e0014006844b04e10036341800704e20d2c00285df056a00b418d86b7110e295c00d8313008600340634043800a001c13882b500360c4c35b888714ae1a0c2ef8307018e019c2d39004806b011c4a58e4d0e8d006e00382710d6e221c0218001000e09c435b888709b22ae400d402d800e0ad43418271000a177c01683130d76221c52b8035099e0c1c7e680c6806b0ad435d888714ae1a0c2ef8067018e169c01a402d800e09c435b8887005a010e2be82f907e20342016c001000e1adc44382710852006e0648316800f0004002800700a2006c35c8889161a010c04c854b0dc600b4312819300f218ec0ad86111c3a0a8456584cf0fb21f9c41180bd0135010e00d86b911122c34016804323261b940eb80ae80870004002800700a2006c35c88930e4222243e48b0d005a18940c981d702b6030c86e86e123fe395488291ef079e48b41e88d0f11ce047a00dc00700a200142f9801d005a01fc35c8cd51112221c64f8acb161a295c047801b00e600e433e8fd7042632744df838d0085006e66a86b911122c34371817711222cdc4478b9b16320014003801d005a327c44386830b72437c04e8f9700f627544c8897713ae011c2a986510d1e1ea4407878311ba006c27185b5061902760bb85f30d0626fc4e089c3131e25d41c6855300ba204c46e842109d217645c881e1079a24aa047c00106e617cc0c982070cd229ec02985eb174e084c879931280ff00040038051000a17cc8c08625000231240c985f30bce3f5c1f38f4f045501460168051011e027403f8bc50a8e009436e40c18002064c62c8331074212c4025806b05620adc2df407f813a023c028802d00fe18a403c85470afa00941f9409d8002001c308807f0d6e2f144448547161a1b941b9809d01c23004751409d805a184403f808f000a001c06086b711122c348c98bc50a8e01440128891166e437c04e40c1800217dc10390c901c6233203fc08f00a200b435b8889110e224c5868a570e4203942be863d0cee160434380c100fe208c1bd88c680ff1adc4498721005a230c4df8f1700fd030637383cf0a8e00944ec40bd8d6e224c390802d104626fc4c7867705be3a742c0807e813b208c067408f800a001c0478051978602740eb8051005a464c37280af8ce6327a04ec001000a001c02881d7005a18940c986b711122c340ad85470dc24934449872111222cdc55c80251ea2437c1f98583013a18a402a899e813b030c51b89e3134218cc48f40518002001400385f301520074209806b01c6143c28184410d72222458680510402300449d8d5e80a3055c96a83e4809300042fb8568805b014404e83cb0d6e22245658b0d015e02642a584cf1c3a2f143ec82a1009202f43088629005a016205ec6b71112152c56584cf0fb2221c52b882301c902be04e86b7110e295c4448b0d00a202f437286e302ee075c8778383018202bc33988e2815f027402886b7110e295c4448b0d017a1b8c372817703ae43bc1c180c10cee02bc44d40c191ce28dc50287310aa606741ac40bd813a001435b888714ae222458680510bbe075c86e830700ce160c01a91ff19ba103430986f510d902be0c18066805b27d451b802d14090146028809d015e106400080070d7618945e285471d76038c75e80bc80a302bc20c800100a2001c06a8005013a18dc35d8891166e437c05780c5178a151c06040dd832a106a028c0010006001c06a8005013a18dc35d8891166e437c05784e10796037406190dd104627d451b89a1130e18cc143805081bb000406a80c5088603047f28efb244d030606c8ebd01823b8206cc0010886408422080e309ee01f4035820121660cb41fc83f70b39031600092910baa176c9448fe50a0613ec03e85e506520cac24280c481ab00041a2852b1249033e35b8891166e437c4e789c1131e25d402a89c4815f000426c8ab9013a1adc44381d721de02bc32b80c9a24a019a057c0af00cd03162c98e22818718ec3188a36815717cc061409d800a001c00e841900021adc4448b0d000e00142f980ab230202b4026801d018a2f14372854706e61c2c05280b5040a02742af90710cd102962f98ba701de02941f281570cd103160558005000e17cc31280c38baa43b4052c5f30baa02a4385855f0372029496f806a815b00042f98568815700140038071011f007420c40718002104c81085f3015201ac0718c01011d00762f980a9094636647eb400f89fe13ec05c8421122627bc4cd8b911301001e0078095003a020c35b8889161a001c64f86732325001e0078095003a2f1435b8071000e152c04c4007803a003c03886b711122c34443808316820f2c0038383012a09545e281770156031406140ab8a0e019a038c0d9003a) (ReplayFast.packedGroup 6 0xa6414e92471302266c49589ee80ef00141e587bb00521072007c0050796009c1b08067012a017c00786b519aa22245a08b0d04aa069c2a3817700a2153c075829d00ee02e42818421048e36da03bc09519aa00141b086b511122d0412a8b0d034e05dc2a780eb053a01dc7c28db6801f009c385805f012a001404c80230a3a01045b180130d6e2f1412488891122151c0d68b41166e3af400780b9130a267c5c889f280ef008c89340618c5e03aa02fc05f0d21009e0288067210a025403b908300c21aec5e28cd50e5222242a78551071a009c2b18211020628ba030c06113b901de03383cb2106018635d888916822cbc5869085012a00141b08bc519aa08d48b2805b82ee03aa012c547004901661278041017500a635a8889161a152c37184cf0a9600141b086b517ae2b9c44482a10052127402d403f8aa2153c2e2823501de072c0e4876f09aa14e430f8a108073147408f402380a201ec02c803900460c0c18d810f0d6e2ccc03b803f05360b7c030407780b20bec02c802307c50186265831a80bb05ec4ca405980a2016401180050db21b7202cc00500ee107402c807f0072008c5e286b70a960f4c4448a05161a1b941c680c080b3018403b8625000a01fc011803901e61ae4449872111121f9c565810f083a016431e863b0c5202745eb805d018300e44eb88cf023102762a583d30dc2343c4ca4061821e00140118077083a01fc02c863b0c52018435b88890fce2b2c04e8bd70542367c02ec4cf0fb20172018c5810061027601c80230a960f4c3708a05132a1ae416f8f6111250186002802300ee107403f810f024e0dcc02c86290db2018450140778046027402880c102662f142a58077140904ce0608bc5021e014404e802300b208c42a588cf029227fa060c051013a030208cc581071e00c2060c02314a2152c26783870c22043c02c86350c7618f446d86b917ae22243f3805c813b008c00280c11c6e151c5e286d9070d00fe01f8118810303040408e3680bb043c5e3817300ba1a3c405875126020272001c0030731000635f800082632e0c000412f8b7e0002096d053000104ae096800082532df40004127a552000208fc6fd0001046e0d1800082331954000411588520002089c36f0001043694480008217053c000410998020002082c12700010406607800080fb01f400040ff9dae000207eceb3000103ee335800081ef4604000405f80be0002079c193000103c697d800081df000c21540eb8006220a074d11300010396874800081c70f7400040e1855e000206fd02100010376620800081a7000c40240cf87460002065cf5d0001032665a8000818f316400040c587560002061c0e3000103060708000817f000c1ca40bd86660002057c32f0001027600180ca81370e94000409987360002047c209000102261038000808b0d0c000403f8692000201bc3450001008e0008039000a01ec0118051006e17cc0448219230205fa01bc0510046086401182fb00a201ec022829b021e141c2c0867f0e3a1d6401b8af906160402011c001000a01ec01c8683021e014401185f3011246040bf803f0121022600085f323fa038420983a307b1008e028800500f60114341808900fe1b64011857d201d022635b888714ae223c42e8089119e26544f48a010b0219fc10e8f7114d61ab4185824a8113043c01f407f800214940708c4106ae110c2b2404580020d24022407b8006043c03d86b71112221c5658a5700fe0c4c1dd80510b02133c1de857d1f42027c147874e80ff000403d82b50d6e22245a0800501c214ac03c857d05f213fc620856d08420f740f086d9076a171a03dc07b0d6e224c3908889161a0014028807f0072043c2a5855107a6153c46789ff11aa16041ed407b8d6e2224586800500f602062a3807f8db2069a03dcab9000101e600084d9157100fe2a584cf007d015e001855319aa05dc30b8a47248e10b42748283053a042c395404384aa27fc3308108807300041a280050736015c1978aeb01a600e4021805100ce0d742be860b05f100e60008345000a0e6c19780b9225e00e402886b511122b2c67c91ff00cf1b6400240578002001489783450086019c02b834b05360ad4181831300f2133c0e086b7009a0b241dd88890c9e4a947d08b410172477c33b813d0ca2149430c82f880f30004002912f0086015c0eb810c80af00040218067000a44bc1e5810f00a2016402b8077919e26540bd89fe80e702fc47340678002001489787bb00ce0b241dd804306060ad41a5834507361ad4444888f16822b2c5cd841d099e193c1de8fa101720cd40f083b11b06216c2ef863900ee19dc32887f30c321a1422d8fd480b72b2c586805a80cf00040218005225e1eec1e5810f00a2016402bc54b099e00141b086b5149a2b9c44488db13de10bc5658b0d00b618f47c04051883a0012021c001000a0d141cd8043007201340e0870b181e092420083c302ca0be42be801a8073000400280430d0644bc1a2839b021e013435d8889159607043858c0f049210041e181650072006c008809080870004002834507361b1201fcae70052004201ec00101d23f941d491308077000438582f50bf61b146659020805b2204000401b800210a417984ed016a469c190400d8002003417a851d0cd600fc01d8ffb21422d3c0dc8ab70101))) (q (q (ReplayFast.packedGroup 6 0x3ac411440278006016400b4023800a000c0c586d90126008c0fb854b099e0096001857a8047000c2e78032801b000c00f800d0316001400181f7099e152c0c38125000607dc8e68228801b000c00f8595000604540e3870b0316147409280fb001a097410e8a6b0f822c6433c823f19ce08a40a08d6905a61a82006c0450019007e0eb80118006005a007c003000a001c0c38e55126e158a003c003049900161168003800e00e40118007000a000c00785f300a208645d38fd714f6084c0f08089086100160038003001e00140138038800b001c001800f0072001406480990be6104c36c8042801f0094003c06700a2001c00880230d6e224459b90df0062003a008c007007e014403380230d6e224459b800321be22245868acb0b721a0c0088305009e00a450140118022275a003c03f00a2019c01186b711222cdc001801f21be009c003804900630c1401186b711222cdc86f8889161a00c40278a3680931adc4478b1911122c34011800506c227844bb899113aa01244f1404f8206022c0b088d0807f014403380230d6e224459b90df079600fc027800f80aa19cc007405580222812007c6b711122c34011800506c228dc4c28a03057638740078f80809f00fc00f8005000602641e5805100ce1a0c2f98011015202445d38bad01ce03dc004c58700120554334855e80930aec6678c4500ca016a01fc003003e0124028806700461adc4488b3721be013c02a8ee10ce6008c4c2803f14210156002809900462d8c01a851d01ce01a4047848b017a2cec03e822101f9013e0028049013217cc2098043815201ac06180bd0086021c2e98b44808702642f980a9082601ac06181090bce2e9c142810b02aa03c2013c023000a17cc0138413015209dc067806b018602ba01fc99f00aa27ca007c00f01a500c601186b711222cdc86f83051f2600c200fc067003e447a014c54b1c3a3e040598e3e803f007c3418005083a1adc4448b0d1596000c2dc854b099e38747c087d9054200444b18e3f093a01ec4b2401f803e019c88a81a50009007e033801f0006008c002910d004e09dc01480358a3a03ec166402980d2023c06540278112180409885110cd2030c071401f8d6e0f2c0018005019200a40338891166e009c00f8889161a2b2c01a899d145e283c788858301f220dc3b88905023a011c89040358cf2221c52b899f142208746bf401f800a1a0c1e580290006032403380270a0e448400886b711222cdc4448b0d006a26745178047003e252c4478b9b106e20342628e170fee20f42c240358d6e224459b888f163219fc8ac80470109004601186b711222cdc86f8889161a2b2c00283610a96133c70e8011178a38fc8e7849d01a500a600280670052045c20e40298006019c046910c804f008c977400f899e0aaa001c00f00ce0c9c1f5800f056a00a418986bb11122d040338327182e0d2c3418003053618bc01a80270ac500d63418035001e019c41b8326804f008c3418003001e0a6c0148313062e009c18d86bb11222cdc6d38047059100d600780030536008c18b86bb11222cdc4478b190b02160c01a82c88007003c013831b00520c4c01183170d76019c193867d056a22245a08c17076a224c3908891166e0d2c002836104621be400187250f4e158c0d8809680070d2c0d7819d22e2000a013c00f00ce0fbc0078067064e009c0148313056a0144267803f05361adc7e68889111e2d045658b9b182e18bc00780290626133c3418023062e0ad41a58309061602c42a684350ca22384164403f801e00a41898051099e1c2c1da800501320ad40228bd5015e0b2431283c48053003c01480398606001436c80cc8067044c027856d023d00a600780510432003c033832700a2008c18b86b7004e00a414d8581111e2e6c341851d059219f4289844f006500a62fd857d05f20fc40144027801e009603382e6801f003c01286b511122d045868073004e019c0d380510a9627fc02e8a04804f08c401286b511122c340078067034e35f4013854b23fd009e01286b511122c340d3800f218a02545a0807300ae010a012c4e100a2018401c805100ce02540078027000a0d8401283cb0d6e2f1404188890a8e15442a78b4100e603ac146851d16c613ec07d80e702be4b440358a9f023e004c92c80008073019c04a80390462014400786b51112221c5a08b0d10c6069c6be803f0afa35da01cc027000a00e4012c00f00ce02540128bc4807302640228113009e02bc03e843d08be107c252803880c3003c35b8889168201cc7708db702f60522007c00f00ce025403086b519aa22245a08b0d04aa069c0bb80510a9e0f4c2a5838d140601ee081856280c3019c04a800f000a0d8403f86b7178a22245a08b0d04aa1b940bb80510a9e027403d899113ba01844f0409d80ce0254007807f178a01442a786b711122c34372817706e62d0412a85470a3a13ec21080e1028607841c685cb0ac6040c513407f80ce0254007802700a201dc35a888919aa2d045868255034e15442a7821700f70e342b181030fc901de2fd851d0053317c630812a801f00141b083cb001e1ad44448b41161a019c04a81a719aa09540bb807700f600a42a789ff140601844ca407b8046003c0338077012a335435a8889161a069c0bb8b4104aa223c58c83cb000a0d84021855301d6) (ReplayFast.packedGroup 6 0x222c120400b8006075c2ca800900060014000800b0022057c05181870c6a2e9c28e8b6301a204ac44c86e30a8e13ec968802123d500460058011011217dc00980530bcd004e001800b03ae00440798ebb018e17dc22085951e860f041f480da80231b64001800503ae061c00881f7099e152c0048005000607dc42782288023002c00080030146075c0c38011024a004c1208045007a1652009c0050012001c8268145028e0edc20840118012001400580030c4a18d40798186801f177c005400d80060014004818703ee0d6c2a58bba8017000400182fc8013000400182328003000c007820f0afa107400180050016024c11f8009000207dc007820f099a0904051812506f63e5c44f88990ef61f1c135400b801a004c005400f80060014004800d001617cc00081f7001e00447eb8f5500a6022446c81dd24b6128c049841900c601bc05c8669013604ba008c0030002003c006800b0be603dc313400f8006141c0048241083a075c0518093002900260018009041e15f400080090e16003400580ad0be602a4276804d015619a406281bf016a0d7a004c00d001617cc0548001175a2e9c07b800f0022106404c80e700110046005800d0db208da007c001001a002c2f980f7015213b40eb80a480170014001800103ee00442a58019000a000c0058241000207dc008854b01260d6c71f881b113e2c6c307400b8006002c107857d0021002e0028003030e00040fb80110a9600341ad8e3f103a29bc00782291036227c3758373002e09742e185a90b9607ac036823f10421d945cd881714ae141c1e585df0016071c0238e09159e113c2f8845b04261fd464e87d1017d002e00b804d0e1600dc93381c100161b641768401020e0f2200bc70b001a17ec02282f50d8a012c00b400f800600442ca8003000a061c0068093045207f412e800106b618fc0fb80110a96133c36c80a3024a006c0e380471c7e471c784881b0b7a1e443de889f04863b1c4a4800e8037000c049800d03fa189436c80a3009a004400081f700160094083821302ca2a842f892c91db209f426482a480330d6c3718d47113d0056002904d1fde066c00c401180060044120818700020d6c0eb809306da009c12d4011800600140038187000207dc3418011041e00540e380f904520d6c025801b04ba007436c8261047e0db4360806d04ae154c425885317122a94228802b11b900760018007000a00040fb8047095a133434180a3024a30d47bc87bd0f8221145a08acb1736203430688dc80371c2c00e800c802b0044000800d006e00ec026801b0202005406f4011800600141148011038e007c12e8047030e00041ad81f70d06075c11f809306da01b41068853166e2a944a588dd106e203200fc00d0022012c385801d8bf60bd400bc11b0d4d00463858037038214945fe859d099213b406f82f324cd00060018001001a17cc0548035041e15f40018005002209040068001002e024c20e80a3024a12ac44c8f96802f003400080138db20072008c003001a00042f980a900e200d42ca40018006007c2ca80050006004c0e28001002e007c00881870a3a008c36c822904ee08fc049836d01d2365c2c086af061619f41bc851308f6109c2278913082e214a009c003003e1654006851d18be04aa000c003003e16540068011002e2d8c28e804101ce004c07d8029025609ec000402988be46bc28b401f883a00460018005000e005c0e3818709c2028c008824106f6049400f820f186a1ef458687c91f2e235458d8ca90afa18fc0b58740803f000c002824106f614746cb8b0d0f923e5c2ae8b1b06c618942a38265005d0046001801f04ba005c0e381870452011c0928029041e03e4536857d05161ef400884d903ae02e45a0823f0a06108448940298e16005c01484190a3a03ec0068ce701ad00a628e84d90a2a3af47f4859c803f000c00280a3002e071c00f82410046083c61a87bd161a04442ae402380ee003200fc05f0019005e00180790b2a00140018017030e037404086d90842227c11f80932479005e001852b00f2045412080a3024a1654002812d2582365a008c0030d3d003600180170db2000c002801f001a028c01181f70a9600a41208011163604a444f825d18220d42014c003003e1654001800d020a097400f802303ee028c0c58125045201340018007000a08742678025038e29ac80a87bd0b622b2c58687c91be619ea012c0050e1600dc0e0800b01da041c1a081650f7a0bb45869243080d008e001801f0b2a000c00b8023001a04a4323851d006a01a404780e105520a9428940238006003400f818b0046083c26a8003045204a412e80d51d62071a011c08d001b0034001833a801b000c006820f0afa007a006c003000a008c12e800d048200940e3818b0cfe028c1bd850706a2048c3de8c11161a1f243ef8b1b19523e1c29d8746804f00148158f96804b000c01180a3001a043c00280030482062c12e867f06f60d443de8c110f921f7c4ac8ca88047000c002802303ee003412080a300220dec0c581870b4a04942a281d68047000c0038005003e003412080a3005a071c1bd818b030e1694092867f0822160439a80f50aa22eaa006c0050006007c01181f7099e152c0c58187001a1b6404980248047000c0c58187003e0034011825d022a071c013820f09aa)) (q (ReplayFast.packedGroup 3 0x494006824106f60b7c69286771c061f7c3ee826518222c343e48f710e620ce46548f2f01da084c09f80a70dea03fc1bc81f7081201f405b400d8006028c0eb800d03ee08a4267812500261dec0018005001e001c0098c111036152c267800b0b72004412e861119f213ac64e809f084a0854090401380120014003889f0b021bd2006c003001603542be820f006a01a4047810d0ca6039477d80d880171b6400180050012061c31a86110146002c0fb822906b6075c267854b1f02003444f88990d5a16a42d5867711ee206c3e385811b0613c403a837901421e8c3c9836a8017001400480030146061c008825d0016) (ReplayFast.packedGroup 0 0x50002000c2a140058db2002400280070006028c005801104ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h31 h44 h52 h58 h59 h61 h63 h64 h91 h100 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u55 := (R (R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u47 := (R (R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u39 := (R u55 (R u47 (R u7 Z1978 7) 47) 55)
  have u111 := (R u47 Z2382 47)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,Z4117,Z880,Z880⟩,Z1636,Z2686⟩,⟨⟨(R u71 Z310 71),Z3840,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1048,Z1880,(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨Z496,Z3947,Z496,Z496⟩,(R u57 Z1223 57),(R (R Z2167 u105 105) u122 122),Z3305⟩,⟨⟨(R u70 Z668 70),Z4025,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1488,(R u63 (R u47 Z2398 47) 63),Z3489⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R u27 Z916 27),Z4137,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1693,(R u125 Z2735 125)⟩,⟨⟨(R u1 Z373 1),Z3877,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1077 6),(R u70 Z1935 70),(R Z2907 u119 119)⟩,⟨⟨Z554,Z3967,Z554,Z554⟩,(R Z1294 u58 58),Z2253,Z3331⟩,⟨⟨(R u71 Z717 71),Z4044,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1511,(R u112 (R Z2486 u111 111) 112),Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z4165,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1727,Z2771⟩,⟨⟨Z431,Z3908,Z431,Z431⟩,(R u55 (R u7 Z1126 7) 55),Z2023,Z3096⟩,⟨⟨Z587,Z3987,Z587,Z587⟩,(R (R (R u27 Z1348 27) u31 31) u59 59),(R u125 Z2310 125),Z3385⟩,⟨⟨(R u112 Z784 112),(R Z4078 u100 100),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1562,Z2560,Z3577⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3792,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1002,Z1789,Z2794⟩,⟨⟨Z463,Z3928,Z463,Z463⟩,Z1184,Z2117,Z3178⟩,⟨⟨(R Z630 u69 69),Z4005,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,(R u112 Z2359 112),Z3436⟩,⟨⟨Z845,Z4097,Z845,Z845⟩,Z1619,(R u55 Z2607 55),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z4121,Z889,Z889⟩,Z1640,(R Z2696 u100 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3859,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1055 u69 69),(R Z1901 u69 69),(R u55 Z2869 55)⟩,⟨⟨Z513,Z3953,Z513,Z513⟩,(R u57 (R u27 Z1231 27) 57),(R u47 Z2181 47),(R u112 Z3309 112)⟩,⟨⟨(R u70 Z676 70),Z4029,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1493,(R u112 Z2473 112),Z3500⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3721,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z4149,Z937,Z937⟩,Z1698,Z2755⟩,⟨⟨(R u1 Z382 1),Z3895,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1091 70),(R u70 Z1944 70),Z2911⟩,⟨⟨Z565,Z3971,Z565,Z565⟩,Z1309,(R u112 Z2261 112),Z3339⟩,⟨⟨(R u71 Z729 71),Z4050,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,(R u57 Z2496 57),Z3546⟩⟩,⟨⟨⟨Z162,Z3773,Z162,Z162⟩,Z981,(R Z1743 u100 100),Z2781⟩,⟨⟨Z440,Z3914,Z440,Z440⟩,(R u71 Z1144 71),(R u112 Z2051 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z601 u5 5),(R Z3991 u100 100),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1415,Z2334,Z3403⟩,⟨⟨(R u1 Z798 1),Z4083,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1586 u91 91) u127 127),(R Z2566 u58 58),Z3591⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3817,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1019,Z1803,Z2801⟩,⟨⟨Z472,Z3932,Z472,Z472⟩,Z1191,Z2135,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4009,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),Z2363,Z3443⟩,⟨⟨Z856,(R Z4102 u100 100),Z856,Z856⟩,Z1623,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4127,Z897,Z897⟩,(R u1 Z1650 1),Z2700⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3863,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1063 6),Z1905,Z2897⟩,⟨⟨Z528,Z3957,Z528,Z528⟩,Z1269,Z2205,Z3318⟩,⟨⟨Z686,Z4035,Z686,Z686⟩,Z1499,(R u112 Z2477 112),Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3735,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z4154,Z951,Z951⟩,Z1705,Z2761⟩,⟨⟨(R u65 Z396 65),Z3900,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),(R u70 Z1950 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z572,Z3975,Z572,Z572⟩,(R (R Z1319 u89 89) u122 122),(R Z2273 u100 100),Z3372⟩,⟨⟨Z751,Z4054,Z751,Z751⟩,Z1523,(R u57 Z2503 57),Z3564⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3780,(R u6 Z256 6),(R u6 Z256 6)⟩,Z987,Z1748,Z2785⟩,⟨⟨Z447,Z3918,Z447,Z447⟩,(R Z1158 u119 119),(R u57 Z2072 57),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z609,Z3995,Z609,Z609⟩,Z1419,Z2339,Z3415⟩,⟨⟨(R u1 Z806 1),Z4087,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R (R Z1610 u28 28) u31 31) u64 64),Z2583,Z3599⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3828,(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1028 u5 5),(R Z1822 u52 52),(R u55 Z2807 55)⟩,⟨⟨(R u27 Z477 27),Z3936,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1202,(R Z2142 u58 58),(R u125 Z3188 125)⟩,⟨⟨(R u6 Z648 6),Z4015,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1475 u89 89),(R u112 Z2368 112),Z3469⟩,⟨⟨Z866,(R Z4107 u100 100),Z866,Z866⟩,Z1627,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z903 27),Z4133,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1670 65),Z2706⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3873,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1071 6),(R u6 Z1921 6),Z2902⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3961,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1286,(R (R Z2221 u111 111) u123 123),Z3323⟩,⟨⟨(R u7 Z697 7),Z4039,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1506,(R u112 (R Z2482 u111 111) 112),Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3749,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z963,Z4159,Z963,Z963⟩,Z1716,Z2766⟩,⟨⟨Z421,Z3904,Z421,Z421⟩,Z1105,(R u71 Z1991 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z577,Z3981,Z577,Z577⟩,(R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59),Z2281,Z3378⟩,⟨⟨(R u112 Z775 112),Z4059,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1529,Z2541,Z3570⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3786,(R u6 Z262 6),(R u6 Z262 6)⟩,Z998,(R Z1769 u39 39),Z2790⟩,⟨⟨Z454,Z3922,Z454,Z454⟩,Z1174,(R u57 Z2080 57),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z618,Z4001,Z618,Z618⟩,(R Z1423 u91 91),(R Z2353 u48 48),Z3427⟩,⟨⟨(R u65 Z821 65),Z4092,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1614,(R (R Z2591 u113 113) u122 122),Z3613⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3833,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1037,Z1857,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u27 Z484 27),Z3943,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1212,Z2161,Z3301⟩,⟨⟨Z656,(R Z4020 u100 100),Z656,Z656⟩,Z1484,Z2374,Z3475⟩,⟨⟨Z873,(R Z4111 u100 100),Z873,Z873⟩,Z1631,Z2678,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z4118,Z882,Z882⟩,Z1637,Z2688⟩,⟨⟨(R u71 Z311 71),Z3841,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1051 u69 69),Z1883,Z2859⟩,⟨⟨Z501,Z3948,Z501,Z501⟩,(R u57 Z1225 57),(R (R Z2168 u105 105) u122 122),(R u112 Z3306 112)⟩,⟨⟨(R u70 Z670 70),Z4026,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1490,(R u63 (R u47 Z2401 47) 63),Z3491⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3716,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z4138,Z921,Z921⟩,Z1694,(R (R Z2749 u113 113) u119 119)⟩,⟨⟨(R u1 Z376 1),Z3878,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1079,(R u70 Z1938 70),(R Z2908 u119 119)⟩,⟨⟨Z556,Z3968,Z556,Z556⟩,(R (R Z1295 u28 28) u58 58),(R u112 Z2255 112),Z3333⟩,⟨⟨(R u71 Z720 71),Z4045,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,(R u112 Z2487 112),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z977 u28 28) u52 52),Z1736,Z2776⟩,⟨⟨Z433,Z3911,Z433,Z433⟩,(R u55 (R u7 Z1129 7) 55),(R (R Z2033 u39 39) u48 48),Z3097⟩,⟨⟨Z590,Z3988,Z590,Z590⟩,Z1412,(R u125 Z2312 125),Z3386⟩,⟨⟨Z786,Z4079,Z786,Z786⟩,Z1563,(R (R Z2562 u52 52) u58 58),Z3578⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3803,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1003,(R Z1794 u100 100),Z2796⟩,⟨⟨Z466,Z3929,Z466,Z466⟩,Z1186,Z2122,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z633,Z4006,Z633,Z633⟩,(R (R Z1450 u31 31) u61 61),Z2360,Z3437⟩,⟨⟨Z847,Z4098,Z847,Z847⟩,Z1620,(R (R Z2618 u52 52) u59 59),Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4123,Z892,Z892⟩,(R u1 Z1644 1),(R Z2697 u100 100)⟩,⟨⟨Z315,Z3860,Z315,Z315⟩,(R Z1056 u69 69),(R Z1902 u69 69),Z2875⟩,⟨⟨(R Z521 u91 91),Z3954,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 (R u27 Z1232 27) 57),(R u47 Z2183 47),(R u112 Z3310 112)⟩,⟨⟨(R u70 Z677 70),Z4030,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1494,(R u112 Z2474 112),Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3722,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z945 u91 91),Z4150,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1699,Z2758⟩,⟨⟨(R u1 Z383 1),Z3896,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1093 70),(R u70 Z1946 70),(R u57 Z2926 57)⟩,⟨⟨Z566,Z3972,Z566,Z566⟩,Z1312,(R u112 Z2262 112),Z3341⟩,⟨⟨(R Z735 u111 111),(R Z4051 u100 100),(R Z735 u111 111),(R Z735 u111 111)⟩,Z1519,(R u57 Z2497 57),Z3547⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3775,(R Z189 u100 100),(R Z189 u100 100)⟩,Z982,Z1744,Z2782⟩,⟨⟨Z442,(R Z3915 u100 100),Z442,Z442⟩,(R u71 Z1148 71),(R Z2060 u100 100),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),(R Z3992 u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,Z2335,Z3408⟩,⟨⟨(R u1 Z800 1),Z4084,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1587,(R (R Z2567 u52 52) u58 58),Z3593⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3823,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1022,Z1812,Z2802⟩,⟨⟨Z473,Z3933,Z473,Z473⟩,Z1194,(R (R Z2138 u44 44) u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u6 Z642 6),Z4010,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1454 u31 31) u61 61),Z2365,Z3445⟩,⟨⟨Z858,(R Z4103 u100 100),Z858,Z858⟩,Z1624,(R (R Z2643 u113 113) u119 119),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4128,Z898,Z898⟩,(R u1 Z1653 1),(R u55 Z2701 55)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3864,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1065 6),(R u6 Z1915 6),Z2898⟩,⟨⟨Z532,Z3958,Z532,Z532⟩,Z1274,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3319⟩,⟨⟨(R u7 Z688 7),(R Z4036 u100 100),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1500,(R u112 Z2478 112),Z3510⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨Z952,Z4155,Z952,Z952⟩,Z1707,Z2762⟩,⟨⟨(R u65 Z399 65),Z3901,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),(R u70 Z1951 70),Z3052⟩,⟨⟨Z574,Z3976,Z574,Z574⟩,(R (R Z1320 u89 89) u122 122),Z2276,Z3373⟩,⟨⟨(R Z761 u48 48),Z4056,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1525,(R u57 Z2505 57),Z3566⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3782,(R u6 Z257 6),(R u6 Z257 6)⟩,Z988,Z1749,Z2786⟩,⟨⟨Z450,Z3919,Z450,Z450⟩,Z1163,(R u57 Z2074 57),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z610,Z3996,Z610,Z610⟩,Z1420,Z2346,Z3417⟩,⟨⟨(R u1 Z808 1),Z4088,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1611 u31 31) u64 64),Z2586,Z3601⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3829,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1031,(R (R Z1823 u44 44) u52 52),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z478,Z3940,Z478,Z478⟩,Z1204,(R (R Z2143 u44 44) u58 58),(R u125 Z3192 125)⟩,⟨⟨(R u6 Z650 6),Z4016,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,(R u112 Z2369 112),Z3470⟩,⟨⟨Z868,(R Z4108 u100 100),Z868,Z868⟩,Z1628,Z2674,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4134,Z905,Z905⟩,(R u65 Z1673 65),Z2707⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3874,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1073 6),(R u6 Z1923 6),Z2903⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3962,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3325⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z4041,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,Z1508,(R u112 (R Z2483 u111 111) 112),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z4160,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1718,Z2767⟩,⟨⟨Z422,Z3905,Z422,Z422⟩,Z1110,(R u71 Z1997 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z578,Z3982,Z578,Z578⟩,(R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59),Z2283,Z3380⟩,⟨⟨Z777,Z4060,Z777,Z777⟩,Z1530,Z2547,Z3572⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3787,(R u6 Z263 6),(R u6 Z263 6)⟩,Z999,(R Z1772 u39 39),Z2791⟩,⟨⟨Z457,Z3925,Z457,Z457⟩,Z1176,(R u57 Z2081 57),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z619,Z4002,Z619,Z619⟩,(R Z1424 u91 91),(R u112 Z2356 112),Z3432⟩,⟨⟨(R u65 Z824 65),Z4093,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1616,(R (R Z2592 u113 113) u122 122),Z3614⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3835,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1041,Z1869,(R u55 Z2819 55)⟩,⟨⟨(R u27 Z486 27),Z3944,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1213,(R (R Z2164 u105 105) u122 122),(R u112 Z3302 112)⟩,⟨⟨(R u70 Z661 70),Z4021,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1485,Z2380,Z3479⟩,⟨⟨Z875,Z4113,Z875,Z875⟩,Z1632,Z2680,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3660,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,Z4119,Z884,Z884⟩,Z1638,Z2691⟩,⟨⟨(R u71 Z312 71),Z3854,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1053 u69 69),Z1884,(R u55 Z2862 55)⟩,⟨⟨Z504,Z3951,Z504,Z504⟩,(R u57 Z1226 57),(R Z2169 u122 122),(R u112 Z3307 112)⟩,⟨⟨(R u70 Z673 70),Z4027,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1491,(R (R u47 (R Z2404 u39 39) 47) u48 48),Z3495⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3718,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4147,Z928,Z928⟩,Z1695,Z2753⟩,⟨⟨(R u1 Z377 1),Z3879,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1086 70),(R u70 Z1940 70),(R Z2909 u119 119)⟩,⟨⟨Z562,Z3969,Z562,Z562⟩,Z1306,(R u112 Z2256 112),Z3335⟩,⟨⟨(R u71 Z723 71),Z4046,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,(R u57 Z2490 57),Z3531⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,Z978,(R Z1741 u100 100),Z2777⟩,⟨⟨Z434,Z3912,Z434,Z434⟩,(R u71 Z1139 71),(R (R Z2035 u39 39) u48 48),Z3098⟩,⟨⟨Z596,Z3989,Z596,Z596⟩,Z1413,(R (R Z2324 u105 105) u111 111),Z3388⟩,⟨⟨Z792,Z4080,Z792,Z792⟩,(R (R Z1582 u91 91) u127 127),(R (R Z2563 u52 52) u58 58),Z3579⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3811,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1004,(R Z1795 u100 100),Z2797⟩,⟨⟨Z468,Z3930,Z468,Z468⟩,Z1187,Z2124,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4007,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1451 u31 31) u61 61),Z2361,Z3439⟩,⟨⟨Z849,Z4099,Z849,Z849⟩,Z1621,Z2630,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4125,Z894,Z894⟩,(R u1 Z1647 1),(R Z2698 u100 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3861,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1057,(R Z1903 u69 69),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z526 u91 91),(R Z3955 u100 100),(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1234 57),(R u47 Z2188 47),(R Z3312 u127 127)⟩,⟨⟨(R u70 Z679 70),Z4032,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1496,(R u112 Z2475 112),Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3724,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z949 u91 91),Z4151,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1701,Z2759⟩,⟨⟨(R u1 Z385 1),Z3897,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1095 70),(R u70 Z1947 70),(R u57 Z2927 57)⟩,⟨⟨Z568,Z3973,Z568,Z568⟩,(R (R Z1317 u89 89) u122 122),Z2265,Z3351⟩,⟨⟨Z739,Z4052,Z739,Z739⟩,Z1520,(R u57 Z2499 57),Z3550⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3776,(R Z190 u100 100),(R Z190 u100 100)⟩,Z984,(R Z1745 u100 100),Z2783⟩,⟨⟨Z443,(R Z3916 u100 100),Z443,Z443⟩,(R u71 Z1150 71),(R u57 Z2067 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z604 u5 5),Z3993,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1417,Z2336,Z3410⟩,⟨⟨(R u1 Z802 1),Z4085,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1601,Z2579,Z3596⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3824,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1025 u5 5),(R (R Z1820 u44 44) u52 52),Z2803⟩,⟨⟨Z474,Z3934,Z474,Z474⟩,Z1198,(R (R Z2140 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4011,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u125 Z1469 125),(R u112 Z2366 112),Z3446⟩,⟨⟨Z860,(R Z4104 u100 100),Z860,Z860⟩,Z1625,(R (R Z2644 u113 113) u123 123),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z900 27),Z4129,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1659 1),(R u55 Z2703 55)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3866,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1067 6),(R u6 Z1918 6),Z2899⟩,⟨⟨Z538,Z3959,Z538,Z538⟩,Z1275,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3320⟩,⟨⟨(R u7 Z691 7),Z4037,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1502,(R u112 Z2479 112),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3743,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,Z4156,Z954,Z954⟩,Z1710,Z2764⟩,⟨⟨(R u65 Z405 65),Z3902,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1102 70),Z1952,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z575,Z3979,Z575,Z575⟩,(R Z1321 u122 122),(R u47 Z2277 47),Z3375⟩,⟨⟨(R Z763 u48 48),Z4057,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1526,(R u57 Z2506 57),Z3568⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3783,(R u6 Z260 6),(R u6 Z260 6)⟩,Z990,Z1754,Z2787⟩,⟨⟨Z451,Z3920,Z451,Z451⟩,Z1168,(R u57 Z2076 57),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z612,Z3997,Z612,Z612⟩,Z1421,Z2348,Z3422⟩,⟨⟨(R u1 Z811 1),(R Z4090 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R (R Z1612 u28 28) u31 31) u64 64),(R (R Z2588 u113 113) u122 122),Z3602⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u39 39),Z3830,(R (R u7 (R Z298 u5 5) 7) u39 39),(R (R u7 (R Z298 u5 5) 7) u39 39)⟩,Z1032,(R (R Z1824 u44 44) u52 52),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u27 Z480 27),Z3941,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1207,Z2154,(R u125 Z3193 125)⟩,⟨⟨(R u6 Z651 6),Z4018,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1482,(R u112 Z2371 112),Z3471⟩,⟨⟨Z870,(R Z4109 u100 100),Z870,Z870⟩,Z1629,Z2675,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z907 27),Z4135,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1679 65),(R u55 Z2713 55)⟩,⟨⟨Z368,Z3875,Z368,Z368⟩,(R u6 Z1074 6),(R u6 Z1924 6),Z2904⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3965,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1292 u28 28) u58 58),(R u112 Z2250 112),Z3327⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z4042,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1509,(R u112 (R Z2484 u111 111) 112),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z974 u52 52),Z4162,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1724,Z2768⟩,⟨⟨Z424,Z3906,Z424,Z424⟩,(R u7 Z1116 7),(R (R Z2005 u111 111) u119 119),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z579,Z3983,Z579,Z579⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u47 Z2289 47),Z3382⟩,⟨⟨(R u112 Z778 112),Z4061,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1531,Z2548,Z3574⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3789,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1000,Z1784,Z2792⟩,⟨⟨Z459,Z3926,Z459,Z459⟩,Z1178,(R u57 Z2083 57),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R Z627 u69 69),Z4003,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1425 u91 91),(R u112 Z2357 112),Z3433⟩,⟨⟨(R u65 Z830 65),Z4095,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1617,(R Z2593 u122 122),Z3615⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3837,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1043,(R (R Z1875 u5 5) u39 39),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u27 Z490 27),Z3945,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1214,(R Z2165 u105 105),Z3303⟩,⟨⟨(R u70 Z664 70),Z4022,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R u63 (R u47 Z2394 47) 63),Z3483⟩,⟨⟨Z876,Z4114,Z876,Z876⟩,Z1634,Z2682,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4120,Z886,Z886⟩,Z1639,(R Z2694 u100 100)⟩,⟨⟨(R u71 Z313 71),Z3858,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1054 u69 69),(R Z1900 u69 69),(R u55 Z2863 55)⟩,⟨⟨Z507,Z3952,Z507,Z507⟩,(R u57 (R u27 Z1229 27) 57),Z2170,Z3308⟩,⟨⟨(R u70 Z674 70),Z4028,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1492,(R u112 Z2472 112),Z3498⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3719,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z4148,Z931,Z931⟩,Z1696,Z2754⟩,⟨⟨(R u1 Z379 1),Z3881,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1089 70),(R u70 Z1941 70),(R Z2910 u119 119)⟩,⟨⟨Z564,Z3970,Z564,Z564⟩,Z1307,Z2259,Z3337⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,(R u57 Z2493 57),Z3545⟩⟩,⟨⟨⟨Z161,Z3769,Z161,Z161⟩,Z979,(R Z1742 u100 100),Z2780⟩,⟨⟨Z437,Z3913,Z437,Z437⟩,(R u71 Z1142 71),(R u112 Z2045 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z599,Z3990,Z599,Z599⟩,Z1414,Z2329,Z3390⟩,⟨⟨(R u1 Z795 1),Z4081,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1583 u91 91) u127 127),(R (R Z2565 u52 52) u58 58),Z3589⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3816,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1013,Z1800,Z2800⟩,⟨⟨Z469,Z3931,Z469,Z469⟩,Z1189,Z2126,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4008,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1452 u31 31) u61 61),Z2362,Z3441⟩,⟨⟨Z854,Z4100,Z854,Z854⟩,Z1622,(R (R (R Z2641 u113 113) u119 119) u123 123),Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4126,Z896,Z896⟩,(R u1 Z1649 1),(R Z2699 u100 100)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3862,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1060 6),(R Z1904 u69 69),Z2896⟩,⟨⟨Z527,(R Z3956 u100 100),Z527,Z527⟩,(R u57 Z1235 57),(R (R Z2194 u44 44) u59 59),Z3317⟩,⟨⟨Z682,Z4034,Z682,Z682⟩,Z1497,(R u112 Z2476 112),Z3508⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z950 u91 91),Z4153,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1704,Z2760⟩,⟨⟨Z391,Z3899,Z391,Z391⟩,(R u70 Z1097 70),(R u70 Z1949 70),(R u57 Z2928 57)⟩,⟨⟨Z569,Z3974,Z569,Z569⟩,(R (R Z1318 u89 89) u122 122),(R u112 Z2268 112),Z3352⟩,⟨⟨Z745,Z4053,Z745,Z745⟩,Z1522,(R u57 Z2502 57),Z3563⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3778,(R u6 Z255 6),(R u6 Z255 6)⟩,Z986,Z1746,Z2784⟩,⟨⟨Z446,Z3917,Z446,Z446⟩,(R u71 Z1153 71),(R u57 Z2070 57),(R Z3104 u122 122)⟩,⟨⟨Z607,Z3994,Z607,Z607⟩,Z1418,Z2337,Z3412⟩,⟨⟨(R u1 Z804 1),Z4086,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R (R Z1609 u28 28) u31 31) u64 64),Z2580,Z3598⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3825,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1027 u5 5),(R Z1821 u44 44),Z2804⟩,⟨⟨Z475,Z3935,Z475,Z475⟩,Z1200,(R (R Z2141 u44 44) u58 58),(R u125 Z3187 125)⟩,⟨⟨(R u6 Z647 6),Z4012,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u125 Z1470 125),(R u112 Z2367 112),Z3456⟩,⟨⟨Z863,(R Z4106 u100 100),Z863,Z863⟩,Z1626,(R (R Z2645 u119 119) u123 123),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4130,Z902,Z902⟩,Z1661,(R u55 Z2704 55)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3868,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1069 6),(R u6 Z1920 6),Z2901⟩,⟨⟨(R Z549 u44 44),Z3960,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1277,(R (R Z2220 u105 105) u123 123),Z3321⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z4038,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1505,(R u112 Z2480 112),Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3746,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z4158,Z957,Z957⟩,Z1715,Z2765⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3903,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1103 70),(R u71 Z1988 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z576,Z3980,Z576,Z576⟩,(R u27 Z1336 27),(R u47 Z2280 47),Z3376⟩,⟨⟨(R u112 Z772 112),Z4058,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1528,Z2511,Z3569⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3784,(R u6 Z261 6),(R u6 Z261 6)⟩,Z992,Z1760,Z2788⟩,⟨⟨Z453,Z3921,Z453,Z453⟩,Z1172,(R u57 Z2078 57),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z613,Z3998,Z613,Z613⟩,(R Z1422 u91 91),(R Z2351 u48 48),Z3425⟩,⟨⟨Z814,Z4091,Z814,Z814⟩,(R (R Z1613 u28 28) u64 64),(R (R Z2589 u113 113) u122 122),Z3603⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3831,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1035,(R (R Z1825 u44 44) u52 52),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z481,Z3942,Z481,Z481⟩,Z1210,Z2158,(R Z3210 u122 122)⟩,⟨⟨(R u6 Z653 6),Z4019,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1483,Z2372,Z3472⟩,⟨⟨Z872,(R Z4110 u100 100),Z872,Z872⟩,Z1630,Z2677,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z913 27),Z4136,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1687 u105 105) u113 113),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3876,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1076 6),(R u6 Z1925 6),(R Z2906 u119 119)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3966,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1293 u28 28) u58 58),Z2252,Z3328⟩,⟨⟨(R u71 Z714 71),Z4043,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,(R u112 (R Z2485 u111 111) 112),Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z4163,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1725,Z2770⟩,⟨⟨Z425,Z3907,Z425,Z425⟩,(R u55 (R u7 Z1120 7) 55),Z2011,Z3095⟩,⟨⟨Z580,Z3984,Z580,Z580⟩,(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59),(R Z2301 u61 61),Z3384⟩,⟨⟨(R u112 Z781 112),Z4077,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1532,Z2551,Z3575⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3791,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1001,Z1786,Z2793⟩,⟨⟨Z460,Z3927,Z460,Z460⟩,Z1181,Z2086,Z3158⟩,⟨⟨(R Z628 u69 69),Z4004,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1426 u91 91),(R u112 Z2358 112),Z3434⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4096,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1618,Z2594,Z3616⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3839,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1045,(R (R Z1876 u5 5) u39 39),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u27 Z493 27),Z3946,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2166 u105 105) u122 122),(R u112 Z3304 112)⟩,⟨⟨(R u70 Z667 70),Z4023,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,(R u47 Z2395 47),Z3488⟩,⟨⟨Z878,Z4116,Z878,Z878⟩,Z1635,Z2684,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
