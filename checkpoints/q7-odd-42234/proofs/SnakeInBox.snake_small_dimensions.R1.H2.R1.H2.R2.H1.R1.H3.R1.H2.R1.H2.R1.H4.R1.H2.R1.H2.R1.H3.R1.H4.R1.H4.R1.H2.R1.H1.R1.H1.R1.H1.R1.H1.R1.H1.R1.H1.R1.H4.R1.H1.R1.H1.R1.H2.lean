import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139100906021037) (lf 136905372803301) (lf 16107315312)) (node (lf 10403111059) (lf 14430101703) (lf 1859763) (lf 138553901154406)) (node (lf 12819095707) (lf 188022797295638) (lf 3260687) (lf 12819095707)) (node (lf 62125695672361) (lf 123710025195735) (lf 12214902838) (lf 62125695672361))) (node (node (lf 319495) (lf 12819325087) (lf 130857723248842) (lf 139649252048936)) (node (lf 7822230220957683957892) (lf 113813212455107) (lf 208915598770236) (lf 7822230220957683957892)) (node (lf 125906229502117) (lf 14564368537) (lf 3375445) (lf 125906229502117)) (node (lf 1387141674337476628) (lf 1843297) (lf 17046741118) (lf 1387141674337476628))) (node (node (lf 1286277) (lf 12819243169) (lf 139104396091565) (lf 116560715481146)) (node (lf 7969714099905612644488) (lf 13893198023) (lf 140203706269886) (lf 7969714099905612644488)) (node (lf 89464347826477860678565896) (lf 999920078253801626) (lf 3424613) (lf 89464347826477860678565896)) (node (lf 855784546461073558) (lf 1876069) (lf 15301927012) (lf 855784546461073558))) (node (node (lf 1695879) (lf 55531042021443) (lf 17114718383) (lf 139652339056726)) (node (lf 10537361557) (lf 14430134419) (lf 17248952545) (lf 10537361557)) (node (lf 12684992677) (lf 139103322218653) (lf 3187075) (lf 12684992677)) (node (lf 855787295844221098) (lf 131407277777095) (lf 12214255633) (lf 855787295844221098)))) (node (node (node (lf 1597575) (lf 16980091061) (lf 136904835899561) (lf 16912621692)) (node (lf 1220629) (lf 127008023044291) (lf 140754200363224) (lf 139654083887216)) (node (lf 14966841503) (lf 122609976533143) (lf 3522857) (lf 14966841503)) (node (lf 16174686381) (lf 140202833862871) (lf 14630821978) (lf 16174686381))) (node (node (lf 1368199) (lf 17114325175) (lf 130857051963562) (lf 119858847760436)) (node (lf 47832446984211) (lf 14698537163) (lf 140754468831452) (lf 47832446984211)) (node (lf 1368103) (lf 136904298930329) (lf 3490133) (lf 1368103)) (node (lf 103366241173652) (lf 193520556703776) (lf 11275395112) (lf 103366241173652))) (node (node (lf 1679517) (lf 140750240579760) (lf 1957999) (lf 16644522042)) (node (lf 10404369013426501156891) (lf 16040714439) (lf 141304358969569) (lf 10404369013426501156891)) (node (lf 1044931881915957384) (lf 123709890977997) (lf 3359079) (lf 1044931881915957384)) (node (lf 31339638497305) (lf 128108474425541) (lf 16107233392) (lf 31339638497305))) (node (node (lf 927837191354318982) (lf 117111747289283) (lf 1974385) (lf 131956025983066)) (node (lf 14832378013) (lf 22817710148) (lf 3219847) (lf 14832378013)) (node (lf 3288719399) (lf 8265136760400524181660) (lf 3441021) (lf 3288719399)) (node (lf 855786745484361882) (lf 1071983720075411622) (lf 14228267092) (lf 855786745484361882)))) (node (node (node (lf 303109) (lf 139100905971869) (lf 9150666052579048063144) (lf 102264782405656)) (node (lf 117108525670547) (lf 15638143173) (lf 140754200363224) (lf 117108525670547)) (node (lf 15100813465) (lf 999917878962077846) (lf 3522869) (lf 15100813465)) (node (lf 12550840499) (lf 122610245099679) (lf 15435874309) (lf 12550840499))) (node (node (lf 6198790635083801870468) (lf 105015911309471) (lf 16175177933) (lf 139650057355316)) (node (lf 100615985504407) (lf 14832738507) (lf 2089087) (lf 100615985504407)) (node (lf 56628540203047) (lf 122610379350219) (lf 3473751) (lf 56628540203047)) (node (lf 1396149973103861798) (lf 9445746397716005126304) (lf 14228185172) (lf 1396149973103861798))) (node (node (lf 385041) (lf 140750106263712) (lf 69826572574767) (lf 16644735060)) (node (lf 102815008776339) (lf 16175079633) (lf 141304224751857) (lf 102815008776339)) (node (lf 102266259734699) (lf 139103053766869) (lf 3506535) (lf 102266259734699)) (node (lf 105016045559963) (lf 1062977070778040484) (lf 16912539772) (lf 105016045559963))) (node (node (lf 663569) (lf 15369609413) (lf 132507192107241) (lf 126458870415456)) (node (lf 8117414157133615939732) (lf 121510330671253) (lf 3547567) (lf 8117414157133615939732)) (node (lf 12819243183) (lf 9298167940976408625308) (lf 3473791) (lf 12819243183)) (node (lf 11658900734477227884572) (lf 62129454243881) (lf 14630920282) (lf 11658900734477227884572)))) (node (node (node (lf 1613957) (lf 69823216672815) (lf 16040878283) (lf 138548666662936)) (node (lf 117110136316053) (lf 972891882010476680) (lf 1040475) (lf 117110136316053)) (node (lf 29140078370853) (lf 16711885015) (lf 3522871) (lf 29140078370853)) (node (lf 12550824083) (lf 140202699579551) (lf 2031749) (lf 12550824083))) (node (node (lf 9887797121271134814212) (lf 140200551833775) (lf 15906676909) (lf 126456051843126)) (node (lf 7896026205551422750854) (lf 15906480325) (lf 140203773386943) (lf 7896026205551422750854)) (node (lf 1035927981531652230) (lf 122610245066955) (lf 3490145) (lf 1035927981531652230)) (node (lf 104465887019174) (lf 1876195) (lf 14630838362) (lf 104465887019174))) (node (node (lf 1433745) (lf 15235342531) (lf 17114718439) (lf 123159664394326)) (node (lf 981871590655615122) (lf 14295916739) (lf 17249050849) (lf 981871590655615122)) (node (lf 12684992683) (lf 123709890928845) (lf 3457393) (lf 12684992683)) (node (lf 105015911276715) (lf 1612349146718330950) (lf 11274616849) (lf 105015911276715))) (node (node (lf 1712273) (lf 56630687883331) (lf 9445818464107209818288) (lf 16644866148)) (node (lf 10805829783) (lf 990909030104334484) (lf 3195149) (lf 10805829783)) (node (lf 16040452267) (lf 53332690001999) (lf 1187973) (lf 16040452267)) (node (lf 16980091067) (lf 136905372803303) (lf 15302008932) (lf 16980091067))))) (node (node (node (node (lf 1204357) (lf 139100906021021) (lf 16175145189) (lf 2031633)) (node (lf 12013723795) (lf 15503843527) (lf 1728691) (lf 139653412798566)) (node (lf 14966579355) (lf 188022327394326) (lf 3391763) (lf 14966579355)) (node (lf 11879702701) (lf 123710025195727) (lf 12483338298) (lf 11879702701))) (node (node (lf 581639) (lf 17114325179) (lf 130857723248810) (lf 100067638165556)) (node (lf 7822230220957885309060) (lf 13758980291) (lf 141304224653533) (lf 7822230220957885309060)) (node (lf 810742502202318980) (lf 136903762026649) (lf 3391829) (lf 810742502202318980)) (node (lf 1387139475112755220) (lf 193520556818512) (lf 1105937) (lf 1387139475112755220))) (node (node (lf 1417349) (lf 17248542897) (lf 139104127590605) (lf 117660227125306)) (node (lf 972861642219094152) (lf 14966972619) (lf 141304359002361) (lf 972861642219094152)) (node (lf 128104984289445) (lf 990912328639266970) (lf 3457381) (lf 128104984289445)) (node (lf 31339772813353) (lf 1603340847951945796) (lf 15435874311) (lf 31339772813353))) (node (node (lf 1433759) (lf 55531042086981) (lf 140203773452495) (lf 123159932829786)) (node (lf 12684861595) (lf 14698569923) (lf 9482770506747171700960) (lf 12684861595)) (node (lf 15906218149) (lf 139103053717709) (lf 3219847) (lf 15906218149)) (node (lf 855787295844221082) (lf 1071984270166999238) (lf 12215001142) (lf 855787295844221082)))) (node (node (node (lf 1597587) (lf 16980091053) (lf 16712081641) (lf 17046683665)) (node (lf 46732801155093) (lf 8486466157489704943750) (lf 17181909224) (lf 16913465468)) (node (lf 10805829785) (lf 999917878962176198) (lf 3391797) (lf 10805829785)) (node (lf 16174686377) (lf 140202833862863) (lf 15033475168) (lf 16174686377))) (node (node (lf 1630343) (lf 17114325167) (lf 1941613) (lf 126455917625396)) (node (lf 47832447049751) (lf 14698504387) (lf 140754468831420) (lf 47832447049751)) (node (lf 56628003282983) (lf 16711884953) (lf 3359063) (lf 56628003282983)) (node (lf 99517749035156) (lf 123710025212121) (lf 12080701492) (lf 99517749035156))) (node (node (lf 1679533) (lf 140750240579744) (lf 69826572574823) (lf 138550948364346)) (node (lf 120407194837147) (lf 16040845519) (lf 17249067257) (lf 120407194837147)) (node (lf 11745468587) (lf 139103322218715) (lf 3408231) (lf 11745468587)) (node (lf 1531963) (lf 128108474179749) (lf 2031623) (lf 1531963))) (node (node (lf 139273) (lf 125907840311491) (lf 13577312605488510992432) (lf 16644784218)) (node (lf 12684861589) (lf 22817710100) (lf 3449251) (lf 12684861589)) (node (lf 7449485359) (lf 9298167940976811344028) (lf 3473789) (lf 7449485359)) (node (lf 1548349) (lf 1908841) (lf 14362001425) (lf 1548349)))) (node (node (node (lf 1122437) (lf 9298010295745849426076) (lf 16040960203) (lf 119856968712216)) (node (lf 117110136283283) (lf 15637979273) (lf 1040509) (lf 117110136283283)) (node (lf 8264866511433774596240) (lf 14564384981) (lf 3359031) (lf 8264866511433774596240)) (node (lf 12148170899) (lf 140202699612367) (lf 15436128358) (lf 12148170899))) (node (node (lf 237585) (lf 140200551866551) (lf 16175177901) (lf 102266795671606)) (node (lf 118209782145171) (lf 15906480331) (lf 1720444884026638398) (lf 118209782145171)) (node (lf 127005875314855) (lf 122610379350171) (lf 3490135) (lf 127005875314855)) (node (lf 1396149973103861782) (lf 9445746397715736690848) (lf 14362001415) (lf 1396149973103861782))) (node (node (lf 647185) (lf 13624713411) (lf 16175194343) (lf 138552693194836)) (node (lf 120409073901723) (lf 8855446076609906966672) (lf 141304224751841) (lf 120409073901723)) (node (lf 4094042157) (lf 121510733455517) (lf 3539303) (lf 4094042157)) (node (lf 103916399648939) (lf 1044961022799544484) (lf 17046683655) (lf 103916399648939))) (node (node (lf 1187977) (lf 15369674949) (lf 141303419363561) (lf 16644833376)) (node (lf 4228112411) (lf 990910679573217476) (lf 3383707) (lf 4228112411)) (node (lf 16040468655) (lf 1826911) (lf 1089543) (lf 16040468655)) (node (lf 12685107381) (lf 62129454227497) (lf 15033171985) (lf 12685107381)))) (node (node (node (lf 1105927) (lf 11732696719070832476190) (lf 16040878251) (lf 139648178307096)) (node (lf 117110136348821) (lf 1044949476048404616) (lf 1040443) (lf 117110136348821)) (node (lf 55528894308389) (lf 14564384921) (lf 3178813) (lf 55528894308389)) (node (lf 837769598330101906) (lf 8265145767599913156766) (lf 16912449541) (lf 837769598330101906))) (node (node (lf 1286289) (lf 9371806279240076607646) (lf 16980484301) (lf 16644489270)) (node (lf 1253401) (lf 15906611405) (lf 140754603065566) (lf 1253401)) (node (lf 1384489) (lf 122610245001371) (lf 3514795) (lf 1384489)) (node (lf 104465887019158) (lf 1892579) (lf 15033171975) (lf 104465887019158))) (node (node (lf 1695889) (lf 15235375299) (lf 16040911055) (lf 126458199326806)) (node (lf 1286173) (lf 14295916691) (lf 141303956250849) (lf 1286173)) (node (lf 15906218155) (lf 139103322218709) (lf 3482023) (lf 15906218155)) (node (lf 105015911276699) (lf 1612349146718330918) (lf 11275477032) (lf 105015911276699))) (node (node (lf 1234000593027235859) (lf 56630687948871) (lf 9445818464106941382832) (lf 138553766936676)) (node (lf 12819112095) (lf 990910679573102740) (lf 3260685) (lf 12819112095)) (node (lf 12819226791) (lf 69825498701911) (lf 10201636888) (lf 12819226791)) (node (lf 103916399665325) (lf 16712016103) (lf 15435874321) (lf 103916399665325))))) (node (node (node (node (lf 1597573) (lf 12685058221) (lf 132506789388457) (lf 2031761)) (node (lf 12013756563) (lf 15503909063) (lf 15168323762) (lf 16644964464)) (node (lf 12819095703) (lf 1540282755446259734) (lf 3277083) (lf 12819095703)) (node (lf 11879702697) (lf 140202833862875) (lf 14228168788) (lf 11879702697))) (node (node (lf 1122439) (lf 12819292335) (lf 130857723052202) (lf 102266661453876)) (node (lf 1237015) (lf 14698520779) (lf 141304224522429) (lf 1237015)) (node (lf 1026915284316102788) (lf 16711950553) (lf 3424597) (lf 1026915284316102788)) (node (lf 1387141674136010772) (lf 1585320401457250336) (lf 1187975) (lf 1387141674136010772))) (node (node (lf 1679493) (lf 17248542881) (lf 139104127590573) (lf 119859250413626)) (node (lf 972865490711134344) (lf 16040714443) (lf 17249067261) (lf 972865490711134344)) (node (lf 792726454291169416) (lf 999919527894007962) (lf 3506533) (lf 792726454291169416)) (node (lf 31339772813337) (lf 1603340847951945764) (lf 15436144742) (lf 31339772813337))) (node (node (lf 1695903) (lf 14295802051) (lf 140203773452463) (lf 125358956118106)) (node (lf 14832345243) (lf 14698569875) (lf 3162371) (lf 14832345243)) (node (lf 15906349229) (lf 139103053717661) (lf 3391869) (lf 15906349229)) (node (lf 855787295844155546) (lf 1071984270166999206) (lf 12482723857) (lf 855787295844155546)))) (node (node (node (lf 106662426886276) (lf 16980091037) (lf 16175145129) (lf 17046839422)) (node (lf 46732801187861) (lf 15637995717) (lf 17181909208) (lf 17047683198)) (node (lf 10805813401) (lf 999917878962176150) (lf 3473717) (lf 10805813401)) (node (lf 8855234388183685070992) (lf 122610245099727) (lf 15301640197) (lf 8855234388183685070992))) (node (node (lf 9739988966106397196292) (lf 17114325151) (lf 68727060930661) (lf 16644472884)) (node (lf 100615582834835) (lf 981897982156300482) (lf 140754468700348) (lf 100615582834835)) (node (lf 56628540153895) (lf 1794139) (lf 3408215) (lf 56628540153895)) (node (lf 846776247694688404) (lf 141302345490653) (lf 12214919222) (lf 846776247694688404))) (node (node (lf 918828892453732484) (lf 1153025970829394080) (lf 62129856897103) (lf 139650460008506)) (node (lf 102814874558611) (lf 8781650092566125297862) (lf 17249067249) (lf 102814874558611)) (node (lf 12550774955) (lf 123709890977949) (lf 3424615) (lf 12550774955)) (node (lf 105016045559987) (lf 130307497435301) (lf 2031751) (lf 105016045559987))) (node (node (lf 270353) (lf 125908377182403) (lf 13577312605488242360368) (lf 138553095848026)) (node (lf 14832345237) (lf 186922681532436) (lf 3482023) (lf 14832345237)) (node (lf 7449468967) (lf 9298167940976811278492) (lf 3383707) (lf 7449468967)) (node (lf 68723570810925) (lf 62129454243941) (lf 14362484822) (lf 68723570810925)))) (node (node (node (lf 1220741) (lf 1564735) (lf 16040960171) (lf 126454038577176)) (node (lf 99516339658901) (lf 15638143185) (lf 1024091) (lf 99516339658901)) (node (lf 1351717) (lf 136903762043093) (lf 3408183) (lf 1351717)) (node (lf 12550856883) (lf 140202699612319) (lf 16107217008) (lf 12550856883))) (node (node (lf 368657) (lf 140200551866543) (lf 16980484325) (lf 116560447045686)) (node (lf 6715326495144419672198) (lf 14832771277) (lf 141304358887647) (lf 6715326495144419672198)) (node (lf 819750800968704134) (lf 121510733439179) (lf 3539287) (lf 819750800968704134)) (node (lf 1396146674501730326) (lf 9445746396616225063072) (lf 14362402902) (lf 1396146674501730326))) (node (node (lf 9961593105864873607174) (lf 15235326147) (lf 17114734831) (lf 139652204838996)) (node (lf 120409073868947) (lf 14430150867) (lf 17249050873) (lf 120409073868947)) (node (lf 11879686315) (lf 139103053766861) (lf 3285391) (lf 11879686315)) (node (lf 103916399648923) (lf 1062975421309026468) (lf 17046757502) (lf 103916399648923))) (node (node (lf 1319057) (lf 8412670172895966150788) (lf 132507192074417) (lf 138553498501216)) (node (lf 4228112407) (lf 990910679573217428) (lf 3178761) (lf 4228112407)) (node (lf 11745452199) (lf 53332690034775) (lf 1106053) (lf 11745452199)) (node (lf 12685107373) (lf 136904835916005) (lf 15033573472) (lf 12685107373)))) (node (node (node (lf 73735) (lf 12819325111) (lf 16040681643) (lf 119858042454056)) (node (lf 6641530511650192507012) (lf 1044953874766020744) (lf 745531) (lf 6641530511650192507012)) (node (lf 55528894341157) (lf 136904298930389) (lf 3277119) (lf 55528894341157)) (node (lf 1482805) (lf 9371954918371161129118) (lf 16912523388) (lf 1482805))) (node (node (lf 1417361) (lf 12819341473) (lf 16980484269) (lf 138550679928886)) (node (lf 119307817394327) (lf 7449731143) (lf 140754603065534) (lf 119307817394327)) (node (lf 89464347826477860678582308) (lf 999920078253867210) (lf 3375461) (lf 89464347826477860678582308)) (node (lf 100617260679318) (lf 15504007363) (lf 15033491552) (lf 100617260679318))) (node (node (lf 1302663) (lf 8338874188302428700867) (lf 16040911023) (lf 16644751446)) (node (lf 4093878293) (lf 14698602707) (lf 17249018097) (lf 4093878293)) (node (lf 11879686309) (lf 123709890928797) (lf 3506545) (lf 11879686309)) (node (lf 105015911211163) (lf 1612345848116068390) (lf 12080021521) (lf 105015911211163))) (node (node (lf 10134659219) (lf 14430036163) (lf 9445818463007429755056) (lf 139653278580836)) (node (lf 14966595743) (lf 1761367) (lf 3162383) (lf 14966595743)) (node (lf 16040452263) (lf 53332690001951) (lf 11275378728) (lf 16040452263)) (node (lf 103916399665309) (lf 136904835915945) (lf 15436226662) (lf 103916399665309))))) (node (node (node (node (lf 1204359) (lf 12685058205) (lf 16712016101) (lf 16912449553)) (node (lf 7748434236364146507923) (lf 127007486173379) (lf 141303956185305) (lf 138554572243056)) (node (lf 14966579351) (lf 122610110881991) (lf 3424553) (lf 14966579351)) (node (lf 11879686313) (lf 123710025195679) (lf 14362386518) (lf 11879686313))) (node (node (lf 1237127) (lf 12819292319) (lf 129757540335786) (lf 117659824472116)) (node (lf 47832447000599) (lf 120410416439491) (lf 139104127525053) (lf 47832447000599)) (node (lf 1026919682362613892) (lf 15101272217) (lf 3473749) (lf 1026919682362613892)) (node (lf 103366241173668) (lf 1585320401457250336) (lf 10201653272) (lf 103366241173668))) (node (node (lf 1417373) (lf 104466222547104) (lf 9298240007367613317292) (lf 123157785346106)) (node (lf 972865490711117960) (lf 14966972615) (lf 141304358969585) (lf 972865490711117960)) (node (lf 1044928033423917192) (lf 123709890978005) (lf 3539301) (lf 1044928033423917192)) (node (lf 31339772715033) (lf 1603338648727093284) (lf 16107044871) (lf 31339772715033))) (node (node (lf 1695919) (lf 15369543875) (lf 9372026984762097385646) (lf 126458467762266)) (node (lf 10805813397) (lf 1744981) (lf 3195139) (lf 10805813397)) (node (lf 8707709976289488486564) (lf 9298167940976811344076) (lf 3416479) (lf 8707709976289488486564)) (node (lf 846779546229620890) (lf 1044962122311188646) (lf 12483436602) (lf 846779546229620890)))) (node (node (node (lf 73733) (lf 139100905971885) (lf 16712016041) (lf 100065759117336)) (node (lf 99516339626131) (lf 15638077637) (lf 16712007896) (lf 139654889193596)) (node (lf 15100813469) (lf 972895731106496662) (lf 3506485) (lf 15100813469)) (node (lf 12282405043) (lf 140202699612375) (lf 15301910628) (lf 12282405043))) (node (node (lf 11342651529) (lf 105015911309487) (lf 16980517101) (lf 138550545711156)) (node (lf 118207768879251) (lf 13758980293) (lf 139104060407996) (lf 118207768879251)) (node (lf 56628540137507) (lf 122610379350227) (lf 3424599) (lf 56628540137507)) (node (lf 103366241058964) (lf 9445746397716005191840) (lf 12483354682) (lf 103366241058964))) (node (node (lf 253969) (lf 140750240481440) (lf 62129856897071) (lf 119860995244116)) (node (lf 120409073885339) (lf 62128917192781) (lf 17249067233) (lf 120409073885339)) (node (lf 12550791339) (lf 121510733455565) (lf 3457383) (lf 12550791339)) (node (lf 105016045559979) (lf 1062977070778040516) (lf 16912449543) (lf 105016045559979))) (node (node (lf 401425) (lf 14295867589) (lf 13577312604388730732592) (lf 139652607492186)) (node (lf 14832607389) (lf 121510599237829) (lf 3514795) (lf 14832607389)) (node (lf 11879702699) (lf 9298154428528259072156) (lf 3441023) (lf 11879702699)) (node (lf 68723570810909) (lf 57731273498665) (lf 14630469649) (lf 68723570810909)))) (node (node (node (lf 1351813) (lf 69823216705591) (lf 15906463915) (lf 16644243480)) (node (lf 117108525703317) (lf 1044953874766020804) (lf 1024059) (lf 117108525703317)) (node (lf 55528894275619) (lf 136904298930391) (lf 3506487) (lf 55528894275619)) (node (lf 12282388627) (lf 140202699579599) (lf 2031621) (lf 12282388627))) (node (node (lf 630801) (lf 140200551866527) (lf 15906676941) (lf 119858981978166)) (node (lf 7895918115861830975622) (lf 14832738501) (lf 141304358756543) (lf 7895918115861830975622)) (node (lf 1035923583082487942) (lf 121510733373595) (lf 3473761) (lf 1035923583082487942)) (node (lf 105015642742935) (lf 15504023779) (lf 14630469639) (lf 105015642742935))) (node (node (lf 1302673) (lf 13624729795) (lf 132507192058063) (lf 119861129461846)) (node (lf 837756402579759250) (lf 14698586323) (lf 17249050865) (lf 837756402579759250)) (node (lf 11611234469) (lf 139103053766813) (lf 3441009) (lf 11611234469)) (node (lf 103916399583387) (lf 1892455) (lf 10201735192) (lf 103916399583387))) (node (node (lf 1450129) (lf 1630279) (lf 141303419347177) (lf 139653010145376)) (node (lf 10805829787) (lf 972894631594852500) (lf 3178765) (lf 10805829787)) (node (lf 12819226795) (lf 69825498701915) (lf 1089553) (lf 12819226795)) (node (lf 12685107357) (lf 15638257893) (lf 15301640209) (lf 12685107357)))) (node (node (node (lf 188423) (lf 12819325103) (lf 15235375275) (lf 138549740404776)) (node (lf 7822122132367603810436) (lf 1044953874766004360) (lf 2072701) (lf 7822122132367603810436)) (node (lf 99517413531813) (lf 16711885013) (lf 3547567) (lf 99517413531813)) (node (lf 1387141674337476644) (lf 9371954918370892693662) (lf 17046683653) (lf 1387141674337476644))) (node (node (lf 1679505) (lf 17248542909) (lf 139104396091597) (lf 139650191573046)) (node (lf 720660063086346376) (lf 14966989007) (lf 140754602934462) (lf 720660063086346376)) (node (lf 89464347790445215167578120) (lf 999920078253867162) (lf 3391845) (lf 89464347790445215167578120)) (node (lf 104465886920854) (lf 1859779) (lf 15301640199) (lf 104465886920854))) (node (node (lf 1433735) (lf 1613893) (lf 17114718415) (lf 138552827412566)) (node (lf 10805813403) (lf 14430134467) (lf 17249018081) (lf 10805813403)) (node (lf 15906250925) (lf 139103322218701) (lf 3449251) (lf 15906250925)) (node (lf 102816351084699) (lf 1612349146650951718) (lf 12080783412) (lf 102816351084699))) (node (node (lf 10403094675) (lf 15503777987) (lf 1859795) (lf 16644882534)) (node (lf 10671579287) (lf 188022797295686) (lf 3211535) (lf 10671579287)) (node (lf 16040583343) (lf 69825364451415) (lf 12080685108) (lf 16040583343)) (node (lf 139100906021045) (lf 15638257833) (lf 16107044881) (lf 139100906021045))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x76c12340af8eda1814304878304b617b416e830d0af2169423480af0d3111a616e830d00ae169405a874905ba0c34040878a81071db43c2860504b617b416e830d0f06015c2d28469016a020c04085130c1a1e2e242834508321e2626584ba8f0f1374246478584b6181403c8075007600fc3b983708f071824302851f8e761d2228cc51f0a3114a6242842108460aac294441f883e07a23c0c0570076021604280d68da715e42d286d28eff0b74242477d832a12123bdc4cf07651de604081e28edb1db430246998d32121217fc2ff07b21dde2a785308ee301e403985a500b60a7414f826505151db63b6848d09aa1db412d807900ea00ec01f87708eeb063c242477389be0eca3b8c36d0766137c30246c9880e01e403986c88daf156c2ac452989fe05420d0c5290dae06823b6c76d064a18123b7c1c5014e022c17581b30d2e14823b6c03b007e0da418f86048e63131439845398a7614e23b5c48108fe096c2d285790d320ee406a85f9068a10b420f84a103d6079a3b3c48509fe076c3704765899618122a6c48305561a6c0ef834488d301d403983230a99096e23486050996096c18f848c8e77132c03b80750e751d8616b848488f701e403b847a88f310ac22a847888f7115423d474989261832392c46708411bfe0c881e28a9b026406344698c1a11a4289c4930c1111a612d805b00ae0d441ad839c8757022412f82f68713046c1e2436f8e4a144a12dc03f0076096c1b78389071e0da21b7c36f07561804234840b0c0913ae03b80750966085424d874888fb106c0f44469885e01e403b84d708f90eae12d836f075600fc01d836905ba0cc419987610bc61814306846906e601e4039805b00b200fc2bc83190ebe17f4233844b0ece17e41f6876504ea0a6413b830907b21534275856f0966126c10a86ff0bcd1d9602c803d077e1d942144769877617f23b3c059007a10d41dc84270ecb12140ca81508ec31814306849b0bce17a43af85fd08961d823b1c42b07851d863af85fd063201e4039876305320a7412f874d0ec20ba23b1c5a50af209dc184827d09fe121434c83b9010e17e404483ed05d60f643b0c6bf0a411d7e03c8073050a0fec18c829c8e9b0fac20785db075b04b41ed43ab87560eb43a6475d8ade157c2a6475b80f201dc217847c8e7b0eec21046c380ee01d4361436f84b600fc01d837107020dba12dc05b00ae096c39e839e84b700fc01d825b06e20e141b747598a6614ec28b425b898a01dc03a824f04a212e411184a704b51d5e03c807300b6169401f8579051609d414d473d8756181402d8057007e00ec24683ad073e130c1b8450f83461cf428747238e460baa3aac27705311d4e261848c8ea3116425e474f814e0c023a6c48d0c0913ce29080a709e614ac180425b8952016401e815100b600fc21284230662096c156413380ee01cc099474b869612b23a4c24d03f2179a3a3c19300191d160f581a689d313a402a44f789ee00e23a1c22304991d0619585d70e7f022c17542ed85da0f0a39ec4ef05d51cee114824e8def0b7437b473984a60abc13a473785ae0cfa041c083016904ce09981488db7083436d47358d660ab2399c2b704e9110e3998443088a1cd221fc733088210fc39ac69f009a08342564733895212ac105869f86ae1a7a398c229097d1cbe22983e28e5b0444062472b82c20132394c32b091d1c9e195848c8d6b115435a47258ada14f2297c55f0a5d1c8e27282fe8a3b15b429545018a02155428e47218772121238fc19103e6069a38ec48108451c6e06a83448e33101c247471783fe12ba38ac0d503d1142610484ac89e313c428445078abe141a389c31909191c2e21f870a8ad315a4292471188960fb41ed470f843a1bfa386c1950466078a28dc17b00d107c628d81f08a17159c285453f8ace14fa385c44100991c2620584888e0f0c7c2474705885a0fb41e2470388aa12f2380c4df0df51bfe0ca81ba8dfb0c7424646fb864a123237cc45f09751bde1c686f585520d12379c27d061d1bc626586ef87fa122a376c5670ac91bae265848a8dd30c6424446e78446139a372c40f091d1b8e0c781ba8dc30aac1a246df89aa1b76207848a8a2313c428846db8416013236ac40f0da913be27785288db3135424642ed85da150e2a1855b0a4d1b5e29d850e8a47159c29146d58632123a286c4ed0a191b4e0cb800c8da3135424546cf88a60f92366c4c509511b2e14283128d9309cc14f46c7886a12aa362c4dd09150c4e16a8313061d1b0e10482508d83063c0de46bf8ada152235ec2b700991aee077836d05620aec21346b385621aca35bc2c90d6d1ae622984288d6f05fc03446b5898e12ea359c2b309511ac624181d5067d04be05580a9025d153e2ad854e8d5f035419f44ed89da150a356c12d03611aae053808b06020bac272c4e50a551aa615d84208d4f131425646a5898a12aa351c415096a12aa272c4f30a410006000811d09c91a8617282e300191a7e1aa804c8d3b080c34a44ff8332003227cc42308520594159804c89d313fc01c84e909f11a6e1df82ab084d1a661df800c89cb00e4272856109ed1a5e2b685128d2b10f421d804c8ac70aa41c9833c89cf06440f981e282630a9c12e412f825e04c4000805509ce158c27f456989d615a2349c25504a61082348c09905ed) (q (ReplayFast.packedGroup 6 0x48e1e983cf02c6048a39ac4350e6a146c2544735888a0ee4255816102b20f54211842704da0b1439a479f877210d425484ab079e0adc3cec0ef06d11e6e203848a876f0edc1fa83e28f330c8c24643a780e201b41d347978cb20d941b187958d2a1e4e36d84aa8f23002429945f18be2002400385028f1f126c24e866e8cb312a4256820d0d29143e045850e86ef1e3c1bb866306fe19621bbc37706f6195a3c7c6770cc20dd4337478d8296109214ec2bf058e0a723c5c0fd02251e2603382c30852056c0a847818056009c18747798206035a3b9c2cb08ce1dc6031839e8357005c00a81aa8edf018402e839e88ef11cc23b84208edb125c3b5c4930c991d9e16c83bf09091d6e08380b68eb30c043aac75903691b4e08380b8877b0ef41f146b9824a06ba2eac0030335174624b86488b9b0efc00645c985ee03b417940b3816606ea2e2c495092e19122e0c25304d216ba2dec19b004e00a40df45b98092035a2dac017002a06ba2d8c02b00520fa22d7c42102b6111a2d6c1ab0352058409245ab863e16a61fd848e8b4f0aac12e4595863e1c620adc42102b610a22acc15702450e961d2855908dd08ce1f78232801b165400645a58b0e16d22d1c5850b6116762c085ac8b1f16742dc45898b1616ba2bcc5990b5515de2d085a88aeb15fc2d345738af616922b3c5930b4515562c785668a7715f42aa45338b0614ea281c5890a6501a62bc806889f715e428140318aee13ea012c0130049006e2b9801a803b004c018400f80d6007400740698aea01a2004c00900d1001e0038068801b172400645b58b6a00322d8c5b1001916b62d6800c8b73174400645af8b7a00322d5c5cd001916a62ea800c8b4f16ac00645a58b4e00322d1c5c50019159e2e0800c8aab16a4006453b8b5e0032299c5b90019140e2d2800c89f7168c006405f80be003202ec05d001900ae015800c805300a40064025804a003200dc01b00190186030800c804f009c00640398aaa00e203dc56700f5135e29d853280f7140c03d403989f600e210dc44b043504be00f812e887f135c21f438987de0e22016c3bb0d71003e007802c8d87135436943fd89aa1b0a099c3fd02651cce00c873285a701e4169409d802a027204fc015013d028600a80a0831b01dc0c64031804a00c2089c07502251ade01586b6816b009c05a40b7804e02da09ac029026902e601380b8814700540514139805204e209bc029026d09d600c8274824b005c0924127802e049a091c01702451ce600c87388ea70aa419e474d83f21d2a3a3c2a90776116c21042cd85520b32394c2dd06151c7620b834281bf037c12544338206078a218c43108660132384c6950955096e0a681e080ab096c02a455b87760fa22acc5590ab614da18bc31709191ba638e81e08da707e425545498ca2152436e4491881e0cac24846c9881e1ca235ac02f017d1a8622c83e48adb00bc19580c48a03055c0f0444d88b2130210dc44d089e0154280821a8acb103c374456183321de22a4c5490ca1157e24986528a93135426585438ca6124c32a452985ae0d4425687370a4b0cf40b280e30d66013228fc28307cd146e1b2836300990d7e1af8361009914360d581a701d6027a27fc0290a3513f600a801905ed13ae18c870885fb0ad42544233823608cc1c4428b8b9a01a212dc56109f908ce286819e815f005400c82f8810700ec302403d8466070201dc28b0c0200f42fe80af0bf20fb412d80830eda00ec1a8834b0bea01642bc805b007e1d4c306846706f6112c17f854304ea1a4c251848c815f096c041803d05fa01e403985a500b602ba12dc0830eda00ec1a885e904b613ac26184bf042a1b0c39d85df0bc61dbc19585d689d700ec26a803d0bfa0a2c300860d08961db401d834b0bea020c1bd83510bd21b0c27585df0ade157c292874087b3130c25d428b80761344205875a807700ec300825b0c121ad43a4403b807a17f412d803b089613fc145403b810600f42fe8609007614a417e86a10d921dc42fc842d07b2150c12f83c30a7a15b42a4874d0a3e178a295c73b0c190f66304803d0bfa020c01d852905fa1a841ec84930a9618342b385650eca14aa350c3eb0ee1150e03c80730ea914ae304876d00760b5c12d85790b4a124c24b860d0bce12fc3b587668a530c7c01d44ff8996183201dc25b00f201d401d803f0a860dc214fc73b0bc50a2e224844b09761832057c407053e0a74133828a807b1db401e85790b4a1a8201ec76d015e0d4401e83fb0776020c12d848509fe0aac1a287810a9a128c24544ff8bd215e401f82750da6178c27f85df00f201cc14f829b06561d0413b85d70a42029c2b6852b060513fe2bc85a50e8d02be3b983fb007600fc3838370807b0fec1dd876d00b200f42bc85a50f12182421a83cf0a52116430682670936179c27f80ae8a530eec35085288f131dcc01d803f093e1b241b8478388b21e22364c31f0d911dce12d807900ea150e19287728a83157c292451383be1212234c5430785084e2af8540815f1a8424240838bda181418c86050db2020c30285ed007600fc18a831706e1020e3c18605007a00ec04180af08d2084c28986990c191e1626584be8d33132c246451380ee01d402c8057096208ec12344698eda096c2f682dd061601dc03a85790b4a13fc12b834503aa) (ReplayFast.packedGroup 6 0x6a40c8823a8087000c02140af86f60e8a000c26304c20002034c12b02d60f6a021c4d90415004e26f86fc800b0eec22e85b48007001400180430b4201a42bc8013015e08a40dc84cb0dd60fec09b817d097901a605780130086168411481bb0006166426584910aca08e2021c493000a000c2c780430da215e2021c069000600140098599081e1354246831906561e3c120853300861c3a034c013015e08a43988069020e06ea034c013015e08a439884c5037212f40be80688087004c0218003016e06dc03180f9026e093c1fc818c8483004c0578003037206f411380b684731d6c25f41ab86ea0c02034c2cb00d105ee2668702828f0cf4085c2cb0841030622f8393098102fe2608473097d01060bd813680330c2414c4017829e08d40f44015829e07a2009c581000a000c00b80410b4202fc2cc871f0aea00642c781f909aa0054060874b0026140c2b9810b062e1692085c73f06fe13ca00ac0bf0006001400c858f0b32135402085a10b0212342c58003000a051c0018005002e1c7c2ba81ab000a000c08585a3002a1264281410b86f61aaa009c32900250066020810a802b006400a835103670b5c17c41ab865615ea0a3c3190b49030600280030b460c7417d4013802a004c3e240bf808208e42d04041800a000c020858f0182088c05f40c1800600140a38579008b132c25e4041828e131425e81ab0006051c28b86d30b0201042cc800509ae15d40e2857b018213142bf857d0dde004c00b822b027209040a240418b02051c0d5851700061b4c00285790a2e161c26283730082011425e8215045608b40348393071606cc2bd879901820da411e84ac8a2f131428b41ab828e1f4425d41478b021e1400280030af208b40028003099612fc1b98399020e03f42c380c10ae61d3c29a8519014e004c0028003002e06ac2ba81c5036a04a42c9857d081e051a2c9c12d0b25030600a8013018106ae05781aa8fa3001400184cb0af11e1623087848f9f07e40f0457f815e070c0d5857e8f17074c0a840af800a000c05785788e4f105c0f245b5829e108a2c2c109020607922c1c22b097905ce2658712815f000c00281730b1e135438980ae8a2f12f41cc8397045601a20b9c0af063205cc246448989be11c61928488833b0f8c1f3845d026902be3808005000611c42c786d90b0e02bc2d08003000a11c42c7831f033913f61fd86d0833b162c00280030b0a1c9c1958573033a08e624d8582833b00140018191032a15d4355858081830cac06040af833a02bc001800508e2163c27e84c3091a0c7c020804506d20e4c1ca833300d208d425e81f902f207920cec003000a11c42c780af09fa120c020804504720e540ce4239800a000c238858f09fa130c11c84bd059616d211cc003000a11c42c784fd02121e2c03482390a2d1e2e25c84810f1106760ce83688f0b117c034472786e60dec2d084fd898612fc11182290a2d11c605784830082011424f8371033b0c7c27e40b184461e12057c005000602c42c780af032a02fa057c003000a02c42c780af02e7132c085c4930b4102be00180050162163c057857f032202fe24b8582815f162c24180af0b0a000c0b985810b0e06740cd81cd021602fc2d0410b86f611c205fc581090602bc2c28587002a004c00184bf097a0dcc36982cb0d5615ec05f810b0b6b118403441738b02161c00a8013000a000c2da857503361c9c2d08223097e12f41b986d305961aac2bd80bf0492042c0b980688e4f161c1bd858108e31aac39340b1816213543e740b1832a160c058849b0b4102f616183428163130c25487d10e6208a4245848d097a11c4165878b0fa602c405e806902e6093a3e9c015002606fc05f817d021601a23c5c0430082000c3ad878b037e093c207817d03191f4626187cf895a000c10481f90335175623084bc8a2f175426bc2090b6906ce05381b30a2e135c3a7459388b2164a3e6c439086e01323e5c09903511f26181877707b91cae107821100991af625584a9041e084435e4529895612a41e880ef0e550ae62948351095a12a41008203057201322c4c1e302b207a210dc3ed071204b429e86bf0d2e0f6c0da81b101ea086a08bc5f5000e1622000c11700011cbe1dd872e8803137420047c78012009a3e2c111018d1f0e26f879888db0b5c1a382f486c3137c246420b8cb20d84105435b80e201bc236416d82da046c2fb42fb802a00642c2835b05f5082e32c870904160d7a3e0c34b07020eba3dfc33f0f5e0be23c7c1cb0eda126c3c7868f09aa126c346471986561c623dec2af06851eee20383d08b530cac2d447b18f620cf23dcc3d50ab2109a3dbc0090af11ed6172819709091ece13285788f63040c1a147af81c201fc04e47ad81c20be23d5c435095d1ea62ef8007001215d23d3c40b09151006200848a8f1f1e3c0e5876c888b12b425584450d3d1e961bd83008f1f1e3c3d1c49b0d1d1e3e3c7849b0f4517ee19585fa8343068417547a38c1a16843bc416d80d601bc0a0416b82d605b409e47278e4e15ea3cac009000e00a2292c4ad0952149419f47798cb20d541ab87948a530d4425684a902ca0b5c05785290f4603ac02686b3068601fc3bc47a385ae0d443d0c31f05e917ee20384888a1705e40a8436586ca1a521e9c5fb0b8613a21d5c11b0a7e142c1e383ab0345))) (q (ReplayFast.packedGroup 6 0xec00340098076002218bc03b087d0c2601d835e85f700ec21842bd80760d9214dc03b06510a5e01d8316851700ec184426180761ada026c03b0099090601d82fa83f700ec13041f1807609020dac03b06a60d3c02641a380761eda0cfc03b07260e541454153807607ea09ec16502c606ba00ec03b07f60a6c14b832b003903d601d80090a750376084843280d3070c09683ef02360f1c29e85470d7e1a5c278851107b60f740d881b500d204f40cf81a3057a03d40a980dd00aa07c20bec48107ce0ef40be813486b300ec1ac835d00991a76259875d07b51a5630082e505c618362c78609892615da300c6010d1e181624a866e8c03124c24c866c8bfb1a1c24986888bd306442f4458388c2160a285c4270a1610822fcc03b000e1e422fac42502ee05422f6c6dd0d7115f601d835506ae15f429a45e9807607fc29a84ad01da06a22e0c03b09aa145a160c6990c62123426a85c0855b0b0412b82ac8bcf06642ba40b7801602da232c4650981156e07f855a8bc70d142efc1dd084d176e0bf81770845175e06781e68b83124c31745bd82220eca2d8c22d04561ea22d0c105010d164620e83448af70fec1f2456b808e0dc22adc08101ad13fe01d84bf09fe12ea2a2c03b000e15ea295c739068a0cf407282b706e1143e1cb86f88a1b00ec00480070b1d13fe08286b689df046c287436b82fa07f601d850c832f0efc0fe40b3832e02ca1b3c03b01c20132150c36700920daa008c4b10f1d0006008800083fb0a840fe43c184aa0f021e9c59107a5131e165878888f311642ad430382ea0542142c03b000e00242b342338076001c0048442843700ec27f42178d1e1e9432f408383f212b201dc03b0bf2181420380830da21822108c217036104ce2ac84228107181401d85f9080e122c265874880eb0c8c247405b8332121202cc4cb0f3100ee03a860d0c0a1a6401d85d70656181201dc05903d6084401d860900ea183424b85a080b3084401d860900b204cc276856b0941016603a860d085a11e43004057885a086a01dc60500ea18341088083095212b414281eb085600ec2fe805900ae016c10487a904660c0a23dc223097904ce099860100ea183430284c7081601d423d860c826704cc108c0750eca1832099c605007617f40998609085a016402b805b09de00ec2fe81330c120fb410881150e3e125c2f3413380ea18340418605098612a4099842b007617f402c805700b613be3d4838906071b742ed428580b2015c02d873b0412178c0e287a882670824353403b8c0a01d4306845907f600ec1f18133050a01d4295428587f600ec1f28059026904ce03a860d0ebe17b418181330bc613bc0538755050911462658750860704a42288604850b09dc14283030bd913be0e385db0de21812228c03b00ea18341fd86a0813b07e4257407580ea181203bc00b013901d625884930c12135403b807504a207e43c785e687fb13543d343c184da170214fc467084504de09b81be84b30b8c242407985ca1aba039c2ab067900ee01d8604807f03540f3403b88a216f418f83bb007618041e085bd00f201cc01f86590632102c12c403b80760fb43b4403b8a8a0eec1fe8609085a124c30685ed078216f403c8073007e0c7c32c803b04b31d5c12c829a807716f419285f50656175c2fe803b08fe016402b805b090e103c2ed85b1053e0dcc1ba84bb0be2106419e429f8a5a1d3c14f43fd89de0ff42ef4545863216f2277c5bd07760c6427783bf0bfa0f042de803b063e1d5c20784870bb60e24215842d09521822277c5bd0a8a13bc18f87410bd116f624684cb0c1a124c2de45b1890214fc37683c50712128408a85b08cb3095413a45bd89aa18222dac0d5068516c63a285de88f301e403b84788b43179c03b80750e8511461dc85f88433086422884b28b33031c062807d017109ae04c82f483fb10dc1358421059209720ddc20d04c101060de8041037507ee0fd81fd0099164e0cc859c8b1708d423084c0862b07dc06780f085ab0b5418a82f28b0f0aec077804c8b0306443e5457f840212aa1bfc4ad0952080c1bf44e18bc6001c004859c85a30b4427083b4817b0b5c05e8736859f175c00480070ae502be16780ae8007000c35e42b980060ae22bec0030e5515ee00187c68acb000c3e6453580061c22294c0030f2d149600185288a37000c29244458006111228bc0030ef11436001879489f7000c32c44f980061cd202fc00300bd13ce001876e80bb000c02e40278006009a030c00300c100a6001802889af000c3c0402b800600aa221c0030b6110fe001851a86bf000c1af4431800610c21d1c0030a190dfe001870a86cb000c221432980061b6a18bc003087d0c26001869e809b000c02642fb800613e2130c0030d290906001869c847303bc07281e48437070c10d420b84160c7c2bc420b800608e427d86950906090417a80eb041612b2120c003047213ec1b242398af208e427d8363000613543c94239895208e4257423f855e0ab211dc1590f1508e60018209047e07e42de4211885a0f1207cc0f9041713542bc41b7841203a425640f9841203e4255416b81d2044a07cc579000613ec34a8211087a03e426184ad0d3e03b428181a9032204ae24e853281f3000c27d86950006084402e8029004e017c2bc86c109aa12b407480ed0496) (q (ReplayFast.packedGroup 6 0x38e172805c81bf038c06f43a7874e17ca118c3930d7901261ff84b502d601243d882a50d7d012602480430969012625a816b04620ed4148828d009209bc35f440d80fa009a024c16b0e720cf43668048876b12d40b580130e8e0ed43a18291051a103422a839e82a310840bc842680931ccc13a87390092012c1a187b10ab60c3c3b9839f084a019c0a844c788c21e3225ac649092e1a2a22ac44d07761d1c3a88395096a11e42118175046510361dd874706161b2c1c885450b4a108c1f4814b06050ed61dd83b487ff11fc16b83b584ea1ce439a423184621be21a3c30f00fa135a0e6c33d039a0d0a118c4550026133425e41cd8206042a0b5c3510e6502161a38732802702140e6816b002607461e483cb0f75004e00982b702d6102c04281cb04be09d416b8351036a103c1fd814d04460c4c24081d105520cdc0f3815304e608c411782938bae0b82139c6b9092618220e8c42502fe1c2c165871b00c105ae042816b039b095412982e3084e176c34981dd068a04241da4189829a109a0b5c01303a20d1c0e683510312103427181b505e20a44042829307fe088410e81f5030e09cc0a683130902079c12880b9018605aa139c1b503ea0b5c0a68313090200fc26b418983a209cc0428221043e062420887470bbd11d6242819909ad066e1e484848313004c0e8808503120f2c1e481b505ae066a0c4c01303a206d41788085056e07d40c48475032206b40ab81e7097303542bc4475829a1c220cdc14d090a108c23a819a859b0e4c22f82cc86cb0e3c39441ad832206b20e8c013010a1ccc1e483f7080607340e843138bb6053421184270552119a0e8c73303a20b9419a85db0842018423341d18bb604040e882a90bc507462ed81d083b30a2c1008364839b088c042419b83b207340b340858626101c0424101866210841658466810b1be418983c90796004c08087bb0109040619884b90841021618983cb0792004c15b810103360d341a38291051e02140d7c2e50af102160d78229045a176c04241af898e08140d3c1a7035e064c04f419b862609cc3984085890a066c04286f58dea001a080c2e302011cc618983c90bb6004c39882e5066a108422f822d03451cc62ed82b7045a158c1b880e5068a0aa4246410180160aac08042bd89aa0af237ec34d00991af602f848c8b7b063c35e4563898a0af2263c4cf0b790ed616580088627004c18983310e62042426383510db60d4408483930769131e15b87330cb2131c004431380260c4c1a885630db51bb60c785ac8ac7004c1898351051e0a34116822b0ac6117c1da45df800e15e22b1c2cd076b143424b85f886271ce4399800b05c604061a280e50202035a0e8c467076a108a009c1d10792176c009831302121cac20382670af10c4e18981d0876b076439041ad82a606b20e8c013076a0b5c2b184af0402080c0e887bd0099158e2b183b50dfa004c2ef86ed0e56099430646ed843e004a304c6b70d11177e1da86fd002601cc03c873700be01840e884af0a1a18242b1c22300250ed600987390dda16d41da85630bbe12e4165800900c215e4385c40b07f6119a2efc421084a11fc0ee83428ac705fc349805e876b0cf41a0847f0bbd004e00983c90bb60ed42638407096f0424246c00703450ed600983138792176c0398407047a15e41728753000d08f6080805d05ca0cfa009c23d076a1bf416b87430026001c18980bc802708f41da86fd091a0b5c14882650e1601842798013034512361da86fd047a0b5c2b18009000e1d0c25b8291091a15e23a1c2d7067e0c4e085829105e908f61da86fd05ae019c0bf817702e21cc434982a500be0a44146828f05ea042c049807d01221cdc189804d04560e7c3a1840f024e059c26f823c8e871afc3a0c68d0e77124c34543b58e721bb439883b50b720cf426382cb0cb2012c2fa43b58e720ed4004834304ea11fc39ac04b0a151cc60bf878d0be91cae00382c30b6b0b942da470b871a002400384d68e13049c0b3470787260cf42dcc2e305ca01821dac009000e16e413a423d847a0ed2085c07f02151c0e17182e500bd1bf608481010e6d1be63c786488de31db424d864a8ddb042408083408db71db4360c78f0c95042e07080d681cf0b0c08540a18186031407380a08d7f0a6c25746bd840a069a35cc67b0b9e181c340861f0c7a01a431746718d1e197c1bd86748cb719c41bd865a8d6f182c2e986210cfa1a0c31880570c7d1abe32e837b0ce51a9e101804c8baf124c286424f82a6175a05cc0ff010202e2039c2e300e506160c28225049d1a86144802a8d3f0dac1f34697843a078a170c007001215da16fc2e105be15da2d2c45d08b615121d1c009000e1692023c3a3013e011c092415d82ba0632217c4d504920aec0af804d047205bc217818c840f0924125818701d20132102c207040a01322c0c581067d161e16b87370b030cf406782a50099159617182e50acd13ae26e84ea8a7b080412d4535881e1c1a294c4d50861149626284308a3707dc0fa804c8a2f080c27dc201009913e60f98580837707ec257403b807606ea222c03b0b0d0dfe01d837e808700ec02140038076000a15cc03b057110fe01d8564886700ec29a4431807614a21e3c03b0a490ef601d851a86cb00ec222435f8076145a1aec03b09f50ca601d84f8800f) (ReplayFast.packedGroup 6 0x341fd800d00ce004c226801a80630b8c00480d30689006e37c804500620d4414582b7003602c2018c067008a0adc00980310092002c1718253068a039406b804d01ee055434d4031808a004c04281b5017e094c19b8589090200c205fc085001a01140da83bb0311021600d8045056e02fa018c14d0109006e1fb800d801a006c02282b704ea03d414580310d3605643524031801a006c39c8045056e09d4171806701ea0d141ab800b0cb200c406b80650bbe003400d8739008a0adc13a80f50516196434d8159034900c6006801b0e72011415b80f500620a2a07ac00d0036011415b827505c6002c148828f0e72019c2958345069a059c07a80d701ee1dea0b3c045056e003400d827505c6019c295834d0e720d140058291051e196407a80d700ca03dc1d984770bbd03d602282b7001a006c05fc27505c6019c295834d009a02c639c80318cb2062200dc01b04ce06fa00dc4070036158c00d83c9001a019c02282b700260a341478267059a00c41b880cf01de08e40f184c109061642018c58b069a01340c483370b120664018401b880e019c02282b70026006c02680cf01de08e40f1848303320d1415582a9029e00c602e81a28037100c1e480450026099c0cd400d835a003413283fe801b07440338045056e074c14681ad002602fc1a881b505e20b5c12f80b1051e0994207800d066e034c06a81cb0b160b340eb816701ea143414287a90b9a155400d803100ae1672006c1cb0b12179c0ca81990b261ae42aa800d0ace006c01882d0835b019c022823106a60b5c0d680490016094c12a834501ae01942ef41ad808a08c400981b50382053434d40b1835a06440ab80b08463102c0e8c045056e004c1328049036a074424084b90b11074e02282b700260f24136804903a306d40a68189066e01a20e0c351036a066c240858901aa18320cdc189029a0cdc154858903a607920b7c02b004e0c42042c1b5084e0cdc365858880cf05bc0228331056e066c033838f071a021420383fb0cb2177a042c067071e0e040228333065e004c17781b504ca01242c4819904b501a628d81e480cf019c1ca8393008a0cc415b8085038219640348274838307440b7408580ce01140da83950726004c1998331010a0ffc2638008810b1624240818880cf066c0b78045056e07040428067046219641fd81008463021402281b504ca01141998013046102160e080450662021412a815102d507060cd816f008a0cc41e483f50382138a118c0490b12066427941c182de0fd41e4819b008a0cc42f1419b881605be0b78255008a0cc4009869b01ce054400480fd0336142c0aac15902aa091a0d2c4770955066e1ca814d05161d020b7c045002601243658333065e07a40cd814d036a1cca0b5c383070e00220a3c19103e6026e0f0816f04910116022825504a6026a087c4af04d213ea058c15303c1026e17187b1028e01a60a88008808b01a40248013008a026c03c833d0aca1ac430684190981026e022810f00d2012404d8203040212a402684c3090e134c15785b504b5026e024816b008a07ac08780690136097c1f580b10bae00342ba858f080e11a42aa842d0786151c2888291081e0bd429d808902360692058c0490462004c024810f00d20b0c0bd83fb03a61212022c10f00d2012400984af008a01e42c0805f00c2053437480b10e1501160b580130092043c034809b038211542eb8567001a15d42c7840706760d0c0eb848103c2106c022433b8aaa00c400d81cb0676078c386840f0b260b4602b853a8383004c02481c1046316d430641d78a26109a0e0c33b03c60664306416b8816043e0e080690092004c2d2810f02d60b440eb82af04620a7a0b5c0490d7a004c02486cd0b49043e087801300921694034816b05a31af40bdc4810676107a0b5c1d7055e075c19d86cb03d205340fb804c821f05ac14682910b4a01a4024801302f61af4157833b0e72078c0f282f5033205341a384f3009a043c168429f83ae0cec0a381d303d205340a7804d01d615e435f872a83a706640e9805f053d1bfe2ef86cd8676078c365c1990af1075e0eb834282d70f24034816b00911afe083808684630e5411885d7872a066406a80170e55169602480790af1159603480490b02140610084ae838301241dd806902d7016c2bc40698092072c04d801304be11fc24182d705ca06bc1fd816b0e72102c20781510aea00a40138555003600c4030805d0aca003429d81c109c2015c034416b880e06ba04dc049002606440b5809b056e0bc40da81530a0206b204dc2910135096e26b84f28137004c024816b05ae0bd404d819104de054c12d804c82d7012400985a502d61cca2d2c049002616942da871704be0fac2eb86bf081611a62d18555001a163c216846905d11156146801308a91afe02480130b4a1af62da85788d2701842ef45e38706177e210815108cd175e024801302d50f2e1a081d783ae109a0b5c3cb032209c40a9816a8b4b0644157873902a60f2c0b5c1e10dfe06b40a68366809301240df85a502d61354254406780ce1dc22d2c3ff0db5138e3b98420899b05440a387248833106424243ff80920a4434c41bf880e012602486f88307126c32440498092158c25a416783fa15140df40818102009a0a3c2a9028d052e0a5818302cd0ed60138029037d)))) (q (q (ReplayFast.packedGroup 6 0x10dc15281510bbe13340808197068a03543494141802e030405f83a280cf0cdc0f2403d83fa00242a284e100ce00f208cc1950371003e27a84f7001e04640a04243872a08dc25f423f8046007c01087c8802f08fc0cc80d5002d02fe0318395017e00c61558030847f11840a7805f077e07761558428823f0e4c06082a908be16e438383450036047c0ee8424847b006c08f409589a202541bf4231877e09620e9c4930c7903ce25f80f30975068e31f86210c36080c09681c7014e1d520c1c393072a132c2d885d50f51056e0d1810a8187056c0e980c3046219342e081828463030c2e084970f45030e26583950726030c2c185f881870e541c985c10996125c28680c30ba9028619580a0841b13743d3420b8e7e186a101c2910c35075e00380090b4503f6195802f081e0a741cf810701fa15b20e9c15302b7192424b815b0d15023604682ea837f06fc361417788b2132425d838507760e2c25e810904360fa411981770852176c15982ac839b0b7c14b40d781aa035a08ec025023900e61f680388137087c04d41bf894e10ba0a3c21f028d06de084823c834f0ca43cf40e385c6038a0c3c245036d06161a88254830712c4378416984a608fa0b3c1650889056e24d80db0d19054e2e0815282ab1c6430c4149848605220a9c6db09960004245410d8cea124c33b409f80fe038404f400180021704086414b89921bea0a2c31f0d3104be343844b0d1d047e15d8446823b00ac03082a6822310342d6410d821a000436084cb097e12ec22f80c2821b124c00084970c9a132c25f84bb045608b422f85f88217063c376848500820efc20640f388be03ca07cc2d706a20ef207ac22b0981000600080db096903ce115822d0919039631a86230e7e183a06dc4c506bd0326154815a818f0a9435440c3845608b428640bf846e02a602e809d85ca075a04ac28b088215fa042c2a905290116199804480f70b5c19f810b05f100fe111815280770b8c0df40398a9e1b5c22783db02d211aa00cc14d00721a6c2bb40018d1a021433c867f04061a1400c8617012a18b43a083eb007e19cc04e81fb087a0d5c01d80010ca2060c16b83570b0e033c07a828d06860aac10540018896060c04580db0856180c2e58597065a033c0aa813306e618ec03d865d05da1d3c000852c80f70b7437b834303a61c9a01fc0430e8100e60a6803e803319fc10186850896025431686030b96165c04284110e8202fc33983eb065a0064357865d013a10ac21d81fb01b60d5c08680c30642194417f849b04f209ec32480cf062a066c044863b05da0004296854b060204bc388400184c6126c29f83c5023a000401c80a900f614143d280c90a5e03cc062c56f0965030e3a0867f003202740fd810d06ae10f401d842b0cba02141018411017e1abc342844b005e0fac06380c50112025c070849b0ca20bfc32482ed04ee055412f8299057e041c1cf409d84061d04009849b0c9202740fc828b0462059c1df80e48033021410184110e8202fc01782dd06360064042820306360b742088741005e004c06182dd01c60d54145829b02ce060a00cc43b03f60d5c08680c7018a025c07086f70031030e25781f9053608341528343039a156c061401985a60d0c19f8739003103c606a8060817f00bc1a584d902220c9c39680bf0f820e0c1c38599030a151205cc32105e502563a080850406104404a80b901e20b8c17280f881e30824257843d03f610ec0788182812b080c3a08085012a1042078c0cf0e3a091a05cc20906a20a2c1ab811f034d0256104802f028a12bc15781fb031e025408680f1018e1ad418d80b8828b0a7c10483550516128c08f8187028a052c2de8138855f12bc0d4809503f50a9e1698298853f15f428440f58332035401f81e302ee053411081b501e90a5e071857701aa076437b8221043e0b8214ac15b03a104f609e81b485231d3c31f428f8926197a101c2030d190a3606783430586074c0f141178012045a0a2c11f02890a16038806d075109d60ca821d04db146c0d94167829a059a12ac2d705e5093e1df82ab02b5035e0cc80d70b42001a123c191049e0132118c47f066a0622101c2970e75076616e80d50332035c37b81e90722053c00341d78332035a0e9c21f044212320e8c1b50b0d038e1df82ab01c507060d9853d0d4d054e0a981910367078c0f080cf036506fe1df85a68367053402641af85161602006c3eb04be1d8c006415782ae04920d6c0930365021637c8741086a02120d2c2d70d21068e1dc87748337146c0994167807e15e20aac5810682120c20b81e68267065434b4105836a1cda07ac72b00f1039e0ed82a706890216009808507720f5407a81050266039c0aa828b0f56080c02682a50b6a1a4a0aac3b902c20c4c0cd87aa82670ee42028473026504160ec84a8807f066401f40f58e2e048414540858026100c1dc808481cf0b8c0724085810a039c07a85db096d021604282e3035d021607280850af103d607385df05560ce419882a5053e1bfa042c19901aa035c03c83450626176c15282a9009a021400340e58556097421082c90bbd038e13e825c81af035403c858903c60d140da804901de0ac41b840bf87620a541d74085820a0212058c2e301c50216076808680cf06542c9404986921bf2022c5890369006e025856a8027) (q (ReplayFast.packedGroup 6 0x19e116823280cb0e4c1ca800880c70b5c1c9845f055202141a283bf01e1004e19182d704d6026409e8323034a004c24740478572061201dc229026d00be02385ac800b003c002802f072a08dc226402f801e0fec002802f072600ec00b8006807700140178393001e005c0048029877600a2017c0650076003c1fa83bb005e0194007800500c6019c22c823280cf001400784630b72018408083d90a550196007800500c60b9406a86f480c708d4232403b800a003c1dd80290076025423280088077118c14383e2805f001400ec177001d001600783bb005e02c400783fb000a00bc1c88387001e00743908199007613ca00ec005005e0e4408480d3001e019c2738387020e0dcc031805d0332021c06e826d011203ac15280a30f6203f439982b5003a09dc03284930caa1c8c33040658ca61c8c32f406385560014017800f0212019c3d880d309ce0e44031837304fe0f9c12e82b7033604d42d4854900ca1984318863f0d56186a032c4930c5e022c32f402f800a019417182e505ba00bc2794065801e001401783fb00ca02b41cf8289060e11d2017c00f07f60e0c04a80ad070600ba032c2c705960f8a02dc3fb012900be017845d029e10a405482ab005500be1c3816b000e00a2013c17502f20f92002c00f0776003c0178027000901261058654804f0aa422d80c90b72012419e4005805e003c00284db07f211c2002c00f07f600bc013800f016a02ac04f805b012a0274002802908720aac004845d0b5d016e00780b50062016c02e402f801e0eec01780d70b72019424280e700c1035e00783bb005e003c110809501830fec00740b585c60b940144095815a086c13083e480cb0b9402d402f805e025404e800f07f20eec032845707c60a1c0304065812a003c1fc8064805300a401583e680cb0274032800508a60bec1198443019e1c0c370402f801e019c04e80e3018202d406b802e82030a1c09840d788b60edc1438442816b03040078067016a019c1fa8005086e10fc13680cf0472120c20b834480cf019c26a86ee8183038c06080d681c70eec00740d780f2003c03980290056110c02f870b07cd031626a8082805f1d1c017823c818301e40398060816b08f41fd8005813a0194002800900561a7c22140b384fe05f2057c0af005f0d5428b828b06ae07ec0a6802e815f02bc24181c108760a941e584ae815f12140d786b1087a12ba056c3e706d60f8a01dc27f04ce00ea055c04b06921602007c701001d02a60cc8714813f01242c04065815200c603180650061009e269874c801f003c16e8027071e054c18c8365061a0a0427f84c3013e005c2a240a1844612fa04fc065017d009e01385c10db501562c685bf0bee13a2013c00f09d6003c2e0809f015602841c88319004e072c16e825b00aa08c407187190322097c13940ab86320b74185830d050209f416e816f081a076410f80d681430e441c681d9043e001a04fc6d5001d009e10e8195001e02cc118802680cf13540df808280ab135c05a86f2804f009c01481bc805f019c0c4400f8186003c017822300aa0502017c00f0cc21704147400f841a030c007871f03e600bc26582230dd6051c124814302b900be00780c30b82027c050802e813f1a0c2498680805f00bc00785c10a86030c0c881f30352022438f8115013e0bac29384ed01561c142fe40ab892619f204fc00f0b8200bc061819103e606a438f867b0d1e19c4343863d025e0fb404f86c902ae187c0f0812d042a1a7204fc09f0c32139c3a782150a5e0312050c19103e606a410e86e304621032045c63d0d56186202ac223099607e40418355007b081c0df40398c4213bc30d400f805e030c2e0800f0996088c25f811f002e090c1b981830012075c2a2803d000e1aac01280a1059d003e01785c1021a150c00780c30396015424986310d0619f4304859f0ba6182c344863f07da10b4364861b01160714355873f05da06841bc837d0a4e098c0f781ed007213a202ac1950462124c318867d0d1210b4387821d076a02b42b0861b03d61cfc2b484a0801f00bc2a1810d01861a04317867b0b361a3c33886070b9e1a1c097805503a61aac30c800f0d92187a02ac68f043a1c3c08c80a50252085c3bb8710805f100401784cb0f3500be01780c3032207cc0d4871f02420af40f9819100aa06cc02683670442087c0768293011b0aa42dc8342805f10040618151005e132c11180170486030425f87a903ae0024270800706e61aac38c8572805f0af42a180c302a200bc31586830c72196c35587190c2901561dc8437054a04042dc85de805f023406181510772124c318863f005e188409680ab090606642bb82ab00aa10fc067834506e61c640d140ab892618c40a8863f0c42070c1dc82bd0d2a040428d81b3042a06c428a852305d2097c2038122805f030c0a884930c7e0ee40178483033215dc1558055087e033c1a1834501d20dcc36986ab0ada186a017c0c302a2124c31f82bd0d2a040428d81b30442087c1708139055200bc1b9833d068a033c1b8402f88121aac30d85fb005e0522046c2bd0186054431e86710c5e1aac0aa40558556138c2a6400f838604b41f8875907b60bfc05380ab0a9615442a9854f04f6148c29c84f10ae20234057821900aa003c0c084f682a30ee40ca82310f6a009c38741018772) (ReplayFast.packedGroup 6 0x1ec01c4041893e03ea017c0cb0909006e07d868e8003000400cc4fd0d1e16ac07d400d831e02cc00d40018032188433e800106321b64275868f091e1a0c1f78601018200bc2a5853f001a03f43b6402f85ba0f741ed827708920c3c04880d88033000418c86d90d1e1a0c310812d0c7e02dc30240018002035c347876d09f203ea000c7010c421a0c30d802f0c7e071c0968041063e198436c848f0d1e18140858373000207440f9871f016a0062085c12d014f029c0e3875880831984053800f06ee1d62017c18f00821b8c05b802f063e1b6430040b78216003a020c227008202dc06c4041831e0102085c2d70215025e16c82f505e6025c0fd810e81f703ec3b641158f1e0292060c0c1001d044e076854a808f011c00740fb800a1802072c4d50412092412880fb030e044a00ac015069e09d200ac19504620052039c12f0d01005616b877d00e6035400a8343017a00940db817a81830eec3bf80c101c904363b080048013134c004402981d60792001c003005103fe11282270049020604080ff001502fe05f80a9097d029608684fd014904461918076814b04540528407001e19143758110822b1654052c115028a029208ac76b0c9614a4052c00f0c8a0294088c4990c9902960078645014a125432540a58086191c26180d70c4a05cc00385830c860dcc052807b0c210296320800f0c8a130c39f86ab0a4218cc28e82290dba06ac0528136821b192c36d80170b89040626184bc81fb005c0e64019802e006206cc01b022100f601e80c4802b065400a409388b21cf202ec09300b90336066805c81a3034402e40d581aa017203fc07f00b9002e00580d881f319b433a83750cbd03d60088644800f132c2c184bb097e117c116800681e70c7c17b40f1880e1bac21a86010157005c21a80ab0db5023e04781a8815702ac07880048157005c05580f281e310fc067843901e103ce21a868a81e30b5c0da83430556032c39040ed83860fbc1d54095812a08040f883170951039e22f8461004903960c781930d420672043c08700b900e601c863081b7132c23d405b895a016c25540d789aa08241ae801d086610f406d40298052035a042c4a90f3a12aa00dc19300b9000e04284350a121b1c00180ef0035023e047805c80c70b2c03140e38322064c285825300b90376125825102e2063206dc0ed0bd9035e1dc84350d8e12a4077804d02c21eea014c43b09521acc15b80288197066402e40c782d20b1421140c383860e241b786ac8177108c1628426802b08bc00a40918782093c0da82d481131a8c2c24049800a0a84045854903f21b0c26a82bb040e087411180490c5218dc04486d50922195c35586128093001415084d50d860aec0fc820704460124044c6d506ed01262a480c301760014150808b09aa1bbc36182bb03f2081c10a8223043a0da4074825103160244063856f011218c436a8048818f02ec2a0852f0e7e03943a782c10632189a061c0050542135436182bb03f2081c11180c30932186a061c0050542135424840918cce1264341403d8a36135401e407981220172039c07300f2017205fc22d0456009205cc2db05b2017205ac163024902c61dd82b3055a02c2030c2210049017e17282e300bb0174030805f004902c620983e2815f032c1a140498cc201242728202815b0eec36740ab89261a32054c399072e0092051c3b9086a12a41e782b7078d022604484b2811713542f440898932112c334408583fe1b1a015c20f095500a621a83b90f7100260048084804b001c246400983e20222003c009000e0d8408b4009800e0c9408b400780521bac0518029002e17c41d080630012001c0128487014204aa012c009000e101c014801707420834045858f098600941ae84310e6500960158025023a0a6421d82fc811712542f8402981460e8403182e1000e002404583fb0051022e00480070926126424d858f0a0614cc00782d706a2022c2c040a386321a64004800709ae0b74015854506220d841ce409f863e1e1a04ec5ef002e182a03ec31d08d900be2d6807d005d02661fc86c4812b12ac256843d062d0226256843d0611021625584a904020c2203dc32b0db1019e083806280cb1204241825c80c70e6c00b839e80b70aec1b4403f8cd61254345401d84121354255401b877210fc1ea81210a160ac40264017807e005c00e801b002e0e14079401b899e005e01f801b002e1e0c007401b8036030c22c83bb00b60aa4064842906060a0c1f4405b8036005c06183bb00b6113422c80668037016c00b803f00c6026422f82a90b721c1c1a2801b019e035402680850af1018e032848d006208dc03d8062810b0efc063406588be019425d407b815e017420d80a880cb0aa42dc8707035e128c0a6842480c708dc260405b8112005e01f8393072a005c03281fd000e00ac02d8479001d016e0cf8017802e00fc0078451007e003c1dd83950726016a00bc0db0d16005c2e8403f80f6051401f84b5002e018a03dc09d010900fe0a287b3007d018e03180bf000d00fe01f807b028a0d4425a407b828a027401f808906a2018c04c403f813a0b5c039833d054a02540d6803f00ba01ea04ac095013b02740a28525096902760a28017033d025616b80b90129026605f848c812b0b5c3df408b86a210f4280408988c203d2042c4c501f1))) (q (q (ReplayFast.packedGroup 6 0x5940fd81e103ca0db40c887c30f5d00e628d86e8806f00dc01c803b85760ac42124039803a00dc11c80b90a52146c1b681e10dd20c7406582fb07820bda01bc0b90f41006618f8018803b00740ed876701aa00341118030803b007429482230c01007616b8015011a0aa41a781b5068a146c0a6801d03ce1204064403389860252018c499000100ae179811105f1008e0528648804307e42628223014212f40448062803f13142878583017d006e07b824c802702e400d8012803b05fc08482cb0049005610f8060802702e417982f504de01e402640038026005c24a80028027127c173808e801f010c003c007011e027c2d580070c020c7c3728007003a0c7c16b867b0d0e1a041f680730c3e003c31786c10026005431e401382260eb2007c61f000e1a3c00e867b0d0e1a041f6807300261864007863d038e04b41d685530a32084432581910ece01742d640138d92004c00386db000e1a3c24c80150cd9004e30f8323003a19ec003868f0c7a007c340812d0f32137434387110a96180416b801301da18ba00fc3fb00e900760038595011d001e375814b002e05cc07c865f0d32103c30f83fb0d02001c31e812d0656029c30c400787f6103c2658031000d003e00782d702b5006623f82f4801b19ac001c003001a19b42618037003a18a4292835d02e6001c327865706e600640b3829b0d66024c01886370d5601ec30940198006003433684c306ba149401b820d029612ac02d80e9003100760a5801d0056007a006c003001a18a401085c4801b003424b80a4801b000c00384cb041a19a401b861d006619940e580db08b2199c018800d0c6d0086265814b0dce0284010802301b5000e08a803900060024331401f87fa1354104801f0a1203a402d4039806a19b2001c0010006124c3364003874213540014037806e1b7c3364037881e1bac01ac493000100ce3cd84cb09aa1802018c1730b06052c114803a800703d433580c50d860aec01e821f0442009410e8637042a10ac0458629000614a433280490c3a030c09a86670776116c2bd402d80ca032a015c4d50f320394284815f062d009e01382d700620aac1df87b1036a05340c481650b09009e0698027019604141108588804f032c16b8109020e01143d880d303c6162415280870099004602f80d50685000e0d3840900050036008800d00ad008e0818062803f082406e802b003309440af80dc8023172c00885c307f61bac00885c307f6174c00c848a8023172c00f80110e2616ca010c1f30322028404d80a8803f172c00f85d30033124c00c401f802e130c2db84950b9d006626a85ce8023172c00c85d300221baa00cc019093216da00cc5cb002e174c1eb8019003e124c2e7401f801e0c7426980468033005c2e98011003214c42a7801f0d8a171a00fc0210046112c1ef4019802e174c2dd837b003e008c182401187d608fa006c011001a00b43034011801a1254303400d8c06135400686dd0bb1003630180270c0e004430584c3002e00e42f9804f00a200d40298033006e00341e983fd0bfe0fc4037806d00e20064224810107b20dcc02a83a5085612ac042804b0d6610940e785f480ab009c30380110a4a182a00cc0270c0e00e42f9804f00a200d40298033006e00341e983fd0bfe0fc41ad855d0a720a12008c13b096200442fb8595003100460278051006a014c0198037001a0f4c013860707fa17fc22583f106b6155c10980550bba00441c485e508561b0a02ac08b015d00e601380430c0d00b6249809c804f009c249860a804f12c424a809c80370994179400d8146181c0488027001a180c03780710dd60264244848f0bfe006c29b86d708de10b401c85f6803717cc30583a706f60c642f5400d8c06028c3038027012202642ff813b07e617dc006801b0161009e051860700de014c028804f006e00cc0388035004e17fc0168055085a0fcc23780a30c0e177401385ff006a00dc027805100a600cc016805502360fcc04883bb00de01ac2ab8507092e05b409f85e5038604a42f0851f01fe0462016c0b30146181c04883bb07a202ac0584027816a00b404883bb027602b401381350146181c24b85e5032a0eec10e81330c06043426e870f01be020205ac02d01220eec05a8027047502d60ac8091015a0c0c05186070776180c08680b1892a17ba016c4530146181c1dd802d0162125c2f281f7048100b604880a30c0e1cbc01682570196125c2f240b18122114c05186070776125c2f281e7005a108c17d80cf016102ce09d81270276156405980910776048a059c3cd0c060eec09d80b3002e019c34d80b505ae006205ac02f015d02ce1dd8423084e116c0b440af80221792051c0910da2180a048c3fb0c05019e34680018002019c2474001881e0002033c31f00021b7c047403b897a00ec22f80668083005c04880170081024629a8000810f017c07780eb015e0aac043408f8c02001436d40198032010600281148033006401cc3b9080e03c41e883cf024209c413380e3040a023c0264019880e03c41dc801880370ee400d401987a215641e780c7084d0006000840700321354051401b80be121200cc0010b2a006a000c039000214a43474001800200e418f87870d12006424a866f092e029400a86b68073195433e8621000218c4020868f0072072403d861a8073) (ReplayFast.packedGroup 4 0x6628b836c8023009c0058019005d002e013801d0ece0efc0ef800b084e094c00882390f590046013876703be0efc005842704a60a8c0088191003600ac006836d006600c200dc0270ece077c1df800b084e094c0c8831d05ee1f0c03b400b804e1d9c0ea81df003a00a411c82bb03f601340af802d006a01f426f801b001500b600e80270ece077c0148239032207ec003802d00ed00d6003836d09260102016c059006900a63b38191004e099417c82f301c20442013c013003a00dc3b38191004e10540f28167005209a4034402985f20bcc0758110804f007400980370ece009c01680f304d200a4026402d803a004c01b8011004e1d9c0c8807706461f0c01c803b029a053c20e804d04d200b402c82c900ea1e6423983e108cd00ee1df81e5084e1aec12982f28023004434d4039812a025c2528317029a0792013c31f003a004c0138037819611f401740298902032c1298188804f09942e4401380520534013831f0025009e0148011001a053418b8025892a001a00cc07f003100460a7814d004e07440da8025058602f400881df046100a600e8029006e12040ee80ca806f1d9c06a81e88053007401b80290ece01fc0f44029807200dc00e80b909020644065842904a60bcc19180770f5e00a201cc037003a08e401d804d0072)) (q (ReplayFast.packedGroup 3 0x7e425781bb001a001c0048417019600543e74011802e02ec008401789020efc00b81e6802305340c48015002201a200cc49d0045003e24d8022801b003c1a1800c802f0354006401386ae0032008c3370019003e067800c80170d54006400985520032003c2ab0019001602f800c8003000401f8017000a124c03340058d16000600080a5093a126c006801700cd000e00b800c8003001400780030012052c00080070abd00160038005001a0094361800703f6135404181f101d2012421e83fd01b9001e05c8013003a009c00580cb005e033406a80d10836039c0f08011000e07d41ac4007800200641b18493000d) (ReplayFast.packedGroup 1 0x1000e001403380030086008400c4007803e019c002c499001e00240028006801307e4009800b03f601340a68010800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 5 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h58 h59 h60 h61 h64 h81 h92 h96 h100 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1516,Z2684,Z4008⟩,⟨(R u65 Z405 65),(R u100 Z1777 100),(R u121 Z2943 121),Z4156⟩,⟨(R u71 Z726 71),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3386,(R u71 Z726 71)⟩,⟨Z1176,Z2409,Z3910,Z1176⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1563 96),(R (R u117 Z2747 117) u125 125),Z4047⟩,⟨Z472,Z1879,(R (R (R Z3184 u46 46) u58 58) u64 64),Z472⟩,⟨Z889,(R u100 Z2264 100),Z3707,Z889⟩,⟨(R (R Z1292 u25 25) u58 58),Z2435,Z3938,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z274 70),(R u96 Z1621 96),Z2794,Z4079⟩,⟨Z575,(R u71 Z1997 71),(R (R Z3263 u123 123) u125 125),Z575⟩,⟨Z977,(R Z2326 u125 125),Z3778,Z977⟩,⟨(R Z1374 u123 123),Z2541,Z3966,(R Z1374 u123 123)⟩⟩,⟨⟨(R u71 Z310 71),Z1701,(R u117 Z2847 117),Z4131⟩,⟨(R u70 Z664 70),(R u121 Z2106 121),(R u96 Z3310 96),(R u70 Z664 70)⟩,⟨(R u70 Z1100 70),Z2371,Z3866,(R u70 Z1100 70)⟩,⟨(R Z1476 u125 125),Z2626,Z3985,(R Z1476 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1520 96),Z2688,Z4012⟩,⟨Z421,Z1786,(R (R Z3099 u122 122) u123 123),Z4164⟩,⟨(R u71 Z732 71),Z2214,Z3515,(R u71 Z732 71)⟩,⟨(R u96 Z1204 96),Z2414,Z3922,(R u96 Z1204 96)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1567 96),(R (R u117 Z2752 117) u125 125),Z4054⟩,⟨Z490,(R u117 Z1892 117),(R (R Z3205 u122 122) u125 125),Z490⟩,⟨Z898,Z2268,Z3713,Z898⟩,⟨(R (R Z1318 u92 92) u122 122),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3946,(R (R Z1318 u92 92) u122 122)⟩⟩,⟨⟨(R u70 Z278 70),(R u96 (R Z1635 u92 92) 96),Z2806,(R Z4087 u60 60)⟩,⟨(R Z604 u5 5),(R u71 Z2003 71),Z3296,(R Z604 u5 5)⟩,⟨(R Z1002 u92 92),Z2357,Z3784,(R Z1002 u92 92)⟩,⟨Z1389,Z2570,Z3972,Z1389⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1724,Z2859,Z4136⟩,⟨(R u70 Z674 70),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3320,(R u70 Z674 70)⟩,⟨(R u7 Z1116 7),Z2377,Z3876,(R u7 Z1116 7)⟩,⟨(R Z1480 u125 125),(R Z2646 u123 123),Z3994,(R Z1480 u125 125)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1526,Z2695,Z4018⟩,⟨Z454,(R u100 Z1839 100),(R (R Z3103 u92 92) u123 123),Z454⟩,⟨(R u96 Z784 96),(R Z2221 u123 123),Z3570,(R u96 Z784 96)⟩,⟨(R u121 Z1249 121),Z2421,Z3927,(R u121 Z1249 121)⟩⟩,⟨⟨Z188,Z1572,(R u117 Z2782 117),Z4062⟩,⟨Z506,(R u70 Z1940 70),Z3211,Z506⟩,⟨Z916,Z2304,Z3721,Z916⟩,⟨(R (R Z1344 u25 25) u59 59),Z2485,Z3958,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z286 7),(R u96 (R Z1639 u92 92) 96),Z2815,(R Z4120 u60 60)⟩,⟨Z618,(R u100 Z2054 100),Z3301,Z618⟩,⟨(R (R Z1051 u69 69) u81 81),Z2361,Z3791,(R (R Z1051 u69 69) u81 81)⟩,⟨Z1457,(R Z2589 u122 122),Z3976,Z1457⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u100 Z1731 100),Z2886,Z4141⟩,⟨Z682,Z2161,Z3339,Z682⟩,⟨(R u71 Z1144 71),Z2381,Z3884,(R u71 Z1144 71)⟩,⟨(R Z1505 u32 32),Z2654,Z3998,(R Z1505 u32 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1552,(R u117 Z2738 117),Z4030⟩,⟨Z463,(R u100 Z1847 100),(R u61 (R u57 Z3117 57) 61),Z463⟩,⟨Z856,(R u100 Z2257 100),Z3579,Z856⟩,⟨(R u121 Z1261 121),Z2427,(R Z3934 u60 60),(R u121 Z1261 121)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1578,(R u117 Z2786 117),Z4071⟩,⟨Z526,(R u70 Z1950 70),Z3257,Z526⟩,⟨(R Z950 u81 81),Z2313,Z3762,(R Z950 u81 81)⟩,⟨(R (R Z1370 u92 92) u123 123),(R u121 (R u117 Z2519 117) 121),Z3962,(R (R Z1370 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z302 71),(R u65 Z1682 65),(R u117 Z2843 117),Z4124⟩,⟨(R Z628 u69 69),(R u121 Z2098 121),(R u96 Z3306 96),(R Z628 u69 69)⟩,⟨(R u70 Z1091 70),Z2366,Z3829,(R u70 Z1091 70)⟩,⟨Z1465,(R (R Z2615 u49 49) u59 59),Z3981,Z1465⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1760,Z2909,(R Z4150 u60 60)⟩,⟨(R u71 Z717 71),(R Z2168 u122 122),Z3373,(R u71 Z717 71)⟩,⟨(R u71 Z1152 71),Z2387,Z3902,(R u71 Z1152 71)⟩,⟨(R u96 Z1511 96),Z2678,Z4002,(R u96 Z1511 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1517,(R u100 Z2685 100),(R Z4009 u60 60)⟩,⟨(R u65 Z408 65),(R u100 Z1778 100),(R u121 Z2944 121),Z4157⟩,⟨(R u71 Z727 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3403,(R u71 Z727 71)⟩,⟨(R u96 Z1191 96),Z2410,Z3912,(R u96 Z1191 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1564 96),(R (R u117 Z2748 117) u125 125),Z4048⟩,⟨Z473,(R u117 Z1884 117),Z3198,Z473⟩,⟨(R Z892 u81 81),Z2265,Z3708,(R Z892 u81 81)⟩,⟨(R (R Z1293 u25 25) u58 58),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3941,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z275 70),(R u96 Z1622 96),Z2796,Z4080⟩,⟨(R Z577 u92 92),(R u71 Z1999 71),Z3291,(R Z577 u92 92)⟩,⟨Z990,(R Z2327 u125 125),Z3780,Z990⟩,⟨Z1377,(R (R Z2562 u49 49) u58 58),Z3967,Z1377⟩⟩,⟨⟨(R u71 Z311 71),Z1710,Z2849,Z4132⟩,⟨(R u70 Z667 70),(R u121 Z2107 121),Z3311,(R u70 Z667 70)⟩,⟨(R u70 Z1102 70),Z2372,Z3868,(R u70 Z1102 70)⟩,⟨(R Z1477 u125 125),(R Z2641 u123 123),Z3986,(R Z1477 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1522 96),(R u100 Z2690 100),Z4013⟩,⟨Z437,Z1798,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4165 u60 60)⟩,⟨(R u96 Z771 96),(R Z2217 u123 123),Z3564,(R u96 Z771 96)⟩,⟨(R u96 Z1207 96),Z2416,Z3924,(R u96 Z1207 96)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1569 96),Z2753,Z4057⟩,⟨Z493,(R u117 Z1895 117),(R (R Z3206 u122 122) u125 125),Z493⟩,⟨Z905,(R u100 Z2269 100),Z3716,Z905⟩,⟨(R (R Z1319 u92 92) u122 122),Z2462,Z3948,(R (R Z1319 u92 92) u122 122)⟩⟩,⟨⟨(R u70 Z279 70),(R u96 (R Z1636 u92 92) 96),Z2811,Z4088⟩,⟨Z610,(R u71 Z2004 71),(R u96 Z3297 96),Z610⟩,⟨(R u117 Z1034 117),Z2358,Z3786,(R u117 Z1034 117)⟩,⟨Z1428,Z2583,(R Z3973 u60 60),Z1428⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1725,(R Z2881 u64 64),(R Z4137 u60 60)⟩,⟨(R u70 Z676 70),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3333,(R u70 Z676 70)⟩,⟨(R u7 Z1120 7),Z2378,Z3877,(R u7 Z1120 7)⟩,⟨Z1481,Z2647,Z3995,Z1481⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1532,(R u117 Z2729 117),Z4023⟩,⟨Z457,(R u100 Z1841 100),(R u61 (R u57 Z3106 57) 61),Z457⟩,⟨Z787,(R u100 Z2251 100),Z3572,Z787⟩,⟨(R u121 Z1252 121),Z2422,Z3928,(R u121 Z1252 121)⟩⟩,⟨⟨(R u6 Z255 6),Z1573,(R u117 Z2783 117),Z4063⟩,⟨Z516,(R u70 Z1941 70),(R (R Z3236 u59 59) u64 64),Z516⟩,⟨Z933,Z2306,Z3722,Z933⟩,⟨(R (R Z1345 u25 25) u59 59),Z2486,Z3959,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z287 7),(R u65 Z1673 65),(R u117 Z2833 117),Z4121⟩,⟨Z622,Z2061,Z3302,Z622⟩,⟨(R u6 Z1071 6),Z2362,Z3792,(R u6 Z1071 6)⟩,⟨Z1459,(R Z2591 u122 122),Z3977,Z1459⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u100 Z1733 100),Z2890,(R Z4144 u60 60)⟩,⟨(R u7 Z700 7),(R Z2164 u122 122),Z3341,(R u7 Z700 7)⟩,⟨(R u71 Z1146 71),Z2382,Z3897,(R u71 Z1146 71)⟩,⟨(R u96 Z1508 96),Z2660,Z3999,(R u96 Z1508 96)⟩⟩⟩,⟨⟨⟨Z88,(R Z1558 u32 32),(R u117 Z2739 117),Z4031⟩,⟨Z466,(R u100 Z1848 100),(R u61 (R u57 Z3118 57) 61),Z466⟩,⟨Z860,(R u100 Z2258 100),Z3598,Z860⟩,⟨(R Z1263 u81 81),Z2430,Z3935,(R Z1263 u81 81)⟩⟩,⟨⟨(R u70 Z271 70),Z1586,(R u117 Z2787 117),(R Z4074 u60 60)⟩,⟨Z527,(R u70 Z1951 70),(R (R Z3258 u123 123) u125 125),Z527⟩,⟨Z951,Z2317,Z3763,Z951⟩,⟨(R (R Z1371 u92 92) u123 123),(R u121 (R u117 Z2525 117) 121),Z3963,(R (R Z1371 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z303 71),(R u65 Z1685 65),(R u117 Z2844 117),Z4126⟩,⟨Z633,(R u121 Z2100 121),Z3307,Z633⟩,⟨(R u70 Z1093 70),Z2367,Z3830,(R u70 Z1093 70)⟩,⟨Z1466,(R (R Z2616 u49 49) u59 59),Z3982,Z1466⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1763,Z2910,Z4151⟩,⟨(R u71 Z720 71),(R Z2169 u122 122),Z3376,(R u71 Z720 71)⟩,⟨(R u71 Z1153 71),Z2388,Z3904,(R u71 Z1153 71)⟩,⟨Z1512,(R u100 Z2681 100),Z4003,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z1518 96),Z2686,(R Z4010 u60 60)⟩,⟨(R u65 Z411 65),(R u100 Z1780 100),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4162 u60 60)⟩,⟨(R u71 Z729 71),(R (R Z2195 u44 44) u59 59),Z3446,(R u71 Z729 71)⟩,⟨(R u96 Z1194 96),Z2411,Z3918,(R u96 Z1194 96)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1565 96),(R (R u117 Z2750 117) u125 125),Z4049⟩,⟨Z474,(R u117 Z1886 117),Z3200,Z474⟩,⟨(R Z894 u81 81),(R u100 Z2266 100),Z3710,(R Z894 u81 81)⟩,⟨(R (R Z1294 u25 25) u58 58),(R (R Z2459 u46 46) u64 64),Z3942,(R (R Z1294 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z276 70),(R u96 Z1623 96),Z2797,Z4081⟩,⟨(R Z578 u92 92),(R u71 Z2000 71),(R u96 Z3294 96),(R Z578 u92 92)⟩,⟨(R Z998 u92 92),(R Z2328 u125 125),Z3782,(R Z998 u92 92)⟩,⟨Z1378,(R (R Z2563 u49 49) u58 58),Z3968,Z1378⟩⟩,⟨⟨(R u71 Z312 71),(R u100 Z1721 100),Z2850,Z4133⟩,⟨(R u70 Z668 70),(R u121 Z2109 121),Z3317,(R u70 Z668 70)⟩,⟨(R u70 Z1103 70),Z2374,Z3874,(R u70 Z1103 70)⟩,⟨(R Z1478 u125 125),(R Z2642 u123 123),Z3987,(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u96 Z1523 96),(R u100 Z2692 100),Z4014⟩,⟨Z440,(R u100 Z1828 100),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4166 u60 60)⟩,⟨(R u96 Z777 96),(R Z2219 u123 123),Z3568,(R u96 Z777 96)⟩,⟨Z1212,Z2419,Z3925,Z1212⟩⟩,⟨⟨(R Z163 u36 36),(R u96 Z1570 96),Z2764,(R Z4060 u60 60)⟩,⟨Z503,(R Z1900 u69 69),(R (R Z3207 u122 122) u125 125),Z503⟩,⟨Z907,Z2276,Z3718,Z907⟩,⟨(R Z1320 u122 122),Z2464,Z3950,(R Z1320 u122 122)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z1637 96),Z2812,Z4089⟩,⟨Z612,Z2005,(R u96 Z3299 96),Z612⟩,⟨(R u117 Z1039 117),Z2359,Z3787,(R u117 Z1039 117)⟩,⟨Z1455,Z2586,(R Z3974 u60 60),Z1455⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1727,(R Z2884 u64 64),Z4138⟩,⟨(R u70 Z677 70),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3335,(R u70 Z677 70)⟩,⟨(R u7 Z1129 7),Z2379,Z3881,(R u7 Z1129 7)⟩,⟨Z1499,Z2648,Z3996,Z1499⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1534,(R u117 Z2730 117),Z4026⟩,⟨Z459,(R u100 Z1842 100),(R u61 (R u57 Z3111 57) 61),Z459⟩,⟨Z845,Z2252,Z3574,Z845⟩,⟨(R u121 Z1255 121),Z2424,Z3932,(R u121 Z1255 121)⟩⟩,⟨⟨(R u6 Z256 6),Z1575,(R u117 Z2784 117),Z4066⟩,⟨Z521,(R u70 Z1946 70),Z3245,Z521⟩,⟨(R Z945 u81 81),Z2307,Z3724,(R Z945 u81 81)⟩,⟨(R (R Z1346 u25 25) u59 59),Z2487,Z3960,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u65 Z1676 65),(R u117 Z2834 117),Z4122⟩,⟨Z625,(R u121 Z2093 121),(R u96 Z3303 96),Z625⟩,⟨(R u70 Z1086 70),Z2363,Z3823,(R u70 Z1086 70)⟩,⟨Z1460,(R Z2592 u122 122),Z3978,Z1460⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1744,Z2892,Z4145⟩,⟨(R u7 Z703 7),(R Z2166 u122 122),Z3351,(R u7 Z703 7)⟩,⟨(R u71 Z1148 71),Z2383,Z3898,(R u71 Z1148 71)⟩,⟨(R u96 Z1509 96),Z2675,Z4000,(R u96 Z1509 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1561 96),(R u117 Z2742 117),Z4039⟩,⟨Z468,(R u100 Z1850 100),(R u61 (R u57 Z3124 57) 61),Z468⟩,⟨Z863,Z2261,Z3610,Z863⟩,⟨Z1269,Z2432,Z3936,Z1269⟩⟩,⟨⟨(R u70 Z272 70),(R u96 Z1616 96),(R u117 Z2788 117),Z4075⟩,⟨Z560,(R u7 Z1977 7),(R (R Z3259 u123 123) u125 125),Z560⟩,⟨Z973,(R Z2323 u125 125),Z3775,Z973⟩,⟨(R (R Z1372 u92 92) u123 123),(R u121 Z2528 121),Z3964,(R (R Z1372 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z308 71),Z1687,(R u117 Z2845 117),(R Z4129 u60 60)⟩,⟨(R u6 Z650 6),(R u121 Z2102 121),(R u96 Z3308 96),(R u6 Z650 6)⟩,⟨(R u70 Z1095 70),Z2368,Z3831,(R u70 Z1095 70)⟩,⟨Z1468,(R (R Z2618 u49 49) u59 59),Z3983,Z1468⟩⟩,⟨⟨(R u65 Z396 65),(R u100 Z1774 100),Z2911,Z4152⟩,⟨(R u71 Z721 71),Z2170,Z3382,(R u71 Z721 71)⟩,⟨(R u71 Z1155 71),Z2389,Z3906,(R u71 Z1155 71)⟩,⟨Z1513,Z2682,Z4004,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1519 96),(R u100 Z2687 100),Z4011⟩,⟨Z417,Z1784,Z3095,Z4163⟩,⟨(R u71 Z730 71),Z2201,Z3510,(R u71 Z730 71)⟩,⟨(R u96 Z1200 96),Z2412,Z3920,(R u96 Z1200 96)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1566 96),(R (R u117 Z2751 117) u125 125),Z4053⟩,⟨Z484,Z1889,Z3204,Z484⟩,⟨(R Z895 u81 81),(R u100 Z2267 100),Z3712,(R Z895 u81 81)⟩,⟨(R (R Z1317 u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3944,(R (R Z1317 u92 92) u122 122)⟩⟩,⟨⟨(R u70 Z277 70),(R u96 (R Z1634 u92 92) 96),Z2805,Z4082⟩,⟨(R Z579 u92 92),(R u71 Z2002 71),Z3295,(R Z579 u92 92)⟩,⟨(R Z1001 u92 92),Z2356,Z3783,(R Z1001 u92 92)⟩,⟨Z1383,(R (R Z2565 u49 49) u58 58),Z3971,Z1383⟩⟩,⟨⟨(R u71 Z313 71),(R u100 Z1722 100),Z2857,Z4134⟩,⟨(R u70 Z670 70),Z2117,Z3319,(R u70 Z670 70)⟩,⟨Z1105,Z2376,Z3875,Z1105⟩,⟨(R Z1479 u125 125),(R Z2644 u123 123),Z3988,(R Z1479 u125 125)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1525,(R u100 Z2693 100),Z4017⟩,⟨Z453,(R u100 Z1837 100),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4167⟩,⟨(R u96 Z781 96),(R Z2220 u123 123),Z3569,(R u96 Z781 96)⟩,⟨(R u121 Z1246 121),Z2420,Z3926,(R u121 Z1246 121)⟩⟩,⟨⟨(R u100 Z187 100),Z1571,(R u117 Z2781 117),Z4061⟩,⟨Z504,(R u70 Z1938 70),(R (R Z3209 u122 122) u125 125),Z504⟩,⟨Z913,Z2303,Z3719,Z913⟩,⟨(R (R Z1321 u92 92) u122 122),Z2484,Z3952,(R (R Z1321 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z285 7),(R u96 (R Z1638 u92 92) 96),Z2813,Z4114⟩,⟨Z616,Z2025,(R u96 Z3300 96),Z616⟩,⟨(R u117 Z1045 117),Z2360,Z3789,(R u117 Z1045 117)⟩,⟨Z1456,(R Z2588 u122 122),Z3975,Z1456⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u100 Z1730 100),(R Z2885 u64 64),Z4139⟩,⟨(R u70 Z679 70),Z2154,Z3337,(R u70 Z679 70)⟩,⟨(R u71 Z1139 71),Z2380,Z3883,(R u71 Z1139 71)⟩,⟨Z1500,Z2651,Z3997,Z1500⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1547,(R u117 Z2736 117),(R Z4029 u60 60)⟩,⟨Z460,(R u100 Z1846 100),(R u61 (R u57 Z3112 57) 61),Z460⟩,⟨Z854,Z2255,Z3578,Z854⟩,⟨(R u121 Z1258 121),Z2425,(R Z3933 u60 60),(R u121 Z1258 121)⟩⟩,⟨⟨(R u6 Z257 6),Z1576,(R u117 Z2785 117),Z4068⟩,⟨Z522,(R u70 Z1949 70),Z3247,Z522⟩,⟨(R Z947 u81 81),Z2311,Z3761,(R Z947 u81 81)⟩,⟨Z1365,(R u121 Z2516 121),Z3961,Z1365⟩⟩,⟨⟨(R u71 Z301 71),(R u65 Z1679 65),Z2838,Z4123⟩,⟨(R Z627 u69 69),(R u121 Z2096 121),(R u96 Z3305 96),(R Z627 u69 69)⟩,⟨(R u70 Z1089 70),Z2365,Z3828,(R u70 Z1089 70)⟩,⟨Z1462,Z2594,Z3980,Z1462⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1746,Z2896,Z4146⟩,⟨(R u71 Z714 71),(R Z2167 u122 122),Z3372,(R u71 Z714 71)⟩,⟨(R u71 Z1150 71),Z2385,Z3901,(R u71 Z1150 71)⟩,⟨(R u96 Z1510 96),(R u100 Z2676 100),Z4001,(R u96 Z1510 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1562 96),(R u117 Z2745 117),Z4046⟩,⟨Z469,(R u100 Z1851 100),Z3158,Z469⟩,⟨Z882,(R u100 Z2263 100),Z3620,Z882⟩,⟨(R (R Z1291 u25 25) u58 58),Z2433,Z3937,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z273 70),(R u96 Z1617 96),Z2793,Z4076⟩,⟨(R Z574 u92 92),(R u71 Z1993 71),(R (R Z3260 u123 123) u125 125),(R Z574 u92 92)⟩,⟨Z974,(R Z2325 u125 125),Z3776,Z974⟩,⟨(R (R Z1373 u92 92) u123 123),(R u121 (R u117 Z2531 117) 121),Z3965,(R (R Z1373 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z309 71),Z1693,(R u117 Z2846 117),Z4130⟩,⟨(R u70 Z661 70),(R u121 Z2104 121),(R u96 Z3309 96),(R u70 Z661 70)⟩,⟨(R u70 Z1099 70),Z2369,Z3861,(R u70 Z1099 70)⟩,⟨Z1471,(R (R Z2620 u49 49) u59 59),Z3984,Z1471⟩⟩,⟨⟨(R u65 Z399 65),(R u100 Z1775 100),(R u121 Z2942 121),(R Z4155 u60 60)⟩,⟨(R u71 Z723 71),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3384,(R u71 Z723 71)⟩,⟨(R u71 Z1156 71),Z2394,Z3908,(R u71 Z1156 71)⟩,⟨Z1514,(R u100 Z2683 100),Z4007,Z1514⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2176902 ok2176902)
