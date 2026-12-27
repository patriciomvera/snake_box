import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440925) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 10201137176) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 23622975520)) (node (node (lf 385031) (lf 3457353) (lf 385031) (lf 385031)) (node (lf 129204361732267) (lf 138552693194836) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 1071986469458493610)) (node (node (lf 7822230218758660702340) (lf 3375481) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16174686383) (lf 15906611405) (lf 13577312605488510795824)) (node (node (lf 2214830107) (lf 1187975) (lf 2214830107) (lf 2214830107)) (lf 8120639529) (lf 972894631594852500) (lf 140754603065534))) (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 119858042454056) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 55531981545509)) (node (node (lf 401425) (lf 3359063) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 139652607492186) (lf 7315234859) (lf 7315234859)) (lf 98530627489893313900199942) (lf 132507057873069)) (node (node (lf 963857191877664902) (lf 3359103) (lf 963857191877664902) (lf 963857191877664902)) (lf 12550840499) (lf 5436465225) (lf 8892402629997261095088)) (node (node (lf 14832607389) (lf 14630838362) (lf 14832607389) (lf 14832607389)) (lf 1116994424494424216) (lf 118211594469526) (lf 3195139))) (node (node (node (lf 1237127) (lf 3473717) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 131953475846196) (lf 31338833174565) (lf 31338833174565)) (lf 17248493729) (lf 128108608643271)) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 136355548954736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142154248) (lf 69826572574767)) (node (node (lf 119307280507029) (lf 10201636888) (lf 119307280507029) (lf 119307280507029)) (lf 11363446580124630417428) (lf 6107619411) (lf 25233924152)) (node (node (lf 12819095703) (lf 10201735192) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 120960977617098) (lf 3211529))) (node (node (node (lf 630813) (lf 3277119) (lf 630813) (lf 630813)) (node (lf 97318121808009) (lf 14362001480) (lf 97318121808009) (lf 97318121808009)) (lf 14161584323) (lf 136355549880550)) (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 1053955576194228418) (lf 131407411994831)) (node (node (lf 50031738707987) (lf 1089636) (lf 50031738707987) (lf 50031738707987)) (lf 4228325399) (lf 1744981) (lf 208915598770236)) (node (node (lf 6644129827) (lf 1187940) (lf 6644129827) (lf 6644129827)) (lf 12685107381) (lf 1135028616360984732) (lf 3195157)))) (node (node (node (node (lf 548883) (lf 3391779) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 10201366552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341883) (lf 6778806307)) (node (node (lf 1433745) (lf 3342667) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 68727060930661)) (node (node (lf 1677910035) (lf 3473785) (lf 1677910035) (lf 1677910035)) (lf 16174686377) (lf 663631) (lf 141303419363565)) (node (node (lf 4093911069) (lf 11275395112) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 5839151175) (lf 141304359002353))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 131952670539816) (lf 56628003266595) (lf 56628003266595)) (lf 17248542909) (lf 1603336999258325028)) (node (node (lf 1450129) (lf 3490135) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 16643981412) (lf 4094009381) (lf 4094009381)) (lf 127008023044291) (lf 139104396091565)) (node (node (lf 18143619768329) (lf 3473791) (lf 18143619768329) (lf 18143619768329)) (lf 12550824083) (lf 7583965261) (lf 811091)) (node (node (lf 4228128799) (lf 15436144742) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051482) (lf 136903762026649) (lf 3260675))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 12482838586) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1153025970829459616) (lf 131407143526599)) (node (node (lf 12013723795) (lf 3539301) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 139654620758136) (lf 7449485359) (lf 7449485359)) (lf 1486237360290627659) (lf 13503584177088541343790)) (node (node (lf 119307280490633) (lf 12080685108) (lf 119307280490633) (lf 119307280490633)) (lf 101716973740181) (lf 6107586579) (lf 141303956054201)) (node (node (lf 2214846489) (lf 12080783412) (lf 2214846489) (lf 2214846489)) (lf 855786745484361882) (lf 120410617757850) (lf 3244301))) (node (node (node (lf 1417361) (lf 3490115) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 1917000) (lf 128105521225897) (lf 128105521225897)) (lf 15235342531) (lf 131407546245347)) (node (node (lf 83418980732527781374738436) (lf 3408241) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 5436448837) (lf 140203773452495)) (node (node (lf 120407194837147) (lf 1917061) (lf 120407194837147) (lf 120407194837147)) (lf 3422871575) (lf 186922681647124) (lf 140754468831452)) (node (node (lf 12013838499) (lf 1917073) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 745503) (lf 3227927)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 136349643374616) (lf 99517145063587) (lf 99517145063587)) (lf 8523341855) (lf 15772475619)) (node (node (lf 1695879) (lf 3277139) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 138552827412566) (lf 837765199746654370) (lf 837765199746654370)) (lf 116561924366468) (lf 68727060930605)) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (lf 3959857203) (lf 14027448523) (lf 141303419347177)) (node (node (lf 10537361557) (lf 12483354682) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 1540278906820018198) (lf 17249067249))) (node (node (node (lf 1351813) (lf 3359023) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 102266661453876) (lf 96218610196643) (lf 96218610196643)) (lf 17248542897) (lf 61029808365607)) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 131956831289446) (lf 11611234469) (lf 11611234469)) (lf 1035945575395639430) (lf 9298240007368015970476)) (node (node (lf 31338296188937) (lf 1105925) (lf 31338296188937) (lf 31338296188937)) (lf 33538661834773) (lf 114912791199888) (lf 1859795)) (node (node (lf 4228112407) (lf 16107233392) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 136354006204568) (lf 3350935))) (node (node (node (lf 684626317392527492) (lf 3522871) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724719606218145800) (lf 12483067962) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1597507) (lf 1071984270166999206)) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 120410282221763) (lf 132507192090831)) (node (node (lf 7969822190145161576596) (lf 1089608) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 14295916739) (lf 140754200232120)) (node (node (lf 10805829785) (lf 1187912) (lf 10805829785) (lf 10805829785)) (lf 68723570860085) (lf 139103053766861) (lf 3162383))) (node (node (node (lf 1679493) (lf 3342661) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 17046683720) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734143692867) (lf 130307900334251)) (node (node (lf 99516339626131) (lf 3506545) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 13758980293) (lf 9372026984762097385646)) (node (node (lf 102815008776339) (lf 16644087928) (lf 102815008776339) (lf 102815008776339)) (lf 1396146674166186006) (lf 119311307530389) (lf 139104060407996)) (node (node (lf 12013887651) (lf 16644186232) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 1040463) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 810740302977712260) (lf 102265856147496) (lf 810740302977712260) (lf 810740302977712260)) (lf 17114325179) (lf 15772442787)) (node (node (lf 927837191354318982) (lf 3424597) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 15705260122) (lf 1417261) (lf 1417261)) (lf 56630151028807) (lf 13429788193594314162220)) (node (node (lf 118208171548823) (lf 3441021) (lf 118208171548823) (lf 118208171548823)) (lf 417827) (lf 16040714443) (lf 141303419314385)) (node (node (lf 12684894365) (lf 14228185172) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 118761685926086) (lf 17249018097))) (node (node (node (lf 188423) (lf 3326257) (lf 188423) (lf 188423)) (node (lf 783718705347707014) (lf 119858847760436) (lf 783718705347707014) (lf 783718705347707014)) (lf 17248526521) (lf 1612349146651181094)) (node (node (lf 5570224147) (lf 3490145) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 16108044400) (lf 15906250925) (lf 15906250925)) (lf 44535120437257) (lf 69826572574823)) (node (node (lf 10330428900450345582600) (lf 1187845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661720085) (lf 5839167571) (lf 2039929)) (node (node (lf 10805829783) (lf 16912539772) (lf 10805829783) (lf 10805829783)) (lf 105015911276715) (lf 121510733439179) (lf 3514795))) (node (node (node (lf 630801) (lf 3522875) (lf 630801) (lf 630801)) (node (lf 101716705222823) (lf 136351925076026) (lf 101716705222823) (lf 101716705222823)) (lf 5570617411) (lf 136905372803303)) (node (node (lf 29139004465171) (lf 3244397) (lf 29139004465171) (lf 29139004465171)) (lf 11879702699) (lf 129206509461699) (lf 132507192058031)) (node (node (lf 1269787) (lf 14362386518) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 14430134419) (lf 25502392428)) (node (node (lf 2617548835) (lf 14362484822) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 1135028616763703500) (lf 3293455))) (node (node (node (lf 918828892453732484) (lf 3342663) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438613270563) (lf 126458065109076) (lf 32438613270563) (lf 32438613270563)) (lf 55531042021443) (lf 131407411765419)) (node (node (lf 117110136316053) (lf 3473779) (lf 117110136316053) (lf 117110136316053)) (lf 11216124826914660876304) (lf 14832771277) (lf 62129856946225)) (node (node (lf 837756402579759250) (lf 17046741118) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 119311307415701) (lf 210015244632126)) (node (node (lf 29139809902627) (lf 17046839422) (lf 29139809902627) (lf 29139809902627)) (lf 16980091053) (lf 8523571231) (lf 3162395))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 116558433779736) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 1859683)) (node (node (lf 647199) (lf 3490121) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 139652204838996) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 1062978719843958954)) (node (node (lf 7822230220957683957892) (lf 3408249) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879686313) (lf 8707854109071898132676) (lf 1657386792661942320)) (node (node (lf 1946378261) (lf 10200743943) (lf 1946378261) (lf 1946378261)) (lf 8120639513) (lf 990909030104334484) (lf 140754603065534))) (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 11275108392) (lf 3154452519) (lf 3154452519)) (lf 1144019321196232862) (lf 59930162274341)) (node (node (lf 663569) (lf 3408215) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 15435874404) (lf 3288703013) (lf 3288703013)) (lf 98531217821735768159698950) (lf 139104127639757)) (node (node (lf 963857191810515078) (lf 3383707) (lf 963857191810515078) (lf 963857191810515078)) (lf 12148170915) (lf 7583965263) (lf 9445818464107209818288)) (node (node (lf 8117414157133615939732) (lf 819207) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 136903762043093) (lf 3219847))) (node (node (node (lf 1368199) (lf 3506485) (lf 1368199) (lf 1368199)) (node (lf 31339370061863) (lf 136351522422836) (lf 31339370061863) (lf 31339370061863)) (lf 17248428193) (lf 131407277777095)) (node (node (lf 12013707411) (lf 3424613) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 138554572243056) (lf 1433647) (lf 1433647)) (lf 1477224663142137864) (lf 69826438291535)) (node (node (lf 119309428007063) (lf 11274616837) (lf 119309428007063) (lf 119309428007063)) (lf 11363464594523139899412) (lf 5839151171) (lf 25233924152)) (node (node (lf 855771900802187414) (lf 11274616849) (lf 855771900802187414) (lf 855771900802187414)) (lf 855787295844221082) (lf 120960977617050) (lf 3227913))) (node (node (node (lf 630829) (lf 3309887) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 14630469704) (lf 128104984289445) (lf 128104984289445)) (lf 15235326147) (lf 131957033582760)) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 1053962173398221003) (lf 131407411994799)) (node (node (lf 10404224882845128286226) (lf 15435874309) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825524759) (lf 46734814781461) (lf 141304224653533)) (node (node (lf 87650737709102135901454371) (lf 15435874321) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685107373) (lf 745559) (lf 3227925)))) (node (node (node (node (lf 548899) (lf 3457315) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 126454038577176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705583) (lf 6913024067)) (node (node (lf 1695889) (lf 3178833) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 15705227350) (lf 129204361715875) (lf 129204361715875)) (lf 112163408068740) (lf 62129722662989)) (node (node (lf 2080579607) (lf 3506553) (lf 2080579607) (lf 2080579607)) (lf 8855234388183685070992) (lf 647239) (lf 132507192107185)) (node (node (lf 4093878293) (lf 12080021511) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 5839151127) (lf 17249067261))) (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 6912532515) (lf 136350717116456) (lf 6912532515) (lf 6912532515)) (lf 12819308721) (lf 13134568224772871192612)) (node (node (lf 1712273) (lf 3539287) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 16912449636) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 1135039063399416012)) (node (node (lf 31338296188951) (lf 3506559) (lf 31338296188951) (lf 31338296188951)) (lf 837768498751226002) (lf 7583965257) (lf 811059)) (node (node (lf 270367) (lf 1916935) (lf 270367) (lf 270367)) (lf 11584834534455803985946) (lf 136354006221012) (lf 3285391))) (node (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145828) (lf 116560715481146) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1153025970829394080) (lf 131407143526567)) (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 139654889193596) (lf 3154468903) (lf 3154468903)) (lf 113813212455107) (lf 13503584176538181550126)) (node (node (lf 119309428007061) (lf 12482723845) (lf 119309428007061) (lf 119309428007061)) (lf 103915996995749) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 2214830105) (lf 12482723857) (lf 2214830105) (lf 2214830105)) (lf 1548349) (lf 121510733455565) (lf 3260685))) (node (node (node (lf 1679505) (lf 3178821) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 16107044936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235375299) (lf 131407546245323)) (node (node (lf 86321931657363) (lf 3441009) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 7315529805) (lf 140203773452463)) (node (node (lf 102814874558611) (lf 16107044869) (lf 102814874558611) (lf 102814874558611)) (lf 4228177943) (lf 1531270608053633044) (lf 140754468831420)) (node (node (lf 15235063971) (lf 16107044881) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 712783) (lf 3277079)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 138548666662936) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 15504007363)) (node (node (lf 1433759) (lf 3342675) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 68726792429645)) (node (node (lf 84023517438318590189256710) (lf 3375485) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 14027448519) (lf 132507057856689)) (node (node (lf 12684861595) (lf 589831) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 119311441748167) (lf 141304224751857))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 12080185396) (lf 127004935774371) (lf 127004935774371)) (lf 17248542881) (lf 56631493189671)) (node (node (lf 3422724115) (lf 3408225) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 136354877866086) (lf 12684992683) (lf 12684992683)) (lf 1035945575865442438) (lf 1135037413930401964)) (node (node (lf 10330428900450345598996) (lf 1089543) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 29140480991253) (lf 131955422773392) (lf 1859763)) (node (node (lf 253975) (lf 16643981319) (lf 253975) (lf 253975)) (lf 103916399648939) (lf 1794139) (lf 3416479))) (node (node (node (lf 756683911430455428) (lf 3359035) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10920724719606218129416) (lf 126456320278586) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 4765294659) (lf 1044962122311188646)) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 129206375243971) (lf 132507192090799)) (node (node (lf 7969822186296669536392) (lf 14227767301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 14295916691) (lf 136904768684216)) (node (node (lf 10805813401) (lf 14227767313) (lf 10805813401) (lf 10805813401)) (lf 68723570860077) (lf 139103053766813) (lf 3211535))) (node (node (node (lf 1417373) (lf 3162439) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 117661971955796) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530236715075) (lf 130307900137643)) (node (node (lf 117110136283283) (lf 3359091) (lf 117110136283283) (lf 117110136283283)) (lf 62125695672361) (lf 14832738507) (lf 9372022478413690945710)) (node (node (lf 120407194820755) (lf 16912449541) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103722518) (lf 121510330785941) (lf 1153060608667254972)) (node (node (lf 15235113123) (lf 16912449553) (lf 15235113123) (lf 15235113123)) (lf 12685058221) (lf 1040415) (lf 3473689)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 11274879016) (lf 810742502000967812) (lf 810742502000967812)) (lf 17114325167) (lf 1053968771877191842)) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 131956025983066) (lf 3288703019) (lf 3288703019)) (lf 56630687899719) (lf 13429788191944442740780)) (node (node (lf 118208171532435) (lf 3473789) (lf 118208171532435) (lf 118208171532435)) (lf 417811) (lf 16040714439) (lf 141303419314353)) (node (node (lf 14832378013) (lf 14362001415) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 118761685926038) (lf 1157564759124410608))) (node (node (node (lf 319495) (lf 3375413) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 12080414772) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 17248526513) (lf 1612345298024710182)) (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (node (lf 12684992677) (lf 16644915320) (lf 12684992677) (lf 12684992677)) (lf 1477224663142154308) (lf 62129856897103)) (node (node (lf 88520954929301) (lf 1089553) (lf 88520954929301) (lf 88520954929301)) (lf 93089501971846011145191444) (lf 6107603027) (lf 3080313)) (node (node (lf 12819112095) (lf 17046683655) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 121510733439131) (lf 3547567))) (node (node (node (lf 237573) (lf 3178813) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 138550948364346) (lf 128104984289447) (lf 128104984289447)) (lf 97322144410151951708749891) (lf 132506789404841)) (node (node (lf 46731190509587) (lf 3309933) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 129207314800843) (lf 140203907735759)) (node (node (lf 32437539397651) (lf 14630469637) (lf 32437539397651) (lf 32437539397651)) (lf 846776247694688404) (lf 14698569923) (lf 208915598770236)) (node (node (lf 2885984291) (lf 14630469649) (lf 2885984291) (lf 2885984291)) (lf 11658617006051033448476) (lf 995415378645057692) (lf 3326223))) (node (node (node (lf 253969) (lf 3375433) (lf 253969) (lf 253969)) (node (lf 1342097980676988962) (lf 15705210964) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734412161093) (lf 129207851638955)) (node (node (lf 117110136348821) (lf 3506547) (lf 117110136348821) (lf 117110136348821)) (lf 11879702701) (lf 15906513101) (lf 62129856716849)) (node (node (lf 981871590655615122) (lf 139271) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639449) (lf 121510330671253) (lf 17181958382)) (node (node (lf 55528088969251) (lf 92369177608216) (lf 55528088969251) (lf 55528088969251)) (lf 16980091037) (lf 8523538511) (lf 3195163))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 117657945423896) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 6913040483)) (node (node (lf 9961593105864873607174) (lf 3539273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 119861129461846) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 1071985919098699946)) (node (node (lf 7822230220957885309060) (lf 3424633) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030833321) (lf 1695823) (lf 1657386792527724592)) (node (node (lf 4093878299) (lf 10201653272) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 990910679573102740) (lf 17114710206))) (node (node (node (lf 73733) (lf 3522857) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 12819341497) (lf 1603340847750594628)) (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 1917028) (lf 4094042157) (lf 4094042157)) (lf 118211393151171) (lf 139104127639725)) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 5436448841) (lf 9445818464106941382832)) (node (node (lf 1302559) (lf 1106020) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 119311441764505) (lf 3227907))) (node (node (node (lf 1630343) (lf 3522869) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 138550545711156) (lf 31339370061861) (lf 31339370061861)) (lf 855787295642878112) (lf 131407277777063)) (node (node (lf 14161191059) (lf 3457381) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 139654083887216) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 69826438291503)) (node (node (lf 88520954912905) (lf 11275378728) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608667668) (lf 5839151123) (lf 141303956185305)) (node (node (lf 1318945) (lf 11275477032) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 120960977551514) (lf 3178765))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 819272) (lf 128105521160357) (lf 128105521160357)) (lf 13624729795) (lf 136355080093864)) (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 1053962173263995074) (lf 140203773485263)) (node (node (lf 10404368998033204142098) (lf 15436128358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228276263) (lf 186922681647172) (lf 141304224522429)) (node (node (lf 11208532131) (lf 15436226662) (lf 11208532131) (lf 11208532131)) (lf 12685107357) (lf 745551) (lf 3277077)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522851) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 15704719384) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705567) (lf 6913024035)) (node (node (lf 1302663) (lf 3162451) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (lf 116561454579844) (lf 62129722662957)) (node (node (lf 5838675991) (lf 3539321) (lf 5838675991) (lf 5838675991)) (lf 1466419) (lf 7449731143) (lf 141303419363561)) (node (node (lf 10478020867438799962132) (lf 12080701492) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 12416622761) (lf 47834326425623) (lf 141304358969585))) (node (node (node (lf 1122437) (lf 3260715) (lf 1122437) (lf 1122437)) (node (lf 6912598055) (lf 138549740404776) (lf 6912598055) (lf 6912598055)) (lf 17248542905) (lf 1603340847750348836)) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 17046683748) (lf 7315365933) (lf 7315365933)) (lf 963883583311200390) (lf 1135039063399415980)) (node (node (lf 31337759301641) (lf 3539327) (lf 31337759301641) (lf 31337759301641)) (lf 1482805) (lf 101553901283135817486237712) (lf 679987)) (node (node (lf 2080595991) (lf 1917063) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 119311374647448) (lf 3293443))) (node (node (node (lf 79791760533807327459983364) (lf 3473719) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920688686960707141640) (lf 117660227125306) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1153025970560958624) (lf 131407143297191)) (node (node (lf 12013756563) (lf 3408231) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 120410416455883) (lf 132507192090855)) (node (node (lf 6789122479188201341064) (lf 12483338298) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996995733) (lf 14430150867) (lf 140754200363224)) (node (node (lf 10625473221738958618640) (lf 12483436602) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504365) (lf 139103053766869) (lf 3293453))) (node (node (node (lf 1286277) (lf 3227973) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 16643981384) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8338874188302428700867) (lf 131407546245291)) (node (node (lf 99516071190675) (lf 3457393) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 7315497029) (lf 8855513644349823500462)) (node (node (lf 120407060603027) (lf 16107217008) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973103820838) (lf 186922681532436) (lf 140754468700348)) (node (node (lf 11476983971) (lf 16107315312) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 1040471) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 139648178307096) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 15504007331)) (node (node (lf 1695903) (lf 3375445) (lf 1695903) (lf 1695903)) (node (lf 1053944578930204834) (lf 14630551642) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47833655337027) (lf 68726792429613)) (node (node (lf 87421443301523) (lf 3391869) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 16040730831) (lf 141303419347153)) (node (node (lf 14832345243) (lf 1105992) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 119311441649815) (lf 17249050873))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 116560312827956) (lf 127005338443943) (lf 127005338443943)) (lf 12685090993) (lf 61029808136231)) (node (node (lf 5570207763) (lf 3440993) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 138553901154406) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 1135039063399170220)) (node (node (lf 10330428896601853558792) (lf 1106053) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538930286613) (lf 131955422757008) (lf 1728691)) (node (node (lf 516127) (lf 16644104312) (lf 516127) (lf 516127)) (lf 103916399648923) (lf 6107586587) (lf 3449251))) (node (node (node (lf 237585) (lf 3391803) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 15704997946) (lf 97318121824421) (lf 97318121824421)) (lf 5570601027) (lf 1071984270166769830)) (node (node (lf 29138736029715) (lf 3539303) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 129207314784459) (lf 140203907735783)) (node (node (lf 7969822190145161576584) (lf 14228168788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571364) (lf 14698602707) (lf 1153058409375531192)) (node (node (lf 725166411895472272) (lf 14228267092) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860061) (lf 139103053717709) (lf 3244303))) (node (node (node (lf 1679517) (lf 3211591) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 119860995244116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412128323) (lf 131407411962059)) (node (node (lf 99516339658901) (lf 3391859) (lf 99516339658901) (lf 99516339658901)) (lf 11215841098488869093392) (lf 15906480331) (lf 1974385)) (node (node (lf 120409073901723) (lf 16912523388) (lf 120409073901723) (lf 120409073901723)) (lf 1396149972701069334) (lf 121510599237829) (lf 2089087)) (node (node (lf 8338730055520019054755) (lf 16912621692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685058205) (lf 8523571287) (lf 3490073)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 116559507521576) (lf 1368103) (lf 1368103)) (lf 17114325151) (lf 59930162520133)) (node (node (lf 139273) (lf 3490133) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 136354072559706) (lf 3020251173) (lf 3020251173)) (lf 56630687883331) (lf 139104396091627)) (node (node (lf 711652314142883974) (lf 3506557) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959840803) (lf 1071971074416656582) (lf 9445818464107210014928)) (node (node (lf 12684861589) (lf 14362402902) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 972895731106496662) (lf 3162371))) (node (node (node (lf 581639) (lf 3391797) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 126455917625396) (lf 1384489) (lf 1384489)) (lf 17248526497) (lf 1612349146650951718)) (node (node (lf 82814444134824463330082835) (lf 3195235) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218149) (lf 16913350780) (lf 15906218149) (lf 15906218149)) (lf 12101424440460528091144) (lf 62129856897071)) (node (node (lf 84122774184073) (lf 1187973) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608782372) (lf 5704933443) (lf 25233924152)) (node (node (lf 10671579287) (lf 17046757502) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 121510733373595) (lf 3383707))) (node (node (node (lf 368645) (lf 3277117) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 139650460008506) (lf 128105521160359) (lf 128105521160359)) (lf 13356277955) (lf 136904835915945)) (node (node (lf 46732801122323) (lf 3342701) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 129207314768067) (lf 140203907735727)) (node (node (lf 50031738724379) (lf 14630821978) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 14698569875) (lf 25502392380)) (node (node (lf 3422855203) (lf 14630920282) (lf 3422855203) (lf 3422855203)) (lf 11658900734477227884572) (lf 1135028616763703452) (lf 3358995))) (node (node (node (lf 385041) (lf 3408201) (lf 385041) (lf 385041)) (node (lf 1342104577880981547) (lf 131955623329876) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 55530505183301) (lf 1071986469458690250)) (node (node (lf 6641530511650192507012) (lf 3539315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702697) (lf 14832738501) (lf 1657386792662171728)) (node (node (lf 981886983952621714) (lf 1187847) (lf 981886983952621714) (lf 981886983952621714)) (lf 8120639541) (lf 990910679573217476) (lf 140754603065534)) (node (node (lf 55528357404707) (lf 98966247473176) (lf 55528357404707) (lf 55528357404707)) (lf 139100905971885) (lf 8523538463) (lf 3244315))))) (node (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 119856968712216) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 6778806339)) (node (node (lf 1302673) (lf 3244363) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 14362116182) (lf 129205167038635) (lf 129205167038635)) (lf 97926681115943859833552900) (lf 1941613)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 16174686381) (lf 5436465223) (lf 132507192107241)) (node (node (lf 2214830101) (lf 11274616839) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 1761367) (lf 141304359002361))) (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 6912548903) (lf 15704850472) (lf 6912548903) (lf 6912548903)) (lf 12819341489) (lf 1603340847750594596)) (node (node (lf 1319057) (lf 3473751) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 16107044964) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 139104396091597)) (node (node (lf 18143619768341) (lf 3441023) (lf 18143619768341) (lf 18143619768341)) (lf 12550824099) (lf 62127843418185) (lf 9445818463007429755056)) (node (node (lf 2214846487) (lf 15435874311) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051498) (lf 136903762043033) (lf 3252619))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 139650057355316) (lf 26940786647049) (lf 26940786647049)) (lf 1153025970829459632) (lf 128108608413863)) (node (node (lf 10403111059) (lf 3506533) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 138555109113976) (lf 4228259887) (lf 4228259887)) (lf 1486230763086635074) (lf 13503521126143398363182)) (node (node (lf 119307817394325) (lf 12080021509) (lf 119307817394325) (lf 119307817394325)) (lf 101716973740197) (lf 6107586627) (lf 141303956185273)) (node (node (lf 2214846493) (lf 12080021521) (lf 2214846493) (lf 2214846493)) (lf 846779546229620890) (lf 990912328639266970) (lf 3195149))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 15435874376) (lf 128104447385737) (lf 128104447385737)) (lf 14161600707) (lf 136355549880488)) (node (node (lf 83417800140907063963435012) (lf 3375473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 1679437) (lf 140203773485231)) (node (node (lf 102815008792731) (lf 1916933) (lf 102815008792731) (lf 102815008792731)) (lf 4228276247) (lf 1531270608053633044) (lf 139104127525053)) (node (node (lf 11476967587) (lf 1916945) (lf 11476967587) (lf 11476967587)) (lf 16980091067) (lf 1040475) (lf 3211543)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 131951596797976) (lf 95119098552483) (lf 95119098552483)) (lf 8523341871) (lf 13060754226330580041762)) (node (node (lf 1433735) (lf 3195219) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 136353804124246) (lf 129205167022243) (lf 129205167022243)) (lf 954875284410613892) (lf 68727060930637)) (node (node (lf 5838659603) (lf 3187075) (lf 5838659603) (lf 5838659603)) (lf 434227) (lf 909391) (lf 132507192074417)) (node (node (lf 10805813403) (lf 12482723847) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 5839052823) (lf 17249067257))) (node (node (node (lf 1220741) (lf 3309867) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 139649252048936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819243169) (lf 1892455)) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 15705358438) (lf 11879686315) (lf 11879686315)) (lf 1035941177349128326) (lf 1080994218401956012)) (node (node (lf 18143619751945) (lf 57349) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834789) (lf 132505178595533) (lf 203416228479026)) (node (node (lf 253979) (lf 16107044871) (lf 253979) (lf 253979)) (lf 11584834533905444192282) (lf 136354006220952) (lf 3326211))) (node (node (node (lf 79791760605864921497911300) (lf 3506487) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 119859250413626) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153024871049330848) (lf 1071984270166999238)) (node (node (lf 14161240211) (lf 3424615) (lf 14161240211) (lf 14161240211)) (lf 7449468971) (lf 129206509478091) (lf 140203907735787)) (node (node (lf 7969714099905612644488) (lf 589829) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 99517816152213) (lf 14698586323) (lf 140754200363192)) (node (node (lf 10805829789) (lf 589841) (lf 10805829789) (lf 10805829789)) (lf 33539064504349) (lf 121510733455517) (lf 3326221))) (node (node (node (lf 1417349) (lf 3293509) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 16912449608) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 130307900334283)) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 14027432139) (lf 9372026984762365821102)) (node (node (lf 120409073885339) (lf 16643981317) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973103820822) (lf 121510599237843) (lf 1153060608667254972)) (node (node (lf 12013854883) (lf 16643981329) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 712735) (lf 3408153)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 774711505958748292) (lf 98967321215016) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819325087) (lf 15772442819)) (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 126458467762266) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56629748359235) (lf 13429734148748914294828)) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (lf 483379) (lf 13893198023) (lf 132507057660081)) (node (node (lf 10805813397) (lf 14227767303) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 118211661586583) (lf 17249050865))) (node (node (node (lf 73735) (lf 3309873) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 117659824472116) (lf 127005338427555) (lf 127005338427555)) (lf 12685090977) (lf 1612349146651181126)) (node (node (lf 1812127763) (lf 3473761) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 139653412798566) (lf 12685025453) (lf 12685025453)) (lf 44535120453641) (lf 1957999)) (node (node (lf 10330428900450345598984) (lf 139269) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638464533) (lf 1728595) (lf 15168323762)) (node (node (lf 10805829787) (lf 16912449543) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 1558295504352788506) (lf 3482023))) (node (node (node (lf 368657) (lf 3440955) (lf 368657) (lf 368657)) (node (lf 128104447402149) (lf 131953878499386) (lf 128104447402149) (lf 128104447402149)) (lf 6644342851) (lf 1071983720075411622)) (node (node (lf 46730922074131) (lf 3178861) (lf 46730922074131) (lf 46730922074131)) (lf 91277957943850287122169894) (lf 120410416439491) (lf 132507192058063)) (node (node (lf 7969822190145161560200) (lf 14362001413) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571348) (lf 14430134467) (lf 2072701)) (node (node (lf 1335331) (lf 14362001425) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 139103053717661) (lf 3260687))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 14227898452) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 131407411962027)) (node (node (lf 117108525703317) (lf 3424627) (lf 117108525703317) (lf 117108525703317)) (lf 11216124826914795126800) (lf 14027432133) (lf 62129856946257)) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 121510599237781) (lf 8523735103)) (node (node (lf 1351717) (lf 17046683665) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 8523571279) (lf 3522841)))) (node (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (node (lf 2751782947) (lf 117659019165736) (lf 2751782947) (lf 2751782947)) (lf 140200551866543) (lf 59930162520101)) (node (node (lf 270353) (lf 3539285) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 138553095848026) (lf 4094009387) (lf 4094009387)) (lf 56630687948871) (lf 132507057873101)) (node (node (lf 963853893275631750) (lf 3539325) (lf 963853893275631750) (lf 963853893275631750)) (lf 3959840787) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 14832345237) (lf 14630469639) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 118761685827734) (lf 3187075))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 15704948788) (lf 26940786663461) (lf 26940786663461)) (lf 17248493745) (lf 131407277777123)) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 17047568510) (lf 15906349229) (lf 15906349229)) (lf 1477220814650114056) (lf 69826572574799)) (node (node (lf 101715094462613) (lf 10200743941) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608782356) (lf 5704933395) (lf 25233924152)) (node (node (lf 12819095707) (lf 10200743953) (lf 12819095707) (lf 12819095707)) (lf 102816351084699) (lf 120410684874907) (lf 3178761))) (node (node (node (lf 368669) (lf 3309885) (lf 368669) (lf 368669)) (node (lf 128104447402121) (lf 14227767368) (lf 128104447402121) (lf 128104447402121)) (lf 13624713411) (lf 136905372803241)) (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 981897982156300482) (lf 140203773485287)) (node (node (lf 50031738740763) (lf 819205) (lf 50031738740763) (lf 50031738740763)) (lf 4228325415) (lf 8043744303020015894674) (lf 208915598770236)) (node (node (lf 2886000675) (lf 819217) (lf 2886000675) (lf 2886000675)) (lf 11658900734476825231388) (lf 1135028616763637916) (lf 3522835))) (node (node (node (lf 647185) (lf 3424585) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (lf 55531042054213) (lf 1071986469458690218)) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849705) (lf 15906480325) (lf 1657386792662171696)) (node (node (lf 1286173) (lf 1105937) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 990910679573217428) (lf 17181958334)) (node (node (lf 55528894275619) (lf 102264782405656) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 663585) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25ac4a78bcb12bd2f463fd89110fcd0e965d8812b000a25bc5f2894306ce25bc0148027074a2f425f7c5d50ed10e964b7840302b20e944bb840917dd0e96201815917da0e945f7caeb12952c2649c89310aaa170c2e485a103861e1423284f30a2e2c242704bed871a07145f7844907ee2fb25f5cbeb0e812fce4818bf1922e24525f7c78b17db1cfc4b98beb92062f863d989150eb92ec64ab8be112de0014095810717612f8e2d18752978f168c3a84b758056009c5ba4bb19762250c5e3836d0e5600ac0148025049e20743d988c10c52257a5e3c029004a2f0642387bd17c52ede1c8874e97632f044a3802b004e00945d889630cba0e545d6874f0b46254c4a78799176e25aa5e0c029004e0c3c1a0836d15e620ea5d8c39b17821cac5d8865f12be253c5e3896a97d310645754bc18056009c1b68bc1108e168c3de8953112a15b25f3c7b311992f064a7895f0c0a2f025f0c00502562f825f2c029004a0cee19d824e97c7206c1274be197be2e963958ba497bf0db45eecb6d108d2f6e184844e97b324e449885a10956193404c8783883a1e0a002c10d00092f5e5b8833c97ab13742e448458f7621125e9c39b061209ca5e8c633128d2f3e3d98bcd92061cfa5d7c3f900f118ce3a08903122e20f41a0400592ae00144a1821d02560da41b5863312de2ebc32f865d129e257c4b58963179718145e34bc98f7222725e3c02b005200942958bc5898621f43d988c10c512f0e3ca8750978300ac01480250c5222fc46087bd0f6623cc43e872f097e14dc249859c977f15ac5dec8c511de226a5ddc3411773227445d8842975f049449c89310056009c012802307362ec44b18051129e09cc184896b12be2ebc4a38bad0b46254c5dbc52b098615b45dac87d1767245c44b4bb1805600943a7878f0f32253c4bb896b0a561ae42618779174221ea5d7c02b0052009c0128341107a21043d987b710fa231425f86290926180c3294bad872a1d4a5d5cb2110812ea635c8743174f1de44808ba192462482319c21d0c662e844b1895f173318145cc4ba1805600944a7874112121edc44084bf0926194c3018ba48c67250c01580251742258c3a089090f6e22044a784bf0c662e965cc895e97471a244af4ba18056009432d894f12d61d0448487b711022e7e29584c2973b18dc5cdcb5b12012e6601580290c522ccc3a04b97920a2e5648388ea97271eac0b24b91893218da5c7c6050c512e2e44088ef12112e0e47f881697032e343a74005821a00125bbc7bd10a52db63de89010e8121de3c58768905b0c443d3c029004e0d0219dcb8110410016416812b035a041c1b4836b044e088c5bb8b8312de253c4ab805b126e00ac0128005000224bc19d80850fa61f543d187a70ff621dc5b6816486770bbc0e28029004e2d9443d887d0f7a1ecc4298921107a2e3c1d3833b1296251c5c583e10722113a5c7c2ef038a00a401383cb1716113c5c6c3910682251a5c5c78f0f3225dc4b58b898d7e1de25c1c1ad0256088c113894f17062e1e49b802b004a001449780850faa1e9c43b87430946242c25f8b858f72220a5c1c12b16ca22045c0c7b712121d025bfc49f16fb143c31b4b7b87222de63cc874e96ef24dc0158029004a0014497825310461ee4441894f16ca12fc04284a30faa2dce47f887696df1d044b7482d80b606b400082cb105a05940958107126e00ac0128005125e04341138b6f12de2dcc04287d50f4e21dc3a184a312121edc44084bf129d2dd629d856a96e704ac3a189090f6e22045b2894e96e31d04598cb3110792dbe4ab893700560094002892f129e179404287d50f4e21dc5b6c4a3097e21f43d988970056009c2da856796a2159c4a94b65805600945b24b6b87ee113a416c2cb00ba000c3d5c7ff0f5620b413d4b698f162d9e1fb876a96cb12fc28384c296c723844164b6186220f4419e4b5f861e0de411383410c762d7641d8b5b9246232a5acc47f0c512d5e302862696ab06842ef84f30a021a0a5a9c68f0d22019259dc4f316752d462a685a30b352d1e28d8b46969f1bac28d8098969b0a3c3424b4b846619743294b498d9a1a125a3c2eb01312d163c6877a968718540104b4182de05dc0ba8b4100420a0c1448079099a02625a0c16f02ea134426b807904fe026259fc4f5056a01e259ec92310352cee27a876896731cd41da85c2966f1b6c59ac7890ef52cce4608b31922e240a088c111021e2b92597c84d165b23bc4684b2b81a615a2594c4210f092c9e0bb85c2964b105c1e14b2392121894590c7b711892c7e086836e963b11fc2b24b1b844e0db258cc5010cf92c5e3088736962b1e840064b1381ba15a257bc00d040e2bda588c5d100f12c3e1f88aee961b0c9c1948020961719fc34282bf09ea01e2584c6e70dca0262583c7d3160b0194581c7a30f8d1e763ce800c9603185c26e868295ff1a1457ec6170c32008257dc0e515f3003457bc0650f3a243c3e24af592022bce491884695e3232c31b4aef8d4a1a8c03c4aed89b61702575c32107c20f0a574c4090ef12b9e26b846c95cb08ac1168ae3801a02143d089110fa52b863d18adf8fa6021256ec75915b71ed448c4ad98e5e1cf4479892312012b5e231845f0cf92b562ab855900412b4e119865295a308441ac4acf81f21602566c02f018206440bc808700f1) (q (ReplayFast.packedGroup 6 0x2b843e3479f8b8227723cec79f0f39325e39d80e3192b242c5e485689927038c19f4c9188fe18945de8564991f15545844c8d810a1b1c3ec88b111c5322e5d586269913117c278848e990f153c2e14bef8f2e32145d786a717dd32163b6876b0bae308a641c60515661b3455d4c818eba244c63fc7bd12422ba263ec0c902392ebe1fd8bae98f71b6411b865098f32cec26f4c778ef61dfc20e8b46989712ac6254c75803e12a432786530db208e2639c4fd091d31c6034806b01561acc3934c6f98d61aa43538b1100f231b61fd876c98d71da43b583f9162131a61c28c67809204e2632ca930b462a0a631c5e7153931862aa85c90b82168406385d302f12c462e98b1098bf1464288872498bb0fdc1ab4bed97da240a609c19b0a02304a62dc309088d3166599873a98af0c0c13a4c558ad6225c3d98c5392061cea628c927189f303c39d4c4d91de22025d3cba70e75312e36b864e9893087432b4c479766240a622c603043a1942621c3970ea131061cb874e986318443274bed976615b25f2c75917b32e844894ba58b4e1d4a5c3c7bd119618ea5b2c6cf1689253e48c8758914b248c45f48a1920e2292430c9231141214e5ad88be8feb19641b34001821a00023f9c7d711c221823edc49b0c6d1ede2a78736825717343b84001800204ac4b78389097b00a4013830f0c650006083812b12de251c08587db000212f44bb8025004e0e0c3f98139038a049439f8901120624243de87b30f6e214c44b88811702254c4a787f5174a250c201838d08920f2c5f6494f92ae153444081c5127224c40118963186225ac4a78b6500a2250c1c683090cb61134139841b17b12d964408b6517ca088c5c34ba5838a0e0c3fa8ba51862250c4b58bdb07960f841d4894a97b70e345ed44bd804a009c095896f070612f44ab47db8fb6255a56acad50e6d1f6e095896f07061cfc48487b711021f6c4bb8791186225aa61fc02b004a2e7a618c02b004a30c261ec32107c20d525d2c38317491fd61138be48fb70094013812b12de0e0c25ec73f12161ee43fa813912121edc4408107097917fe1c68309088912f601580250bfe179c4ad85550b42124c25e47b1810a1ec43ed412b821a04aa61dc3d1075130d64658c27924621ea5c6c7330cfd24de0bb85c886cf258c612895e8257255c083893702560d9c1bb874f181a253c2d189530056009c012856d112e1ecc43e84c30a5625ac32f8b8c981b0ddc3a84367981a168c4a9894f0056009c3cc836712d530363c789770bce309a5c6c37f128524de4ab8c35171a168c4a9894f126e2e0601580270ad924de44b889d0f661ee442189370e9e2e041c88c3a926f21f440e802b00520094606824f126d30ee1878946971b30d44ab81070fda251c187802b004e2d445c68953108630e63dc889d0ad930de22e84ae986b255c083802b004e1e543cc897312d62d444a9856d11321ed448c8ba30eb130ce187834098632e7c4a74c2f87da1dc2616c177079120961fb876c8f771eec412481f920e207a613cc270b3530ae610875c98532efc5ac4c278aaa256a000c10d000130960158029171d308e3538c1298432b6c41f4c1f95b6226260ec6b91833181431b4bfb8c0a18ea5e2c6050d7218e25b7c8c11039208628d87248fdf1ba43bd44bd897a253a2b3c2e701310d9e2b6852b113218041b1c7b511690d8632c874c800b124c31b400192ae00140d68027004a0d8c1b0836b06ce00043f785668fe71fd43dc890b0e7d1fbe0158029004e009409c87ef0fe61ecc3db883d104222045c0824f129e24de4a184c30cbe2f12497c85b07b91fb61c887508003009c01280010acf30644b7405b922e20f2000c05b126e0004497878f17f50d8e0028027004a1fb42b3836306d204e43f787f30fea1ecc3db87b9107a22044858b6f129e30345c0c029004e2e02606c02b004a30342618bc58a5625aa5c6c029004e2e343a845678fda0014083802b005200942b3837706fe0e0c4a1896f0e9e2ffc32f8963129e257c4b5852b0c0a2f12460c9171181304e35480788fdb00140d68027004a304c1b181390fda1fd43de87b91242242c60e89770f1e2dba60ec05b126e000449787790be2179c1698c0698370e6c3a94c13800a041c0138025182625dc3c7896f0706306639f8139182f242c60ac8bb0fe9304e01580270ace0e0c4b787950f3225cc4b58b5112a615b444a889711321ef43d987b5124222cc48c87790c021bdc3ac45678056009c01281390fda1fbc3fa87bd0f661ee442388971216159a608c6b90ef1303e3da89048ff3243c3fc4c0d8cb2197c4b182271285302e28787788acf0db439f872d0ace25ba604c3210785301e04281650fa61fee48887fa800b04340024c058d122d5a601c3ed07852f2e015802717952fd64848b2d0c712f2e29c856a97631edc4104b0989b617221d2c4890af900165d88957074a100c002812b035a0564083805b126e000449783671796258c5fd81c50052009c0128b0912b62fd4600c78f17ff19745fec39b0e9d2f2e201815900b624dc000892f17962fee4bb8409081e058c3fd87a317f31f4c2f88084979707140148027004a1e3c584895b17962fd64a18bf5128e0d045fbc83d0f6620741274bf58f1e00a401283910ea2168c1278953104a2dd43dd889e979707141cd844d0612) (ReplayFast.packedGroup 6 0x2d0e2018778912f35fc4fc856f0aaa1cec4808923108e240c48b88970152029c0448087127a26042cc8b4306ee0e041c1837d138a27044e483f7022e11142118c3d0642084439b846900412d0e083856f0aaa2d0c1b7830d175234da5a1c1070ade17344ea85550152029c2018409139a0f9c2228d1b022e2d0c6b383709a37021c4c0811d18fa031c1e14b43927a260408b8399138a089c4f284a91686346a6bfc56f0aaa1cec4808923108e166c664c1071991359e49e8981061a1cb418783170ad227244e680d307da1cdc1ad846903d60082664c78b0efe33fc6644cf199e21cda2b7c06700d6176c4ee8d7f0ade27846d489f10152029449e898100d6153469f85990b36369c4f284a9091616043a180d3017e240c5a18021122e1cdc41e830d03de0c8c0f48d49139209ac6b383409b4f15bc4ee89e11b4e36a44f885e713f215342cc84931a7e181439e890911de23446d8c6370d6e36be3c5877a9b5708141a048a7965a229a5b6cb6d119536a62b78da91b5627e43bd8d550ef636043a687511b5b0e6c3314cf38cbe33ca6bcc0ab015235e26d5c5e713b9330605480a7198136a63ca8da780ce01ac2ef4da58d12327a6c4c0ab01521a1c6c487209b4708cc3284da18d6e1de26cfc9290e06367647788ec99e733cc31c4d9b8936366629584ba9b2f0c8439b4d95961a0a42623c73b188e15926c9c3250e6d36462a685989b1f126c60c4b6b8152029c1c88b6a8abf006c00f855e9b1b2bcc44a436b86d618f26c5c7d50109327e64f873a973b2e7439d4bf397e61cea67fc37d19fe27222b7c9dd00ce01ac2ed85df0ade16946bf4d798d6e362a2b7cd790ade27c42d18d7e9b1734043914d898d9a27a26c3c8ef11a233be31b860513c115be2f389f9138215bc6c389ed19de242448289010bc623bc483892313b2220445a884713a2168469f852b09261e2c30084c10efe04a4664c403083233226c3c5e71a5f34bc4fc4d85810a1f5c4708807039935e66bc85e713f1360e35b87229af70e2439f4d799af627346bf85a313e234fc6bc4d818dbe27a26bcc1070f161dfc18b84031af135fe2f189d89afb02a40538403089935ee20c87b38f661dfa6bccbdd06dd35de4858d758c0222e645d88b89adb021c4c080f901e604726b5c4190f6535a600e817719991ece3c787b313d2339636787848f6735b4044808700d2019c3c287b307820f0c6b5817b19ca006c6b487369ad716ec0bb8d6b0e6d35ce5f987608f6727c43c587b29ae3041c1b74d578e6a137458083bf0b911ece19089c906fa260449e8b0d0e6a01ac03389f50bbe27a426e85c90e7a0efc4818b010f661a1c6ab4d6d930201ac033893d0eca35b439a8b0d076a177c2e48d6f89ba27a26b6c765011601ac03387910bc2177c2a787850e6e35ac00e81770b920f2433c84e09ad7022c0448981127a2d0c57e86ec9ad319dc1494d67840a271269ec0a7014a0e5c2d48d3c9acb14dc39b4c2b98560cf26b1c3d10eb935862a887369abf041c0684d5d8e761a1c64f47bd91961ef44898758999333244e64d5b8d0e35543914d598f66355e48a87589aab1b3c4f44b3d8e5e093c59e88f29aa71cf43448c9e9aa30f2c5f54bcf979e24523dac921124e1ef43da8913119e1d6434489ed0cbe19644e289e51a9f181465a4d4d96b6244a6a5c72b0c7135260438981027e02fc08e4d478dfa35164908d439246239a6a0c4030796111269fc0a7014a0ddc1be8383139227042d28d3d81f2055a69dcbd90eb934e664f873c9a6f27a458b89e49a6b2fc44594d338cba27125a6c6191699336e2498cda9a5b034c6964d3181e60d6a697c78919bd34b623785809a5733d439b4d29840a2d5a452c8a5108d349e33b83c89a4b169c6214d2392021cea690c0ab01521c943b187209a3f19643924d1d8d0e189268dcb0d0e6d346607183409a2f181468ac2270c71344e113872f0c722f9e5f388f49a230db44938d0f920e212a686c9271a17241c4674d09840a0cf45d58b589a0f0df439f4d05992a1d02681c6110cf9340634e89e899ff02a4053837716d533f603580670bc122761ce85ac8f73227466287b911e133ee4548cf99176213a67bc14b0286034267ac01b003a186a679c2271389337e66f89e899e32bf44f44b43930224f43098b4299df0e0c39f436386c62412676c3cb0eb933ae1028b8e99d30e444e44ce790c22402672c08700ce033c0bd4ce380ce24f4062810299c310943a84cdf815602a4367869d0e45337629c856499b71adc31b4cd98aba05e266bc5cd0b81335635b877a99a70e543a74cd18a7215a262ccc590c4d333e5998626999b13842e44ccb8f121daa5cfc47f173d332618b836e95b72b6c4614cc78a561bf2662c52b0e09330e24d863a9983100c204844b07ce273265fc47d0c4932f62a1879c9977029c0528087130203e41ac814d064a048a65cc46f0b0532de3438770996b089c31d4cb38a7a14fc57c4cb186460c940104b95972a1fc258ac5a313a211fc4ea47a192221e823d1c7a308f22c52583cb07010932be1518704995b04342c84cab89362bc629586fd11ce248c5784ca9861e0dba653c53913b1329606f833e994725f449c809b0212042c5724ca1843a18e23e2c7c500c91e7e2f3879e993f2b744824c9d8832112a64dc0e30ad1326623f862495c3))) (q (q (ReplayFast.packedGroup 6 0x1ccc301810710a227442d389c10b9a275449e898115fa02fc4f08b151b7e1ecc5ac81f71242272418780e306f60dbc6c6856c92431ed4462c3f706b51ece45f88c5124623bc423889b0ada1594071872d13920dbc1bb8c5c8c932604045864908d2370425746498f6a15bc4ec8555011224f44c0808b0e6e19242e48dbd07760efc58687b3095227a43428b010d3a1bc2324c56f13b215543da800513e21cdc42880a9014e02240438069127a2604045806b08ca13842578b0d0c9227344908d210ece1d8c6d98423089524864e889ed0a5626040458465095e01ac27084930d6e1b7c4fc89e115d22c544908c2709751fc648387f090a315bc4ec800513e21ed42aa85990926166c2e6885113a9220e1b78cf9110521460438981011601ac3ca8b6b0ea227241ce839b1382047463e89c501c6371c39b86030c2227844f2884b840a2d7a3dac7b5000a27c44ec806700d6168c2f047b593ea276400289f10ade155403480670b36041c67e87b51392214466489cd0802358c48c8907109633c44fc8dcd0806373e3c7877e9b9b0c3c1b783771aff1e3c3a84cf1939a358c48c890710960c3c05480a70112021c3ba840908460dbc1bb8444999315bc4ec85550b36166405480a7127a2604586846508ba17242c083b50776352422248518ade00144f889f513b215542cd87b5127a2604428811719e124b63cc836090a3272418785550b36041c044808700d224f44c0808b00d6270408e837b018e37344fc8d7f06de2124428891710ce24544968d630eb21d743bc89cd0d0e0f2c35b8d69199234826bfc08b00d635fa6e6c5550b36031c6e647b58ade33f400289f113b215542cd80871302022c0358d3d023a31f406387b513f2373639b8dc70b9219d46e5c78f0ef51ed62aa859b018e022c03587b51aff100c2048d7f13991ed62aa85990f6a36c63cc87ec9aff35a41e487370cf617223dac9f5092635fc3bc83910ea61ed44f04d7f93da155435c8dc513ca12a46bf4da78e5a15a268dc6890f7a3072677c4c1123221fe483887e800b27646778db113f227d400289ed1a36369c39f8897815602a40538903120a245c4838915124e1d643ae868707961c8c35b88970ef1346e4fa8da71a36001439f89ed1206245c48a87590d0e15bc2aa808900d224f44c08d8913d21c343088d209ae3100c6b84d1b9b4e36c44fc89f50ade15544f28dcb0e7a240c484891711de2454468875d13c20f2c20489cd080618143bb80a9014e111431c8637044e124c4e285a10732346a6e5cdcb020e36c44fc89f50ade15540448069127a260404585a10e7e240c4828917120e12bc48a892708d21d643bc86870d6e34844f44dcb93ca36c44fc89f50ade1554044806900ce24f44c0806b0bc234fc39e8903120a240448b89071246245449388470eb21d743bc837306de1a1c1e586b7044e0c3418789e9138a27241c68d2106ae03cc57e4d6f81e60d5a677c9d9000a27b46d889f90ade155467785990b4235bc3cb89f91af22e9a6cac86710a133be2b78db1000a27b42aa86490ade27e4044808b19de1adc379869d13ca124c4c0808b0e76242448288ef120e234449386370c062ba439b84af1aae2732677c9e5092615bc39d890911de23446ca87631af233ba6cac08900d224f44c0808b13d2348430b84ae9a431cdc33e867f09ba07c46ca46498ade15540448069127a2604045806b0952192439b8b0d1b7a1724270869d0d9a19fc0f882908c9319043248d209b93041c2d04db1800a27b46aa8db09b8f00740638ccc9b6300144f68c618f221dea002c56f000a17344fa8d3f1aa6278244bc403089500164f480050ade33f444b873b1202248c423890911de234439985550112021c49e898115fa3184211817707ce33262e4867b078d318630889e50c0615bc2aa8cc90b42124c6d840058ade33f444b873b120a241c493890911de23446df8603010e371c4fc87850f661adc4f486110cea27940028c609b8f1de46e2c6b91b8727946e0c61113d136fe399856f011201a449e8981080636e44fc8409139a0f9c1e183c102ee07cc57e82929b73100c6bec78b0efd35be20180a9014e10244e683e7088a050c68d48978ade15546dc87370ade15542d0810719fa225c05480a7010e26041868c7d02861cec4808923108e35bc19089c906fa0dbc20183e7088935be2aa85a1020e03244c0808718fa050c6be8d6f18c135f6186893d13022c3401089cd064627241be836f081235f43c589f89b7b021c0338dbb819a05e26dcc49313aa1cec48488ef1102274429584bb08fe27826dbc0e30ad936d600e84a9023a16826d9c6df0ef5361e3028689193135ae35b867e9a6f1adc37e4897912e27d42b78d371ad6279439d85550b3212a44818901122e248c48a884713d218446c3837d1afe27226d4c47f0ad9361e4f48611020e24f44c0875d079635fc4e48d63061e27341b78b0d08060f0468d828f022e00826bfc93d130232c439b4d6b9a6e041c44b89f50ade15542cc8d7f13f2369c39e89011b0e248c35b88470f0a1dec201836f062e35ac4e64da780ce01ac69f85e09b0f124c6c389089aff124c05480a70d721cec4818909120a245c4778907122a2344493875d0c7a1de457483cb044e100c4e689c51a36359e1cc84449a6f15bc2aa859a912f15bc2aa88970b35) (ReplayFast.packedGroup 6 0x255435b86b914f229ec308864f0c02194425584a9038a39546958099161a38fa73ac4fb14fe297c5788a831c7a2a041f3852b0e76242447788ed1cea1bf42f68b4114e539d61f38e751d0717b45394e758d7229e453d86110d6e13ec53f8a5f0e76241448388b5121223bc476852b133227544aa8601038a111417782fd04b61c1432b8687095612a45c68099161a39d271fce3f078538f657884fb1c791f3603288b10f9939f639486249cf3313c4754e7587860a3c71fc17100412bc63c58a8109f629fc52f873b121223bc476852b0f0a1adc73c48e78b62166a27dc39b1cea13ec3a748cb91da23bc45b44fb92aa27541cd8e751cfa2a0427d8a7314be197432f8a7714f229f424d8af11506307446688cb122e248c48a88e71c7d2bc624d860512aa275473e8a810d121df435b8af09d03232c49188e7198d39d627d8a730f1e38d62f68a8289f70e6c73a8e3513aa255452f84fb1cea0e6c73e8a8115aa29da73fc4930b312b562958ad49cfb0f9c3b5876d088e112415c8501033601e273dc39b0b4e1d42712ce250df939d627d8a5f0f3229f42958e749cf31bf473bc68914ed39d63ca8a810f3229f453b8ad58d1233c227dc39b13aa255435b8ad51cea29f432f83090e3e111c39283e507c613ec03c4e758d6e1df454186b917fe29e256ac6b7133225543c78799150629f435c8a7914f61974308864f0ca212a41198b0d15a937266e483709ce7116431b4e718c0a29da437c45310dd39be3e087a18f420032437c6ff0dfa0bd42748837090622c44374e419c820bd448888349cdb24044918847121223bc46883710c7a041c249859e9c831a447204e6b8d6e1e12581c2f500ca2c0c41a4b8d971a0f02436c8ff10d92d062f38a750aaa26644ea89550d0e29ec7358287162217045a085c29cd70f045808b0c9cd30ddc1cd8a7f071a28d439e89011246211c48488ef11da240c48b8915061e08f44e989530f162a0434487850d6e1d6c37f86fd07b20f5c29480650f8e244441a82f51ccf0b1c162836c9ccb0f2c1e04e638796034c19f4e618d0e1a2472fca811cbb0f9c3b54e5b818a1cda72cc0c10322040a72bc1e7043539560f781ed0781394e249864e9ca304345014e4f8dbe1e12726c61114f530c635b8c3114f5392e115860d0c71392635d86bd0fe702143f984129c8f0a3c1e04e45878638dc2224e4386420f02720c7c710222d4c10580df068138fe35c86890dfe1d6c17783cb088d38f637a87570f3538ee2aa87369c730df451a4e37836e063c0ea4e299c5218da71aca7d1c67197c3a74e318d121d6a717c6fd1a87350c4654e2d89b211b2715c54114e938a639485909c4f133c26c807900420f940b583c29c4b1d6c5f888e89c470f241e08193161534ae16d82e1088a0f9458546ad8d0e19fa355c6ab00ee1ab2067c0cf1a55388617a80850fa220ca439c90f10e5387e48388cf0c71387618b84090751386e03a80730d5d38662a785cd0eda321c70bc5c1057e064c59d80789c2b07045a84e139a8e2ba2708c5d70baa01e2707c73d173618ea6ffc35906aa067407f4cdf89f614c2648c6051921332e6ff8cdf131a0fdc665869d1359383632f8cd299bf1e343bf841b19bd23d647a872e9c0711fc5314cdf99be2cdc20e80988acf010c2b34dff8f1a37fc665869d19be380a705c04305ce08e2701ce090efe2cdc20e8e029c131b74703c41b0ef9381601780330b01380629d8b1c9bff37fc7008b449c0726b404c4e018f1a337c36d86dd061e1b541e5877f084a10743a880990b4626a44ca8989133226943028d0986f234226ffc78d1bfb197c5fe4dfb8a9a168c2bf4df989f21da266fc78d19bd37de1028df11a5137d60e085a09be718145574b6f96de093a5f3c49b0e5e2f9c31b47d1921e1f426f8cbab067937be22f84e090a718dc42986249bdb00bc0ce8c229bd700bc01985829bc715bc4fa8b5f13c2378c4f6868913ea37a664f89f09bcf10643c24de393ca378c4fc8de58daa31826f1c5ed0009237e48788de8adf27845af89f10ade00142e689d51bc314e4623847f13a1371e188833c99ff1e2c67f4d558aca2ef43144b5f9aaa27b4002856f1b8e17344ea853916be27944e8852b093637744f04ddf965e0db26eec47f0976376e5da85649bb31a343134dd78f0e1dea3afc9190ebd371e6e389ed1aab35540024dd58f321c9a6aac5ed13f235545a24dd18d0e1d626e3cb5f13ca375435c8dd11b8d37560028b5f13ca274424d89e113ea1a245af89e50f7b18143de86369ba7126c4e84dd18f1e27e26e6c3cb0ebd371e35b86b91b7f1dec4fc4c278b721cda5afc9e916be309a6c6c74d1a4322743a74cb1927a26046584c27984e27a4308856f000a019c03585e10a9e1cdc69086110b0e260404584ad0c9e1b7c4904d218c2201a403584dd0b9236f41df8d5716921ad267ec6df1b952b763448adc9133241c44c4cf9877e1cda56ec47f0aca2b7444c4c2793c219644f68c2713ea1a24034806b0d6a27444f486110ade0224033893d130214ac2f0854f1a421adc678c6fd199335644744c2793d22d7e00289210f0e36ca490c5ed13f121465de86248f6b1d643d9cadb0c4d192648388c2800b15bc4ec800513e221442d385550f661cdc4c086490b42021c63e47b393d215bc4ec85550f6a00144f886490b42)) (q (ReplayFast.packedGroup 6 0x24162788dee919f00cc64444b58956195a097c4b5025d20fe10a8078825f29fc09784191506100c4678ba6896b12d441f8bfe91db1a7453d44b5896a0ddc1cd8a7f0e7e2414483892711d92bfe34e876a91db04bc20c8a830806233c3bc44b5825e10645418403096a233c3bc8927120e2414476491583a6113a476c73b14fd233e0978419150626644ea8415082e026435b8a7b133225542f68a730bce245225ac4b5107e38ca461c71f0a2a1c9a25aca7914fa297c41f8a771cc21814097841915061ae42018779124e24a448388ef1186233c4768625183a12d437e483f825e10645418aff107e196c4ea8999082e105404c8e4d18963a0a609c21d17bd2bfe57f8a7f14fa04bc41f8419150626644ea8415082e026452f852b18261cec48488ef11da179c37e8a750d0e29ec618c4db0c221b8433e4c13907e04bc20c8a8314f618444cc89d5082a105c04c8e8314f61adc2f38a75191e136c1de868495ff04bc20c8a830f3229f43ca8a81107e19744cc89d5082a105c04c840314ee1a2452f852b15fe351c3bc4aff8bda30c42558a72907f04bc41f8a7f08322a0c4cc89d5082a105c04c840312aa1cec4828907124e1de42f686b714e6179c53d891594ea136c64783bd02ee2bfa437c4db0a3920fe53c812f08322a0c201823d13a6254c3cc879514fa2a0435c8779124e24944948907122e23bc46188cf122a23b441f8a76908f0dec58f483f8d722f14302868916ae307411686fd0c4a1d6c154852b10dd1fce6b9873e8fa7103c3bc476f843a124c32944fb920e20fa12cc18f089104be3e989d512aa096453e8309108e13ec53f8a5f0ede0e64501838d146a0ddc09787f2908f2a041f3844b107b1dac609876c8f8f1a7c350807884b313ec53f8a5f0ede0e64501838d146a35ec4808923108e242447788ed1206245c41e83770fa608f412c87c69c7b2bbc3b54b53850e0f0212cc4fb14fe297c3b7839914060e3451a8d7b120a241c45a87f30fa61adc35c8a7914f618445a98a811c7a09a412c86509c7b0f9c22581c51c4f14ac3004b538fe613ec53f876f0732280c1c68a351af6240c48b891513a6254c4cb8ae18d7e1b045708758902f12ac28e476f89f629fc3f987d313a6254c4cb89d512aa1cec4818905122e241c48a883d124e1dbc53e8309088e0f2c1f083e707ca0f8c51a8a8100f20c3c1be8e3d067a1d6c27382ab0be62c343bc85f1102d1f463e880848edf13ec53f8a5f0e7624044918847121223bc4768903122e24543f987d313a6254c4cb852b16a628d4187837d0ede1bf438182ef1cce111c1f38a810be22b823b7c4fb14fe297c39d890911de23b42958b53146a241448388b51206245c48a87f30fa6274c4a9899713aa255435b86c10d721afc53c8a7b0c22389c17783030e0a1a1c33e8ae115020f9c3b78449033613cc58885da95c317cc5868ae09c4f39042264b538fe61f4c4cc89d512aa0f84223844905de0bf418187030e0a2bac35b86b90d0e06dc0c78a7914f6026403c86111683133c33e4881856a0a4a3f9ca830fa61dfa3eac49b1c511f1e1878a0313a6254c29586fd0e061a1c1538e6705ea20d448887c71cbe23445a947d389f629fc52f87d514fa1e443cb8a8315021fcc1bb8399071a280c51a812f993e1cec4818917122a2c341878905120e249c2f989011246211c45a890911de220441e823d13a6254c4cb8e270ef2103c2f880850fa624443e3881116821d741eb806509d613b430084c3025204bc1b8834103b2082a713c73b0be6240449188471206245c48a85f1061e2bf458689d312a6265c04287d312221f1c71347f389f629fc3ea8a7d0f222a0c3cb8a810e76241448389270be622d44818917122a0c244e98953132e38fc3bc840f0be202143e989110f8e1fcc51a8b0d0eb21d741eb8065079613ac2228e41838a18023f9c99913aa0f8419085ff0fe62bac1e082e5036e02643688a7a9c7f13ec53f87d514fa1e44541879715021cec4818917122a1adc3f98a351c7b1cec4818917122a2c344808923108e0c3c1be8afd0be6274c4a989970be202143e989110f8e1d64713cb4114ed34ae26084c308a6121a5a0c6930d2a0192586c3d90eb92bf616a82d306d91fce184899913aa25541f083210bfe1d643438a7b171a39145758287051e0a340e880991c4e19f457e80c106ad1f563f987d51d052b865708b5295e3184432b47d58fe613ec52f8af10732280c1c68a3508721f52468c0df07b20cfa3eac77514fe35ec4808923108e241448388b5121223bc44088ed1206245c41e86f50f3614ac3ea8b40902f103c58347d58a560c3c1bb89d3132e1adc36086b90d7e29e453d86110c02072404287d511fe205c46886510c9e0874249837102521302468ca79061e0ddc11e899704ba195c53b8493098204a40978371068207fc11747f389f629fc578839914060e3451a8d7b1202248c423830f06ee0e8c4e9899715062344539810d06de0dc416885ef0bd61fca468ca5f0a562bc41cc84fb0b621e2c5408a7f14060e3451a8d7b121223bc46888ed1206245c41e830f06ee08f44e989531cd239ac38186fd0f0a0a9c53d86df14f239b4725822d1c812bc65788a831d062bc45418e7509f629fc52f8e3d15020f9c295873b12122414477890711da22d45868b4196821bf2586c99913aa) (ReplayFast.packedGroup 6 0x2dcc777c45309453bb62d1874c9dd7278c4d38b069dd308146964ebd9d7a2b2a696c8c100b618a469683409dcf151c4474ee5839a1802771c3cd04020cf2770c5490a8e057c5714edf957214ac5344edd88120dba76dc51b09593b66534895113a23aea76bcab913da25b475d4ed58a2614c2769c2f10e053b464f08ebb154927764ac89dc9d9f10342058b069d9b0e1c39f4ecb92e227c475d8aba93bb276475d8a8a92bb25744ee8a9f1d762a62764c6590e9d3b1e0b08af89d8b271475d8a269d8716a47554ec18fc61f2275fc52b09813af64bc89f9157e3aee75485d70baa3ae65778baf0ed53ade187888e9d6b2a1c2f18a949d67277400c8015002e22a2758c95b133e276c5108a9d040a0e1c39f8e9f12053abe18b888e9d5b0c444474eab873a1d42754c7690eda0fec5774ea78fd2362a752c21d04a13a8e34387689d4307343d788069d3f0c445d9805b111e0d046e386070c12039406e83cd0f3a1f1474ec4810ac9344e3028d129d3718144474e999472178c51b4e9794ea178c5394e95924e303c749c73f1d230e041be8a169d1b3a342f38e8f8bda2a12746ca931d17178c5504e89862e0db2711c28f1c453a1e2948523160d3a1607d83f506ad39d61c1838113f539b61c5804904a539a617282e903e9398611b86569cbf0a3c3e3867e9cbb1f1c33e4e598d0a245c1484e5780e201b42ef8dea9c9b0114020859c937b26f455c4e498a5601242604d4f955a28bc6a78ab69c8b00c401783589c83186419187369c7f1c34388867c9c6f154430b87369bdf184c3274db586461cdc0f5835498eb0d5c1ae8323042d014e0528052937b1a2455249b9801e004419549b58c2e186401049b1935a177c2be49ad8b02067c2be49a9864a154c39b49a588be12244c0497580360c944ba49a19ac61d643448a3a933b199c328499987a21a244bf899598421d6a4c8c07502f12636018802f06b9262602280430cad2616447863b0b1b16341b849818cfa245c35a497f840a2d824bac0f3126b0d641ab82bb042d24c6245857c9247137423649178cfa0ad4342491184062d5a487c61318e9241e2ab8db4804325b401048fd92b223f247dc95511f523e64ba88f891ef25c447b48f592f223d2479c96911e523be4a888ee91c3252447048bd928222f245dc965117522c64b088b0915f251445748ad929a22b2454c95d1151026649e8098912724f444948919276224201fc02d007d00d6499803490cb008c43248ff806237ba029c02d00a501460168050809b0274026404b813a012a027c09d009d013601b804c809700dc025404f806e013a04cc9350131006600c8098802f005c04c4015802a0262010c9b1004123f64ce802091f7266401048f99372008247bc9b5004123d64de802091e726b401048ef932a0082470c98d004122f64c28020917726a401048b1934a0082457c989004122b64c8802091532684010489393020082448c97f0041023e0478020811b02340104045808a0082021c043004100fe01f8020806b00d4010486592620082048c09100410106020802080cb2194032400d90ca003241cc8651071021645880848f5b22c43d647cb91c21f2a3d7c8e10f5d1ea647087a88f4b23fc3d2481391fe204a3f4c8ff0fd11f8e47f87e28f8723fc3e1460f9222183a400c911100120a648888289023244440847e192221f823efc90f0fbd209e4878826901b241c406488f922e23d23ecc9170fb1223648b88ae90ab245c42a480b9246202a16bc92305ad1f3e49187ce90cf248c45647d790ce1f5a05ec8670179216643388588fef219c3fb445b9176116a434c8bb1151078e47781e28e5f23f4397483191f61cba406c8f70e5d202e479872e901323e4397460f917a183a2a5c8910a952006447854a8fbf22342a547dd9126152a22dc86908b50b5e41882d683c7202c0f147d99012078a3ebc80d03c50636400818c817b1f7c05e47cf8fba02f2042c7d901091f2e3eb808480cb1f3c03247c98f9201923d7c7cb00c900363d7800c8f5b1eb400647a98f5200323d2c7a5001938ce35c8e488f6b1a243da48538c0a214a63ac01918e9044601c811095cb00ec572483d814e20f2067c0cd019d36d600c8db49ad315746b44c77808a31da637c79718dd383e3028e0e98e302a46384c038642300a63dc61518f512f61be84bc969f01145a741138072044a17bc0a105ed2d263088b4885f3028417c41cd813e0732074c02701d10bd605082f4841b00a4106420980520822105c029041508be01d822e894300f425044a3807a128a242c02b0909120e0158482890f00ac2434b4b8c2a2d2a026c0250099012e012804a8a5b028c296404f804a013a073c02701cd37be1588e569ae71e5472e4d47872230f25b5c79516d5337e0558cde986f011461b4c73806631ca63ec04118f914ce0558532895b011425644b1808a12c2259c045096512be02284ae891b00cc2464053807e014a29ac0ab0a6914c6055853081fb00bc07e4101805e040207fc02f01fd040e0178102861702a41854051807e01420eac0a703a92d1e0228b46823b010408e41218082048208fc041023d08e60218238824701040914105805e041211dc0430475123e019848e891700cc24544918066124210dc0310435085e0188216843300c410c4c89814e38da60ec02f1cb1)))) (q (q (ReplayFast.packedGroup 6 0x2b7c3fd8f6718d229ba7b3c1af0396059429f8f049ecb210c5e4884116423d527b1cf63040a2aaa7b1c38501c60c441a08843179220ec5d08af3079a0f3c4b989f3136e10243bc85f30be20dbc1b68afd0212087c7b0c7d11b161e9423a87c49ebf0714177844e9ebb07b414847a7945a0de43d34f5b80b617b454885551e7f169c7ac47a78b6628b43d38f3f158d3d664248f5786de3d46083859a9e7f3aac79bc5ed15211e9e4b989f3136e1e9c789c73f1206016c77181f91e7d36f65668eb11b7a3c4a793c53915253c4e4fc89791e8231ac5778abe9b7b3c9c7898dbd070e27c44b88f4118d62bbc55d4f139b7a16cc7938f511e261cfc481890917623d5c4ef89a30f4f1024124c3110e7e240c02d834101c603747718ec50f4e242c45c8901174224245d888550ef217cc2f88f4d1e6e1f4456f87bf100620cc3e287fb039a059430083af0a4a14a40ef804d05ee09227abc31100b61e9c7a98e9f006e00ec1274f53813a02841294f1388123c4a13cc27907593c4e7a88f530ef217b42f885f315523c4c4208b2110862f245368f5588fe15943948b589e2727bc4d98311068203740718f1310923a9a7a6c2c905a6092a789caa913de26cc4f8897112de23047a68f129ea72aa44f789b313e225c44b78311124e249432484fb1e263d341a04f518b6600a410281f904022aa44ef89a31e7f3cfc3bb8f4a9e6f1cfc4818bb31e6d3d2e39f8901174217c42f987791206016c7628855176607e401483111e663d2c29e85651e9f115c4474f4b8f521e943ff8d8b02ca3d2a7a6c7290ac618ac3438c6a9e970b3c1d74f498e7e240c5d98d051e8f15b478184810f893d163e887c5090215b279fc73f1206016c762890117422ecc3bc85f30be2102c79bc7d11b161f1423a8f330f493a7e02d88c1062208147878e9e9e6714fc06e8d0488eb14f423a85649e630c444d989ef1e6220ec5798b7706de3a9c05b83a89e630c44762833f01ba26cc4f78ea71e622122753c36f15fa3a9c0894f3190aa0ea460383a69b7b3c9c1bc8dbc9e5b2a2c7558a0c9b7b3c9c1d18f311e6e17cc2f885ed0eee3cfc7968b5f1af227644f685551b8a170c6de87369e5b0c441d18f2d0eda0f2c6e3883b16ee0ea40ac85c30b8a155459d8959175d3cb679986871e5a25647558f4512813cb679986871e823cb47a2c0e31e0a0d043948c8a9e5b2bbc35b8a8b0ba22c445778f2d14193cfe188876b0ed23cfc1e583f916be20ec5888af316ee008c499893b07520e9c16787cb1b161fac1b7836d016e044c10f87a50a7a3c127a1c6110cfd3ce623f862c9e6f0814799876b0ed20fe45af896116213cce4b089e11e823cda798cf270be63cc45748311124e24a427d8d9d0f4e3b147718dc707961db43b58b5f0ba63ccc49384fb1b8e0f2c3b586870eda2d7c32485d306223b8c76287a7125236744928f43126624ec79c4f438d0e31bc5778ab91356279c7974f3195d23c9c1008205005217b42f98311124e249449484fb10aa36747628f3f12c23d047988b5f13b21db42aa83cb0b86056466083a89e83174c6364f3f8ed61da41e583f916be0cfc58880e31e7b256475589409e7728247558a869e73189c3948e9e9e6f2bbc5524f35840a2582799c9611e631a1c61189a313be2a9c797c6ff0dfa0bc47434f2d8aaa169c2cd85990232045c0bc85c90a2e11942708e4d15de3cae30c82850cfd3c9e4a289c51e4d3ca629c880c9e4f3ae45134ec586220f3c072833e959b3ac45668ec50d8e2b2a792c019002a010a78dc33f03060ea2400c801111d31fe63f873e8d8f17c42f98a2d158e0e1c39f890300b63c444808af3118225cc4f989b706222aac79183cf18fe1adc3bb8ecb157a2ad4308836d15fa0874042899d11c61bd43634c7f98fe240277bc04909853b167628f1a9da31a2c29486fc9d9708143028d290d8a3bda762cec51da20e1c7654ed19d8a17343b683cb1d963c8c2a785cd1bd63b42791c2051e432dc46e34f1f8d0e11bc3164f1d840a18b2762c5cd0a9e37ac7624acd9d622b345408a2d1596153c1bc85f30be217b454885a31dda2d440838f1d15560de44b989f3136e0c441028ec314261024574836f1092016c69683410c0e182430280d50f422ad456f86590d822b0a78ec311124e343c76e4acd959a27e470c8a82959b2b3478d4c07859e301a70bc76d0ed2385c2e14f1b92aa275453d8eb99d5217442e98eb8959b0e8c2a785cd0eda1da415f8e1900d63c646fd8acd0b853c662f689d89c3317343b4854f1bd63862758ceb11e2f291c78ac5e714713c06305860d15c53af6366864e9d633af47468eb112ee26ec4fb8a2f15062a8429d8f0115920e1c39f8903155a3c4e1028e9e9e032a0c29d8a2f155a0c441028f051d562852758cebd1d1a3bfc78085e71d6229d2788c3871dc70c447714eb1952a0e1c39f890300b6230439c8311040a3ac4787c3411e1b1ca42b186289e17179c54f4f018bce29d454e8f0115293c2635c8ae89e03179c1888f01040a0e14071834110862f24701856c9e0f2eac1a04f05870a2eee0718bbb19353c0e29e853f0f393c065038eab8b4e3aaa77fc5e714413bf616287d09df7041c5a84ef98d0e3312779c5490f493af67798ebc9def18a456f84ed16093bd634c806511b93bce2f3895c9de301246c584c10986) (q (ReplayFast.packedGroup 6 0x17c42f985b30622038c7828081158e25bc4d9840904f22ba2040c5f10be63e6c2058080994b17b42f885f3062232944e9899714fe183e1c3840915d21cfc481890100b62bcc753836f1d122bf40038009015e02e41138adf0682223c102860e994b3bfc2f685f10be616cc1888ca5158e25bc4d9840906f22ba479883cf079a1e5c56086c11e271f447438803039a180445a88991a1e2c4c7534ca586223b344808af30812092401c803b06e909261c38ecd1206016c416824890af0c441e78ca484f31e5c56086c104f2226427d8b131dc63b141a081f91ec109e62d9838501c63c14040896f12e227c44d988570bda2a3c2aa85f30be22b7c13c86b706221ae45598abb0c223d140bf83cf15de3c4c1d34f4593660e140718f0515be215c4b785b306223d2c1a0884317923d145544f4b90521fec188820503f209ec7b48f6b075e22540b2880b0012183a040c0e3070a17c42f983111af63e6c481808100b63d2c1a04f058146027c04e860102721fc445a427986220a641e6820116223c142e18f6902b209e27cdc0e3070a0c446bd87ab1206242c5d9805b182a20b41a081f91ec600e401b81349e2b2cb431e4f1384ee19fa77fc0a3013e27bc1b1c60106c63b32124c3871e260922603c3870e7e2cc476247ab870e1eaa3d3ce871dc9115e22b8a471e2a115c3d38a471dfe28d450b8f9b180e249c4928d0f1f413e9e13d83ae85430f4c3ad82a1074d3e960d68e1c9da71b047694fa3881a102c56f4fa197e23e847d18a3708120c5c1bf8b1e9f47168c3a8837708123a241138a3d06c226845204fa19d8627f2603c4570f4e291c7cd8eff146a301c48c8d0f1f41244634a89109f4317b451b85a316a21d4408383771dbb0c5c76e4c07980e2ba27cdc4571f36249c607873b14853e6e22b8a430f4e291c7cd85f10be6285c1c5873f121231345d8890317e2271c4c589470eba1d641e983d508121de47d08adf160a13ac2768ef714653e8616482d304a201245194f9b93fa290c77f8a350a9e17b451b85a51d220c5c204873f12022bcc7ab4bdf844e2f7a77fcf15142e3bfc1bf8fa113fa3e6c5214c078eba1d641e983d5180d3e867488efe9eef13bc2984eff938e262c4a38a171dfe290c2048f771232244c5f888991a1e2e842f68779181628dc2f98f9f13fa0c5c1b78e8915fa042410f8adf1b163da43d28a3308e215927cfc5550b4e0c5c7ac4f9d9392005400c801711c13dde50b8eff14863e743ae83d507a61d6420489c71316251c2f985f1062e301c3bc89271132343c1b78e890212087c1118f60980f17b451b85f10be61a1c4e3898b128e301c35b86c50d8228f451f8a410c2219647bb4f9d93fa3e6e75585ed146d3bfe39f890311822ecc5f8875d0eb20f4c1ea8efe9eef19f438e8c4b1eed3bfe4e3898b128e28ec77f8a329f0717c43e88f7d100613ac7724eff9eaa11fc34981fb19661592603cadf160a1a4c51d44578f4e115c5178379180e28ba22bc4571dfe0de4758c4570f4e10242f38f830e7e2a742f389db133e3c6c7588ec31f12281a7ccc54d0b013ac618883d10812179c4cf89db14ea358c4898b7717420e9c3bc8c0b059e17cc7584f979232303c39f8c629f2329e435c8a7c92f7131c444806512f6003222bc457145e0de47c84f93908a247c6b141ad835a02dc0b24f9188ae28bc3d38c079ac6246427d897f15590b36166827a96e32dc419f445788ae16cc3d384091f2228747c98c069f2b005c4574f9386ee17b450f8e91178e28aa603cf1b130e270c18883d10be617c46b18919122613ec5bb8ba1067e0ea41d387790162301a7c8c37917253e3e00b88f697272e4c78dc31107a23c6a5c9c5b306220f446b18919122613ec5bb8ba11b8e3b8c19f83a9074e1de40fc80b1059e17cc5c94f1b961a246448984fb16ee3c6a7c6cf8112493e2e5868c2111a13e262f885f306220f446b18919122613ec5bb8ba1067e0ea41d3877901aa301a760cec101d13e1e1c38f858e7e3e0e4818f8197e2358a7bfc1db053a09ea7becb0517f13dee069857e9ef3009c012800102693dde26a85309eeb130c4e74f738ffe0592788c0070016152a3d5cb711e21115e3d387ab145e0de46b18919181e13ec44c89f7137625dc18883d10e7e371c7628ee3067e2b240fc80dd01c628547558a930a72337440684570f3a1f1423d8a708f571e9c20487aa9d630f443e587ff1ac60c4448c891309f62ddc75883a88f57358c4898ba10be217cc3bc83d106222ddc1d382cf0752246427d88990b662e0458987ab1386261c3e58adf0ffe059407283430ad2076c7b447ab86f217cc3bc82cf09f616cc6e38ee31d6207e43d54eb186223b1419f80dd02c92c4e29f8b12959b1a543498af88f4f3ac43d38acc9ee3290435c8a3c9edf1f4456f8f691a0a159424084790f8a036c3d04f6d88fe12fa7b3c60516b12b365668a449ec71f4456f8f631ed234127b1c0e101ae1f1423a87a08f4736f44058629063a1e8a6dec6090c0e1e82566c9c912923ae451f47a79d622b346de8a2d15961e9c50980e3070a25cc4f989b706223d8c19f883b10862ddc5d08bc91ece07e42f985f11ed62b7c20583a7059e1de27b5cc9b1ed314f429f87a09ecf038c18883850b663d8c19f8843182a20ec5d08b7713e626dc20483a9074e1de40d782cf0be2) (ReplayFast.packedGroup 6 0x2c22b8acb0f2a002c51789f7137625dc564838706c62a0c76689031d3e2ab24a1c1ab0c0120b629484ed0df91b1e2958a7086c7002c56584570f2e002c5658a2f15920e1c4fb89bb158a1cf4484890b1b3a2ec445c8bd1155a08147918363079e173455085e50bd229c429586010d8e36141788f4d0e050d8e1c3873d1206016c18882050682034c46083628d8f2f440058ac9145e0e1c562873d121231345d8890300b623044fb89bb12ee0c4455682050682034c3638aa10bca29c42958e6d1dee0bc423e882d15bd1b1e2e6836399721b1a0fcc2c704a1059634786fc80170c441b1875707a207e44e189870016358c48c891311322ddc5d084090bce0ea41d385ed18161de40d782cf143e2b7c3fd8a210aaa056450e85c30b9213cc2f0817f16260592005c1f906c6002c22b840912861e6451449438bce28842a789871286270c1888f8d0bda302c3bc85f3143e1b0435c85a31b222d446c58a27144a12a40838b830c221cdc06488af03ae08bc1ba8ae117e22122610cc21067d2f462a68b638a9e3a320fcc00b06c6115c2f685f30bce0f4418881f908120de46b18f1b1232244c27d8d0f16ee0cfc1b783a90162044c5e881ac83f317cc2f3879907a20c441c28f8b1b5610246b18919122613ec5bb833f16c23b8c1d483a701aa07e40b287ff16c62e843bc86c104f536ae18883851f16179c4d789eb08123e2246dc5250975201e0518e869003236c34b43638016115c1b1879514590d8e005845710021e545408f0b12e627cc4db8807124e0de41b148838a561ae437e48078b661e64561897313e626dc18885f30be217b44038a1308120de45748f5b0d823b8c7628f12900f17b42f885f30f322b0c4b989f3136e10243bc86c10d722b7c3d8887914de14ac441887d00b6215440348838092220a603cf69111d2e4e295870291073bdc26084710945201e071838506223b147718f4b0681200640388011e1520b61c288571dc62c12403c00b0622115c2048801105a249c27d8d0f1106284c2d4839d06f20dbc083805302a6201c555488386220e141b78107021a2d44548482d92e627cc4db854f062217b43bc8c0b0be62a442d1882d14260de47ac8f5b10aa3b8c3cc8ac30d822b7c5558829040a34b41a086091b7a09ec05883ae905b17b454885a31b222d441888385105a1e64561482d8926041c53780490a56220c260480180161e5422b42798a2e1382005c00b100228ac1bc8a2b04f2318a400ce911f0a002a13cc4091725002e0058e9514560de413c47ab81ca334213cc00b04f23a545158a7f124e27bc4d9896f06c717c42f984fb1d8a3b8c6878899062210241b6821f04462c4c7b041a7834e0dba13cc00b124e21fc18884570746179c1b18a2b158e2a74204854f0b9a09e42e18797024a0204560858308de29b42958ef686c7002c4938c0f1002002c4938c0f1af617b42f384fb06220e8c3d58e9113f6288450f85a506c5201e0698daa90033b3451647ab8016249c6078ecc8f4f186439b46c7870e3c8c78e83cb196d02060c880c101f9002e04085e700162b1c54e897113e2153c2e685c1190e2aec26a84dd175e1dc4577848b0322160a13cc5e7153a153c2f68a8f14220de42d2836300b63d62005c6c704f20e2439f890300b6215c41689091b3a21542f885f30bce020418884570016270c4c38a210b9a321c0ac8a1b0f4e1de41d783a9053e0b3c1e58adf010a1dc458288370d0e1e5c29282f50e0a28a23d3c987138617c42f9840b0eee021441b87971452092629586fd0e060a9c17a400b84f20e2439f890300b6215c416890b182a24246268bb10bda17c42f985e70102115c3d584090ef2002c4cf89db0f2e2a6c35c86c11d0e362c5b98a6303c301242608eef0985002e1c4805b10ae20b442a83110b9a321c0ac83af0752002c04f809d02720ce47a9400b859e17b42f885f30bce1584124860f15be20a413d800700160784400424984921e9c3cb89ae8f4f01241c485ed0be217cc56f8d8b010a2c145b988370a4a0bdc26084c304a2114c11384a28c1f00f401b8ebf13250d8e2a785cd1bd615f42bf8c870b82034c0c880c102f2117c278833f012a021c1e584e115de1dc213cc0810bda17c42f985e70622115c1b18279133e183c51042798bda0c442a78279145a284c54883871d9a16944808af308123d5a13cc54f06c6173464385c102b209e21b1c0a3013e0d8c4e142799bd617b42f885f3062209e44e28943130e3a4450f89fb0e7e16944818901121615fc2be885515e622e45748afd1c3a03dc27887cb07960f3c1e68079100e1dc435487a7145109e618883871d9a24045798279007200ec1b84279870e3b34481805b105a242c45c88550f5617c42f9831108121de41d483af079e0b3c56f87cb160a201c0e687a70c021494124c79714d5020622b82790bce17cc2f8895b133e276c5108a9f14ea2a7404087ab1d9a301c124890b081622e43e588070f2e073454d8e870c0132964e78493098109e622b83110be617c42f682791386250c4c38a2b143a3a4439f840915d23ccc48189011766016c5798ea71d122bf40718c9b15be0d040ec8f6884f317c42f985b3062232941c2827913a6265c53f8d7b0f56102457489031202016c42a8af310ae0dbc7448afd0212087c56f87fb105205947d34279870a))) (q (q (ReplayFast.packedGroup 6 0x313445984c30262180280bc95112b23fac4aa85871e7a038c23f800f0022004c3dc88f9061a30e47c58205128a197445d8605202e18927c5c47f16b20d043948f8aa0431dac4b4c69d12d130e661c88c6a0330e7c3a850178d0e2b867f7876a8f73004c008800f11de408480b87b912b23fac4aa830d005e00b40098011001e258481487472032038c4a08157038a1e6401086890a562b843ac502992b23fac4aa8961202e1ee42c3830d1e7a038c80c4df19be23c72813cc7d0b39408680b87b912b23fac4aa830d0026004400785a712a222f407189612033004c008800f08fe15b444d889f164221141a08205128a197c32e80211b0e22ea80bd02106ee1ee44ac80130022003c3a8901712820de44a28fc30f3219744bc90190041405e4b080130022003c1c289450f1e1e6432e8979202e0082810c9590026004400790208f7325640098011001e1ee41bb87532043169c1bd88bc8f7325844ac8feb12aa254423f87b910862f24810856ca04b1ca42b5502192b23fac8108954a047181c3048af88f7325647f589550f7240860718941203f169c80ec39d0ea51ee64b089591fd6255423f830d005a004c008800f00620d041028945073609d41778309004215b434487b8932b265419f501b8cba40664b0901795aa22ea80ac5c32027056470e4ff78f2a1d3a7f9c47f040a35524acc959001e00440098ff31fee23e2808c6df0ef9403e3738968a01b1b3c4b4500781321b944b44ff78bda25e43c3877f083226e47f78ff69fe73fcc4ac806d00260044038800f0eae177c4a889610bda25e480380210d1214ac3ac891b1b3a402e37e86b71b95401e3c69006a01310646e750078e6a004c0388b4516ca1dfc36e86db09c202640df85c8a00b1a240105003890211e457c4ff392b23fcc3c790018bda25e27fdc68912c13fce4ac87351bd62554007801100263fcc47c8ffb079625443ae89190a7222642b28fff88fe25827fec80b12253fee008800f1fee0cac7fa89791ff310643bf4ff7872226327fac5ed12b13fce3ca8fef0ed93fc63708e589fdf00440078fed87ee0f9c1954feb8e6a168c7024fe981f20d5a359c07500e61aca453c591114e18ea61acc350981127e24e849f15c53f9e1fe83ff00f13f9629d8c9a9fc7246432486249fc3223c4244fdf87860acc1e44e33861e18146948227117e2d6c579863906e20db40d88e329fbb1bf45cb873c9fb730241e382e311013f6646088e89faf192427d8fd58c4e3f3e395833c9f9b11fc29d8f899f12189257bc1ff15ed3af63088ebc9f930f5c34a875a9a371824189888e95ab346c3448cc915a9350e01e8fc895ab1ae47e6850b15aa00f43bc8d43036a18143448f5b0f6221e47e78fd38c4a3f46590891b0eb13f3e28584530bda12827e6c68917c93f2e41a82f495ab1ae456a4fc9960a3eea6a1c6b90d120b441638bc51a861bfa7e3caf310160dbc1b6860b0212042c5724bb987a20cfc5dc85689f8b0e3c61e4fc38f1e3aaa7e0c1bd02393efe3098fbd8c2a23ca7ddc50b036a2b7a7dcc36f05a20dc224ac543092a16427dbc0d5062a0cfa72cc7331cb13ed600b801900813ece36686509f6300bc01985849f5f146c61b4f75814602747ba4fad8bea2a1a7d5c3070e453dee1028f7b06812cc60718d7b16620cfa7d4c6890e093e9e34486fc90031f344004fa190b2247a7cfcbc910613e6e22e848a8f4704243d14f8d88ca145c2564f8b977215aa7c4cb2110113dae6ce86fc9ec300dc01d89a3040a093a7adc0a301421c0a7abc40b1e971b043bc4f459ea608144ef4dab91d21bf26cfc03d00721642356c7bf0099115e12982f1849e0b1417b420d89021a2c78e41e188ae08343cc81e0848719643a941e1841a36ac1b18a47138e262c4a38a171482179c2f985f10bda28e451b8555146614ac20482f10fa21ec479888791232246c4898bf11a1e21fc6ce8ba10ef21adc35c8a3f147a18440f089fd1f3e169c2cc859b062e12a425581070232045c1ba8f9d11c2090c14586ad0e090bc636082f11b3d3cc677f8f239e261f1478dc68f0eb13c4e1ea875c9e0b0bcc3824eff87a63a7e348875a841b36ac3ab8363148e271c4c58947142e115c521879b0dea10242f385f30be217b451c8a370aaa28cc39d8903121224045f88855176231345798ba10ef23a4418b836f1d122bf41508107043e2b7c3e888331d3e166c2d08493041a27f477785a51469083640880491cda042425f820d08e61e8274fc2f7054e39fe1e9875a9b570d8c22b8a450f2a36aa6cfcd9f0ef136ae1b18a45148e115c6d58e7f1d3d3bbe18b836f1d4e14fc0578d049cff290c51a8a170e7624045d08af3121231344818bb30f2e29042f385f30be217b451c8a370aaa39fc20487791d22271c4c5831706de3a9c29f80af0ad139fe2958125009216c473f84c09dc7089c7444e958c1a088431c4dab86c6290c74883631486285c74f873b121622e44808ba115e62424626890310aa291c4e3898b08ae1e5c520852b1b5617c474a4dab8a56291c0928ef708de179c5e88daa9d9b15f475fc45f09e2122a74fc36314653a5630085e70be62f4451c85cd0b86056418b8ae915fa38740c48d849b5728e42e68d358b8632e6040858286c7115c0058a2f06c60de45178f8715922ab44cc879915892b8669a860086c7) (ReplayFast.packedGroup 6 0x8c4b085f11da22b7c3e8903b0d1a35ac07287c4a07738141868933004636f4405862703fe3da24c6cffb0026004400787b911ee0ddc1be89491fde26327fdc0130022003c7fd88f8a06f08d417e82ec9ff73fec0098011001e1ee464f88f6a01b0f443f94e058026004400787b911ee38141bb837d129226341e58fef11f23fec7a4cbf30eb5381639a80130022003c806810f021223f44a08f4911f61694702500d80260044007830d201a26e44808af306de258481d88ee9e93004c008800f1372240c5d9853f0ad240dc7a48fef11f140ee0098011001e1ee447b903b12aa14fc81ec47f188d40ee20180130022003c09980210f7223dc3bf89792066354c47c500d80260044007900d12f240dc3c588f8a06f26e44818bf10eb23fee0098011001e04cc7fd8020a01b1dd409980130022003c3dc88f70f363fbc806837706fa26344a4500d8f721dd4099879b00260044007900d205340cc47d500d8026004400787b911ee1dd4099879b1fde14fc6828f4981ba035c4a489411e6b0e3c4c6456388fe23ba099c0130022003c09985630f2e23e22b1c0130022003c3dc88f70e76158c4bc830d127624cc011890312022fc45d08af30eba1d641e582ad12c21a4c2f885f31e6a25341e88f1312922c147678adf131a1de41bb8afc9e6b158c4bc89011742240c5f887590eba0ab44b086930be617c457980130022003c3dc88f7061a24ec4998023064223841be8b0d1caf2c146f5cadf12b3103c57e877891a30a3433f45638f2204ca134c5cd0b0504ce0998979201a1dea099c95906ee004c008800f0f7223dc1868735127624cc01181331bd6255413488f90e7e240c5f8805b12c2158c4a2838d0732238445e8fc901c623441a081ff1e91158e4b080130022003c3dc88f706ee1cfc481830d0ac6360e5f8861d0eb1158e0098011001e1ee447b873f12022bcc481805b17e22ecc460830d127624cc01187590eba1a543498d830c46158c1a08949064225341ea84091e92087c7444d838e5224ec49980230ada18a40c581fb196525a63438d3884d304cc4b48768826725641bb806d00e226e4480813304d2178230ecbb3111e18742b24d6b8682188c2b64ae1839618024dcc0130022003c3dc873f11ed04ce0098011001e04cc47c826992d22b82099cb5b1742004c008800f0f7223dc4ac83770eae1cfc481890912162fc45d88c150eb21d7434382ad12c21a4c47989b90eee258439a8e0500260044007895906ee24ec01182690bda1b3436888fd117616943028639095e22f431b82d10b42350c0838189031604ca4dcc7790d6e09a6399867f0cfa258439a8e0512b2004c008800f0f7223dc03780711cae17b426d88fd0b4a254429888bd0e461c741778269060222bc1488e6d0642081447049598026004400787b911ee1ccc49d8023205223844ac8979137223e439d8903121224045f88bb117421d643ae8d630d0e0ab41e583d9115a2584349837d11e62c146c18403077235ac3bc4d83927624cc0098011001e111c1778309115e08142f885f30496088c56f49b98022004c0078d8311f62564819897892b340a44dc89589b0740a46c189791d631dfc4dcc4191371360e0098011001e1ee447b902911c20df4008800f002640dc4848b2d12062304399802d0062360c75883090cb6258413589511176087423f86050c72189447986b70d0e19fc170823a9d63004400780132052238481b890300b60c344578eb107963cd419e4eb18022003c009902911c240dc4818909176222bc81d890b182a113c0e28eb1117a038c63488ee9d6300440078013205223843dc9037120624245d888af2076111c22781bb0806240457987750ac20c34399802f005a3ac44568415047202641b6822706de259408386d702a6195c25585aaa077016c5d988c1061a24cc01182ef12c208141a0825301c60374786888f1b7a1f047aa804c9b07004400780132052238481b890115e624245d8890300b60c344b09039115e081419e83410796038c4a0903b05de092c10e80130022003c45785610e6a1ccc0368071044e25946c186510d9a146c38585e709c21dac45485e10b8140ee0098011001e40e44578775205223841868733088e113c20181d11d6222b420a809904720db411389650dae194281cc02d00623faa81bc0130022003c3dc873b11ed333e1028ccf0e7940d60e0814ca0671cd4019802f00260044007858320631734817c5e7115140a60098011001e1ee447b898d07960fdc47c8be197c2314a7f5c30904e92566806877c8f73256439a893d0f7225e47e1878f18ee1dfc2d0841d18f91ee63dc8949064225340078011002640a44c683f711f20f2c4ac8feb0eba244c5bb807100da178439a8e1d0bce05642e188a8a05b11fc2958ae91c26249c34686491a1620343148e4b20573c0c4078208a0531ee41c889489b071ccc32786530db208e261cc605044e3a24424884d11822ec46268b2d0c4a094426186390d0e0bbc28f8d828f73004c008800f0f7223e43ca8c38a02f181c304879c9ecb08147b283409873256480b874d0026003c00885a7117a1d3c7f5895512c20ddc071895108fe30e4814839b128940a64a8830d1f1708147c5501792c225440078011002625647f589550b0e11fc79e80e3202e0e144a2865f004214ac2b6889b1766)) (q (ReplayFast.packedGroup 6 0x2bcc45c8341067a062c1ee8063054a0ab41298ccf1e3a181c6a8886b1cda12e4772486b90d61efc02680e309051fe60078011002623e4102837d061e24cc011873d1206016c1a0833d0ff2333c30486070f3a037449e47f98316003c008801311f224ec0118687055a0f7442f87cd0d1625b43cb876a82c708141be830f074624ec011873d12062424480890d11822fc402d8bb115e63f241a0833d07b2325c58287c50f9220d43fc886d1aa2316c07180d502c6301c3948ccf0c521a2422a84831cda399c17b4d518822339e0d9836e992f1a4c3ac4c5b840a316a63bc0b102c5316e1be873d12062fc47e48023061e016c19e83d912761d6434987c90fc624041a0890b11722bcc4998c5b01d202bc7dc8f8298b72304786861c980f0c3c4998023111e346c303879d0212035405e4b3187ae3a7a4a6c41102160dba04ccce70b2100b60168eb112f20df4187893b1266008c39f890312022fc45d08af30eba1d6458685f30be20f5c4b086931cad00b611e82691d6225e40098011001e23e41f3802d117a02644b68797204102660078011002623e41d18099127b23ec8178033005e0b5e2e682cf8a9e160a04cc37d0e7a242c45c8c151206016c480830f01c62cc41a08c970be60aa42f880990f7e216c16581cb07b90b2e30081390a56013a04ccaf3127624cc0118f030fa207640ed840f1cce2bf416b406f87ba1ebc42e402d86fa1cf40098011001e0e64167802104d20f9c1be830f0e7204cc037806d005e00b401889091202367457982cb029a074449e82ef085e0bf41e183c1052602640bd84db129a09c433086110dc2254477c867c929b0bbc0098011001e08ec30886e10cfa1a1c8148704927b004400782cf04d20f9c099806f00da00b4038803104d609d410e836d08060f0c1e0817b05c20a4c04c823b09b61b8432385350a390b3e13483e7005a0044018830920720b3c135865b082a08ea167c79718b50b2e4808af3073209a41f3837d061e1ce4099806f005a00440078031020e0dbc1b88403043a0f0c1e0827104d606f416c830902460a4c007806d07ce04cc1e181bd02f6155439b86110cc109a6758894d059e0b2c134894112f2004c008800f11ee23e46b588e106fa24f4204893b12661cfc4808ba115e617b42f9877918163bba49ec011001e004c6b588e106fa25e42048317005e00b447d800b07322f741b7810702a616947fa42698026004400788f9127a09a447d493d801e004400988f91ad6004c008800f11ee23844bc896101c60e0c2048317127624cc0118d7b1206240402d8ba115e60d043bc8c0b06de0db40ec81b315fa042456f8dbd180d09a64bc8033005e004c008800f0bce2f4413442cb9d6225e42f38eb112f2003c0088013059e23e46b588e10f2a0b2c1bd8c768597003c0088013059e23e43ca8eb112f224f44548e1912aa35ac470894d0596038c63bc5ed1e791eb6017802d001e0e7475581570f53054c0e8812285971e544bc82cb20023cf2165c011001e004c6b588e11152102418b81331aa20b2c64d889515e6202c1b78603021a38ec47e42cb862e0cfc1e683411d8a25441658849176631da165c53f0a7a0c5c49d893300460dbc1b681d91e061ea43d687c50ffe20bc23d81ad0ada22545bb83af05963dfa6a8c8431792254463bcfff0ad90b3e7588979129a102418b893b1266004c008800f1aa223842f383d106c6358c6408919122613ec6878ba116ee17cc2f68c0b07520e9c47e82cf15be1fec63b897107363fec1bd89411e7a169c3cc8753203600827fdc33f06de060c0d64c7798ee3e126a8c133005e004c008800f00623fec1ac835b11ee0ddc6a8504186fa3e1281dcd9506e109a613488a89d633ac481d4bb98a762ee281dc77b0022003c009903b11c21e3c47b8c770e7a240c5f8878500260044007878b11f210646b1894ca07704cc017803106b20d6c81d9033884a1e02758ceb12066252420e903b0efd40fe3d7885d07b540ee099802f00620d6421c835aa067004c008800f1d62401c47b841d06fa1dfc3c5879111f200846a98960a01f12bc2d05007883a373a5dcc0e317713fee099802f006226e27f7c80b12013ac6807900697eb089c1c08bf50e79391620c8e0587ce0f026b5c133005e00c44624c7782660ddc1be8e45129126e61c88358931b0f841e047eb8a7615a2099c30d00260044007898d137224045798d6b06de24f47fd81070e6a3ac447e85a10f7204cc4bc47b98f1631da099c30d00260044007898d137224045798d6b06de2e8409980210f722e240d987ea8f73049418680130022003c3dc898d137224045798d6b06de041c39a8eb111fa166c7fd90330b611fae18680130022003c4c689b912022bcc6b5836f1d6224246ce8e050266008449d893302263a9c3f589510f9614ac79ace670e053ac67fd8fef061a26344dc890115e635ac1b7810d12823cd48008ffb0f163ac2814c52b11dd36e60c58cd09ad735ac4bc8db91ff535ae0098011001e3fec2078409082222b419088e12052004c008800f131a26e4481805b118224040998021127624cc6b586bf15be1f444b080130022003c702813300420c3449d8933004640ec6de868d0d16202c3e28f6901ca07fc1a04d6b80260044007898d137224044848d9d1206016c5d988c102660084186893b1266) (ReplayFast.packedGroup 6 0x3c5854aef801e2bba587c00f161d3ac6302880a9c6706840ca83c49bdb1cd42c18ec301f934de1bc8e3298f31ccc63c443f9f2637b43b68ff5001e3e4c6f6876d0e6a3be47ff8583008601143998d370ca622ec4588687007e1cec48188c116ae07dc75880fb11c234a4457826f087e09c2758c00f1df2224c7584ded801e1cd47c98ef91ffe160c449819d1d6134de8008f931df21cd469b85a90e8a3ffc7cc876c9a6f3e4c69b876d1df21a1c4498ded20353e662c1819d1f3137b639a86a71bda3fb280dc00f11de23dc3998043008a0084330852b0cae1cec35b8f6b121134de00788f71df21a1c3998043008a1c4439d80211212367447786610a5634dc32b50019df21cd47c9857d1fff13fc2454ff58f2a23da7f6c48b0b053e661a680fc9f27003c77c88930ec61d9c2eb8ff49df3003c39a8041008a400477c85cd0bc622a2578c00f0e6a2bc277ccfed0ee12bc62d18e4c907f003c5788f930f161e547cc83f7011e3ffc4568ef920364084479877111ea23dc41f867f0d6e3144574483f801e23d447b8021011e024444986030e6618441ab88bb0de2067c35c868117ea13cc41f88aea0430ac4148501b801e3e4c3c588f507ee2bc4020804506aa1cd42f690018b4223f27ffcaf11f261e2c47a879511ee3e6401083f7064230f41ab8c51001e0c8404688931df21dc40cf88f31ffe100c2f6877911fa1ae42f388bb1152184471d4fff801e0c8460183c102f60ac45884af1801e3e4c3c588f50f2a23dc7cc802107ee023c1bb838f085a1d0c4808ba115e222b41908fff07821dc42b188809fff003c1908c03011a224c7ff819502f60f0458882b106b52bc60078043008a10245748ba90d6e22ec57888f29fff067c81880fe9ff70fdc0cd876c9feb38f44794fb1832e112a7ccc7971f270fdc77c876a9f17066c0ea4f83832a05ea5ebc37d061e2f5a77cc8f30ac7003c4498aef07fe1a7401086a50d0e158c77c4f478c2231e636f86568ac7003c63c8f4711ee224c57783ff033e0d5c1bb8743001e22c44498aef0d4a240c5d98f830bae2c4447d88a90a76158c2b24f83801e1a74010889315de0ffc35286871df131e60078f4711ee224c57783ff0d3a00843528687064231e477cc76d0f163be263cc00f061a22c44498aef0d4a023c04887630bae2c4447d88a918f214ec72c873b1206179c44788f50c0a1b7c45d4f47801e224c57783ff11621a94343808f01223d1c3c3876d0bae2c440cf88fb115231e47b2830d0642396436f88bb0c0a3f344774f6586ae0d6c1ca82169e8f003c4498aef0d3a008435286871df13cfe35c852b1c253be600783ff11ea02340478ef911ee0e443ca876d0336067c22483571e7b0c842114ef98e76003c0218045120624044608ba11df222b457486b70d722bc445d4ef987fe0c8477c838d042e0d6c0cf81910eda10b46014ef9864222c461e8e8503ee23ec2b1862c9ddf0ebc772c1df045d3ac657788f295ef120423c8af69d3f142c2c84e57844a3d3431c4d6b840607ec57c4c8b83fe0c4c1a04c5b81c625c2603c65f0ea92b367c98b6092f3184437188d092e311fc5df895492db23045ac49658d9e1df21a2c3d901be0d124b0cad500411c6e22484450e361e6a4aac2051f161cac5ac495188e6181c3144949843a09c24a2c7890efd25063c7874e927711fc66e49338dca1e12428c7850e1a1dfa3fcc31b0a7e223a296c6010a1214b23d6c47f204a3262134c3ed06b504ce23c856480e3037405e406d805e362a019c5a51f3100c62858636805f2e0c117402d851a107c1e440238c0e1e92009c1570372048a008c65d0ea5003e134800f0022004c01188f907ce00b44b887950eda35cc0188d4711c23ac44bc8033005e1fe43d688bd00da16042a68ff480db0dec343830f026601b4009801100e2003c4aa85db01c617b447e85550ea21cdc1cd8603115e25841028c8b06811fe61f387950eda35cc008800f002600c46a388e1026601b403885ed11fa3cf42d189550bb6254407185550ff21cda401c0e31ec91fe6301868712c211fc428856c804700440078013005a25c475889790eae008c47d87f90b463fd23fcc06d006600bc03885811f62153c2ef402392c200440078013006209a401689711a8e23847588979061e24ec49980230ff2231c4648b2111822f2445c88451236200c4578379040a0d0419e80e501c60f5c4a0895108fe17cc2b28cdd0eb23e0c29b88fd081e3cfa401c0130022003c1cd8803004221ae34487588ff300440078013006209a401689711a8e23843fc8941073a254423f886b128a200c01086890c4a24f63948adc90d711fc187893b1266008c1bc820516b23e2c78e86090c0e039406e8acc8ff300440078013006209a401689711a8e23841878eb112f20dec07187f912ca21ac4578f8b11dd21ae071837b061e24ec49980130022008c007839b0cba40e40108689132a0f641eb886b068207fc3ac891911323d1c2b4486b89f6253a3fccad512da1fe44a2839b1007197c81c47f98c0a038c1bd830f040a089c1a0884110762cb457986390eee0db2016c269026600bc018802d12920f841ad41638472195a016c2691d6225e40098011001e00b445789610746004c008800f02c623e41f387f910b6200c102837d061e1cf448189091202242c460805b1762))))) (q (q (q (ReplayFast.packedGroup 6 0x212c7ce89e90c32361c1b089f10e76240c30b88930e62160c06080bf190e3acc6e28dc113b1371630b86110e62403a6e0c6030a823ada6c3c06b2109212e4f486170c32224c1b089f10e76240c5d9884b0fae2fc43998069071a085c676835a9a9b1a244f64cf38e622c9a653c36113e21cec48188c10c06329a3ebc9e106c227c439d89031766230430b861911261ccc39886030fae212c1ac81f70c5211bc2c189d5194f2d644e8484b8e620224043808b01a6030407985c313aa1fac75947d793c20d844f8861113ca1cec4848b2d1762240c02d88c1121a185c30c8893015a180c044808700d2022c7ce821b10961a4c34a8ca7138a0e1c4bf82050c52395c670822108a632d2110c93901361f244be87d704421e92670cbf116191f5e4be809b12721f243e287a5104e0c4c13e87d6994f02a40528089124308ec135484b86c237a23cfc73b13e119d629d8c468cdf1a247e9436193c20d845af86030112021c045806b194e27b46e089e50cea168c67089d913a2034c4f4849b0c32185c44980f31f3a19bc3cf865f10962712337c08b0112021c33a806b16be0d8467089e90c32185c44980c10b462764398866f0b8e3ed23cfc0ab01521c8436789208ceb27544e889e9194e27b467983610e8a180c05580a90cea35343914675994e27b45af86cf0cea1e7c4fc4cf3994e27b430180ab015227a467987211a9b1a1c34e903313e933ce65389ed015602a43348dd4994f2d7c398806b194e27248428cf313aa160c4f480f30c32185c4494cf399e627d434489d10c0640ca679cca716d62722653c36116be180c05480a500d20cb465389e90c22186467989e50436168c58a89d113aa18943148d870d0e08144fa89c50ed21d243a2827499e727644f28ca7065a0d84301897d013601a449c86190c2e086c44980ad13a2126c6798dc513ea1a248268c050c4a34a410381ff08e627143d290010f9208741ec863b1a9a1d826e2cb5f0ed21e1c4904cf393ca1864034832d04360d8404486871a5233cc4e24d018ed227d2653c9d100d62d7c1b08ca719c227544638b8508fe34044e085a713b214ac25d849b1b8534060358b5f194e33844ea847f118e2e14196852b1dee27146e089e906c202240348619043633ce11d900099c31cc48428582994f231c5c28bc9117e2d6c19683610c0601a44f486110c32279410d89d1194e168c2d489d91382126c295863b0982087402490011389329e033832d13a2034c4ea810508fe169c653856a86c337044f08cf313da0d844f2878f13f22b546704cf38f320d82670c79513e91e7e398879e8e0f05dc2e3436196be1cc4034806b06c233844fa87690d5e185c383893113a91c1e4f0836113da2d7c67089f50ed21a1c38389f91b8a180c4e88ce98a5611fc37e8fd90c49338638389f906c227b44f08ad51b850d864f0874d0ea22d7c3988603015602a403583610cbe27944e289d1210a15f44ea847f19c227d481986870e461adc6798629040a33a2679c8bf16b633ca670cb5f1a011c1e3a68b5f0e6201ac67089ed13c22744842857d13aa420c4fa87690e0e1dea841c6032066356e05580a91ab540ce23f8fd299c31d4467489e119c240cc4fa875106ee420c1cd89c4a10b118c24550839332273464ec0a9014e3272670d03313ea1d443a6897d01360224043806900ce022c670877d0c7e27944f0868907223e74200839b074634dc4e2503396be1db43a8876900d21bd403586af0cd240ca840c4631ffd34066808768a0ff113420c8400a0fb02a4052821d044e27141cd865f04e541ee72a82388197032c0915079814e0294043907782aa055c05f8122a0eb03e42bf50738c521cac1a0507193ea2b544f6506f86121c7a836c3fb15dd390e1f68e428b1b1cb42c6506b833e31cc00e80fea0d30a3c341506786420d541f5c3e907d601e2832c7b111c9418e14683c105d619fa7a5c2c71e952eb632e8bac8c3f0aac1998065111e237430f8696a0c30bac21180950ddd41762a6905ca0bf15740b985c2a0bb168c2be505b8a02068403c4ef38a8e3bca82cc3211fd1415e1f7876aa0ab1db43b483f11845414e57783ff0ed9414632d904f846a1942826c693197d412e20e877ea0931e2c703c6eb1c0d411e1928611064626241908e5909ea119432786570472411632d86b4a08700ac014862ca0731fe418c87a498931024574836d0d6e3122818c9c1002e006400a88bca05f067407e5029a04a0db41b78227021a282a812ca891dc62932740c21d13c219744f289d10cbe27b4740865f00d201ac6eb86b49d031a1c30286b71d01406e1ac80c51bfd3a067408638a00302a4052826f0e9609aa212c3cb080602a405283e7084a27341878dc706da07dc1028ff5843a09ac4e24fe78112021c045854f1f6b178c7594f998d0e3e4e33f89e8801f003c7f34f25801e3ed271ec00f1c793aee0078eba9c2f003c70b4eb9801e3ae2635c00f18d53be60078f249d53003c7544e5f801e397a711c00f1c45023e007808e9cbb003c72e408d801e0232020c00f0081024600780908087003c0214e4d801e3932022c00f008926260078988907b003c41e4e11801e38423e3c00f0f8d37fe0078dfe990b003c6424c23801e308a5f7c00f17dd2ebe0078bae98df003c6374b11801e2c4259fc00f167d01e600780789617) (q (ReplayFast.packedGroup 6 0x27a44f6879f1212240444b8b2d17422bcc2f8857106ee10b41c689c50f4627345758cb706420f045f9867c8f4717cc4be809b12723c4c57483170f8a2bf43e845718f4627541a489f50eea02a40538089010e019c04584450ae217b41ab80050bce2f440798b5d1d6605e42e1479f848a1e7a3d1c24513e2314412289f1069227d46d289ed00d6019c2b085e106c202a405387a307c20c845ae84450bfe0ddc4e2873f120624245f88b2d0eb21a1c4f483c115d62fcc33e8cb78d6e1b3468b89e497e70224043808b0bce42847594b5d848a27c404480870116100c3bc85ed0d6e27642f38eb30aaa170c1de8bf306c23e643ac47a3869227d412289f1139a17cc3ba80a9014e02240438ae9084617c43d18377088a0f2c5f047a388120c5c12289f112fa026c49c873f120624045f8885515e61d6478982a115fa1a4c58343498ade0fdc3b8824513e20d244ea80a707ee02a465b844506ee1cfc4808ba112062ecc1c689c508961e5c4f68b5d138225f404d806712721e8c6a4820303f6396c1ad80ff01820f0c4e68ae90be6371272dc73f12022bcc5d08903176625f404d8939061a0c844a689cd15d237167ab86bf1ec53526343824513e20d244ea80a707ee02a465b844506ee1cfc48188c11e7227423d1c687048a27c41a489d5014e0fdc0548cb7088a0ddc39f890115e62e8448188c108961e5c4f6838d16ba27044be809b00d224e40fb8347042e31640f387290e560f042f989cd15d210247ab86bf06de1e8c56f4cb796ba0d241fb856f0eea0d840338571104a10b41ab8e5b01fd2d761a489d507ee15bc3ba80a9014e0e3c222857106ae034c65b824513e21cec4818bb311821eb44e845718112021c79e434987ee1dd405480a70112021c1a4838f20b23c1a1a4c3f71a920fdc2b7877506c201a40358dc50d5e15c423789a90692224c5e88e408ae309144f8856f0eea371439d890112062304034806b0d5e2d741fb8cc10c4a18b4395860503ee2794751836113520d244498cb11c8215c41ad43498152029c04480870aa238dc2c1832106923c1e21184449d472bcc5d083f706c215e41ae835b06ee0c8465889cd08ba312273ec9030c0a23043124d498ade1dc2660c56f196d2d762b785ed13b215342be806b091611740439027214909165ae89d516be019c0358cc11cfa24c48388ea30f2a09144fa80fd1b1235242c38f06a0e316142bf855109153c1e1ce90789a93022c04480871f3a2d7c4ec8dfb20ba034c2378d49061e27141028f1d06f23c1a122c9d10f3227b42958cc10f2a27d46c4806b16be2d744ea8e7d072234f43a989c10cba271402485ed13b215346fd905d01a611bc2458ef7095221f4442887f0b3a23043fb88eb020e18b46628245026939f65ae89d50b463c625e0cbc106e1330666089e4908f0c3c4234cc196ba27546608e7d1e313a8e76187ed01f924c600e8553126139f65af806700d637ec2d1905d1d561fb42458ddf803a03f2660c7950f3241c25aecb5d13ca33044fa8d890eb22464324889913a211fc6bcce7d0ac933065ae89e50f2a2ffc4e2808b0112021c5b58f9d0eea02a40538cc1089e0f9c0f089cc99830ddc1ce89c1061e200c4e84b5d998227b45ae89f50f2a35e43028b5f13a23a8c6744cc1811602240438b5d13ea2dac7ce8795198235e43ba80a9014e377c226844f07ce108a6efc37720fa0c3c6ef909e96bb35e4044808701162b544f68799214e0ddc1c8839b073a3e744e289c1061e081483e8d1916ba427a853c0a9014e11342278403079634ee69d87789af3181405580a90d6e1ae46bc89ed13ea1e64391868720662742852c3610e6d090e2d48242a14713ac30050a189ba424a84fc6050c7142760448087011615542f38eb29b131a244f686591b11426e1e581f706a942660f28216a12f1a343e24d798d7227b43c98d789c3f089c70f509584ea09cc0f2821aa127021c033909300360a3c0bc5093811201a444981770521424623284ae9adb1b043814d4996be02a4052808900d201ac82e854d0b4637ec245801f08ba16746a48d6d0ea6086c847c65d12414236069833f01f22722845c08b00d6153c2a9855109be2d3444950898de219fa843c539188d420e23d85649fb3029c052806702ae055405f81029a3f02ac05486d51a3d12166c184849fa7156c39b4f938d821f4a593c55d164d307e60f87ea9bd30c841ad4de18a12143c37e4dd589ba17026e1cf5d1f250d861b08dc2994f11fc6e043619baa18bc398808b0c3e0d842cc461f88d212ba1b0cdd50c5e187c1b0808b13d216c430c8617194e224a6c3c56f1b0d37564f0836113e2187c4ea8de113b137163cb88249b831cec59986288c3f01ac842861e9b0f1a1c43b461f8c3e27d42b787310b0615f44f486190c2e224c0778361011602fc6e285ae909710943be461f93c20d844f8861f000a17b439d89f912062fc4425875899e705dc1e3484b8d1227b43c88d5a8faf1f8c073461f86c227c40448087011627844f486110c32185c449873b015a240c5d98bf100b61f5c1bb884b1f3a361c4ea8c970c3e276465389c101c61fac7598cf3139a0c441e8833e994f1cc408b900e8c3f0d844f8873b12062ecc66880e50a7225f404d89390c3e2bdc653461f81ca2304301809b1272189431486890c3d361e0458089010e) (ReplayFast.packedGroup 6 0x113c1e5875b123221fc6c0810a902b001460089f8821727341a48069021601ac35a89ed0a560d8404480490982124c6e186568a4b20ec212caf31d110d2600289f905e227c4011809b0c5e378c044808701162dac6008f9d138a01241028bf705950bc608589ed0a56026c00289f905e233fc3c5874312062424480805b1b3a2bcc1a486fd0d6e1df420184191d1227321a4c08b0112021c00289f90c5e378c3c588251f3a33fc343877313d2109480842f193ea042c4f68689000a27e40118d38821700144fc8791000a27e436a80051b7d02c63c68d1e813700144fc802313a208741b082f10cae194424983490cb619644e289f1043e088c02487411212242c6268c15098212fc290852508e6026c0588136813725f404d89390216042457140b18e82242c60a890115e624245d8890310aa0124002897d013624e40e481cb15be021458287a110c6080c084831b1cda04d41b782a5053602c41d6841286c715347f389d8869327a44e889ed0a5608741b0800513f20bc432b849300460d8c4f8873d1212313425d847f13aa18bc6f1808b00d60d24343867d0cfe119425684df0a9a424c2e14349800a27e44e889ed0a5608741b082f10cae124c011836313e21cf44848c4d097611fc4ea847d08e6240c02d88c10ca2199c11e834911d618bc4be809b12723f7438282d317e607240e58ca30bd627642a684a9198208bc40a8b050f420a940568fb7112639044e44cc18c1207643134ca392fa026c3cf4bf393a227b42958349116a18023cfd0650d950d8e17880051b9627e21a4c9d10a5608741b0800513f20bc432b84930ca2008c43f8c0f09821cf40248d3313e10bc60028d8113f10b2e102800513f225fc6e389f5079609163c5876c8443034c1e5835680470dfc1c189c5180227c2002c79f12122ec4481805b0116022404383491f3a09144f8809b127200144e083890596271410280230e521cb46678dc1067a0d0468c82ad09da11541e580df00ca1f346608871106e27d4241868900920bc473640238116022404383491f3a0b2c4e282050f3e240c5f888c112fa026c49c822113ea2c347e48c971a361f2401183150f4a25444e840239272026c12289f10116022404383491f3a00144e083890f3e240c5f8822113ea3f2458682cb138a325c3e48d1b040a016c4be8341111e035401142218442378c12289f10116022404383491f3a1dd41658363139a2714102800513820e243cf890300b623041f38bf30682346406989d50ee23c7c5fcc5830b0a15342d74bf3848a27c40458089010e0d247ce877505960d8c4e683e7138a00144e083890e56330466742218116022404383491f3a1dd41658363139a27143cf8903118234a4343822113ea15bc2b8c3e70ee10886110879f120623040458089010e0d247ce82cb138a34a41028b8f09da18144848b2d17e225f404d8939161a3f2468d888f0f8a0c543ce84530c6e1b0c2f98eca84431e7c48188c10116022404383491f3a0b2c4e28d29040a09144f88b8f09da24245d88b2d000a27041c486051cae1dd41b1805b121a1cb422a833d06820ab406f80d504410b2e12289f105961e7c481808b0112021c1a48f9d062215c4302888f12022e842f880051382016c1c488570be62bcc42a897d01361024574836f1d12179c57e8ca315be11543fd88291b8206b47bf83ae8ae309144f8879f12022e8416585f1000a2704481805b0116022404383491f3a0e2442b85f3062208f4579885512fa026c2048ae906de3a242f38afd15be362c3fd8b83035a3bba165c9cd0be209144f8808b0112021c1a48f9d000a27043cf890317e20b2c4fa8fc9161a24045798ba1013624e43ac8693160a15c25aec6c50f471de4168909e8ae30e244be809b061e25346f542cb847a022c044808706923e7412289f1000a27041c4879f12022bcc4848d9d1206016c05480a700d201ac2b783e7061e25343d18b5d08961e5c4f682cb01a6038c06a89d519821dc45f986af0ae21bfc5fc8cb7840e0a9419e45718f3e2404579808b0112021c1a48f9d061e09144f8800513820e244a68903118225f404d89390d6e2bf48458adf0b0636f42b842cb8f3e2404579808b0112021c1a48f9d061e09144f8800513820e244a6890b117230544848d9d1206016c4be809b12720d0419f820719822fcc5fc86ff0e0a2bf47438d8b03121f0c1654bf992fa026c7338e2097e7148c35f8fdc96bb15bc216876c8f47022c04480871f3a0f9c187856f0152029c052806900d611142018b1f06da276410e826b03ee086c1a08d19003e034c4ea909d1fd900160458089010e0d247ce80050bda0c3c4ea81250f3e2404579890300b6230412289f112fa026c49c837d0be61e8c1cc89c5040a0d0406e8f0d111e36f43f381131f722fe23d1c24513e2022c044808706923e741be830f0f3e2404579890300b602a405380a50f4607dc10289c504d608741b683710806041c2228e630299225e0f4821a8f470c3c05480a7014a2f5c1a083cb01a611146b8814c800b00142d28f18800b1e7c4808af31206016c0458089010e0d247ce824513e217b44ec80050a9a34fc18787a307323dec4e247a38152029c052815502ae041c8468d4106dd0d2612289f10692314a2b8c46f0c490d265f8834913ea0d843ac875d0d0e1a2434986950796))) (q (q (ReplayFast.packedGroup 6 0x1024744497d864e1cda49dc54d0e6d24e606a834092633d2c6b64005800a278244bc01b01f9212e1e889949073038c1bd833e86c320dc17b425d86f63462123c39b04e5090607c839306b1032e07c85ae81630f443ad40ab871a0d52054c5a9014b0e7c3a9408b86521cda044c1ef0471021e0f7873680d7079411c4069a0762352011c78f1d85001600289f904821e3c01140678c0a40ca011c0690482008c4e0800513f20224043808b00ce02947ce80a9016202ac32f89e5138a274469488c7179201ac2d485a713aa24ec4ec406b800a27e412080a901622794302806713a227d4034806b20662752035c0690116022404380a51f3a019c05480ab0482197c4e2800513f202c44f28d29119221141028b5f00d641c43a880d306ee30ca054c24100462704761806713ea27b412080a9014a008c4e0839d1fb102a61208023138216a42d389d513b22744053c53915b90296034800513f2090401189c11a7a310462189d50b4e27644e88539192211fc4f284530aca02c432e887d11d2226c4f689c5164233142958f39048e130a033c24100ce0d8439b8023138209740528ec319c50296120802313820e74120806706c21cdc01189c1014e02940438751029a169c065406984822d7c343806910963402034c241000a27e43c3878d1a9a27d2033c24116be00144fc806700d20d3405486870ee227d4344884b0f1a27b2054c067000a27e41208023138202a43c78c428153019c191808900d20d3c054823901a6008c4e082411a7a27546588321000a27e42d389e913b2274429c847f0ad6226c59086250c0a279436f8c7908ca3962034c023138209040338397064a029c0528087029a055c2d3812280cf00144fc824116be008c4e08089010e01a40458f9d00ce1e1c3b4876d0d0e0f2c761839d07ce27544e689d108fe24c44e28897107124c61bc82051e3a2eac6e34067848200144fc878f0482008c4e0800513f20e7403340a98482008c4e080a9014a02241cf908f04e90dbe0f38216848300144fc82410f1624c41b789f49263090400289f90f2227b2449c47f03ee15b42b7c0d306b90d8e147867e848327c401189c10152029c12089f510960d8c1c7844f07963d22292c5550b410d8e00289f9011602240438f9d06fa27d401189c100ce0e644e283631799019e05480a700d2019c83f844e86c7016c5f8884b000a27e44bf8362848309044e84453976623046bc425d800a27e42b78244848327c400289f90ade1da43b68687079609044e2889306fa081439e89031182016c7ea42418ade27c422987690d0e27b42958089010e022c1208f9d06fa1cf448189091202016c6ce8af30dfa1adc29242418482275400289f90ade1da434380231382029c052839301f2055c2d28cbb03ee316430289e51b021dea120c45313da15bc3b48687048220944e4424188fe14ac1be873d120624244608bb3189a130c23f802312fa24e464c8f1d0f5a1824303804b01ba39ba011c25d004627d44258fd10481212e00289f90d12356c4f648158d1234da011c2411642242439d89f1000a27e412e856f0ed21db440a83cb0d0e0904464884500462794044808701160fdc1f38f9d139a0c3c6e38df703ee27141cd883884bb09045908909000a27e439d878f13e1090601189e50c0a00144fc825d13da09043c8800513f2356c3134241909627d412e89ed000a27e4044808701161e446ad80ab04823e7410289c50cbe27c41c48930848309744f6800513f227a45b289f10706212c4fa800513f209744f6879117e6273401189e50c0a356c31280a9014e09044f8873b120624045f88af30eb60f2c2258bdb08063b8c4e24bf387c232725b5c6cf0f222c5620c877c926340343f989cd07961e4464e484b84ba27b4229c0051a5d02ae00289f9015602a439286cf18e1097612e845313ea00144fc878f06dd097622989f504ba0dbe6d289f086c71d844e683cb1939097601189e50c0a114c4fa86890c4a11bc60281f7024a0d84044808700ce022c5af836f1f3a34a44e2884b04ba1d4458a85ad06c61cdc2c180c31bd90dbe01189e50c0a114c4fa86890c4a3014120c1f70152029c05283911a8e1fb4226844f139a2c542018317079627643ad810d1232343c1b7837504823fd2229c00513f215bc22989f10f0e1da41228687004627943028125000a27e4044808701163e746948b570c4a27140fb883904ba212e033806b2002274423f89d520e224c407e425d8046279430283610112087411d825d03de1d3439b8b150a6e27640868dd3114d20e605480a50e9e3a0413548158112021c04583f706f63e72229c00513f233fc00289f90ade09140458089010e3e7422986b70e762404579890300b6149600289f90ade1e2c425876c88a714942b0802313ca1cec4848b2d1b3a181484f86371da220546948b570c4a1bf437f820708a614ac162848310e220e417a4525800a27e42b7852511272724122c3f7048920560028d8713f114964ea873b12062ecc0718da913a1008e01189d086931a246bc42f1861e0dc2165cbdd06e1042e48c8d0f06e1026e23f866e80470bc44f8800513f2026c20c8023139a36241a489f4813700144fc878f202227a2011c2f113e220544e2800513f2008c3c7809b0c5e378c05480a7080610644e6834913ea149416589c90722) (ReplayFast.packedGroup 6 0x305e3a18c17026942461c580490675423e28984aca11b07bc0f4826ea1170c9419188f4a0ff14043ca907f0896111c0cd839d00f20ad464483c4a0ff140415c8079032a38cc1e182d9064e0c2c34e8292a0fb0e6c22384490606066c03c41f38d0219f40f98290813314e404c873aa0f303d41ab506d87ea0fcc03c50698a763412833cdfb20ba067427f8078a0b7416c2e150658a9e321c82dc5c102de416626a80789883198c62050558b463642828c3ef16a518c6642863115f31dac3b485d5001d0eae1d783ab063a0c7c1ea83d315f13c8641282bd0a021aba76dc7951d753916108835499631db43b486318d4e003a2fbc6511db6194a036cf2120a224045798ba1120615340368cb11526391452689d7133614dc2fb8317081235441b68afd111e18c464645f795d22a4a036c54d19622a4c0368a911c8a29342a78a8513ae266c4ab9051081b240c4808bf117423d5c82a85f7081a3c8e77f8f22a0ab24045d08f5712062fc477f8c0b0bf23c8e3e88f22996332c448c8c0f20a33c8439e4cb199623c861bb854d0aa6154447e873506fa0e0c1c08a37140a287c07c8ad0996315340368a910aa6154447e8f21151a1e443ac8cb1083610746f6801699631e443be8cb1150d3c862a6806d1522354c54349dd8516005a036c54d0e6a3c8403683f720a101b62a68a3706fa15347228a4d17de154c2a888fd00da2a4c3c589dc80db2a340eb89d713361cf4651890117422bcc0365051a01a0d6c2b9877115de2a2a790d0510a9a391452685530aa223f47908e1107f20af4107876b0f160782790c54d20a2153c7228a4d20aa3c843b6878b1d193c8651b81f71e4141562a6905120a70df451b50518a9a154c2a888fd0a9e084c70882451d1940e639a821307fa0d6a790c3cb1e4140ce2568656a04f0f1c0df817aa01b1cd407d835a9c8b15347228a86a0030f941f180789ccb0fc41f780789c8b2f442a6900d0e6a39947228a909ccb4034800890317e215342a9855111fa3994810c86b1519399639a90210db61b7465880170eb6108473250218e622a2c6e8867ea01b15342a9855111fa0a3c54550018e7e15341be8a3706ee0e0c50283e120b132363bc8c0b19193ff614183c09feb0ef47434fed8da21b4c00a4005800a41b27f3c00520b53f6600290669fab001482a47b9800a1ee2007c005001d38f60028e3c9d77001475d4e17800a385a75cc0051d7131ae0028c6a9c33001470c4ea9800a3aa272fc0051cbd388e0028e229cbb001472e4017800a005a00ac0050029006600280189c23001470847c7800a1f1a642c0051909308e0028c2297df00145f74baf800a2eba637c00518dd2c460028b10969f00145a74b3f800a2cfa028c00500a12d1e0028b4680f3001403c4b0b800a2c2a577c00515dd2c3e0028b0e9f830ab481f4f83878e0f040df8f829f7f14e456c4fbb8a7a14fc5724fb7840e2d5c156833c9f3300144e680150032005c02286549f2b00142e785cb00f13e3e07c819903363fa439a857e9ef70014007876b057a0d6a7bbc00500323e3a358c0051c221ac27b1c4ff0a02160a1f5c00507d53d7615f82bd06b901b657486b91eae143c20483171d1235440364f3d81ea0e3c63a4f25800a2bbc33f4f1f800a0fc41f783b100f22c4426a85c49e33001400c8f949e0f146472bc5550b9214942e08b8f832a35025b7c0bf023924be5b78b8e8a43126429084c091930de41138605040a18a445f88c916b62bcc3dd8845213e18ec1b683711cae092c19e83410a1a06c4152818b0fa224ba77cc7330ca637bc777c2e904713436686909e9dd7172c2e34ee38d0619f41728290823f047c0e14ecb800a005c00a801911593a8e33e86810c323a1e17182909d03001482987689cdf067c1ab4e6d800a1e5475c4c0787361e646034e678a2e119426f415b803e136414940db8cba194205ecb050f42036c0ad80bc9cc70ca419388e09cc31bac3c24d41837a350272dc605193138860b783c69bef089c11582088a4f149c23e84ba98ef16dc0d78c769bdb1b6c3bd4deb883a106c7ce4de3823602326e9c1c101a1372e2888f769b8b102418b8374822b04540464dc383c228c26dfcad51481366608d817301a1214e23f88529b1314e46484d87862e28c26c2c4f309c136063448d798a7235c67fe87589adb295c5288a1914a6272c4c788149ad729441028a189ab717242e0819502f1353603985e09a93295c3448a509a83031c0bc4ccf800a1dfc667877a9a7f11fc6cc4d3d800a00547924d378c0a189257dc53d03fe2bea699c8cf0b9217040ca84fd0bc134be372877a9a3f1b9c3be4d0185d61bb267fc005002e006400a88f899c71a1c33e89bc999f07045a34cbb85d2273600289cc99631a2454586cf1519312618b8c48994708f463c4803870a200a005c32d00151776002819100f117662ec80750bb93276395903898f31dd40f04c71805235aa57bc02915ed127e01e849e97ef0cb40f0400b8eea002a5dcc31117712fce1c38cce9757027c6c249a588c626924b1c9631dd52d7e36c905093f300f47dd49f58c2a39824f8c61920d127b61708f5c93d3145c84849e583ce40824f0c0c71f8127663088fbe93ab001400b8015003222ea4e8c005002a006400b89888acf00142b349cd802e3be24e4c7f7113d27161f3876c9383)) (q (ReplayFast.packedGroup 6 0x64c6dd51078e7624246268aaf14d23b7c88384ba854f1c0c15386fc859b0eb416683a8a3eb14ac24d8cdd176a12ea12cc19304b147ce23790869cd31cd473491409f6306747d851f181c631528f7c44708960e6464451eda3a21e02858d0b104113fbe7f7873aa3d727444fa8988a3d302fc02051e7871a0d628f2c67d05ca1a0a8f1cae914a1258600a8cff13aa005c4b090b485231a0404b8290a3c3296c5748acaa3bf024c37851dd94ae358c52051db82e602328ecc6890161475e10a8354a3ab0d5c132835aa3a70c8c87d51d18a3224128e7c0fb01e641b403c913d011947361e883aca397167405f8e4c93bb18644ee867ea39318641428682a38b05a40b991c500f1471e75f86650d9a340a8e2cf2b0119361e1878d869f8f3f1c8df51c38812296a3d4c15712ea1ea258fcabf23862bd652d8ac71522284c18b84090e7639d457a8b1ea3872aec39d8e7512062424480890b17e221546268ba115e630547ba8f7914aa470618b84091c3a2ba476e8d510542302c1ea8afd00722c1a8dfcebf091613f42e051bd840a29128ddc3010e4546e600a8178a3570e441ab513b802e23ca87ac3212355421e53d8a8b210e2aea467d13b08c6117c2ad88cf21ea17228dbc37d147546d61438682a367156c69951b18e6e0ca41938e4ca35f440455f51ad93c2167a8d5c327043121be372886ea2fb0c848be51a994ba469e2f68a4ca34b078476551a38f1e1fb28d0ca591ac6290a8cfc35506ba0c9407f51838ab6460a5efc38117bd467639b8e41064a02328c1c01d09ba460a8cdc323064a39328ccc9191226303c5d0873b0ef22b228cbc19f03420d6a8c3c095230d465655d91938e76240c5f88abd232328fc6b18a54a31f293408689fea31b292c541800b1469462e83683569f571e647d551498032005c8a448cfa316153c467913b003a117c8c1513b919e13f42454c53a276314a8c5c8cf231313f42485187812e108a8c2c7951d55460e8bf85c8a1ef2af489a8df30eb243dc48c518192062fc43ac8abca2ff06540df8178a2fb0fac1ad517ba2162b128bcc55d15da0052881caa915922b1c8818ab2a2ef0e0c50447078aba1c1a8bacac922ae1cf28b9caaf0d722ae28b8d06d1a630c94698516f8622431a8b6c5a10b32169c4f0516b8dde27428b0d16114b545a652c8ac90016290a8b3c30f147d40968128a1ea2cb41b41ad51639f3e33728b0c00b14893de67bc893ea197432c537512da25a28fa8afc1e114b94576482845f0121456e860859ca2b335ac518515786fa291a8aaca57109629028a9c39306ad454627b8530919f233c8a7c54f223f3afc2e0499184320b020b1c65d02c5233e4c888cf091a156c23185c721eb0eec39b4991a1ea2644467912f119e453488f85c4a29b17048a5c55b0aba024288fc019002a447a8a4c01511e5451e3cb87229323024c46790f5228226442e3514583ee09aa8a1c0c1225545062ad855d011d44ee5f88abd137a1d6289cc9bd0eb5440e56a8ac093231234248801d132143d689c90f5220644ec89fc415002d44f610982c0a27343d4881913b2272005a89dc1bf190d44e60499103003e006c643817900ea122a89bc41f0842005a89ac9bd157944ce3bc91090d724432898c2eb05c619fa897c1bf0b8944b60058a54a25344a40f08a5d14a2294c56a8a56a25706440bc512983c2296a661ca93156e330c5384087810e195a081c15302aa065c08150418a722a3c8208a36a24f29f429c8a8ca24b078452a5123975e1dc2890ca4d0a72292a88fc17900ea123a88ec205144d446e216842b0e4544661c78fe8a22f0e547225115872a0d52464caab136e27cc55a8a2d148a0c3c46451139e6e2b2a888d10d15aa443e2f68a86a21b17b4544510b93ee26ec5178aad156e20545235109958a17b4546510789362a2a882cab1093629aa881c01f091937ce6f98aa4a1ef192487b50f5a1ea007c266848aa20317b454550ff8bda2a3a87ec303058143ee30a8736a1eb007c87a50f986aa0d6c1c980fea1ef189455250f58b823f1e2a7848c87e30fc403c4f019f8e202c2078f00a1e742d44ea801519fe3ddc4588865112200d439d8903121224045f88b2d17421d643ae8c0b0be62d7434982ad160d25864b088b0a1e30c8433f869f0f8e38861f58e20a1df06f40638122a1db1e848754b6d96da427a6eac55b1ba943ae202840715bd06ce0e481b3026d42d600b90b4a1d30c2432d827295f72d64589856d15f61592873c3fd0d521daa134c32104d1439666e85650a762a1283cc07920da41e218fc31f1015438e3998358a1c3156408d85a0a1bf0c9419190c0a1bb169486880f90afe13f4708800f21b708541ae50d98b32166c25581191a79435e03690d58b4a41d2869c4c1008e09aa868c0f90065433e08b85a09d8f057476350cd9766159234dc06511ba1a6a865ca2d2193284c7248ac2a18f0f440588fa107514316028826a81fb16044d680fca1870bf413550c18952011285fc01911e542f665d8652a177185432b86d70db2005a85cc0491a5542de2548656a16b005400c88f4a1671b8c3708d3ca163204c3e450af8daa1e443c050ad89ba3b8a855c4a90956005402250a98032005400b88fca14f3e644e886410e621682852c19f01fd428630a8613008142766ff80ff00e6085a849c38b0092) (ReplayFast.packedGroup 6 0x83c65388eea5770fa41828287042a0b0295cc555256d388e30c83271c454ade19491b29c3f387c4934fd192221a547e852b593e205dc47b52a5a54a2d0c4f789b312de1adc3628adf160a05fc03c85e11e562c9c47b52b38d263f4494f50659f2a4192958d1f300f14abe051809f0c0144ae6438dd525360b3c8e2912aa55b078452852ab802a3c62283c5070c6d0fc6951905107e14aa60078770a54f3c4c76752a587d60c84951c3c3078205bc9514f4d9e9a1de416382d10495248e30b8922844b0894362909ea5470a1c03c52a1807a00ec31d4fab9622416a3e9c6c50fa534762378d1d1f550dbe158836ea53f12043498624a53b142c2c4845909414a6e07982cea5331cec94bc909252b3674949cab91dbe1bf2948cae914ad4a3e1c189fca51b289c68a8aaea51703d41ae4acf8c1618da3eac54f159d0dae24d836b0fa932e69338f9519714a261be8a32a50f012450a51f38a9e03ec8f9528582da170a941c3d106220e9a0fcc22503f14a061c08a18a4ff0f44640527d94aa0f4451f4f6b8eb2246c2958f6aa4eb45cc3bc4fdd86fa14ac7ee52679f2a321a639cc732299498e00c925f8776135c2e4525d8b761cda679c32919e5495e2ad84dd08da19f48fdc51b24652f965f28778a3e73e542c151d18ab6471e2e185c102de134403c51b382ee2c9c7ef83c30b923e540d084f30bc141e61c790789eef00547bb500f8e6a0f22468c6d311a13f1e08c85b09f7b27a42d04dcf803234f48074d4d89b61b4433e40cb8afa032c2c14cf98d8a1f4217bc7d110660bda639c4d701212c7e26b8018919f01dc6a6471b8be2258a159c5ed11f9053e0a788cf1b9e3eac0a7926309fa12442e7854f1d7e172438d848b003a05e40db8093012a421400f8f9b1f2a233c58f8b0105660abc3a34b1f8cb2058e32e86ef02c51c6e7d5814f24c613f4248854f210a3afc2e485cd1f2a15ec32e8659119e11bc67c9257226a497231fd25f1231053e4678fab029e393c3c291d10c7e1ba44288e6124c613f438d8fc7003a007c2ad8019052e17240b480790e6e199c181832b042a2bd683682c08e370864639854f0b9205d48a442198ab600640ba85c8829f498c0a785cd2311053e7d5926309fa233c10c8fc7003a156c22f85c9032a05e403c81b7029e2c048e382b3055e499a38cc4092331053e27e8f9b0ab6117c2e481951a8200740bc8525036e056423791f30aea15ec55f926b0cb6014c892814f20da1c6c1bb90ff221e1cf458f8af51206123e3498d5884333afc247854f1f56498c7ca85c902ee086438c84630c223ef238cd1b524d50866247854f0b9205d47d5926309fa3e6c4678f950af6495c8e3865b237e007c10c9001060e47ec00c86d70a3a147c38c844b038a2aec6bbcd770e753eae7d59274891f498c27e91b3091d49ee2958a5ea4f345cc55f50f7844e28727d5c8cf24f2373c7d55089842a0d627d5d2631f5617342e7854f08de42247e3801d08be118c2e48179012a48cc87b5089a4f2498c27e8f9b20aa3eac2e688cf22223e54844828716013eae93c926309fa122c00e8ebf1f2a173c2a788cf0b9249ec93e8179012a024c8a886f31f55495e8be83210562495a93ec799060e40042258447073a322293dd2791d7e153c2e4926309fa42142458f95119e2b5c58091e50da21c3c1598019036e1d1a93cc661119e214493c8660a11317347ca90890e6618647ef8177245942268da82870b7a136c9328fdf21120f1293cd2630aea153c27e92791f36166293cd2631f2a153c4678fc708be118c2e48665235e0c1c5808e3f056647ba93bc30720020b0293ad18924c549ce5148ac3154e295c5208a0f040a0e145664c6b8f2a31aa3a3c44b0e8e1112938cdb1224949be17282e10cad49b60a28444a4d744d455e8c9f157549a680083c4a4cf1e6c2255265864e0a0c1e452639f8e156c22f85c082c7058c3315261948a29bc5408a2d1556200c509525d957a2a947e8925ca4bf1924552925d947e3c74513525b88960c0400c5259946a081450e525787d60f0292ac3e323f709fc8fd5253867215b2928cd1514450efe1df868299f333e4341524f8fa22c343e24e47864e391a844c3290766023c844524d876e1a0a91dc3272475492e11882eca3771b743c891baa49305d41e451c78cb6471a923c3ef0ee1491639d8b97198925f630a897ca4871cdc920c327247d447655d8a3f154a44745eb51bda37a28b291fc08f012202348b5523d87860f2415983e500f13ff603c83e31ff948ee14783c8a4730c841f09118a46f2d74583523581a63152919c67d23ca1bc2918c31714a948be09d8444a2232afc55e9111157148b60478091011a2582915cad514a148a65568acb156e2b14913c6050cdd48960058a41147a285c4fe82270d720dfc2048d1115d1488e68a8a16a443153c2e08c87120a487e04a91429adb35b4518521d8a7235528faca4914a6292c52b91f51499486e1ad8355072e03fa90cc7350b81466e39a919aa3c31adc8f05217956a2a445618d9b14dd485635b8ae8a4271cec5c58ef6a4230df451f520fa0da02aa906c3cb01a60d6a905ca5700162902063c0c7008143fe87f8ac8a41306f42d05207837a1712793cf27150548160c78dbaa40703dc2bf52018b4a47fe4f085a0a3fb0a048fdc2fb058147e615b8400a3ef)))) (q (q (ReplayFast.packedGroup 6 0x4a7c5f88bb307460cb43ac8b8113ce29a457a875c84cb23045d98bf10eba29a453d8a3f16b211fc9294035806a1a1c1328c9f1555099601a87c70d421a1c132854f1f2a499c2e081911d7e0b3a132c73b120623045f8875911a100d6159870d208200d4132854f1f2a23649334265856600d45288aab0e76240c5f888db006a0acc3869041221e155413285c311b3170426a807902d205b449088b084cb199439d890317e22aac1c6875d07962364192826491b34104458821106ba067c7f640358e1a053c1598665047a1bd419c8035156a29bc5408605194e1cec48188c111a20aac817832d11b140be5408a6f156a1814653873b1206230446882ab12122cb442a847f14b627cc4db89730b6617c42f98c471ee71cb429f902b03b2076c84f87770d8a0ebc1d387cb030a3dca19cc54f1f2a499c2e084d50bba0b3a01ac73b0566240c484890117e22cb45d080350eba1d641568338806b1c341598665205e00d42ae85c30b8205b482c4035865a34c42f885f312062fc48208f130eba1d641e582ad0d2600d410883230155248630c8d4d1242005a698c90317e229245258a5300ce34c43ae502f8cca0acc386890317e24104817875d064a0f2c132d0ad09aa01e40cf8265232d42b6192855d0b9203048ea426584ca0d5a2b7c1f70add410600f8617215940be159890317e21d74332832d0eb234c41ea8693055a0f2c2f885f3006a084419191971fdb0c8c10890f8806b24045d08909165a22ec01a889110ca48da698c69312062ecc5248a4b1296272c57ac47f0ada062c7e049218da62772386c14f05661994182870d15562944887873b12062fc457a88db21a2014410a8ced20b647f41c6892095eb29445558af511b7358c51d470d80e60a640a782b30cca3fb42a7870d156a29bc30285ed0be217cc39d89031212240402d8c4d165a2e845798de91a62291481788f9015a296c18889f3136e25cc8e18ae906fa0db475386c510ae18d45728adf08e6236c582502f9e561adc8e187789a6301dc10a8d3122e223e26f4c61709ba11b466d8e5c9a634784795470d85663fb40a786651a62321c6f4873b12021c3406082ce8e1b321c6ea830500e601dc0a78179236647140df81b720b61c342268399205e0b3a6f4c54f0b82136c6438dd5060a01cc03b912b0da619e416791cf237134c61598fed05321994698873b120624244808bf1165a2e8419cc75d0eb21a4c2f885f30672358c1ea8a3d138e251c4c592368673252c518898f13960ce45294d31842a1cec4818bf119da34c42a7830519da37a430b84dd230638fc8f785c89fdb01cc14c82b30cca08f4467873b1206240442a8ba115e63fb44b989b713e62ad45378a812226296c3028ca70bda17c42f985550b8617040ac8d4113d2167c2d891c3024a0c5c57487f9075e3a9c40581db06fa40aa7f6c6650e7624045798ba1120621545f888cf1baa01cc57a92bd236615742e185c102b235040b989e91fda45e4140867f0c06361c40585a1224241044e989531c72123c8e052bd860a33b482d4af5919e3754332830500ee08546f4855d0b8605cc8bc828115e937a610a8ced20b637a28d9c8e1011a22b445d831102f2181440585370b85416e1078285058123664b989b7156a29bc5408a450c0a11fc653873b188e07fc48189090a7e14f43d28f031766114c62688d90f7e15b434c80e3257d3dbe02584c29cb7185c26e89169bd300fc0218c25871a09aa159c2b30d0e1a84832873b120623045f88dd11556234655a8a6f1cb62a02159c665228a0acc55588d120ca1cec4818bf1184923461598aab0cca451439d890317e2443c3ae85550796309482d88d1051e0a3445891b302ee178426a85c891a3234467985e11162368626a89f0984b01dc143875d079649dc679820f11610ace8a28665056641941438c25156a1cec4818bf100ee1d741e5927719e6083c45d4c25a0ca0a1c03b8c25041e49da612d06525760a1c14c9145184a0f8c6794c2591c200d4432889111f217c42f9873b120624244808bf1091e2cb45d08339961a48da159c73b120623045d98bf10566299c53c8ab508fe1d742b2856d0796034c78681f7067237a451e42b38cca1cec48188c117662fc495e8901174245146d08c2520b63dbc14782b29edf1cd4398867f0d061adc2df877908060f22612c73b12122cb430292a112062304612890117422fc45d9914525820a3c14682b32366178426a85c902ee238447d88ef112223e41be85f10be6329c5ae8fc903fe3dba159c5550aba0aca8d9c19f02de172426d89e91ba6023402085ed0b4242a26e9c3292366374c00a52c1a28a23442f084d50d021a0c36886d30e6217240ba8dcf21e717b485448d182fe05bc0d08e33078e33cc2018733064e3534468808d21e53686332873b120623045d98bf1257a45146d08b2720b61cc42aa92c1051e0aca960ce2109aa1a0a8a2c61709ba353446882189b43199418486050cca1cec48188c117662fc495e890117420e3409783e11b420a3c96084d5228a157449b514591de00fc0219145194d4b061f083211cde01e26d0c3211c420f0426a84031b421a02710c3211c4201e295ec8cf060a4aec6ea92bd14ce29e455a8a3d08fe15943ae856d06723c3295ec28700ee181480092bd025d4afe02584eb09854af61608cf303ee) (q (ReplayFast.packedGroup 6 0x214436e92c39b9e4b060e081bf1f7a172295fc41f1c46023a8a7d14f257b153c2e191430b054aee5eb8a30a56b00d4953c7910d9e1dea613c6190cfe19f40f88c26a3e701cc8f952a58726054c133835c9247156c4915277822e0102929cb2d1b3a1af484f82c50dfd250e35e86f712862b7a927c6051e1d475614391d5160223d257bc0dd15ed492e3458af49b8f0f341518dc6a3c318148f0520f961e1db2906c4d50b8147865ab8af70c4947561438cf2a39f2c443b18303088d471e17081ed047547165748a4ca38305dc04851b385760adc135519f95de1dc28ccc5190de1458e1c683f7162208541818f7306aa0c8c11d82e705c2111c3b182c0a27b0fdc1aa835d06460fdc3b88aef01e2170426e883ea2570e341fb85cd1622174c10a919ea243245c83250c39eba3e5201ac0350cc10cce1998628846308c48614ca986fa32a2845c383141d37a60cb819906ad368653e8ad51501224e5468ad515211dce115879c867302d4074420f8f2e1dcc22781d3184500d6637803515922b2c1078a5d0e76240c5f883390e1f358c5234339806a2ab455b86051592199439d8903118234744848b2d1126083c6d082cf01f62afc38783f3067136861c6854f0c0a173c7ca83f323ae2afc6f4908a8e1f1f1c3874893806a083c52e8acb155a2adc3028ac915061cec4818bb317e2358c3ae8893148d34c61c18a14984b0c7c3e2492195062a4c793916291270f2c332838d11250c7e781831f0f39083e01a820f157e2c9c4908dd5200223d449bc69f1b41083e01a893715063e542e58abf07c61a84143914519e649dc89588f5041e43d41e34937806a24dc5658ab7155a2b2439d890317e21814460929f148e26ec4bb89f71f9230945384937806a2ab4564832107c224dc8908ab70c0a173c7ca873b120624244608b2d1a3a2afc69887c7050e44ac1e3493787c200d4890803515060f845658aad156e181456488cf0e76240c5d9893706ee224e5388893194d24de01a8aad15921cec4818abf156e1814460929f065a29c4033869517d60e8c4bb89f7207e05fc3e3914502fe062c03c8d0509e6368429b8936a25716f40bb91c911e924de49b88f48e1f153c2e084d5190e37540a7912b0e1e19e4167929b0bba44f447a5121957e24865938dd511ea0a3c1938e47078e06fc0b787c71241431e6278ac8a15b0c9c1e350599e1e233266cc5c119b217120c9c5cd190a1da46118193190d40be6a085a0a057400420a844a9e1f230402d8f0f111d3fb600d80fe9fc735ec0718bec9ee70e3410a826a99eb33d40454f2b8666315201acc6f00693b3e2f68a609cff18a427686989a63153c26e8de902de173c2e34afb814602744eb849b09811c6680092a28e1b07fc166428ba09a1ca4841426591b24a9a01ac035157600d4563866504ca153c38c8a430e1a29641888afb1f2a499c6ea85c102b2135426d807902d205b47bb88f70da60bfc145924b1242100c34390c695f729645218aa91566181453691a112321924826891316ee246427d85f30be20a6455989ef136625bc73f831107a210246408e1d25061b140c18085068620bc7bf470da0ca1a84182914507c61c3238cc2650a9e1c647ca8dd50b8246fc26a92b08e3300d4332826515f629642a78ac715522acc302829900e61a8410a814f1a6224646858de90e321adc03b8f2b22e223da73fc7c51d9e1f4436291989a63325c78985f30be227bc4d9896f11a21f1449387d11a161b1467cc22d213d2bee46d906484cb00d45638aa9156618145368a7f08fe099457d8a4319f23f2434a8fe299f325bc4d989ef14b20c443028cf91232192444c880d209a2d6429f853d03fe1e943e480e51b5133e66b18a5895f700d41328a5914fe2b1c3328a6d15522acc4f789b312de08f42d9832d035f11fc30292b300ce1a5457d88d11232244c32488991a162ddc0d74afb88fe181449389250c9222646858855035f2d640d7856487571adc64041afa05614f40ec81db213e1ddc28783ab035e3dca132c03514fe2b1c5368aa9156627bc4d9896f04ca290c3d1c47f0c0a17c42f992b300ce1e8c34a89190c92226457d47a38c0a3f2458687c50fa21b1461288cd124a1e8a612c47f11822ecc57d4af58ada15940728cb284cb00d453f8ac714da2aa455982650d0e019a132c321006a29b45548a7f08fe2b1c55986052566019c34a8265124e2494324889917e22d642b6875d03ee483246dc6a1257523462f885f31e264a9c3e28cf90ef11c361438cf320b623da132d14521fe17c42f98555254a135495a85c8806b00d45528035157a099401a86650e7637cc48188c11a3a1c344818bf114aa234446cc6951cfd23464808ba112122cb44818bf113ce26ac4b38aaf14aa123c5ae85f10be63c4c583470d92022e844848b2d12062fc42a789e71356259c557848f16ba23447ca9267164e17048e3816f02ea23cc03c84cd002e0bfc11888d9147e3f2438648d984220b3c07c805118492346159829912022e844848b2d12062fc44f389ab12ce2abc51f848f16ba1c362f885f3249d0ace03b82150642483a132c035154a00d4159873b157a37cc48182651be6240c4608a7b253e24045d08909165a2fc45d9832d1a6217c42f98f130eb22e044f389ab155e1a5491b42b3806a37cc39d8abd1206099448188c114f6) (ReplayFast.packedGroup 6 0x8546bf906d0aee0d728f9c54f253512ce96b854f1c820e5499091f3211212cc0468043007e4af47ca821523660d742bb91a2a05b4b5c98b81af205a4c448d7502da5ae0e542a78521205a4a6e75f91bf029e170424486b50af63d72816d2d726220e542a7852123e612cc8169089a5360c9407990891f2912ce49192f90965478e8f18aaca05b39049164f5f99121112640d1f5157930d661a8636835f36240d78a81262e29bc11e8aab0c0a1484561932115961ae44db897314b60cb418b902c835f36249908521204a06bc5538aad0d724b5c98b8a65072a14845539321155a4c3c8f18745190224a4495852b0796367445c87031ebe1802990c55525ae1484960d30f0e8a1dfc984877b258234bc1758dcea4532afc56a8da100ce29aa0d7d317047a148481285b3035e2b549148a83263f11fc53841af865a2b144b589af13d629f40d78a6aa04b409452e4d898a42362498ecaab15024c065488539158629bc915c49b0a5637728fac78f0efe1dec37292de9b13362452a85211b1244d46f98a7b26022a2a6c4d22b0a424b5c6c48a4b1492294423f91f49b1349c46c4931b8f1e1dfc3bd841b083a1b94964c015259136263c7877f0ef6106c20e86e5002a005c8548019200a23bc6c488faa4e349c455653198f1e1dfc3bd841b083a1b9476553178a42198a938c605158a2a0c5498689260148ae2908d08a04b48ac52b4d09a21e1dd456a91088a434b5c9388b650a422adc6848f3ba6224432684c52125ae49c45b28d0914a64b5c32f81e09a13148493892d70cbe3cec96b8b651243443455b4521a4e24b5c5b2865f00a614845388a5d12424c44549849b22be2a4c51787a91a9e0c5c1138a1511aa0dfc086903a92434b5c9388b650a422ab45388a830c0a2b2c52e865f145e2484523831107a23422490d2d724e22d942908a8314e22ab423f860514ba197c79d83171241148696b8521204a4c4479b50258a424b5c52d927116ca197c0f092d724e2197c79d8f368f5303e41cb85a90f51148696b85212622443c96b85212622409476753118b464c3a812d025234d487669688cca04b4b5c3cc85210cbe3b0c2f68a1f12ae28142048c3906fe11f48128849109a23045f88b2d12223c4c98850e3901622fc5ac4c2988fe30e22b7c47f11a20c3440588bf112a2d642b7856a91a311fc1ab835501a607dc61447f583ca010a290d2d70f324b5c29090e3234e3b3c302865f11a22464324887f1a161fd482692cb254217cc2f68a1f14e6089448884091efa0f5461248d18cbe23444668f1311b218143ac8693262200ac0148957243a254a468c6050cbe23043fa904d1e26236446893118be64c4498ac5ed143d4c4630292a1044a32d424d849913ae2c1a468c8d3165a2e1449492cb0bda266c468530f8aaa4c442cd50e3a5ae49c45b2865f1e7607844a589cb1496263c51887a314913cee2aa83911c823cec4f485c90b82065446787c7042e410477180450182438a79dc5551c8234cc2d0916d12462e3c2e191e909aa233c2f081a118e9148696b865f0dea299488792d70b0e288c52889df13463cec0248409062e089c1bf8e89109221344278d0f17e221545d88c4d182a249c15082510a4206cc17b82c923c549c6938879925ad49c69878abf25ae197c98793152202168c9385315955e2a9453492d70cbe4c3c8d78a7b262a11fc2c38a55144e3cb461cc04908120dfc61c5315a61e2afa4b6c96d10f94c4e2048a4aa62316644f48b8ea61f4b5c3c6877b0dba1dfc6f6930d883a4522984c77b26121dfa985c37914854c267838d00971f17045c785c8a60f04341bf8370a393106c3c245b9962216e435291c8a60b3754981d1db0b852bde0728af6a6030c5c6bc52ff883610747bb4f299e522a3a97ec51909c14bee2e692bca5f3025400e84d702f2172297bc78b1d714bd651d860514794bce28d851908da0242978c09501261bb2783c51b1e0d4bbe46785c2a5db136c48b52eb85d61074758cecb13aa006400b90a9002a23ec45883170a723ac2974c4db13014b9e0dd81c102a94b9615186fea00b005400b900511614b8e1c6821106b9462e1c6918aa24f2ac44358aa29d5f449c7574b1989aa2c62970c41d0f094b7e20d841d19fd4b761818444a5b735243ac52b594b62a0495a8a90a5b301d42808cd8a5af00d433052d58842023495bc55d256d46e60db818f23714b4e27985c8a59f005c85f52c5990e448616781bf2285415e58886a920ad0fce26d9120806b0fcc01a8791259e4b12968c6dd0ef94b3e1f98035083a106c7bb92c78f2237b26a6c7c71a994b163c086cf15754ad629c831710153096302875d1232192494f891316ee226423f8b5900ce15942b686950e5a14f41d483a70306076c612491f90b2247c3ae43f3806a0fcc3c892c5256a4b1a4c2c90115e6242459689030702089c18b8984a59b0c5c44785430ee71514332c5ef15c90fce33280350f22064c95a8df3154a4b14545873b1206230468e8909165a2af45578a690936363c826863b0d6e08741f98a3f162a2fc455e89671356279c52a8b0d0ee50fce184854f071a032c7ca83f3042a3dcc5ed835d028a01423b9cbf106223f2444787c50a8615143b952cb93c62bec4e752c9802e006445852c7954a29ec534847f210d33368dc801919994b162aa877b1bda))) (q (q (ReplayFast.packedGroup 6 0x2b7c3ce82298d7a08a431c44c98d762b7a22dc45b0bd613221a4c6051fdd0a461488e6d0691230e1cf83972249227627a86ae89672a0c2598ac486930a443ca83490522033c70b874d0e9e155444e44b3955a2a4c55b8f27245629c21a4c291019e0d2466984b286930d2414880cf11864492690cf3b1559230e5888c6b05720af42e88baf0736473c6ff826c8e4f1c9c461853086930a4406787870e9a36341a48d209ca3156c2e44d8d98de0a426bcce5114e534663c78d1906931dec984877f1a5e1b9c1a44d198ef61dfc6f686dd0691342621d82749a0309d413882fd047532f62a28cbc99671e3c6c64ca1873a1d3a379c2eb0de5324e1cf875498b707dc1ae48a18d6e1c0a057c53911322284685880d19a21644305860d015e04443d0863d0d7a2b7a5a2d1e513ca1a0a4bfc38518b5252631183428ccb07dc4a44291819e0a444bf878f0efe1dec20186b71926296c55a8a81155647d4302874f0e9a2d14984831706ee0e441cd8a13256a19948de883b1a31324e148878f0efe100c4bf8cb306ee0e441cd839d1ada33646b68d871cde268448c84fb1a1e32847448227142e27ec1e88c9299b329dc51a8a7d13322872659c2910f1e34025a2cab50b4e4c024bfc291019e1e345a2877f1bda1b743a7837706920e441cd92df083a37ac975801500323b2c00b883b1e3225fc45843498aaa4b0a148ccd905220e441cd912885230a4466c8348927b24f404d429199b20a446848a5b12e626dc4f98a8115562b2c5618c27148a181418891131af2284c071837b15d2249c492892909f620347878d9d1916215c1038ed11965342666c8291204a34246bc91b3142a2a0c5628aad148e038c344831106f6212a8d9ccd9204a368473786b913422b545ec91e29cdf361c5208a0f23ba0f441bd80e3184135e60678ba49a1340946848a83158a2ab45498a470d1218141888d7885230a448d99112852333648ef931d0aaa390466c88cf262e410491683250e6e0a4427985e120da39ba8d9ccd9204a34249384da19b4229da8b1c2bb00f133668b191b307360e7466c51b3819e2de28b1c0cf16f540a6060819101fd02962d380a496570c343968b2b06ad3ae6302847f1b8530ee60e8c3b0bc130762808c1c9a03033c3a74c3b8342066c2274c1d89f21c9a0d7cc1d0299033e96b81af019e153c70c85cd0e8a15fc643857d0322053c5779220986b293450c8a4913fe126c29580491869052629c922a819f4b5c814865f029206bc3c3877f1bae31ac75c841d0d0e340428c8c3b25b2033c8bf85c90a6e2abc5528a7b192229a2067c0cf201544be0718a0ca053198c63781aea01700742ae92fd0b9130ee3c3877f0ed2386c61d4f418ba22c4400782bd0ed505260d792d70292402c98e930f0e961d142d38051162217446358baf06060af48e7826b1bff113c8c381bb0acd336666c8dfe9e77291c5388a2f100628520a4c149035e4b5c805865f22123cec53c8ab715463d045334f3ba2123cec6c4500b829206bc96b8e6d22493d0637a8c6b0f2a3ae43438df322e633a279dc6050dea31ac3ca8eb90d0e28fc93c8f3b14ba2a4c5388f2706222f9a79dce830c0a33a47674dff83c2294a66cccd92559370e7cf856499b318140f08dc314962864524915913fe11fc401872d1aa9247e5238a71145e3c9c7f94149835e4b5c48f839518d61e54412912b22c62c4462181491eb930ee8978cd8923f4b5c0d784b3896631ac3ca83911e820fdc4128b111882148615e8f5d18760d52259c79321ce2c4465841af9bfe4b5c0d78ab50a422ac45298aa30d1212cc51e80b112363674533852b201512ce0d78aaf0a42247c6ff92d70cc60e548f984b29bff06bc55b891f1e764b5a650caa3147a48a45124c3b818603fa597c2111bfd247e0d7852106932ad453c8ab11546449c48c86491132299c23f834883df0f4448f8c3a835f4b5c0f79311035d19966c38a1724462cbc81441afa5ae19940d78c80908f12c428e41af83de19942908663035e211c8d98ca0a583053c2be4ca194a24b5c98d8df3194146ce42392d703de19942908663035e46cc94dd31914a946ce3028ca18f1e008c1cd877f0ef6014420e86b7229e3e2c7ca89a1060624642278d0b194246ca423c1ef0cca06bc2908aa714d6290496b8a8d0f1e008c3bf877b141e100c35b8847165e363a332d113035e148481286651b13443c55646659b0e1814884868915aa25dc4fb8a47152629c405889191a1620343ed8cc30a86151435d866483df14840f78d890aaa4b0496b502d802a22c20f7d02d0a42477c0f7852125ae4a6c98ec5550b8617044f4916ca4530de44cc51dfa26a2af49148aa4a1c30b9c11d4c2795861ae45654b8f954e1ae45564961812a477a0f7d2d7035e1484467929b261e1d2c3a2896103dd0a4630c8555171e168430f851b0521258698b90410c3248b498785a7184e136c4f484f321c201e47c5896103420bf42274c27a61e169c2aa8b8f0b9216840ca8c890c3e10048c3844883df4c3c2d38051262e41042aa873703de48b477180c91f7907be0f881e9184e07bc341851904d60b7c37853178a021ad294dd31d1a122b145418aad14e2029c549502d835e148489441af835e153c96b8521262e0e5481691f3253615f496287450efd4a6e0d79317205a4b5c1ca85cb1f2a) (ReplayFast.packedGroup 6 0x429c91f848d0e6e2ce4377900f04fe39a40b785bf0782140c8b150bda17a47aa995c4ad23d61b8c00b872323ea42a467f92c9014e0082926c611249217446b489d8a4930a4459389d8846f194411b81ed24923e6259cc65723d607b492442f78ba2399458885d315de0a1c17b43f196721cd41f886a309aa1dc492685c496731cdc7d58b390d4a1dc2994cd3f14d14c9e5778d56a64b194c65d864ea647146428b864ea643194428d8652a63b496c509531b856a33ca98cc6b717c930b61948c2ca6230af410d500f84fe403c2e1427f964e0a2413f91d1011d4b0e5288a5314ba295c56a8a5aa573065c227526380a209d2910d221151120e61878838a4b7282c5078ad5141148b68c18175256e48ec046518381260254920429183d640241485127934247720f5c1eb05213ef63918ecb23ea42d4955903113aa30a49644e6f958a1a245564dbf947a291c5228dbf1475344603a8c2180e61ad2429c2e90d091e8e534847f14f511ae2d3859888d3259c4d589e7160d08964af89a313be2c1a0f5cd110f32214c112931d119e308423583a30aaa3aac67a8469064e1cdc0f58d47224e29ec3d18aa3144a28f4533880314151e8e55f89671356279c5528a3f0f4629a2234c7991d5615548a284690e6e39bc20b841524c539be2aa91450f323e7c7c5811d1f7a16842e484a51cde496a688c853184234428a2c04500821682610c8531842460a45ec8fb115e23bc45888bd10062382610c2250aaa45143d38c20a28b155495c4c21844a308426a869f1fa24514022518390a608942aa87a724593086112855523064c72429c2250f2a3aac2358767082e15547368cf5023a214c24985a090a739b453d8c6f18d61a1c7368abf22e62a94557885314d111ae1128c2108d60f848338dfd245a344295fca45061e291412e8a1298771814674446b844a0e6c610931d08d634443cc83090cbe30ea7cfc095012605d40468219052613cc934446b844a30841cd931d119e15543d3846b00a248b432f8f9ea45b08942aa8d33263a473495f922d25734ae40bb8417082a323c6e752bf88d2495a8c1c5e102de17247de84dd008111ae11285550f4e30842d3846b0b3634cc08b8041263a11a48e6925698430e6c3ca8c6b07ce27147558b1123060c0c61047678f2a1d9c4e24f67956a3d9c555446b8cbe0292234c46b08d23f42401c30f100549865408a1324c229145558a2d14de1cb44bf51df822e1672893ca81155629bc23f88c89fa315548b685c885ff0bfc13947a7864e1e9a7cfc21b1a0124de2aa85990b3627a449b4e35872e2e926d0d127156936162e48d850b8534468ef8aae926f27842e448938aaa16644f485c0896713fc24842f7a57e46d2112c7391b02402425987391b02224c1128a371516351c49b8dfd1b4223f41b782170d422c02112c4b31526224c6378a910dea2a24543860514e6266c1878dfd143e08147e88379044e3c3c40e88cd0496427c11285f30d860bda449c4b3150e2a4c54488931cda2a2a610c44f082e3e2a490cd110ef1247e610875c91a33e7c64d44b38e723604259891f0642351c1f088d108324b0c1b783c091a3248471a8539123e0e4439c8d8106420f842599311154a23442f68a70a6230f846a389371bfa085c35085ed23a9234630288d0923f12cc3cc87391b023fe448f85ed156d247e71a84b31bfa4c0430285ed123d37f63cc8dfca60317b455652eba0fa1d9a259c7391b0240242f684b2a5a317b455f4d4b9a960db2961c78d1c1943c618d87a4926f0c8430c828f258643c4368801702ea0f1c49b83eaa5871b4c14690f09b430dbc10b82bb19e523d66d08a788e0f1c1c47a52bf8b7a0f12567cfdf0525080624e8ace809b1efc3e2804d0402094a724c49b1c914ab60f2823aa4f3126c69f5129884249e2816d02d24f24b24016d129065205dc016527982ea48ec938502d883e44dc2108019205949c604992d52483137410c51298dce0a3489486172457137434252299266136c3728b4d229645342e488cf262e0ef434051cd919e4c5a82bc79320ae3f527e9c6171fa536866d08a829b030a4487f8291151e360452c40af8bde17ac2c7810f015e1e7448c8f309b032acc8e683171552181453f9223158e360456052238f221dfc6f692fea443224c543520597662fc44478ced1655337e32f8c928e3f1c9466f871e9a3f106c68f51f7883647da391c01500321c8a8fbc78d25a147d600a8019002e23ba391c01711f50ade15b8722a3e7007400f832aa39f03942b451cda5ee2aea8d9c68d040e2d5a899c7752265429e19490a68ecf1d9c6b94f3d87ea3cf286ec39321b901c618a8070a22f1bd488b4ffb9bfe3fea05ecf6901793cbe7ad8f2e9ba705dc6e951839bfe473a17bc0a105ed429e3999240810f1854043507f9a7a429a3b3c76720fd3dee03b8f7a9e7b01cc79e4fdb86423f6a651c32d194508a63068228a00b0064802457b8af6488286ec54d21b93be600f8ef890970c4442540718a7e01c2894c6e7257d3dce1818f72a22f18bc93c50d786224732835d1831ba9419e19191169ff70afc8334fe78b0e435a358c5010d613bae2a78eea9e7710cc7fd4e5f8c32397a704c7911c1139a63988e6882b7025c0ad4f198af641aa737c3b523ed398e0db92049c2f0c847314dff857e3f9a6c6cb050f8a)) (q (ReplayFast.packedGroup 6 0x1fbc00c8015139a005c45780451e8d22be3c781ef1c0e401c8a4484f918214ac6d541ef91de2d94011878f0a9e213c30188af20121dfc3bd8d19019e100c35b86e50a322edc4a085c91b0e0e6c0ac8a8b03de2ad45168a6f1ad2284a0f7cd871176294c0f78a3c9177361c51f88bb1452283c6b48a6a917707bc61a48af915e401c57848afa00e1e3c2a788bb201222ba45dd0071176374c96748ef8f1e386245dc84f0f1e186430b88bb0ef62d944da86170c3222c43c78ebb11f21a240488d1f0c061adc803804520aa42a465588ee909f401c3c7854f0e6e213c00d83271ba6005c457c77b0a32356a427c54f0e6e401c3c7884f019a22bc643877b0b96402a578cdd3002922be68f8b090029213e803854f109e024426b90091ab5213e2a7873716ca401c3c78e211d76347c00c89d519fe2bc401088fd109e273401f88af2592401430291f50a5638bc35b877d08320cac72c8f7309aa3afc9584e2f9c5e1f6a427c0232062006457888fd021a0c341bf822706e2213c43491f51cab35a424d87291959388680390bf1ba71e3c20d877e96cb401c011878f0a9e37b48fb8dfd002e4aac00c801523ea40c4022905511fa1bac4ea8b650e6e0c3445886051ad3126c113837f021a01a465a4b65a3ee1bac5b28d688dd719643754d698032005c30d4cf38dc6413a08fc11f151531ee991846526492f56259814e88d712a42358906959f427449a49f58dc61a12440c0450086023c8a086550c221bba3d1c5c90b82065497c46eb8daa3e6231fd009011516fe00f8017095a1bac4fa42378c2a0c9c00b91370dd608da2ddc41f1cc116e637484a70c9d145663d801685cb3c9c999427f959e0f220d7c2e105ca19420b1c2870d4219fa08fc0a714d1022e148808b20ae047c39886150c2227640bb8b27024617244678097099a16ea091c1770b722c9a08fc2910116196408f827f0036007c1938163012a1b5c62593210c9e08cc0f281ed211e014c0918d470f321c94217842b084e1d541e381af0b5909fe148808b0cb20b9c0b186d72646193c2e484a72381058e045811f0522196420b827e81170a440b1809701161cc430986150c2202440bb8b270b9213cc28a88cf0b77178414981a119e514560b1808b0e620a4430a8613012205dc2e48b2709e6184404b8e6519e622046b94283a25e28fa045c1630522022c00f8327050635a42aa8bd51ba6197424686ab0f4618fc6a3821303ca079c1e38e210b7e16ec28a4dd385222f542aa9321046607946a3863e97ab136c5ea4d6981160c9c87d82908c7f44d431f4bd58dc22d32141c08b064e1cdc9a185bb064e17445888e6505060f1a045c11f02c6452c045873724be02420b1c29102c61cc43089243249205dc2dcd2d31ad1058e08f8163082e44fa0b1c11f0522105c20a916b02c616e42ad855d0aaa023487a45b98522058c08f8bd502ea05dc1de85b91baa47345804bd58522058c08f85c90b8613cc26e91cd0bc244c40cf8dd3011a16e68a2932a85cf156c2ae914084ff4c942b38b470ca1058e148924d023e0a440458163003e0c9c87d8e3b04fe0b9c256841723d50b9e17586ee84ff0c9c78f85b9051e1dc41e3816f15dd058e04581630ab639b491f4163811609fc39b83bb0b9239b491f846502c60bac173865681171574045427fa282156c39b90a70776174c2e4932708ca403a08fc29104fe196482b92b7023e155499e8c4b12fa2f5208fc27f20ae4adc148865913b2047c36b93210c9e129c28980911caa1e6439284350e9d047e82b92b7052219643cc8bd5064e31ec00b817507861d3c1ce8437023d2f563cc9057256e0a4432c8bd52282156c85388cf1f3e006418086d90e3d450602180450ca5429e2e085c302ea4c94232804497ab4adc916932f0d9a1f1c4e8898902de45045ea427f8522429c95b827f0aaa458c04a84ab0b3216842d3811ca2c70a4413f855512fa458a92ec87f24ab2ae49948aa4a2c70a44853827f256e490c8b185551a6649bc99d85c2a2c7155495b8291268247342e08dd50cd6388c8a2427f8522429c95b924304fe458c99c9255064e4cc4990865d0f4649741e15331a14e395411987a2a4ab490c148914b247e34cc573c4a715cd490e4ec8290a2c7458c8d7463f957e2af455287590c7e29a423f8e82a2c709fc14890a7256e48b48e6897922c5429e3b38b398f2a2ffa13fc291164e492413f9331266e48fc59c85c502de4d0c35590a7091a490c32e87a31caa0f0414180790a2b140c28a85130cad1e8e55e8aa5226a0f2c1f0875d0f4618fa921d3211caa400428185150a26193a59cc0970a324c8c26685170cba400483d865684ff4d0c92186ab04fe156c5938533095a2ce2921c27f26862c9c91690f58ab64cac148427f964e0a442e085c302ea4d148b5924304fe4d0c8e8846507c639a41e090f50d5649529a2c5c302ea4d0c59382911baa4caa9a1c795138949be467923f218211b427985e11c6649bc1495341a56e15549168979267f006400b9144a67b184c30a9144a6771cdc19390c122d94ce661882f723994cde04b80950ab62c7c2e05335861e28ea999ca8314e2291c5178a1512fe2ab2998cb270dc237547118090a65f4adc91689790032005c02290bca65b1ca4337516380324caa807c6530c9e0ba43774e698cba08d43294b398522) (ReplayFast.packedGroup 6 0x10b46e7873b15da323c26d8903121245fc72b8bf1189a006c249823b04e649cc86589a11ad9121e0888c73010e1fcc35b88650e76240c4848bf110de121c5358a33149202c43448a64890f1cec4848b2d0d6e1584470873b12123134965890317e2477439d890317e23c4c4848b2d189a36742958c3f0dfa1a243478a871476126c10084870975238635b8891949a363c528486f965a29bc5488d8f15552196043811118e60b023f9c1110a6a31cc58f873b12062fc49708ecb19fe3e7480280b08a6b048c043854f15da136c3d185cb096214d443742c1956228f45298ab505820df43f986891545044658f8123010e153c8328b2708320f8c91692b71c8e346447089d5003247d41be8de71b9e224447e88650e7e1adc24d890912022cb443085eb040218f40888e28964f17343529246963f048c479c6e723911e262a785cd25f637548df44879dfe02c43e4868910da121a3c1c78b1d7516e65198d631491048e0f78123157510be3c283f38d6e052a091c42f0246172c83685cd07e6021c0678f950b9e153c6298e090f220c1c3938687057a45c42dc86db199a1074223837723021cfa2dcc7910e4a1c7c3c185111ab50c16182821504e910be09185cd23260fce09183b70b9a314a1dbc419052f1e443bf414ba26a4a62091c0870a9e17042e189e9169e021c0f783b7006a048c2a785c30b820fcc3c890ef029615ec48291ed18be15fc2158309085e16bc029814c8297153c2e181ef019644843c887890a9e170c3c086db23724af4167857d02d202040a5829687e70edc091854f0b8617045938175163e1e4420c87810db644ea1dbc0870a9e17044f485c3169e021c1f980870a9e17042e18123076e4af49789056876f1064593816f02ea2c7c4798327002e13347fe42fb876e2cfc3b84123810e153c2e089e90b862d3c2a785c1012e241404992bd1c12153c2e08097120a07bc0658c730e762af44818bf10b86048c20d8093059e15f4040814b028e0bec8e888f30b720f2c89c4b4fa402224a374c0f906b916fe73e873a8b770c1413a82bd0e4116e61938017051244dc1e043f388de441a160ca3d07a22ad214bc44923f21132043c0870b7e393c14b906b0a9e422214bc6df0c2216ec1f98b2920fd021e6f28086846f2aac5228bf3145905ce0b98d84810f08dc2e681ef226a0a5c0434237810e08dc2df854f0b82170c75f92bd20be06f499e85250b3612a402285a525fa01dc2a78737064632e2043c2370b7e021c2a787851f3e0b042dc91bf258a4bec6e98f948583153c7cf8e6120fd08de2df808703de153c2dd8fdd1bce1ba4091933d046e3e542e58abb058210840ba8fdf24ca4004934830d21820abc2d08653020e06e410e844506ee0b2a160c6e915ce2d3c85e42378b86429c0ba8236810f07bc71285cd226a427404382978d6e42fa043c5cd03de16fc73086ab1f2a153c3c2877b083a10a4216843120fe12ac2d085990b4a15dc63e808706ae24ec14b8603058142760f78e250b9a44d484e8de69c4b16fc2a785c10b863afc71290570c8648248a74e258a9e170c2e085bb164e05d458f9145002e1ba46f345bf9c4a16fc2a78e4f20d642268df8e4f258a1b7c72786111f2a4bb473089d1883a27427cfc0951f3d374e3c2877b03de153c3558e61083a10a4216843115ce3e648448dd31ab6024430a93229ba7006c4ba8dd2a1131aac84493230c061ccc30a91d7052e0b0616081f7232643d65608aa90f6a2b1a844c54f1ab642248ca50c38c26185404650bfa52e1cec5368ac11ed62b1a84ecabb0d6e4a62712cde503de38942e6926a9cc3106c7304e258a9e170475f81ef0b7e032c6398e250d6e415e96287849c4b44d494b873b14da2b045638a59148614ac1e88e2498e71e2c70c48518702288a3c4c789032516fe82b8c730b7e1064428504f88fa2c1a573c61315ce00622dfcc730a9e16fc0a78ebf19ae1aaa2dfcc7303de199c2a7904f1bce1ba40918d8502ea16fc479504f8b7607bc2a7801d003e184c573821900321344210817504fe499c1909001060642fa17dc3e305f61112639c54f18e63f762dd91bf1d7e413a639c54f0b763f7436a878508423e642dc909d0b822c9c639509d9f32153c7ca897d012205dc2e485110a2e195411c83050e420afc98d45b98c2616e27eec5bb0a9e3f742e685c30b822c9c0ba8b1f213a31ce991861518e5427611b88f29fbb16ec2a78de70dd2048c20c8fdd15d605d484e4fdd83de153c6f386e902461adc89a85bb2186170c0ba823723ea00647bb8f9d1fba0082861c4190a9e07bc6f386e9024616ec7ca85cb07c642740ba92691b0a17247ef82af08ca3be485fcd670b5e03f26b3c1d11acd427611b90bea0af153c58b86df0c221e9c01683291a3249044c4504f8c2616e410c501981e62762805c32122fa0fa415883c69f3f1e140df8d850b923c7e2328dee9c434a5448d4dd3852e264265cc54f197134662a78d189b5719246024d198dca136c1f985c90c2e4702470cd19005a153c4708f9d0c2e1b941f94d19812a49c261ac605061e32d4102921c91c300b496a88e11f3a05dc584432b803a007c1958e3696cb03bc2c047d58b52153c83a80f9072e430c2d483970faa053c3a94af19d7e1a04477cebf21021a1245dc5a9203122be840814e83df1e3c80381ef1c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5c875822d040202bc1ba4b358c0a36947574949806a0fc43b08948817b0c5c72580bd0d1a4b945ab4b298d7a33e2391ca5b14a2369452b4589805a00d44a989d314e6292c3918a7914ee0c5c0d286050e76240c484888f165a2ca42c4863a965315142a185eb15c90d2618b834893a30a5c4d0c02d1c9e1b7c30889d091fb07b411c48f7883a393a3b0d2f7052d0fc614b802d006a1d8417b83b70dca136c5a6914b229a1724467816f02ee01e447e88f685ef0fc47bb918308420bdc59448fd8c2e2c623d1c6e51bcd1d8620c8975256e0a5c916802d12661e1400c80170d9e008467f8da520590fc637287610ef50bde0ba923b05ee023433b8c2c85ef0bdc1f8476189b62d348a5914d1f561d8c1438680852f2aec54589a1052e1e8c29c8df30e76240c918888e852f2a2c20c8761052e2ae23b0c03511fa268453d8abd0dea44d439d9087120624244608bb317e2334455787610bd62a940c585ef24a6301424082a908d126864d08de50b1d2c9e1be8a4091e71f243e287a511e6043c7dc4b1f8c2a24d24d0cabd11fb23f46378ab891fb2a2c01a88fd12ea360439d8909189a2abc53d8aa524f229a24bac78b1ff10a4e158829291fb00b43c5877f0fde4c32479c7d10f3a043c74f48e1807a00e404c899a9123368c173486f8c2a08cc99046dd88fe315215fca6d08fe2aa2016c035057e00b420d87850dce2aea1f9c4931a7d00b64798e09005a0fcc8e4402d90de4bdc01686dd20921fce3c593088dbb1fcc545402d883e1b74448841f005a10ba3f9c0350b0e39843f98d81005a2aea3f9ce0911fa14e473087f3006a2384161873b120624045d98bf110c22f2c6d08d9f129225d45538a5113be3cc42f785eb0fa125d639d89030b0e18146d28eaf14ad25262c3873b1202240c5f88da11556181495a48fd806a23cc53d47f3883e1fcc36ec6dd0f091fce470802d0fe60b0c39d890317662fc455e8ab90eb21d7434786911b7217bc2f584688b1f2ae46d28aa486d30da431d445b8bde181429c858f021e18ec22d8ae491c3106c6be4891883e35f222dc47908b521be36e8b348fe700d40168a7a8f7b1574308867f1e4a1d8c942444d8c22197467944019b4a2a1a15fc2910f1e381a0ccc447089a400483682bf033210023d1c03514f51e2693d8a7c830306042e445b9938e3d144e145358d121ef2243caab18322ad21f4c09509b6356a1d6c37d251d0b06192835683df08ec13641818a2e11946c24123a5e20fa2043c6130c2a023a01ac1ef006a488c24381a503de00d45368ac10a56021c55982c114b227bc4d9896f155218140918f950b9a0a6456386890cde43d43ac8cf108fa244c48e86bb0d7a2ddc45c8adf10522c1430083171efe0f540c083ac8247021c0f7803515662aa43028487012a29b4560852b05822964091854f1baa17045a791bf151e032c24d8a43062214d435b866b1956363c34488cd11a62b1c02d8b8505ae1dc425d80d30796252229ac54f07d2170a243c03503de2b041608a590246153c5548487012e2bb437284db0a6a17342e487890f0a2b1c0ac8a4308061a248b7448783de00d458f8f76858300d409181ef20ca00b41608b27076f44a47bb41119122292201ac12302221b3c3c2841d02224b1c08883b7010e07bc01a81230d9e121c2e785cb0f8e14c43c8871c890f153c6ea91bf25790fa60df87848223048c043854f163e04441f48487261e39042d287a30e76242459685b90f1202545a78f9504764b8435b89a10e76240c5f8875d12122cb46268d9d00a2158447e83d50eb21fcc55386051ee6345451447f385323d6c6d2868f12be28243e48f730a5621b485c8a228f13048c043854f261e373c6978aed191e24cc2e785771b7610a421683568b73048c043854f1c8216e498785a500a21e2404a8b4f1f2a08ec96f8f730f0a28b455586b71a2d1e2609180870a9e39042dc930f0f1233fa3d1c123010e153c72085b915621fcc55a47899a5e2bb464784db0f4624cc04885cf0b9615dc6dd842d231625d22dcc54f0b9a4c143c4448782220fa40438b1f0a6a121c2dc81a510de23844d0ca6b1b4a2992470c73b121231349658b2d12062384546896b14ae44145538bfb0c0a17ac96648e18e7624245968c4d1b3a240c5f888e10c1e30fc2958f3113422a1c34486fd24a61aec3e849a18c1e126c2f587d10d7a08b431e48e18e7624245968d9d12062304196898f149a3524528849b0bd633149298b5717f6362c15188131bed21be043848715621fce6d28aa28b731cec4818bf1200a1d62243c1ef024604441f48087090e14d458f854f156a33fc4b989f3136e29bc5488ac3034a14ac24d873b1212242c6268b2d10de22e490b84c10d761af42378d8b0fa2032c3e18f950c020a6455586050a4e32d43e281cb0095121e2a785cd1baa46fc06543e98222048c83283e900ee0c8420c92a285831b9426d8b4d1a31044658f8123010e153c0888c73090e4c3c2d287f30d6e1b946e782c10e76240c4848bf100b6367459688e1134216e25a7cdd50b8612bc0de852493431adc89388fd94ae14ac6a486fc91c30694522897313e626dc5378ac314b6284c1c488571556219629582a7172618145b68ed10c6e0b143e284990fa11fce243808702224c3c2d2805118e6033c58f81230a9e1e143bd841d0862) (q (ReplayFast.packedGroup 6 0x5424d8bfb11a621a42fa88a905223b0c8188d690e5a32b25e9c65f17a5395685a8ecb1dde022c7598e550bea42a272ad1f5002e006400a90b51dde23ec765808b1d6614ec955832d007e34f4458897f20620e742d3810299f7089c1bc830f021a395467d82f09ddf005400b80191d6243ca765c32d23493ac62d1854d1c992bfe3cb8afe9d5f160427e8dfa9d474ab413a40418232045c28a80409d3f193c39890cf267939f612287f3169f386c5a74e2b85ee38ac730c5e71559395e07085689c57349471f8e2b0bce285271fc5e714e138ae29d847f0a56159444d8c4d1dee179c5174e2988fe114a712c32321821662470c79511c1379e1ca865d0ea6345c2d18a6315363fdc6e9ca7519bb11fc54f932d15b930d677786528e0f034c07c85691505090e3cc85a9073a3aac1218c07152629c455b8a2f093630d455644859baa1c1a059c9db005a27da004cbf1176614ec3ae87590aca0ab40c584ed0f8a1ebc03287e510e223746e9800901ce0cc466e888e8013002405984849ba72ecc29d856509da11fc34b48e18a9a16a447087d521a241d427e85de8ebf3f5c3af4dcf94f63bb45454dbb9e162b2a6dcc5e71531367e733867c9b1f1854861808701223e626c2c7310ab615748a082330bed04de3fb81369b033c9c0168b4c9ab708e432a4b4d9ab62d345394d7d94de11fc5554d6d8eb22b2a6adcb4d1c55345e32c8b7a9837168c60d4c378f2a345a5b7cc3716dd341e2d18d069a47179c54b4d19a3ae01e268bc5a31dda1d4445d865d072a341e6808b510b4615346838c37812a30dc82a4d0796de04742bf801d0baa122a680c54d0b0203f405f8b5099fb248c66dccdb1cb52d962d4855316c91bb637690c699f31a2c84b46ed885e2a0c556889919f20814517856515063c9c29d8aa10dda169c50a80e31b5133e644c8aad150610bc67c864916b133e6394856499cb125c24c8ae299c72d5c37f8cc1054608fc85847f58e6a155c3fa835499bb405c34b4cd99bfe2be2668c65d0e9d333699184e090a727b44294cb984e609c4181821a996b113c20e879a98e71ccc39a846c98bf1e2c20e8448907f03b441f4c53953a178c5474b9b8e762e6c5fd4c458aae167261fc2151a0130b63b58b4f8a02176a118c119022e0e642ab8041042208c47e2842282770e6407a813b160d2d3629d853915092cd6108832307ee43e2583d06d25ba01e2576c23505fa09ca4e8c2550ca5268639d8ac692eb1e445ed4949a0da436c03c4939a4422a4a499c1c1084524361c483151271238607d83970b523e3c0ab48898a762a823f9c3f70f2a1daa3d5c2051aaa25c406e80e520451e8e08b90a12182195a3b0c39f00211bb61cd8011052118d619083571fb203ec15e80788bc329644258a428b1313cc03c41a98b9a179c52741a78352069a29ac02d157d011e02384c28a4b329c534442f95064c7c5564401857e29fa1f8c205154902664478c4506d900d629c837d1a0e240c4608bb300b63edc3d58e9d0bd617bc583402d806a02641488cfd00590ede66c8a4a805b0264803802c85ef1974669416da32e486a0a5c465095902be53e878919e100b60578099006a0a4401687ef229102be3c780998132155401a83b705ee00b4057814b02da3ddc1f8842f0a490fa61bd891e82db155401a809512661b9426d8c8f15da0fa40b688cf0bc24b6475143f1805a02bc7bb922307e2124c05783b7158e4b8435b8ac1156614d455443f185ee02bc04c8e4f09564bfa1dbd2f705ed052e057802d02960bdc3d183b685ef02bc55d414b815e00b417b8aba815f0264057814b1e0e1dec3c8878507e2155401a840109b62bb446793171d45100604c80af02963c1c3bd879107e2314a05ec0bd1501052e1f880af013200d40a586e509b6323c4999229169a05bc0bb83bd01221f1c580414b87e202bc20c87850d6e1b6c0a543f1a5ee0fc40578099166e25d43f943f1815e1e2c3f740af813202bc2aa8401005a0a5c89483f1083a33942c480350b624c3a2c4d1290aaa00d408c8525169e12bc22dc8cf262e4102200d2f7015d0fc60168099015e155447b8296815f02640168555052e0fc43c2877f080202ba217cfc70b31100604c802d0aaa0a5c1f88d7d215e10ba1f8c555038206fc0c08524852f005499f40af8f221bb204cc035052e0fc404c8d810dbe18443bd8401012a136c61892ed015e4b6497b86b488030a5c1f88035013226846c040af89b618445a492ed1c7e27b43284099815e0a5c372877b0ec21e4404c8a9108022a3204cc035052e0fc43b080af0b121b94499877b085a1e4404c84db0e76240c5f88da108b614e43918759166a358c6718a3b0c06481222dc035017b29dc6d28a7c813324cc2018505006a16cc5408aab0a722ad4561873b120217bc5798909165a36744818bb3118224344858a5b062e26dc4b989f31d3a2ca43d88adf1112116c04c8375093a18d405e4589852e0fc43b080af09b61b9404a86111862379496c92e8815f00d41f8802d13a202bc20e8eb11a4502be01a829707e21d844e88ce50e76240c5f88da1015e2a445268b35150d02be4e880350ec20a5c01683f119ca1cec4818bf11b42242c45c890115e624245968bb30b1223845e585eb0e4625247588cdd0eba3c4c0d292af0eb20f4c2768b0515be2cd455389430452) (ReplayFast.packedGroup 6 0xfdc1aa8211011a184c2a8846d0afa43040c780cb03eb1e545db418f871a0fdc7f4865d0b5d023e002809109fe140421f838d0d0e023c1e583050466084430a824103ea138c355866d01b61cdc2a7854d00a209ac21d84272022063a271c65b061209b221fc0f30aa6160a182c08f000a0e340468551197603e41a98051060a196c7f54305962e1aaa138c38d0cba34245db418f93ca1cec4818bf10eb62a7c54885f51595023e002838d06ae0d540798211031e0236046808e831f00143098d6081230e34742906d1a3100161c68005031e024413884ff0d66252407c834f18ad09c60488005031e1cd41c686ab061209c4280858301f20d3c9314271812200140c786ab0d660e344a4807901f201441824091800a063c1c68bef1fee024470d843f0d5e252415e80f904e110fe27a8501087d09c613886ae81230e3427f8e1b0d5e252415e80f918ad0016190838d0cb6024427f8f9b09c6001470d89490af603e478c8579048a3644746400591520012271c4ff0916196c3559045134a001432280f900a23dca048c65d0cb60c9419187350e66138c03b84f50a02160c07c834f00a210fc35588f718e64674047c091011e005247bc65b0d560e34323864304d60bf4823443f864a0c8c39a8733087e11b486080ca89c7197432d832506420c8c39a838d20da23dc3558e1b0d5e10fc4a4830301f201447b986470c8a31cc6d78ea309c644ac065902f190d3a8e04a918703aa111247bd06d0cba196c1928323071a001407d80f915de01e402883031ee608d4323804318e6136400a8ea311ee1e6a751c44f037606624f2cac9153a17d4547418f800a0d3c19180fb15de03e40798611071a450462b818f13c93a56335864e98af13fc4f2c07904e3014462b418f8c2233cc39a807709ea411c236864d00a209c2002c611031e279467980051ec623ba65dc38d06ae462c6ff84ff0b05279639a85530aa2479c108914091df0e347ae918b0d6a1b348234005831e0e347ae861115de00143518e1118ba0d7497186350e6a0c9421f89e50b06117447786530dc2095465d81cf1313068c0df8444831f0e347ae8e95031e26243c18aef000a1a8c708835d034618d41318445037e108a4c4ce950cb60e347ae8611262e1ad44c484ff0dc2160c00a89a90e6a15448f3821101193a5632d838d1eba184404b86e3046a3a5498b86b509fe160c2a8854d20653a567ae86110d46384462e87350cae3e6c2c1418f8cb6197474a838d002a1b844c48aef000a3cec62e818f25c63024192843f09b239624c4c65b071a3d7430893170d6a411c27f91e70b0608442a9855113113a561c68f5d039e07445778949262e13fc5fc4d6d9caa2b2439d869d0d0e240c5f88d6c9cab196c1848e1789de1b3430887211daa193a277c6cd0c221a7c39084ef0cf937e6800841708951d561ce85a70ea9353632f85a900a23a8c139492f8d0e1a246b98aca83d71e647558ab70b0e1e6450a81eb1506319460387ed0ea229c45178a471a020ddc5568049044e11bc102892e83d70c5c55b856103d634f6550853b14e23ae45564ca18cb2328236cc6d90dae005268fc5f5153d33fe50b8e91044e383a647cc8f09b615542e081950dc2184461889171a9a2bbc98b4c418f2236ca5f3c6111f652b66157830a88c7118c00f807709fe3b8a2c5caf30b163b72567cf511db927560ff800719160cf40c58ec0939b00e401d82f091f7197400548f990521e840b082cc917b15045f345739c2215cc81c48b187222f0a456c4ff0af905b63ca816c915303ec57745dd8afa15fc27f85dc82db0fb43b688a902da00b42e6808a91530fb43b5876d0a020c8400d88a91c7a01e47ed80c11ef522a6039819f1ec905b61f6876b0eda14041908f83056a384403c816d033e079c7b2486986420fb48138e428d5b1e1c1c887f307ee0914356878718811ab63bf841d08363e2c22782b90615127e3c78d1f1a5e0ff6825802086d70ff43b5429786820cf40c582ad00dd07e61c082271381043e361850b0c79011639687291a2a1ddc5ef401992022bcc113838112122cb431c872b06e20db40d8860b0c7a3a544308bb106d60434087849f0f3a1ab40fc40178c0a2b6200ac019002a005c43488a9008a42d42f690a90aaa0a5a440c3af1c3a0a7c13d4869808a179c85a46eb8a762eea022c0211eee1cec8fa802d1d66240c5d98019002e005402288fb0a76159423f92c8808b00b475985e32152153414b403f8d4637e2010c021215200fc2f690b4807f0084854802d1f69008600b801500323ac437585a710d2008401f865d117a2b3c39a8296807f1bac0108745002e005400c803f23ea169c8188eb111f627541488eb30a7622c423f8c910aca1a1c802889f11f221143b583cb07ee20e47ce402190d247d400b8019002a3ac447d803f004201141488eb30a763fdc67f8add2591011600a8017003200fc02289cd1102195436f92ce90d31bac2d38015002e0064758839b072222f2375c019002a005c0228d3d0b3d00fe01f802d1d661bac2f190a88dd700fc37589d50032005c00a88b10c0a47d40168eb31d6223ec29d847f1b863554187831703ee3e746a388ac807f273400c8017002a00fc5e992ab0f3239547ce83911a2e47d44588869215234947588fbd1c2e2b3a434c9d50c0a089c85a8019002e))) (q (q (ReplayFast.packedGroup 6 0x14413881f704be379c71f818f0bce319212fcaad0bce2a520c7cde708fe14ec2b2889b16423ce209dc04320da37fc27a813b0cba2edc052878f1d1a197430892191b0a1cda09dc04320da13d46ff83cb000a004c343818f243204ea12dd04312bd083e3948c5482771a1c09d820f04b61d6c2e089190a6e2264607856b0e76100212dcac7155635f4160873b0e522c8a107c6870276034c12d8ac714de2aac39d89031182083a12dc68702761d6c48c8649181e1cec5548a6d041f3ce40fb91e6831f0f2c09d818f0e76240c5f8875b153e35f433a418f958e2a7429d8266827729fc7a48a8080870e3409d80ed008602341918e4481572a6c6e98a628087010c09d846701560d3c58b40ab8086119423384a900260e3405586df0c8619341368303262e063a055c38d008604ec30880ab0ca20d5423284a7003e1844009838d06421a1448b8e59041e23dc17e926c8157010c232801f046a02ac1908e58808704ec0768005096618441c6825b0dc2095c32b823300861364639835484b7004c308838d04d6193c32b865d046a096c12f801503a232d2160cac7150235f462a426b82760014259866b0dbe1b8c00a8611071a09ac1aa873518e64672135c0ed0c2208441a7808d0e6e3f4c2ab8e8c84c7098c4e84145882e0f0209dc611071a0d7409d81d1028a095c12ac6e104631b8c00a4145827607441c680131a22252427a835d03ee3d7498b92e3000a1a1c11880970dc2129c2559047011a45e47b28c53193e0512118d2e3071a005411882fd089a111c727879a82770e340098d11129213d41ae8f5d262e0014259861102760bf4131825504c219443299321029a055c36f8015240e1654746413b871a0b0409d42578c9e095c32b426795822aa456e8a6c8463184410789f5002904ee1c6844525c604ec1ab420f9d0e0b8c0b4c417002905165638a6f15562a0439d8b331e7104ee0468611064248646398e8721821a1436f8e8c81e310bc6234013871a0fdc07881690276004c3518aef0d4a074c07a907906ba4b8c1908325011a05143c587630346083c2228ff5037e108c0be84dd13e9083e17e826304c215ec0de814c828b113c22482fd04c6098481a857a82770fdc1c683090f2e308c5ed819b041d004e1c680f102d2023c1fb8005060a1e2c3b1813b1eba0d741ab92e3113a12cc39a8325087e31cc0a290c104ce16ac00992a482770c143b1878b071a03c40b4800501ea03b459a808d027608c42ab8d851d1908c62598145832e023439b84270289065e86081458c9e4bcc807413b800a03c407a84b301da2cd404683050ec61e2c1c68169011e0fdc11881452182155c23684f5160e04ec0a3859c828b001407883050f1603d40768b35011a05142ad8e8c828b03c41c681690e6e03c4182800501ea12cc3c580ed166a02340a28095012e2b9c7464145869e00141fb808f01e20e340b483050f161d8c07a80ed166a08c412f8197002a0bf4222814504d5065e1fb80f1000a023c1c68169060a1e2c3b180f501da2cd411881d125ba065c746425f846a096c6b38014846303b4046838d086608c461e835520c2461c39a85630b56109c32b825f25ce159a213c465084d158e86086571bea159a118c38d04ce0d3c11881550ac616aa118c38d0282070483b82310e6d0c160028305005a2d3c122430581e20fdc1c68e1b060a0c844128501129201e4181844f088e05140e891870ace3dca182c38d07ee3c841aa41698e66184c30a883f18b903c61fb838d02d203c4182816907ee0e34357835d06ae4b8c1908825011a1404895894903362f6c2278e1b05fa098c2bd8c5f1d191abe0b48005214a2092182c08f000a0c1435985b10d5d1ace0b483f7000a0e344128501214a0d741ab92e312921ccc860819b0ca60954227430582d20fdc1c680f1864a31741aa80f1057a01e4280882482d3023c002838d02d216c418286af00360074192855918ba1cdc32091ca8d5f0fdc1c686af0d660d54108808d21823112359c7350646456a357c3f7071a04740e081b9088a098c1aa87351c49158e2ab8736860b1e2c74687630f2e0fdc002838d060a0d741aa90290e6a170a182c2bd0422065e0cb81cf8aba156c04641978ec6170444e84dd0ce619ac3de856282d31e5c3c583f7000a0e340b48197039e36d41828733064a10fc860900f0a430254483430587ee0e346da808f000a317439b861323d2239a0e7c38d0e6a156462e8e1b01fd065e3b183f7071a184457781cf01e2065c1aa87370422155c2b1419795de1d8c0e7819701e2034c3088cf30f2e1e2c04783f7000a0e34343873506460c842b190c10af6193c35b866b08da11bc6fa844505de0c1447589270a421bfc94845218dfe2b12182c899189e15b453f41cf8c2233cc57783f7071a0d741ab92e306420c942b190c10af6194c0e78255131105a63b1878b07ee0e34182861115de33cc290835725c60c8419285630af6073c0d181691d191486182878b0ec60e342908735069e44f4746457b8c22005463d8ff08a430c14308878b07ee0e341aa873704220b9c7464305860a1e5c1fb8005071a386c29086ae860b001427a80750f161d8c182443f8e660c8c192923e860b0e3418284278e6a063a182cc5d01fe03140c7c5c11d19023e32e81f4800b0e34002809109fe13d4280843f011e) (ReplayFast.packedGroup 6 0x1e4e2f38a468c632a0c550863114291c5e6fe81e08e1737f42aa854d0bee14dc40493328dd74c7450a46e78dca1b9c00a45f78f1e32d42fb4631861e1baa2fbc78f0efe107420d80151a5e3fe42a685550a6e361c6f9880b112a29ec5068a991fca28fa290c5210ddd0ba619290c11869064e492887d0a562e24778411b82361c2c0c9918517de3a5a08dc2e9023619643c985f70e1618c453c42e98bee1e4c31882e88d4f10244f242e98bee05b438582e90236197c53b8a5f143a280c52590f70c0a0dfc18b8d6913ca29cc66586a68bef1c2c174811b0cb2197c38b88170bee297c50e8a79140628d492c90f70c0a0e14024830f1679205e385811b0cb2205c5f78a78902f361c38b870b05d2046c32f860517de297c50e8a03146a496487b838500922cf238bc70b0236196432f8a3b144629945518a771412341c67d8a868e171c5c0c9870b230a3a32385c11b05d21c2c38b865f0ac24ccc0c988098bce1392385c11b0cbe1e4c3854717a3ee1c5c59b80148e2f10744a242e983262fbc5a6918505d214ec08d819317de2d3466586590cbe1e4c272816d0b290ba608d819317de1c5c32f879305d24964385c39107ee30ec3b542e997de046c32f86590326205c87b895310121c2c5a687931d561bcc1bf8049049e207445288ed0fe60ba2452c19317de274c08d865f0e161c5c10283850cb2205c404872d0e521bd43ab88c100b634a4314833d068211f415680df1de9205e54b853b14f12026531853b14bd1c5e54a853b14ed1c2e510853b14391bce501853b140d1a9e9898a828327046c32c879303260a422fbc793116a32122cacaa1152a298c5108a07149e29d46148a9689cb2a545318a211472281c4018a7485d328e429d8a34823b081437540d181a2023208dcc1d18461e4c6368c1d0f260474385811b0efa10ac3a7411b983a1aa45888e8d183a047438b870b1846066c0ca86a91c222c4434e86a70d0e1e4c3a7874d16f60ddc2d38dfd060210ac3b38d87094e046c6c384e5146a4c4c17444e5947e37cc54c853b11a217dc504411b921e139440b80150386165408d90a10c9d04766fe8793183a047459b86f323ee0052379cc23033637fc20e844a85d329e453b88a51439047660e869d05d22dec3c9874d0d523844611819b162237fc3538687023a169c746411d8e9e112c37991870e9a16b41bb811c8de71bcc38f411d889640ac6fc8015101214dc67a811d0b42144c5a387249013459c4044821952e298c6488a74901337cc55285f790122c8431385f724b1119e52e8311148d0ba65bd87930e9e0ddc3a68c1d1846066c0ca86a91c222c4434e8dff05d2112c2d68ccb08ce1b6420b8d8714f6208429d8a39152a281c53188031441208612f85f7947e289c1028bbb1419129e6908a8288cf1c7c04b84ab1896195430a823885d31d343a785a708ce1ccc39a82e912fa0ca461a808d094e1c7c36a8e8c88cf17dc00f86130e6e119c61a45f7904217dc398861519ee02322fbc7370abe30d2174c73323e620842fb864f05d20222444c8891505346654485f5152d34267d68a94983b1e4c3b4876b175e1e4c3a784351839338e3c78b1499770c841f68269078e03040c88868996b381c62fc7ef0efe107400a471d8e4210ec38e4c57866e15aa61acc350c9d0c2e191830a98a70e4c9454c2d82ba0ea2329cc2d0ed90ffe1ff8652989f28dc74c85ed005a291a622c39d1fed30ee1fb8c230d521c4c95c8c7498430c8c192808c983f40a41ab4bb791ee365a185c321064a3b8c22f808c85bb112422782dd06152d3e32e80a4966b0ca40464821895a423c4104b33803e18542fb4b2f8da21b4c00a45078d76141c37e422f8c0a182411748a586f22292591c7a108ee2c12452c30f1a52229458d4b0786420f1a4f2c3171fc23a224e8c731131319fc28c8682896b1b8425a44f58e62155c2aa867f0d0a13d426f49078642351c1f0839106de0d5c1e08145078e105400a80c1032240a40bd85a3191e24da47bc5590aae0232477c4fd0b0122d673287930baa3f52454c5a9203922768d9868d19c520fe394853b15362a7c531809b1529088645a88b311322fc43f582210eb902ae3ba85e70156097a3deca6b14de299456a8a668d6b2a6c359cdd3152919d65358e01154d194e70d876a8bb318fc2ec812f07360f9c6b987950d0e140483e8bff0bb610640cd844f0612194c33a8aa115361ae45318c3b04bd1abe5c98a628ceb18fc2ec816d025e1e545ff8d730a020f9c83e84190ca6179c523830f1a79194e54b85e7156d1936800879525d50976187825c8af717cc79145679506158e2f38a7489ff307c3ac44279bd20752211c28f2159102e362840b0ef10c163058ee685cf107420d8014858306e40d1426d857a085a133c7352035063e9488ac482774304255801507c2105c0b88c08818b04ec32e818f20ce099c062826b8c2213d47338e94818b04ec0c79067071a19743a98611000a09ac27f80c50e6a0c94046846d095216b2062c07700ea419c3088f6501fe03146c9426b8276063c2268013000a0e34477826b06aa0af435a426b864a308407f42678cba11343088013000a0b9c6c9808d09ba170428090a511dd063e32e813b0c2200141c6868720da37fc27a818f24321cdc2ae8b2f05cd063e32e8bb7071a1d4c3c78e8d0b0e)) (q (ReplayFast.packedGroup 6 0x306060808c815b02b4046401d803a05ea080c01d02f9006e00d810091a3006c0bd48c3945a424453748a58a7611ec62348a39a8a331a449ce79198d0d4e1c6835290df2a7c434c5e315211ea63d48aa0904b28e40058a4e8feb022c50747a995362a5c4418a628f4726a471b808c8d632b2c6138ba68c8f39d469c46438e76240c48085f117e22e847ab857a8bef0c9c59a4597833e38442e680f3056221a22c8c3f7104a1dac0cf8f41057a2bbc28086b10bb515761fb80130ed5156612285010ed5148607c8245071e2be47ae8e1089c3124c244846c86d3161c2f18a9b005a4422081c72b093614ec45188cd06d21642045c07509c22a340458291020513867e18ac5011601d414882ec88d71e5476b443f80a61ea40f6c8e11a4901d62d48023158a0ca445481ed00ea03dc83885cf05d910ce75f843286530e742d48bc2864b053c4d28ffe83db008c562808b064a07b41948a9b0a9e1cdc4da88af16c90ca601185e715890c9619282ed8bce2a6a0f6c08b0b52008c88487350e6607b4176857d1d7e0ca4219c9a51ffe19f2194cfaf0b310bb62ef84f30a0219f48fd859883db022c011910915862ac45538605019e1cd439985a90f4e0ca4726889309ba3e548da86870eb224647e88d0b19b505e6187860506f23ba208bc76d0bae38f2045c08b022e44220abcbbd1e39045e0458a8d005a040e2f18a9a81571064224408b811607b43c7808b8b4e10cc6218bad00a623843ca85a708662eb40298ac50206055c08b84090156022c52b41578b4e2eb471a8f3d072e310c2ce815302aa12ac32384a90c8603b48cd82ec822f29ac53e84330b4e2eb471a8f3d154e11fc56180530206310c1cb8ac5022e046421f86750ada2a6c069808b02ae05e421e92ef18e910fe08c889511322e8448c87790eb202ac35b8687137a166461889dd0c8e1e8a219cb4f073a2b14219920a81ff169c1ce875307ea03fc23591b08867169c081875307ea0d648d843f593b219048ef435989521662081c39d020507b66d98ab8820723dc2ac87350e62040c08c859707ea195c0f281ed0bee1fd41ac819d16162ae21fad0b31571040e2a685a7169e014c3a887530ab21cd4081815302aa03d41fa859f0956190c176c43d08660744221921b002a0dbc17643f58ab210f43fa435387ea1112192c2470cc50bf632f839b180e1e641848d4d012e1c7a123c247005a205c89a82fd0eb2246c6ce8abf226a45cc94942fd902e2af2138c7331ade2762123c087023e00b455f85a32201086e5998cb8832f1b6432a4173a622086c03b8726823f0e6c00840fd8a9e05cc2e4915d01f904162d4876081ff15542d380bf8232166a043c08705222d3c40b8dfd157a2a9455c811f14f5021e6fe80bf052219741cd819701fe091c931839b0aba007400d80870522197440b821b00ee01cc46784e1020a48640288aed1b320052123c197073602fc2ae801b010e0a4432e8817095645b4028827525de086a0cbc39b017e157400d808705221974016808b102e0bf48d78173157e014455e90ab1972168410e8107232224646878dc514a905ce2ae801d012a05ca05fc291017e00b407f801f13b2197486088211cd2148207fc02d235d02fe14889d9011a00b4148865d10de08cc32886ef05be01441234087817e021c0168291032e17148528e510649021e1488d170cba00b4043827100ea03fc1924197805a0a4405f9029064a156c00f89d9175a345c32e88171a66065c2d643259a2e10fc452808c84e300b42688086817f0a44461801b064a09c47b280bf0aba2eb468b8817226a16b455e894f14f61684249925c84e3205c01682911a2e1974669832504e2157489a839501160f2c1a9843b157e014455e82730eb6087448c89131a1e2ddc52a8e1d1b8a05646af427185224454028827091870e5403b821511860c948369114918701cc03b80ff129122d604b8d5a86471ccc174c32305d1205e46188b50ba22c4440b8291005a022c6358795175e0ae45ff81bb072244920ddc44f088e06ec7c548c3916a17445888817052200b404588c318d61e545e18baf0572202422781471eba4492461c02d102e022c46148b5902e0a44016808b0f2a2ffc4129124914b0e545684087810e3c7c6c78ccc904312a46f740878a321bbc97e8093010e31ea40bc7951c3120261cf8cd08fdf178c545470b8efe1fbc7038421002919363c389c51ae61064280864c80e3461403845f780e215342aa8537230a3f0c05585939506075e5628acb102e29c2038c5f70a9a164c54188f70aaa1c2c78b8aa1142a3f945d988b314e22b142958601104201c44048ab680e3072c5418fe5113631346ce889f14e22b1429589f7137625dc0eb86fd054e2ab4217892f1da234fc67c84c314ba125c3ce81291d8e01c2410c5f70b2628542aa854d150614dc3858f1715423f945d988b314e22b142958601039617a42f289f7137625dc4048ab70d7a1f445568cf9192120262a685f70b262a0c29b85550e1629c456288091b76205e56e8aac901317dc2a685370f2a2ffc99945938aaa15342b185550bee1c2c78b85e7140e15545318a9b0a56276c4cf895b0a9a14dc64d889511362ecc5ad8d9d116618042f985f103962024510839b0b26097c54b88210d722f1467c8efd0e0520264bf8a948b2723dc5a585930021) (ReplayFast.packedGroup 6 0x107657989591a350a260168687137a088c20e8415002a46bc36c8555051212ac62585c90caa18542888c31047110760168687137a088c36c92d11516155441082890bee0f0c800871d1b9613e42e342898db220840bb861518961452111c7570c5e33ec4de86f50d0e196c513810305121cf4481890912022fc45d88ba115e61074616802d029e2afc11189e7154a348400a85530a0a17cc5a68d050bda2cdc67a8a8b147e12ac1f08ce715d534864f38757137a196c51381030e7a24245d8890117422bcc616802d157e088c20e87390c5e33ec37a81a51a0a102452a8d07147e44741ec85f11699341e0ba8aea99cf41ec85d81768447256420783170ef2088c52a4c2d953210744de85e7215e2afa20ec9bd0cb6289c3ab81030e7a24045d0841d162a2afc20185f30ef22bcc4848bb10c5e1bd44f38d0504472a94534895904463d34164872d061e09440fb8623147e01241f08a0d071e48e41ae923514f5107620189bd0cb6289c3ab810305121cf44808af31742240c42a862f0dea295418b89ab13ce339c7448223083a323455f441d954a1a542018cfb005a107454c80150a0a11a41ea8c2c99cf2954201873d062e24045798ce685131d5c4de865b020618bc67d86f505860a24201841508362afc39e890117422bcc6058a55062e35446834d1b981633ec4de86f50be6341e5a680551a090a266838289157d341e85789bc851317cc2f68a8b0eae26f432d81030e7a240c5f882c319f617c45a68b371e2628fc2f38beb15320f2c2aa8a55064230241e087370512184c0bb4d059356323267dc693154933de28b85c099eb1a4c4d589e712ce099452a4cdb8a76311c23f8aa499a70e744a043f18eae334c0818a2707a20c441f88c2a99b300b40f04cd39bfa26f2668c1e1014d333620e90ae95a7084427147318b321cc456988f6808312a4255804098630c243904b4d954a1a542344103944e040c1c08aba96571a544f38b35155d040e6668c3106ee44d43cc8d171d5629a46f9843f14f60a4454c8d1705222d3466883170fe20f842b78b2b150e2a8c5d9810299a32d346e1847f1d6933365138379147d31ae3cc8ec8988b00b45654c31944e0dfc5064b158f221b5458a4c1d983a06f44684c1d818e06f400e462d8f8a33e4103862c80631b0c0184bbb88fe1ca46e08c99040a081c0ff8f030f7e1f14275856d0986038c0254ba586fa0c3c6a84b798d862e4259bc37d149b0f645f5474f8cb60c246e58720865f18144608bf1111e3014197875a83c709f40f142e785ce1dfa053c0a70e9e292c5248a5108fe1fc452b87290a7619bc61840a78e9e292c5248a5108fe15945dd80a70fe2295c3a78a4b1136295444c8919189a2924528847f0cba28642958ef713fe127c52e92db0bda296c8c28a4c814f294405389ff0fe21d3c5258a49166e28c407188031b52286444c839b12323fdc96d8a5a966f1fc452b874f149607d449e8a5a92ab07146ba40a7814e311452d40a794a21fc452b839d0e9e292c5d28a49014e29323f8c7f1177619641ce8b788fe327fc5248b3712321d3c5258bbb0cb22dec51880e30f32046c52d87590d0e1fc444d8b2114a22954366906f14320e144aa47f18e9e1fc45254b378e9e292c5dd865916f628c407188990fe336a4528474f966e1fc460e89ff177631ac52b86590f3237f43a78eed149228648ac83771b0e01248c78bc1043a2f9c52a4c6b977631ac1cd80111802168c8d44c6b94a21fc450c91591b0e30744ff87f114620e1452d86891296272c4c78759185624641eb83d90c9213ec31686270682035480b87c508fa292260eca491776041450c87f114620de46c3894b1396263c0118ec314ba1e643ca8a5714b629448ac8d490a5633c496d8c2b0d7e1b0448c83d707b219246878f1d1aa2413a3f8cbbb0fe2041421f47f187221fc43a885a3149a31ac60e47f197761fc450c8bad0b46293460e8c0117751fc64ff878f06fe2eec68b879514ba29240248a570a562eec31789cb131e296c6a492db19e224645f886c10fe206cc665c5ed0eee064a65cce41011930c66188a5a996b308471d4c8598421cda63dcb1b0e56345208bc11719b23a025ddd29b177531ae01685e3149d30ee2378d0097772eec8d44c1d8bda29725ddcc1d1bfa286452982271776168c2a68c1d14a230ec083859d09262fec46681791b6228c261dcc1d14a62eec1138a49047a168c3cc8eab0fda1d444ff8d8722b20ddc0248bc0986305ec5274c1d94a6409452d8bbb166f1e5459b4bbb8522293c94d8ba78bce29725c4c7990ea12d960ff8aed1a352d2e2e69122968f14ac66387051bc20b243e84b3d8d1a080c79c4b379d762952070c0e11a092cd62479236964709f43ec4009976600243f54b11862a03741a04aed8e521cb47874ae79b7a189c31281ff16452b46309861523d1279605889d99f424a0a4dacaa314ce2ad404d8a78935303cc39b494f8a562b0a4a2d2a11b192276031889c8a0f18142834485805a1212497c02d23a9243e016925691db046c35648e18aae1662062cd170189156e2aa8d848aa7156c573417d9aae17da0bdce6d102d03ce2a8817a811b03cc046416b82d602320b8c171011903ae075808c81df03bc04640ed81da02320bbc17701190336066808c8187030c04640c9819202320bdc5530119)))) (q (q (ReplayFast.packedGroup 6 0x122c2c080d3026b3d4409a47db892628bc556854d0b46088c523892d156e353c0bc88cc8a6b14d455b46fb81de15fa29aca930a6a1ca4320c72d1ad114d6549810d0936089c65688a711561cac6ca87b489bf06fc468441d86421e8c1478b0b0845064e33f86830a32137a011c5350326008c20e8cb3157d107620e864118021bea320c0231152190232ac08d06ad19065068a270326008c32a8641157d1ed69838a928c83190451f4655954a195429a87b48cab44d455c81930caa16cc4de8abc8cab19546228a9e8cab0e1435b8999014e338c55f45358326008c47687db073a0e6c1c881930d6e14d455f8dd719c6498432a80a68fb7008c0c987da91db3bb43c78abe909717dc3db47db92822afa37dc193157d107655c81930d6e26d420e8dd71579107655c8193136a008c6698a0d03262ae44da802d1532008c35b8ce30f1e190493e8a3f1b0e0dec48f80e3083919061c8894083272ae401181930c8222a453d46418c822af427fc6fb14d1064e3208abd11da28fc50686bf0d82064c53d80e30be60c3c1bd891f09fe0f641eb868f08d113fe27f884b0fb62a620c9c8ed147e28343208abd22e618bc4bf8a27070a44d455282050ebe0f641eb8a6913ce26ac35f86c10be61ddc2f68193091e11a24bfc02318364402476c023072217b45458be311d90bce1798691198923b65348641157a29ec37dc93d1549190640b8a9922e6008c3ca8ff703ea2ffc1bb839d147e289c506830f0c8229ec08e8aa48c83008c3ca8775102e3bb4746402396fa008c40b8a990512008c5be88ed0df645cc2a6864091db008c40b8b7d153245cc29b853b0a8229ec54586418b4619744588599225a12a432091b08df729ec37d88ed141a2df48b98aa514d21974513802312fe28fc0b68317014d1bee53d8aa514d211fc8668b7d22e619745138a6911da28340248aa508fe008c40b8a991572207443e84c3097e1bdc2498fcd0c060dfc37d48ed8046205c54c81250f2a178c79648bb9c36194a04dc787102e23b41ca8e7d048a1fcc45d809a96fb008c35b8dd7157d20fe2f18a8c8f6b205c0ddc7ef1531026e7088dff057206ea011c02301362a9455e865d14d21aac0a791350c5e2ae40168abf0d82289c4f389ab0eb22fc43da8a0d0be6332a3dacab9127a29ec2a78759123213ec51387d50b5228fc2c0820501a61ed439583790681008e04d91350cba2ae455e8aa514d2289c4de8a0d16fa008c53d883f15b92df64f18a98937b2ae45528a990d6e26f451f83851332029c67189e2937b2a6453489bd13c7179c55f49bd9532468c3ac8919113238042f18a7b0b462a2a4dad117156d026e55c8a69157a45cc89a8df30cc608f41cd89b5222e26ac4f38aa5013621ac3da8a7b137a2a2c2d18d7e936b37cc5348ab71546278c4d389b510d61ed46bf89bd0b462a225a6cc27156920e61e888389657184465a49f98c2238ec61082e909ba12a45ea8c7293b31bf438282a305922c0a4dec52b1236367437e870505460b2417a88330bde2d1a3dbc7b70c7d259e3088e410f451bee35b86fb1d4a195a3edc63f014d030e06187368f0319042548c848e3b2b2c5568ab7085e489a385c611236106760ce83c489931af426446db86f20dfc4fe4655953229ec5068a3f144e0e145dc451593b2358a169c63b05a618da111c5a31b61040e0818abb0446145455f8655052236e232ac1031576145455f89bd0f321a1c2f385ed15322a2c7558eed0b46053c2a9cdb11a0114564de810315760ff63cc83f0820726f41fe86b718c20ff42878103141a1454534873b12022e844848b2d12062fc45d98cfb157e2a945ae85f3169a2c34789875d147e29540c592391b5229ea1fec103141a088c6f9851514d21cec4848b2d12022e844818bf119f61f6c31c86371516124c24c83fd157e2a945ae85f30ef21a545a68cf513ce2c344fc8a3f102237dc91c8ca714f50ff6506802d07fa29ec2d28d90820714543ab8a690e762424596890117422a942a98abf121622e432a82231be64a8460a890317e21ce44b389bd0d0e179c2f98a9916564b5c0e5875d0c02062c28f86db0d6e1c841848a270206319a36dc637096e0e0c09c455394d2145439d8909165a2a9432a869512022bcc4818bf119f626f40168791153217a47fc8a551e26154c23486db0f02100c1c186d5845a3a2232ac515044637cc24c8b7c86cb0d944474553937a1e44173451584462aba1feca6919b62a621f8d1f71bda0ff2144c5f51515088e1118abb137a1e641f8822315760a240538abf137a088c55d86590bce2a6431f8eed220110762f18dce87e326f41118abb07e20a243f843f18f1a1c2a144c9bd04462aec32c83f116f628fa111c9bd04461b5455f86b705121cec0d28cfb120624042f38bf117422a64574877914aa17c4201840f1a0e2d345868a3e84470a244de8223199a2afa111c5e715321dd414482230a2a1cfc481890117e22e843ae841d0796105c0ba83c30bee4b444108a8a8a2b0a2404a82230eae26f4343810306121c846e5853109f2156c2e04289937a379455f8db90d0e26f411186d9005a2afc14492d115161454184874f0e4231440168abf0aaa26f436c841d0706283474f84ab0a6213e42e0441d94aa0c5c204862f0e7e107448045158eae295418b84090c5e040c3a089011742) (q (ReplayFast.packedGroup 6 0x1b1c562852b097611bc74582bb0a9e34d217ec5eb0ac2319417e8a708bd728541bd82910c610bf62c38ab7142a0dec03a839b061e25dc4fb849b0b5a125441d887b06820cf41e585eb0f320c2417e89b5088d17ae0698ac50a5612ec2378e8d05760b3a24ac49b021a0dec579886105e232b424a85eb0ee5075e23b81d6936b0bac6a6497f818e16824a0ce7714f9217e4d9896f15c51c3e20482a08dfb20e450446c7980e197c1cd83090b52498a2f7c5ed13ad129e22a8f4e873f1cec4818bb31626311c8e79002857700b455680750d8e2b1437e85cd1f2a2b2c15d839f020a2adc30284a70c9221fc6858c0503ee0c0c2f78a93198629c410e852b0936434a2f7c02d00ea1b1c12386fd057616a42a785cd158a2ab40828ab715961a2425386491a6e11bc68586051f2a33f43db8c1b0f4e033a253c02d155a1b1c56280750dfa0aec3ea85a90b9a2b2c3448f950a9e091c47589190e1e0a1c3d38a71198e1adc72d8af10f6d0aee01686c7158a2ab437e85cd15961a247ca829900ea08f44dd85b301660aec55b8605094e2a4c538852b1c5e1af435d85ef0fa220cc17a870799923312253c6fd0576168c49b42bb805a01d436382470c221bf42a787370cba306c50a85cd15963e541cd830300a2129c13a908d148e07dc15e82bb06f62b344978a5c8dfb00b43638ac5155a2a0c0bd8acb127a29c2363c02d08ed148e71b808c89d305dc1e344779bfa01d21efc97900290f3e1c08a2e8663003c1aa835b06ee034c5f6873e853b0cc46d3423f82ea2c920fec65b25ad076e1e782cc83572b1447681ab0d8e2b24562873b1212367437e884b0592017c48188c10c4e07dc48588b9176627dc4bb89bb0c02072c0e38de1142a021456f883705ea2fcc0fd8a4707ee0e3c1ae80f90e0e3da454141ab958a2b2439d89031182189c312890b1172240457989091b3a27dc4bb89bb03b6018c23b84e91da218044258de103560b245d58d8b010a20dc17a81fb071608fc3d2831b02120dc20edcac9158a1cec48188c10c4e24246ce89f712ee076c10286c713b1076e5628ac90e76240c46086270c4a23b452381db03fa11cc53841fd8ac21cec4808af3121236744fb8977137607f41bb838d071e28bc50a820318e21f2418d810910da0dc4241823f248907f60fb83f70ac227dc4bb89bb06ba034c07c81fd142a1f2443684830a5627646388109212507f61fb81f705320a8c1018e110dfe28bc3b88005071a26d41ae80fb233d076e4768a4707ee2b14564873b1206230431381f70c4a27dc4bb89bb150611e40ed829d05520a8c0fe8203109628bc291838d187a0d5452e830d10aa1fe487683a683b71cec48188c10c4a2a0c23c8a470c4e07dc4848d9d10aa1d5c4fb897713761f143e487cd160a217c1ef8941111e14fc7818c7103b628bc4ec838d0a4630f452e90eb074d25064bb89bb193923b65648acb158a36945564719882a479426a871890971cec5cb8704863b0c7440548439766492c22947f1a41e1da2037c205070e01bc6ec82a5202e01323edc189031604e23dbc0ef0b011c3e3878a5c8f6b007c30c81928f5724e46848d190bea2b5454f456f84be0bb42f38dbb15aa2a5a1ffc3ff0ca514d66c39224826b04d443542e58bee1cda09acdab123101d65178a7100ea04d450a82e5148e14d4253cd1703ae0bce68b8abf0c2229c4562852b155a2a4c76d8acb0d123a2c2a787371842137490c85cb19e21adc4c042e5826a01d419682e505e62afa1fac65917cd0d8616286930d2a1f341b042f380ea3a345388a2f026a285403a8a93155a3b6c179854f0a6a28bc1028135142a0e14538804900ea184432c873717ce0c3410e824f10362bcc3da42f395960e1402489f712ee26ec562852b13323a2c0538243170a392426184c1156e11bc24986111246212a121c689040a0e14463891d11e2210c4a886271e3a0bcc586872b0c1211f43e4834101aa1e9209ac135048616a41ce8b8884872afc09a843f0b5201d45498edb1596457c1d1917b0c223a2c3db85f709ba090c2e589810dc21b8c10c42438a9e447c2be41eb890a46d47ca413580ea075c3cc8ca10269075e6c08a831526075c0bd8e8a826b2a4c1488e8a80eb04d403a9185159501d6029813503d62a0c0f68a47145e0de42a685a700ea22a412183f5158a2ab44cc80a7236212a482a407580a604d40f58a8303da291c51783790a9a0784885824300e907ae5178aad0ac207ac5658a71026a129c55b82910c0a2a844448ff31c02291c44c839712321d741e5856e894f28bc2b081eb085e2afc5568acb14e227dc4bb89bb094e2a844448e0103ae226468b8919148e325c7e483790f55129e31f89f9014e291c6b186ed123107ae8c2813594e228bc50a8135150607ac08d817b158a2a842958aad085e38045da8ef683d704d40f5832d061e129a2c9c8ed014d07ae09a8a83148e1f6c4448593072229c43cc8ec9155a2adc0f586050fe20f842b74593826a291c3ed88890b2523b61e8891e8fb70a444fc8abe826b41543ed8a2f155a28541bf8a710092124c09a905d0baa2b2c4768ac50aa7168c2a948ed8a5633bc4354135892615342d18a71142a11bc27e84bf1bf6221406987f702691f6e82a8a2f142a0dfc2a685a314e2012424987db158a14ac260887b110a2d6c3fb8d4f0952) (ReplayFast.packedGroup 6 0xe6c5f189d3139e37f44f5893d13bd06be04e89c3027227bc32e8ff7013a270c09c839b13dd04de4fb813913de027460089c2823b05ac03c41178bc617b405940a3842223da04fc241042203ca04ec09d043627ba04ec09d013e27da04ec11713e602744e980a30522276c29d89cf023608f435689c7023a277a04fc0a3013a0a442f389da813b045c4f9809d02f6276a04ec11713e602742f189d70b4622c204ec9c7013e26fc1c2809c813f027c2f189d6813f045c8c289f2813b028c04e809f137e178c4eb85a3035e2d444428107026d045e08b89eb255e22cc5f8886b13bd06be7ba8c3b2595047603d807d00ae01fc02a80590146258c3028ff2822f1e64051809f022e271c4e7811d1eea4b2c2378eab0aa626fc4e9829101c6276c63489c90fd5047608b89c7110a1eec0fa411780f601f402b807f00aa01640518963139e089c3cc8225023a1814190811707e2272c692822313ee26fc61489d2823b01ec03e805700fe015402c80a312c608943028227139e045c1c8822313a60a44957822113b5045e4eb8afb09362e1c43d40a380fe01f403d805900aa015c234811d13e6045c0d7823f13de1844050809d0e7624246ce8bb10146194410e824d87020942051c0a101461adc366870313d504e609c873a847f02840518d1713d64abc45b8d9d0e0a1a244ef41af823a27cc050807f00fa01ec02c80550146015c0d789eb044a1a2438289c711d6207c0fac3791e8906be0fa81170c2208f45f381af11f907d636689c7023a27cc08b861100fe01f403d805900aa015c112824d03ea09ac11f82a3843a2f9a135c81d1f02272c1f28b0a849b015c02c807b00fa01fc02a8117044a04744f98ebd17ce2d24232821d0bee08fc4e58f81103907d602b805900f601f403f8055022e089436689c7023a27cc30881f5043a08fc40e8f8113960f1c5a4867f0f8e05bc135423f840a028404e824c83eb045c5f3411d93be045c10d89ef1fee3b6c0bd81f506ee0e744e989db138e26fc187811c84370e0439e8139921622e49574117822e04e44f741178702045a09cc139022e086c4e3823d06fe26fc79e8aef0fe5086e1bc81168273045c02b805900f601f403f8055044a02844f9838113de19644f589cf0d121c1a08bc23f13de273c32c89eb00ae016403d807d00fe0154112823d022e16e4411881f170a23ac7ba847f13a60aec76d89f2822f08fc4f789cf0cb227ac02b805900f601f403f8055044a028404e80a3022e08741288823103e2e144758f7508fe274c76d8fa913e5045e11f89ef139e19644f58611013a028c08b8823103e2e1447584c10926195c35b8f5a822f08fc4f7865913d6015c02c807b00fa01fc02a8225047a3d4c10d811703ee04e41ad4117939e19644f5873518420a8c43e887f11d60aec4f981170f0e1d1403a83590bdd045e3b581170d0e38a44e942bb8142028c7d442a38642272c4e78611013a028c7ba84c10c46124c32b8f4700ea1adc709421b939e19644f58611013a028c10d873518420d341518f75098211bc23f84931246274c32b846d0b06160433586790e8a2be45aa42a3879621f45f883f71c6227ca10dc1f70cb227ac4dc8139939e1844050809d013e028c069821b1eea130423f86230926274c32b843f0d6e26fc3808b950271086e069809d013e21f44428bb30fee04e44df80f913a611fc10d423f8e7a24245d88739047a028404e8251043a1d044848c4d0cce184404e80a30d9a329432b421b9aca15aa0f7cf4b05e907ae03a88ec83cb085482d91fd03dd075e610809082632adc5fa8a2e825b0e3461e411f825a185c30c81770262047c7758f95200224ba098c6170c3205dc399867b09aa40041e3412d825a1c6409884d509b6400411f8014826327c40f5412d8bee0c9c26e81ea823f27c4242407580ea04b408f8aad02622afc76d81d71d1a11dc5628acb0d122adc30281d7152604c409682bb0a9e15f42378625118e2e146cd8a7083af2adc0988477157e2b1409680751836153461b8acb155a29c4344860503ae0aec2be83251a3a1adc42741d788ee2b1403a813114e22ab461b8acb0d1208f44dd89f7154204d47b58d590d7a1aec4748cc5031b0a8c17a88330bd21f42098c13108ee2b140968075155a29c4376891910d60e6c5e18aca826311dc562812d00ea291c5d6839517861c72096c131025a168c0c682f3148d06360c682ef026201d41cd865d1fee2b2c0968477158a29c42d48051142a158463285a3065a2ab410d8689198a08744758d0f021a0c3c1bd8370831b04c40968075073619742d48051142a1584632827504e607dc0f2821d021a03cc0c68a47061e0dec1b8884900b60d0474580d30576447c167418d826204b42d182f2826304b42b08c650b5201d455f82fd148e3a2c15d854f1baa170461084d5012104b609685a703ad04b65388a8300ea25dc4dd89f7142a17ac0bd811b0f2a2ab42178aa111122b1455f8bff1c0214ac7548ab7112a226c44f88990bb218146488ddd092e12644338c4d108a29746aa86870d161a3426187f30ed6291c23383cb01c607fc19f8ec7026204b43e785b7031a25ea2f5c05115062b2c5388075155a05cc49e8ac482e70e6c3cc83090cbe2f4c706827503ca05ca17ecab7142a25dc4fb856118ca29c424a887b05fa07dc24d832d00ea))) (q (q (ReplayFast.packedGroup 6 0x201e748930b1455200614280788fef39c453c45358a6a029a3f6cb5b15e631ea3e8c33b04a11f3617e82508f97126c113810d06fe32b445388ab0e5640ea3d5c20517e2016c64b834104d603541a6418d944a2b54511409d927217d43d58a9a806f00dc04e4055806e01540c6449580aa12523e4c05510bd1f1602a8800873f00dc02a839e8f77015475047b180aa00dc421406f80aa00dc03747af806e01545dd4009806e0154004462d80aa18b21b0c05506c1132601b80550991090e01b805504851e9601b8055168d190e01b80550c851e8602a803715cd1e7e02a803716691e7602a889c8f0f015467c477380aa27522bdc03700aa15ea3aac03700aa339200cc03700aa0062397c055006e1e7a38ec03700aa400a14bc055052d1c6602a803710c91c1e01b805511e500d601b805500691c0601b8cbc8ddb01544a246cf80aa2c0a34dc0550d35013602a804c863f00dc18f426580aa00dc13246c780aa00dc57b46bd806e01544a146ad80aa00dc8f0467980aa40fa318c055006e3092307c055006e2bd22f7c055006e32322f5c055006e43aa2dcc03700aa3b1a2dbc037202d167601b80551e01103602a80370819157602a8fc089cf01547dd44bf806e3bca24cc03700aa31c2242c03700aa205223bc0551a8511a601b8f6888cf00dc781444f806e36f21ffc0371e5d0fc601b80551ef90f9601b8baa875300dc4034395806e0154753400d806e00321b9c0370f410dae01b80551dc10d3601b87a4867700dc3ce4327806e015456f4325806e01546c542fd80aa00dc3e842f3806e01543d842ef806e01543e54085806e015404242cf80aa1eba15dc0550f99019602a806484d701543e4425980aa2c12128c0550f89093602a8ae4848328945118ad5145108fe1f0814484630c5c52c41ab956e2ab430281aa844300b41fb878b07fd07d625a8230835f31440d6418f8eb2063c34491e2835b179c5748a4e830b074408c815080771e446f6803a827330742ce40b780aa00dc42a831715d2102476e89591aa2143c7538085016e20bc4404137a4ee166a01cc3f705ba00e41b540ab8f2200b41c783e106422fa420c80ab04b2074400e88d101da0d5a08bc2d915b102ae1f080aa81670fdc79e919e814309ec01ec3a7075e06140d64039889e0ae416e4037835e240c5f880370d0e00e43ac89b6806f07d44d78037132500ee7048014806f268c08b89b3047e00e44db873b0142266c01b803d12123134260851f097e11bc5d8890317e200ec05982210272261c3ac8623212204dc4c190d1131502ce05989a70d9a26aa110c117136600ec01b872105de0c241268986826f045c4d98387048100e608b89b3007204dc1c08986826f045c4d982511306088411f80b3134e0fdc002813721ba04ac4dd899b0bea267a128c117070626ca01cc039131609ac4e64039822e26cc01b803904a2260c13582bb01a6305a15dc03b00720dc41b9830d062e100c62e88c5131e38141c6836e84d7045c5ee89b284a30fdc11f8117136600ec01c9119061a0b2a120c117136600ec01b833a847f06bc4cb8909189a264c4d18037007a3db20d7c117035d08861be898a83eb045c0fa89b28273045c4d980b3134e196c0fa89ae826f1e2c2ae4117822e266c09b89bb005a178c4cf4137822e17b44cd41178166269c08b8bff026e260c05989a7022e264c4d189870272168c4cb88031316345c4d789ab1b6627e4715899e8273045c3f6898b026e260c1c28f610272206a09bc0b3134e045c4d1803b006e00e42d38d2513160c3c10d898706f204da10dc65d192504de1028bc0822f1e5408b89b713461a243078d5910f902ce0598605134502ce11092a1134623546ca88d3170a086c4c980a1133602cc09b8037007a08fa110d2a11346234c5c280a1133602cc09b8037007a262c1108395132608fe5e38f6d132d08864c592a111aa261c09b80a1133602cc69289831b2a1eec01d803700720dfc12781f706e20c5c6a380a684370ddc4e641f58e762e2c3074137826e02ce4d9803b007a02ca034c0690c7506be39d89b282732bcc4e64137822e04e44dd89a315aa04da09cc9a3007600f43c3878d136e26bc43589191a162fea09bc795136d045e3cc89ae81672e6c4d140a18bc6267c01685ed1375027618c90f080ff2a1c6568a0880fb0a3c143817102ce134c03c403f80fa00fc34e87970ed61b3434e86110cfa1e5c59d8bae80fb046c554403f82361a743cb8a6d0ed6046c3cb8ebb14fe11fc55986050d3a2d9c52186f507ce2964637831100f614ec01f807d0612202c51588bf19d500fe5d78797007d01f602a811b07ce296437a8baf18de01ec3cb8ebb14fe14ec34e8b6714860c4427383cb156611fc302896f136601f48a38ac90d6e3ab4405872f119a22fc42c8b790c6e18e4314849703b2081c76388f91f460ea203ec3f9175e0f9c3cb869d0d9e46ec59d81f280f72a6c08d8a9c80b3347c54840578c22193c974814b1301015608b807b00fa015c03f805500b204e44f7809d13860e6c05089f701661e3c11289cf178e274c23f853b1bb63dd2050c09d138604e44f780a113d6197c3cc875500a205ca050c07b00fa015c03f805500b204dc4b180a10d72273c95788cb1725045e08b89d6826f06bc4eb85ed026d06be0d789f3013a270c09c89ef0cba) (ReplayFast.packedGroup 6 0x2b144bb886503ee243455681ab0c0a254434586ec823f3b6c3c18ebb17de4b5c0d586870256047c1fc843b087242548af425f8f063b6c5f781f106d2097c5648a71156e2a4c39d8909189a366c2f1846f15420b5c2a785cd01ee2bbc9068b4a84bf07c48868ecf0d723b6c2f68a8f0e76179c4848901150a36745d085cd198e1a1c2b891c4835b097c1b081ad0f060eb40f88e8c84bf1e0c76d8ac922ae06b66c387831db606b45508a5d148e45d44808e8d03e2285412f80d5021205842a487ce84bf29c42959175121622e430081cb12022bcc4848c4d1206016c55085e5156e0c142f48a4712ee0d14126812702520db41a0833f0986130420282a908ee11f412f41ad86c21cf44808ba1035a126635c8d2286c33b6c631434592ee2a848ba8ab71206240418285e915e609341b841f18a9a3aec2d28745068a0d8470885d50b9a07c48da8e671b210d8675d854d0e8a15c40f8c54d068a0d843b8857d0afe2ebc24484f101de1a0c0f8873686c30a141b043f5894a38b21b0c54d065604da1a2c6170c3203bc41187b685bb0fdc0098770850b175470885cd050a1ed20dbc387036d093e11d91c70da619fa121ca9120422a1a10dc6190f6d06de102863282ab06dc0de815483db22ec3b5408f8072127c54c407b80ee0c1c14387b5132100e60f68a9b007229d403d8a390446086c542407b807229d40f68a9b14c6023c51087991d86281c0248a950e7201ec54f895b040a0e1454c82430c92207c27d824f04a60d1410e83611a520fd454b4243807229d40f68a9b0f323b0c503808f14420e1454a820514c6012439c807b153e256c48c8fc9161a325c12c883508ae20744608951048618a423785531d19090e1c2872b0c121eaa0f6c075011e07b4412808f14422a540f68a3900ea0b7454f8ad5152e00e453a895b14c614ac54c861109ca03cc4d482e50ca6281c1218049170a130477b849308de126426986b31d19194e03a8a95153e2b5454b803914ea16a42f683591509139601c8a7515322f443d341ed94c6023c02982dd153e00e453a8e8d152a1a240478a2103da281c6ac84e48b2b1afc19344e5809214ac43e84c10926415216ec03914ea3b6c54c403989ca158404782dd1532046c3ca839107ee00e4740819b0ca50fce1f98c4885bb01d4272808f104a1ce43ca82dc89cb3a3454f8a9509ca2a6c49e8a6289cb2a7c2b0808f152a1e645318eab09ca345c54b859500ce241c08146b580961f0c19242f7a0ba217c6fd421b8b0e3a320a4c70104a1023e17b865d152e023c53a821b14c637f41cd8bc7150a05244ae42f797fa086e3cc821b011e29d417b8a970cba0e6c3c78be31d190bde54d82f715291ace2a685a320ba26b42ef42f795aa1e3c03a421b8f2a2a7a0a4ca95153617b403a86050d123354655408f952a023c50386b314c6086c51c82f71c1a349454b81491535086e35a8075152a1acc531847f0eda2a7c10d90e5113224646b18ff9014d086e35a8075152a023c50386b314c611fc3b68a9f0b4e127c66f821b1be619bc54d46b5811e281c3598a630eda158435a8cdf0b4e3a3a359c6b30f322a6a359ca630eda1584359476d8f2a023c5038a630e7201ec54a88091cf62a5c0a4c1491509023e3b68a390efa2a7c047876d14721df454f873900f62a5454b860514c621ec03a86b90fe633a243dc76d14721df454f809b8236127c04d47f38d0e1fca3beca630efa37f454d48779a1a1de23beca950eae33723b6ca9501c6298c6d4877d0eda2a7a3beca9501c6298c6d48dfd15362a6444a8ba10e721e545ff82dd152e127c0538f0900e91db644c89191bfa2a544358a9a8d5b1194252923285bb2a7454c93431ae605b41f3811b1db638f435285d903360b741ce84e4893331cc2fb419f8642263206bcabb0f161db43b586871d7638f4554817f01ae290c0cf8499083238cc336877c89332acc302802d153a29fc29d881b117e225458986ac833f1e2c6d940d7805a2a743c58ebb14fe14ec3b68e3d032a067c0bf8aa90ed61a1c5f480d71b662aca06bc23114fe181440d8f89117e225423c848116ae07dc1ae838f071a2844515856901ae1262433c37f163521965d790fc90bf2dbc5a848599df63b72427c4fd108b3e6c82a476581f238443b283928ae715cc0794823a10a17542bf43938726436a3a5c08d0afd1d2637086848e8b1d8c9018aee86d30da45464089812e1cdc0449320813f1cd404f47278bce335c54e42b581e608cc59942af95fa1cba13fc8770ed617545d7426f81ee068a0fec6b71e8606060118aba82870844096410b979e210a07ec823003e05d4049854f005a105c683884504fe1ccc6439267030217342e583e324d20ad4157810b03a206e407e85a104de111c0fe8143075a2aea165d211157507f601687990e8a091c0fe426f86ee11040a1839b0e961c9c0fecc352221050e88988431232303c39f88148217105c6838175190e172c93488ff24ce0abc422802d0b9a02542a785c9120a0f8c411801f012609fc18681c31bf211140838377027e03f43a480510f360e840fe826f043a042c1658ac68217042c421413f828604fc2c04845882e208c0ba854f09ba17047758f95050e49a2421c1030eb120ee5648aad16da2ada411c1750bee499c20b8fde903708c44054815951e43fc2f1802d1539)) (q (ReplayFast.packedGroup 6 0x4608680111459043602c8a8119020a4401c853b15562ad430280a9159635f411e8227021a291446483790d4d04361cb8c430ea61e6433140ff889e0c9a054ca13015200461cd805900220ac2054ca6f155601645408c81159628b44018a4505622af46dd89f91e6d0166537810d00b202a407f821b85ee213c2a9410d955603fc55a860500b2284c548810d145a19043e540ff821a03fc516410d9bfa02a207fc0a90cb22dec5228aab040a0c3c02c8a1306fe02a432c87991dda29bc5488049021a0a8c5e040a9815203fc10d82e18cba306a10dc0ff015215342d1821b07222f8c16fc7811b21086e516805914260dfc6408acb01fe29bc2d180a9155629148de9161061e41542a68493095243248d8887d0c0634b20bcd1d3011903fe640911281533204054856f159502a664091130b4624dc02ccc810b520164054865f01fe444c2a68105048e38dc71d88af043504166408dba81ff32046dd80590152197c537810519022ad488987350e662aac5a685a91596091c07f8c190926364207fcab50c0a2b0c4668b2d1a16230449488eb1a3a2ba46638a5b0d0e243c1724059945a16a45558c811596016455a82271d861e645618bc5119a36ec2a787d502f2291202cc0ff19022b2c2a7854d00b103fe21f8c8103c2296c88980ff1b750a8e1518abc85af284c522837b09f6343c95f86651d110ac664082911b75086617088fc83fb00b4437417d978e36b4776412b82fa015e24f807500ae127c74682910c7e029c0958d170e2d04ae24f80751d1a18fc053812b189e3e0449283690522184439c8757221e0adc8ec865d12262ddc57481fd0d6e075432841fd893e3a34148865d00ea18fc0538f81124a0f443088ae903fa1adc448412b86d2127c746863f014e01d4887868905620f2c836875b09aa244c5bb812b20261712095c49f1d1a0da403a910f0d120ac483683cb0522184431f80a707562c62044c63f0509015e887812b014e1dd474687570a9e0864308873701120da43448057184213746ea85cb08124c644c04057a21e1dd4746812b0a9e086404483690d12029c3ab8c4f1f020f44058892512262ddc15b865d15d207f435b85cb00ad0ade63c80a68113184468b8dfd0cb23af419580890959086605387751d1a44340678ad522122dec38b412b8eea3a3431f90650a9e0a1c10c910d15aa44243cc812a8433184417284dd0e9227d410c42b1805a01d4887836915aa44341c887570c7e05f43088285184246ac1aa87371d9e034c0fb85371d0611fc5df8f38850b116c6ea426f919e4102130c0dd01ca1f4212fc131151108ee0988a1e83fb1dd480a8e8c83ab473446789ed03f905f654581318bda178c03a802d011d04ae07e854f20ca1e9c59786a1050e396c0be868109d2372c15b401980321d02080cbef1db63aec08f83f7035a04ac3b18aef0d461a9407d813101664464629838f21ba074c13781d70e6a43bc2c1814d08be09841a981bf19ae0402098c0fb0cc201440ea8bf92102122c22e845f003e1544136857f071a16bc098844304e6214c11d41d581f640348b2835d0b0615fc610844108ba16bc098d1ff034504ae08f81ad07ee1e0c76d8bef02561dc41428e1102620ac4140823b032601447b981d505da0b5a0eacac914e22b1450a8aad035628bc1b0852b0c46484a0c9c38f0dd104c608f83f70ee215cc708812b0f062fbc0988733184219fc341896108be146400a913123fa0b7c1a783470b0211147c585a51d1904c608f83f70ee2175470885d70f0606b409582851db62fbc88c809104be07548b281f706a2064c301813106c20bb624c82ec86c32b245388ab7142a28bc113909082630b5c0988ac886a3047c3c183f70ee21754048812b035a3b6c30b867f0d6e0b5c5648ab7155a28bc3028bf485af06bc63141d5811a185c33f868312c214640ea801523fa0b7c1a8844484bf0fdc3b882850f063aec5f7842d18ba023430b867f0d0644c48cc41ad87ee3aec1908361035a15c4708828720a232ec216859718b906b61908ebb15de1a8c74280fb012210b4134836f1c85047e76d811f035a0f9c1b08c6317de3aec12f811f035a0f9c1b0873b121622e41fc82ed0ec624246ce82d7165a179c5318a97140e256c21c86b9071217cc38c8a9487f32fbc0d683e70e7624246ce83610f0615c434383f90f510d862e6919f02de321a16bca410bce28e4095868705ad06b65f7811f06c20bb40d68361823e097c0288edb17de17341b0919f0ee205fc343843b158229b45598f3f14b110ee39d89091b3a11dc21d82d7148111de5248a571106294a21dc73b1206230412d8901174224246ce805b062210ec5358a0f15622a9c2f985f10712102c2df8fb705fa11f4128443b88760e245008883141510ee6518f570be617c417e883308761bfc38286b90a56299a21dcdc703dd0d8675d83cb0f063b6c96b836103c245a48ac92ba88730f9c0958a63140e14ac57043f98bce047a1b0c3f9087610e484a42d794663dc4663411f84be01443c18edb17de2b145238a15023e2a840d682d70d0e06aa16bcedb0f062b2455b8a711af6242c45c8909165a31346ce838917de2b1429589770ae238442ea85e50c020a6414385e903960b5c5178ef7155a06ac23e8719068b096435e42d785322b2455b8d7b12122cb4481805b1182) (ReplayFast.packedGroup 6 0x23c54e83930e7a240c5f88b31121622e458686bb12b610e43478344827704ec11e808f153a01ac51c83930e7a24045798909165a36744818bf10d5e05945988b0d028905962948164828b0e4c4ad86cf058a0b1c6a5413b874628840358a39090a2a5207fc1090b39028e156885b1116235c1ed80610316062411c869680d701ac54f80a301fe2a6a051ca99035e2a842f985f11d1a11dc527832107c2028c3688b2f02d205147238677176d028e0d78aa100d62a7c0478a9d072617cc2f88477149e3a3454c8167014625a426340a3835e2a840358a9f011e2a741c9873f0be604ec54b85f108ee293c0b383e11d1a1bd44818bf11532028c30b86190916129414384e5011a29d4174875c89cb0f84190835b06ae0e3410b44a5960e1a040b587c68917186430b867b0a2e25fc583416787c22a640b48e47033e2bac146807d1d6605c40b386171cb911de09d8a9700d62a7c0478a9d07261cfc4808ba112122cb44818bf112b63c4c2528a9485d3023c54e83931a720ab439f890b117224045d08909165a240c5d9895b1b2e180c54a92b316ba1e7c17e818b0312222c11cc56d08fe14b20d7d2a7153104ee54c81af153631047468a9900d62a7c550862f08ee293c0d78a9b011e2a741c9873f12062fc46e886cd0c2225e433f867d051e1d3c11c813b0cad06be0358a9f01ff023c54e83931aa62a52051cd97149d01ae2728e8d09ca023c54e8a99099e2a6c274806b0c22004c39d890b117224045798ba1120621545508a630a5617cc2f886010146293c0d78f57062e102435b83270cfe1fec13b83a7007a062476e838307c9028e1c68d97014630f2035ca99099e2a6c274861109ca2a840478a9d12b628841c08743120624045d08af3152a122c0598a071d1e0ba439b853711ee01ac5278f57062e17cc76e85f1111e042407f406b8c220fdc723828f082a05a465d806b0969122e0478a9d153213a451083810e862404579861109ca2a8427f8ebb0baa06b43b18a4f1382122c10e8d9f0cad13fe0478a9d153213942748a9514420e043a1890115e62e843088aa114ea3a3417487370a6e380c62342e9811e2a7451083810e6a0c8417487811892293a274c4e515422a642678a9b011e2a7454b86b909d228841c0822716da2a52274ca95071a2a642678a9b09ca2a8454b86b9011e2a7430281af035a30f453a81f7194e298a272ca99011e2a743c1878b14ea2d9c39d8a950d0e240c701845280771e44825803a899f0fdc57f44c791ee0a3c4e844ad8be61e7a252cbf1093323643cf448b811e2a7455086b718fd11de18b84090726023c54e895b1f2e1cfc2f985f112022e8457989590af617ba22dd0df0b31113602583730f8109a6814826888873b744a681090499056e1878958823b293c7c08903075501f6146828700fa0054267815b02390eae1c983aa82d310540b443a58d2609621a8c0f3074a0d421c9c08f153a0e4c1c08a2087272a54047839314ea2a7439d890317e22ecc460843f06ee1d741e58e030aca15b40698c5b1e190e4e047843f06ee2a741c18a07247203e454a873b12062fc46d28a9b0eb21a1c081875d0796454c1c992e30e661cd4610830b1dc643442c184d3150a25242f6819b12ea2a82220c60500621e7a21fc08f153a0df451c443b805e0c9218cccc106320db221cc08f193e2a721fec18b0cf10fe6306834c8757023c39f8a9c872f2adc0168a9686c32a540168aac86ab1b34390435181e61d2a1a3cc210f45052e32c8be704323af4308892d0b46052c5a44025804a00a4129432b861e3ee218dc0630bca3b44345852910960b242f482f505af021441b42b1873224520a5d32302950a8e30a861301da2c7a142c21d138109765028a1f03bb081412e408983ba0a14044849f15710a16044849f09fd09be2638c7683ab18140ea41dd87fa02220eac53b10d61a2409a8919123635c433781dd1a163674929831b08f20dcc28381058bd20c9a06dc08f014b179c03a408980ea02242f3808e811301d43ab8561052218fc05380a50112345c09580c500462ba2062c29113f20a44308863f0cba156c0628737184209bc6ea40898ac20a4431f80a70112036c03a810511f6358c48c84fb107204ac3fa901f127a2802082c63f0e2e029a06dca33127a07846fe8a40814b02242b0863f014e1d5c4928bf10eb2210c34480a50e2e449a052c2911a2e036c884408980ea158431f80a705221d5c0958089147607846b188fb123213ec05286fc81130a4468b8aa501122caa06dc63f0522184471d8285184102a65008a0314121bcc75c40879bbe3ffa02cc171078500e67008a80802300440548aab14de01645408087145a284c4018a45002216b401c832b052100e65558a6f00b22a040438a2d1426200c5228d7d19022b2c01c83911c02226c5908c4d1dee253c68b8799156a3d9c61c81f7187a296a043cc811b76016408280110b5a0a8c32e8051010e156c647844d002a016404386110e6e3204565863f2386029c32e8a810e7237f41cd808918420b5c4938ae90d6e036c11981d526050a8e02c82b0820b0044054cc810b4e444a008c0a9002204143b08a2c820b0164151863f02090a8e151823d19020bb65fb80a68547004452282a305da2a7a195c9f915790bb602c8c81047a2af44fc911285473204086c5b31b75))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc4421407b8b46153424588450b0101c603880890022046c039c63f00ae1e541f381ec80e329ec02bc0570c7e0e8c0388011011204bc50e807b14ee01cc51a848514fa2dac04a407b80ae18fc0388011011229e403d80958ac601d203dc6df19c501ce03880110112015c097863f06420f846a391ab06de2c1c1e0823f2052064400e84df01d901c66b980570f2a1fc40388b0f15de01ec0ca80730e6e23dc1e3866d19c60482039caef0f2a1fc40ca8b0f02361cd4063866d078a0bac0778139013a025428d8072813b19ac2fb8057013a1bc209cc057018e2bbc3ca87f1032a2c3c33683c501de048631f8e8c81df1b9420f40c795de1e543f880570bb201c4587807b0bee1d9c1dc816909b21a12060c2191c160f1204ec4a9096631ca03dc733072901ce2cc85a10b4e31f2038c0570c7e1e9c2af816d00e1015e76d801100ae027403d854d0f4e01cc060816b027103062a685a301de26b2039c0730a9a1e9c04e807b018e01e424580c1024204e62fb8d2705c904862a68073018e01e42458e370c2e1224269832107ea47946ef801502322d42060c0c11c6e185c26983be818f01cc2a687a70b4601ec14380c70afa37ec0ce87330bee117c8da40c780f615342d1807302420fbc1438077018e3f7c2fb8b010bbd031e03d854d0b4601cc09083ef050e01dc3d383b5018e177a090c28707820f1439985f7236a2c04232813880e715342d1809d00f619a40cd866d1ff6365c17283c500e601e415c80ef0b0202045a8813f245d03be2d1854d08ba1662039c0731c66177204ec07b1c4603cc04e8287076203bc39985f7076605c42d181208337140445641719db60eea090cedb02e212244d28ad7024201e43cc857f03361d34389874682e315f44d8850109e619f2090cedb0912269456b80790f323ec4389874c81df01ec711809d051a03cc71b89a90c2219ec0b883c301de10e40d0857d0afe421427b91e905ee12c4090851d038600820d0cedb0b460eea077c07b02e20f0c71180f3013a0a1c0d08e1100f203bc24583bb80ae0042077c09d051a03bc010807b1c4605c41e18e3723d215dc0e18121886e10f43a840ef80f6388c04e82871c2200440b883c3034201e41e589a90cf618440798e37012a04840698cb923d203bc6718b5108ee36fc375830f07d10486079812101a105c604e807b1c4626a4308867b01e638dc146828702d603040b88079002a122c1dd84f9108d0eee03d8e23135218440798e3701820274143816b00f2122c1468171002a19ec2c184f7108d0ec61439064813b01ec711809d018e1ccc91585f6818f38dc0bb83c8813b01ec711809d018e067671b80c10791031e063809d00f6388c0798733064217dc342845f0afa16a46ef80810339031e03d8e330762031c57785de818f40045c6409d813a031c1d8c50109e61a02063c07b013a38cc063409d80f6388c079809c818f01ec71180f300f2031c1728f2502c626942ef8582818f01ec03c8e2301e61ccc82885df013b2bc42c1407b887e0eec25689a90c2238dc0bb806b01e605ac06380c1077a0ec476d8169083246ac04e84b5098e37f43e38af100f61a042c48582898f01d42fa8938896b37ec24585de813b3b6c03a86d116a20272256c7a70a9a10645b1441f8842107c010443f883201d421f84a58bce01aa090c0f3091604842d488ef0871122e2d18eae88ef14bc423443f8a9e2c240b4443981e616a437d43eb87d618d21edce210eb10eae5a08078872b185c338816b078d0e4e0538a58871301d456443639da209421a2c20517e606dc19e818b0f0d0ba63eb826a858f18641b1413ba1461d6205bcc0b062e02dc0038394823b1ca43108c5481cf2ecc46085650ada1ca429f80e70fca0b3c15482ad0c55003600687dc811f0c541a6406b95320b1c08e8a9700d628e409d8a9f011e2a741c9873f12063e0452781af17e22c34550890115e62e844ad85f30eb21d742f882ad04b2056c19342c782762a7c0478a9d07261cfc4818bf1192e2a520d7c4191c9d04ee0d7808f153a01ac51c811d152e1cfc4808af31742240c42a81bd154217c42f9830f0276293c005840913823b744ac823d064e0c943fd8b8303eb3b9401e413b823a2a5c0de8e8d02762a620dec78b2092317a09dc3e7023a2a5c0478a9d00d628e4187837d023e06f425584a9027506f672388f706fa18442cc85a1020e1cfc4808af305e2087432b81f5037a04641e282870cda15c470885b08277391c2fb83c3078205c41468eb2823f18442018169182612d208ec13b023a01ac51c8a9b152a29d40478a9d12b60b1c531411d823a2a7c08f83e715fe2a62173c6390c7a182c250411f823a2a7c317806b05ce047c53a42e7811e2a7439d8a9514c611fc0478a9d0c0a293c0358a3912b6240c4608b5903fe0b9c3df8467188d0b9e302890311822d641028909189a016c5d9847f05ce012c1c491f110ae1eba173c605120623045ac81ff040e32644848c4d176611fc26184eb0c1d0b1e23f86050e76329c481820703fe1ec2162c78b047334bc17341af80d610fa09dc11d153e18bc035811f823e2a6208ec06b147204740358a3912b604ec55083ab120624244808bf1165a2e8458685f1152a3f24256413b82762a6c20c879112ca2a620b3c3d70d223d220a2c6bb0d7904ee09d806b1472) (q (ReplayFast.packedGroup 6 0x100626d806a87ff133403543f589ba01aa1f7c4d500d5073e0e7806a87d3155403543db8a9e01aa03dc613003e12a461a405d8e5601ea026c05d0f390096012804c87931ac40a3400380061dca04dc09b028d056e1be815a8783185c3564019870200621dfd0430f41099664b8264877b230c0a343bb99fe03f205ec0bd02350ee63918392846f08dc0a343b78716319a1dac07710c9098601382608767155c1ac43b180561c721d0c07720150ad62a682b4873b184c85b423f864208fa1cdc3f70ab10e563c5852086171ccc185439189e2118a1c2c38d12910de63088cf280fb0a3c03e42238076088a194d05302550c1e944813e860346dc06242f79c72046a176d28107250bae8ab838885c312f40b642df973205b2169ce9102e10b2e2e0806a857f172403542b981f60272061c0c301a1004600882ca856f004440342a3802220ea14cc01110290a4e008872681af004406b42918022206a12fc01117f108c60088230848f0044473423b80221f220d5c0110355088e0088d6c843700442f04201802210020f6c011057d079e0088f288197004406541bb802245d20d0c0112205067600891a0832f00448b4417d802226720bdc011190505ce00885aa82e30044515416d802225ba0b5c0110741053e0088ac0829700443cd414780222b1a09fc01114d904c600885ae825700445474121802216c208dc01114fd03f60088a4281b7004450840cf80222aca063c0110cc103160088aa881530044333408b893a022c10040a78456392c707850d0d9102767ff858281372ad41a48aaa81170b4c364407b8c0e18243834075a4ee168202cc5f700b101a633f807d0cf9015e36482f311c9008e00889a080432aec008c06900460e4401080110b4615345f19055234601d42f3806b0f02033a008c0110256097c06d812b01163a32008c62f00d2026c02b862f004601a41c8801102f61e545e38e8c802301d403d802300d20e44010801102562f8c067856e8137026c2f680748137161c317809d0136008a045c17b002102262f68a0480f7008c034811b0022088c0954069804601a40448011023601ec24f822080f701a4044801100ea05ec25240698e72051c034801102f6158a034c7750ace1d5c011812b018a29ea011c0230152022c59c8068804700440958021014e00440118089146a3e044598849062201ec3c4808b00ea02a40638b4f140618041bd8edd024e164a063c02300220224098808b80f6008c0548c01011600440448a35143a0de409f408b837a02a203dc0a918d60e74011811b0022022451a8a770042029c1e8831100a2280c0b99259143a0e146154023804602a40638021014e01ec66c806a80f702a403d814b147e16cc03d811b002202a40a5810318d60ddc0118021014e02c448c84fb16c23ad4102812080f701ec2358021011649ca03dc07b029e0ca436d80fc829f008c04e407b80f603f6011823a80f7008c03d817b1db606ea03dc07b0046008405387390022266451b82b7071200b601685e300d501ee011802114760bb40168eb4804702a401080a70046004461b81bd03c1008e05485a3125a00840a7849f1afe01ec08180231b0e0ddc06980fd00423dac8aa414f8152008405382e103c1036e0de8010815302a406d8dfd005a01a206dc0a9005a01d40bd80110522008409580cf1152306c29a40a98e7201ac05480db0bce051e1c4849f14f504c6010918c81b701ac07e80210e7212941c4813102363b6c0118df31b0e036c45e805681b7036c12f4131813a036e06d8587093e015c55740a981b6127c06d80fd00d6158429d80211be6361c4188dc3179211fc75a8569154628ec7e180e3015103f607e8a5f011200440bd806b026238fa09fc021002202241db40fd81fa04c624f8a6881fb04c453085a300ea03f411188b10f7a04c4530807501fa0e445f185a30a9a0b7a09cc5f10af503f60988a61146603f43ca879902722f8c01080a711f61ef209cc021014e28cc07e879500223e04424813114c20ddc42c40fd8042029c519813114c22f1c1cd800a81df00b403540af869e148a052c733054501a60108cd080af127c02b8a8b0b4635fc1cd8a2680af127c3c78a8b044e008405383170b462d4482a8c0d020e124c1b88057109a008c78a4057844e008405383170f1a30346f980688043008402b9009220201d2039c1e7052501c60a38426804301c4039879900e60084755821a80e7015c01180a50b4601cc0089135011202ba052c02100ae029440b83e70f2a05f40f640a58042004404480a5201223d2052c02101fa01d402b91350d56004401180ef014a01ac09c808b115248e409f818d029e36fc7ca837900660c3c5f287590532034c2088919123626543248d9d07b2096c1ff4139804224da07ec0210f1e05f2077cdfd00e2015c2d1824700d60e6c6bf80a4804300843438057020635cc0084021827205ac035807101fa1b642a7897d0cb203bc3cc80210e4a1c7c28988b4804301c463580fd0a9e19640778301060e10ac21a907b00423e5467b819682d704e458a80a4827305ac326805702d6205c09c8e8c82d7004402b802307b504fe2a785a9258222a209cc057004604e41ed8010827301c42a6897d0b4603bc3b38e15082a42ac2cc41218bc6287a077c0710cba0e6c5f180c7967202760958010812b) (ReplayFast.packedGroup 6 0xf6458681c7030e246448d891309f6343c6ce8343029e2e847c9813f0a5617c4042883703de33145d08f930be20c9440987e90d12082c00381d9022613441ba413d828e053c0b681250be617c41f286c1081e2f9434786910f75039e1be80e7146204f40b482f9148e0cdc01985e7147e066e30886e1075904f61be82b705f204f419b819b079600cc1bd83770586111c2228d670296071436c865b0e42147c6bb42c3860e0df415b82f9027a066c1e5837706122c9c0a5873b0a5611244aa890a85370a6c33e41399f2604e2073c2c305ee066c1be813d148a0f544a3837b024a0c1c180847f0e7640f448187292566039a161c2c306f60adc19b865b06fa0ad462782b18b4a0ac2161cc51164e066c1be813d148a0f541e982b705f2291c4a3837b024a08f47c985f30bda0ea41948307027216946c88bf1092613aa09ec37d05f2291c1bd813d0bda28fc0f88328827b0bdc09e82c30e7504f61be803302790cde1be82f9148e28f419b8b271ee20c0439d890912022cb45d0835f17890cde1be8a3d00220cdc18043b385e6237417e8759055a028c34b8f1307ca428a19bc37d05f2291c0cd86f5128e00cc19b82f70e7604f448189091202242c5228bb317e2123c5968ba111721d645ae85f10be61a5417e825107aa028a19bc37d05f2291c0cd837b00662fbc39d8a451206242448085e717e2123c5968ba116ba17c42f982fd0eb20cdc35b909f06bf0d7c3bc433787b6251c34a8251189e05fc1ea85a5146204de72f83370c2e04da19bc67d02c60a6e1f7807883370df417c8a47066e0a6c1d9819b1ee10ece180833706fa0dec20d8b27076628fa20dc2b700660a6c35b874f1a0600420cdcbef03350ece26c81f1189d0a6e14d873a866f0cdc39d429b85360df45f08a4512022e8417c8a4715d228c41f3803306f6179c20d83b3086e03ac00843b380f20df415b82f9148e2ba451883e706ee2d0c96e429b8536242c45c83b28837107c2b843b3838a2c9c7138306866f0a6c17b82c3964e0adc1be82f9148e24045d08f93121231341bd8125047a17c42f983250f86012c1808b9f060d0a6e1be8033027a066e5f08a44827b0be45238797017f179c24e403380660adc1be837b017e05746ae8a4480670dec05f803b00660adc1bd80bf02ba051c07e83010d0e066c09e82f683370dec05f82eb033600443e380f70bce2f4421c82cb1d7e16120cdc033056e0dec05f815d028e03f41808687027a046c2d28298827b1d6448c8649113215942b68729066e18aa019c37b017e00ec1bb82b706f602fc10082990b4a153414d87110e2a1c24175846f0bce0ac401989e900221f1c21c82ca806716942a6859f135a066c0198079027a16ea158c7310082166a14dc29b05320dec05f82011bfe11bc2d2858501ee133214dc2b706f602fc18482b1099905761848c230f2e135a05fc29b0b0e057417584db027e053c09283010d0e0adc11e82c30e5202fc295801103e20bdc100853d19d2189435c86bf118e2e1469f84c30946012c43987be817f0a6c0ae82eb09b604fc18082b7028e02fc0a742c38536057417584db027e053c18082b70586051c05fc0bf127a169408d42c389b604fc0a782b702ba0bac14d852b024a1a1c11e841b058621f44748cc70be61afc0c082fd03e21efc1008f6e8587136c14d813f01fa0c04343802103e20bdc10084c8817f053c29580fd024a08f40a386ab034224f4308811b0a9a02fc2748015058608d437183b30cae124c2758f810e160e4a275c87d098217c42f986b489d312ac6c844c991822ecc62b8f3888371a1c36088a31f250a6e26d815d05d6057e2f6812a82bb136c14c84db027e0c040ae82f702be0586162802082bf053c49e814682bb15342d284e9028e03bc0a780fd0d0e21ac7b5891912361adc3248d9d198a1e14201841908360e4c86c916f13ca0574067816102be0a6c1df84c889d3035c0cd8bae89bf074c21b80ea89bb14ec64a873a81d705bc21181a3039e03ac1fa806a89b70adc11e837d024a0be45238301164e0c1c26d8687147e1cec4848c4d1b3a14ac2f685f306521e940f887bf05ee012c23f84c289b70df4593830109b3369452244d787f60ac226ac73b12022e844848d9d09a714ac268c5f30be21ddc38182a71e960b5e16b81ee899b1f1c00844c787de0b2a25ec1010021055608c81d125ce05540e143ad880219f21c3c16f00d50b4e196838705a50dee1d680fd06f6036a25ac16907850c7e0bb8462863b0c7418f4465803e184c25488f708d909e62328278895b10dc25644b1832a11ac10984ad883e01e2252c01d08d603b224fc3e9185e0c848e98737086e107c309807902ee0e840768ad1048d12763b58769083e2eba0bcc5a50b42020425481788917241490f8462877b0ef450944858c2e11b217cc0fd0e7600ec5208a3b12060be45f8886b14890be63c5877f1bd61e2c6978a3e80ab0154382405d8e5201720f7c1ef05f1013602f804c806b0c3c01a40038626000a1e0c4a9078101a6163806884ff1e2c13f439b8f160e6a23bc5b30bb511ae2d988d0803b16cc00e406b8b8e01aa231c5c300d5117e8ed806a82ef05dc035443f89ae01aa21ec5cb00d510e62e7806a886f174c03544358b7a01aa0b7c16f00d505d60ba806a88571734035442789a201aa20fc5d100d5))) (q (q (ReplayFast.packedGroup 6 0xb72039c2d900e62f4417b81310afe021c144837a810f15c42be80870afd0b662a680730bce10ac1e2407380e61cec11e8909120236745d081791dbe1342039c38d07ee1cec4808ba102f2100c2048a57025a067c601807305b23d7a245ca0b1412122c4fe40dd81ba15aa247c007147a4bd47b88639175206d41b2448d94822ac4245c30f1d35121623f86dd01bb18b406e85b689031d5c06e8b11067e0aa41ee447586e61f9c193811306550fe61158b2287db0b243974341860a0fe4447411d84c204741a0426987da108c108826888e71844191864f0ca21cdc255821909e904162f281048693295c1a48ab080530a641f4802880af143c02b44718052118c21b80788267181439f89030be22d947f78469064d00de3968133006d1186234888e86cb139c1b2445b920624045d08af31dba02dc0838125048d113665890e7095900a620f84c6804f00ac013802920e6251a170c2e1128d111e5e58956801f3a0421b841f001e38f218ec47b08e20c74128443f8a76473a00bc30f002d10d66a889590bdd106e19382fd04b21e1c2408d36880f1cd422d429b8a763a72117caef053502661b6888f013208bc11e80a887ff05bc211428f851e01621fdc44f1fdd0c4e7f690291fb5023e189808e83b70c4425f85b91056076c13543eb83fe37021e3c68b197d0f161d48463059616940408ebf04bd0ed61f7806b01b303640ba8b2e875b160c75f806a87530f6c76682ca810f386c04343a787b615fc1bdc3db0596122c2be43758bc6179c549436b8bc62a1a1afc13106bd02762a6809c86bf097c2bf84611ffd0d0e71b8cb906b50b064f082c118f90cde2cd8ccf0b310cd680c87368653420480c8582863f153486a43078c0a1aec5c841918bce0e220bcc5e707b610ac0c88baf07ce0fec3bc85ed0596118c27883ef1a8215f42c1917302f22a2a180c06b167e0f120c8c5e708561dc41ed85ed0596118c0c88a8b08560f6c23182cb1c363afc59f857d0b06169418080811c8635040bc9274832310ac1ed919f03220c1a180c42b07b60c041658463037e450c183cebf0b050c06215857102d22714216842b07b60b2c23183ff087e05bc1f5831f112e027217bc5e708550bae20082ca858713740a342b798423914046424d8e66186430b865483871cd472280f280d301a457540e787c2066c4bc8169002a05d460440d982de0a9c72f8176800f039c003829880231d3c33e4007800e00ec0084033849a0c946e287e90225004607382b706f600cc00380111caa033c01f814705d604fc07e816d03860c0430285f104ee179c06c81370be60c9c12c8fc90d2a081c3d942a787ea185c33e42919832392c2498497067602b41fa8ad7090904de20786c5045a21da06ccb0d12262e843e98b0d0be60c3c3028919101a13ec32483d902fe17c42c3832705de04dc4a8834316b203642a54137905205b40ff8f7f08d2046c2d281370726102428a413787d204da13bcc9715b641320e1c03f028e1adc59786d124fe074408c839302d2070c2f38174847718546d141d989563a7a0e6c0b113120a02058c7330c2e05dc1e34007800e039c0e6811b01620bac1bd802103e2057a0e6c0b105d6039c0a781cd000e179c0ec801101ce03f42f38437083e01e42b0830f006618440cd828107261024148827704760804153423b81ce00cc2f3841f086e01e4308819b05020e4c11d8ae8854f249c492889910aa15b419a83a68523039c09f85610a5603f41878033056e0ed479281f70d6e0c041008ae91c26249c492864911321874786856c85030a1c8da8169086a49a211dc0e7027e03f42f382b7083e2ebc21b807900660c0c82d81cf033618442b0852b061e05b41bd86b70cfa19fc1fa8281015a00542f981150602080414c813d089e16846e1849308d212ec0ff896c83b307340038033002215842b8819b0a661dc45d783ef0a060e4424641cd81620bac00380e7027e053c06784bd05ee14ac35c875701ce03f40b6837b024a0adc11e81cd03b2249c268877883b31ae429581cd054e2e4c0ec889910fe342c1488b131c96039411d882d08ea113426141cd8a561ae40e641d98a561ae466381cd91d623c42f988991a160a4445c8b1301ca18040ec880503990a4668588990d722c4c2b487290be6060211dc6cf16521a6a058c00701ce08ec05880ce84771e2c6d98010816303bc0738007006609fc17b813f0a7603f41878eb90189001e00380e7028e053c058841906021a240a3813f029e39ac7b540b181ce02c406241d99c960604305834c8303392c31c8637045a1d52058c0e7028e03f41c98f8111d2233400380ef027e053c0b686890162246448986490302033c59485070c0a2d5c69b829103fe11cc2a4836b0476101c8b7418181ce051c0a78689027e3dac073800700661adc00880fd0726051c0a786890c2219fc13b89e508061e12003c2eb01ce04fc0a780fd06f60adc29585ed000e17cc2f88181064e3e4c6ba892a830300cc07380fd028e0bac15b8181029e04fc295816d047a33c4347869104b20f645868d3b1236244c6ce8ba109a1071e4bc8611058e19f420083f507de05a400a900100b106062f3814f0d6e060435c8777019e184433e867f08020fd41f782770a2a0e4c0348169038b17dc91e413d8d821652003c147061e049411e813d00be) (ReplayFast.packedGroup 6 0x5e426a8a488033006455c8019154e006c026838f035a0c847e28a6b14fa31740fb847f01a6083c653404d80322a9c00d800714820c3c2f38279039a04cc53e8e93145205ac4818205249e2ac200cc019154a006400d8125009a02cc1c783211f8a48e462e81f701a629a453d8059194d02ce0038e931206230402d80270746289c51f85f10049013600c801b073201341908fc5247231740fb812f01a629a429280598e521b72026c019000e0e8c39e890117420134097873d1206230402d802712022e842f88f930be60bf4193885b021228fa026c23d02f213545344019803601340598059009a288c1c0895f0746006c0928e93266a28ec481890912022ecc02d8b2d15e6179c13c813302d629dc55180c10d721fb472582270e52182c00c840f0822043c8e7847505fa216c24040598036013402c80b3000d0166026801b00b202ce1f38f3d01663f14577836f033e08fc58381690962179c058898880b3006c02683a3024a179c13c813302d61cf4481805b1182009c4808ba112122cb42f88f930be6016417e8327091e216c084416b95de18442b8819b083e0a0403c413387ce137a084c05b17660c3c5b28469239e3fbc240844e80b31cf4481805b1182009c50e8a35004b1cf44808ba11f262bcc4848bb11b3a240c4608757061e2e9410281b705fa2f5c0c5885b07ba0a943c3806304a61c1478e84b9004901362f381cc806f0fa4039401b806e013400d8e750e7a24045d085f30bda179c52a8a8b08120fa40bc83fe809b00dc00d804d1452295c18b840903c20da45ef85e702fa2ac2026c037003639d402c804d14a210245d48aa30bce05f488740cd87ee15342f3842b0265013600d8e750e7a242c60a890115e62e84481803700b205ac7bc804d234e2ba44e08edd062e10242f685f3016e04f46bc8109143e113c10f8460809b39d439e8901121630547bc8af3174224245968d9d12062ecc46085870bce17cc2f883e902fa03340268f571e12270476e831708122ba405b8327144a087c084846907f505f61f4861102eb1cdc054832282d7006c73a873d12022e8401b805902f210248d383f70a9a06a42f381338ee2467c16583f50571016673a8e931b0e0784481890114a2252c5188a1913fe35ac02d8ba115e6253448685f11f260bf41418326806f016401b801b1cea1cf44848b2d02d604cc2f3910106420f9c24f83e91c36474c189826d118905ae00d8e750e7a24045d08059064205e42018aeb033e0dbc46280fb0bce2f4421582fb059504ce8b98df3251902062a6833480b3006c749803700b229ec5528a3f1206016c51381dd1419016600d8e931206230401b890117424404552854d02f2100c1f385e708561dc43438e1b0602289c51f8f1d010211bc12f403782fa00dc2f3811e806f006c0be873b1206016c0ba801b02fa1cec481805b0bda00dc627910f04ba29ca01bc01b0e76240c2f3816b12122cb45d98255006e4cd45048a3b144601645518045193500de12a801b0e76240c2f3816b1cea00dc4fe89fb061e081402c8aed091500de12a801b0e76240c02d85e70be217cc0b58e75121630547bc8901174224245968bb31f260c9409981dd091e00dc02c413380361cec2f985e702d639d44858c151ef2285c187813300b2289212ac01b02fa179c0b58a35143a0c3c02c8f9114f21fdc5fa417d8bce09e20bacaa7145229f452081dd141d047e1f38321001e0dec21b841f00f20a1c8288b07085a307a060caa30d72494202cc3e907ce39d4308811f1c8e03040be825502ea08bc02c40c1a0f60b6c7af80c08507113c1a2427988560dea134ca4b1e1229e20facf0913823b7418b840903e901361b38a5113fe294c35c8b29213e01342738e57083508be1fa82be819b1cfc1ff8a4a80e70bac23181750029006e03985e70036440409083e9019a107c123859913c209e415f40cd87d2118c4f08246805f2a9453482830f59006e39d89011742006c01785e7019a44248d38ae90d6e1ae48868013871a0fdc308801305ba0a9c21b8c2123ae08ba066c5e700360e34039812100a2044406380cd086e107c1c280791fda30fa0e5ca5114963264524411187d2184400982dd23121cdc1e08c20819329445258e01149100be00d838d00e601441908c3d04d23174814859115d610c401780130bce039a017c0c721c209ca00dc73b121622e44808ba112122cb46ce8903118208f417085e7039a006c884802f234e2ba47ab85f10be61bdc17e85ed0c022a1c50281cb0f0d00be5d0802f0d723c24088402f9b0e001c5798ba1221e469c6f08f57138235441928cc1005d006e03985e7039a006c21b841f15de01e45d7830320b6032403985e702420b021e0c3e907ea0f0423642c187d216642cd89e913c20afa064c3e90c221cdc8f980c9048d006e03985e700360b021ffc58712022e84574840908b50b0609080cd87d20b2c23189e92359006e03985e707d2073430884c70e6e2ebc8f98771233e033400d82c1048d033635283e9019a11c20e6c1cd06f70f9c1bd919f07fe073a0e6c3e7086e107c5778079050e0c0c82d81cc86f70f9c3b8919f070e0fd420086730bee05a470242d9800e1cfa144c2d9234d01ce0398087810e179c215828885ef295c16cc40902f10a262a683c4810f04c42f3842b075101ce039810105ee)) (q (ReplayFast.packedGroup 6 0xbe04385e7004229ec0038741120623045d980590f2e1274343802e810f01643cb869d017d01be3cb849d0d52308c2568c6c80b3004c010806f010e01640804087802601bc08d8087002603140678605029e0fdc06b83890d7204fc0638ce90d0e0fdc3b8838d0bce12b418181e4810f004c03783f701ae0e242f3811080df004c0b0806e80ef05bc934406f80260084025c01301fa01bc0b880c5040a0e240a78007032e0c3c03b811b0096033c113860520b22f12025c013071201bc0cb85e7009501be009806f023603f400380870026053c1c480cf0d720c3c0b680c50c0a179c0e6839308123c244908927125208ac32484fb101a36748d98ec508ce0d8a043c00700de004c07e861100260c3c08d8389029e05b4062813f03da179c0e68393010e230402d8b6500f63b1439484670f0e1892043c84910fa24941f9407b91822ecc4478e9d239e0372037c01303e2021c1c44013808e004c3c5806f04720882037c0130f0601bc3f780ee80df011c0098b69048a384415e8573072a1e0c1cd878b037a1dec3dc83370b424bc42bb8c7d22c9011e0238ab9058a004a023c04700de004c003873d12060b146f982f901de29ec29d8eb680df06f40094047802609fc343878b1db21e2c66a88928027004c5628aad008e0fdc0378a2f07021cf44848bb100f62a0c05980c1156e06ac30282270d0e2fd455f87710d6e1be420f82a7049630840fb862306610306059801300f62a0c556806f145e0e0439e890b117224045798903176623045628977085e29c455f8b3d0a56012c9098a5d062e114c2b686010d16069c0c387ba8167004c03d8a83155a01bc51783810e7a240c5d980b280f7004c0378a2f07021cf44848c4d008e0fdc03d842b07b61dc40668a150d0e06ac5178ac514e202a4194852b11261adc06040cd832644640f4826c8183012472984c080f7004c03d801300de178c549806d008e02a41918967157d01be009804707ee01bc066873b12062ecc0608a83086e107c1c280d3085e15b2066c3f70856030616e87710d0e06aa037c01300de2a0c29d80f080df004c023806f00f7040455f406f8bc62a4c55f805987ee0e3413881c31c820b741a385d50bae12a41c285770b31011e0098abf00262b145568a47037624245d8890300b62304187800712ee1d5c0378125008e2a0c03d8a2f03c208140db820d067a2c4457680e500b101ee0098aad00de011c541807b158a291c0dd8909189a240c02d8bb311820c3c0038977039a29747628a710f5e3fbc74e8484808f01ec0098ac5148e06ec4808af312123134481805b000e07c413c915f047a0e6421583db12ee29c429584c7175e1dc48cf868702fe074c07b81a3009a43bc23e8047029901ee00981bb12062ecc03d8a8301673804538407b83e20dd2037c013155a291c0dd890300b62854037807b145e457c0ee8279150501ee0378013142a291c0dd890300b6001c0e68a5d10ae01ec5418909189a240c5d988c1155a25dc2178a710f5e47c203dc06f08560f6c1d483c5026101be0098a15148e06ec48588b912022bcc4848d9d1206016c5d980070bc63f945498a8300de457c03bc54d0152040403d861105c901be0098ac5047a2ab418d830f12ee29c4080852b0c5e2b84026868d04b217a42f28105055e3cd2026c52b061e224c4258afd196e1b3a025c37b086e05aa012c67f0cfa08647c6865680370dbc07682170c2e01dc341847707e900661fb80fb0856467a009c01b024a0064009896b154e295c204802514d61cec481890117662e8457985e70bda17cc2f882f7252229f405b847f070228a40198ab105ba10dc20f856d01a60e12019c3170c0a102c7f787f90a7a00ca012c01315720064009800706d2295c025801a80270094552802500322944204801b024a013439d85e7120624042f685f317422bcc8f18f090d6e02dc551801310a10136012801914a2006c003910f009707c439d85e707d217cc1ff40258032006c012804b009a1cec4848901189a2e842f88a7b0bce17cc7c985ed14aa0c945458f0916e60fa492a8aaf0926128c8e985a108a249da026c04b0036006462885e70099012e00c8025003601bc39d8901174217c44848c4d016604942f383810be63e4c17e87bf0096030478485ed15d21adc0668013015211cc50f40cd84d22e7c533406f871e0fdc88c80f903260934080806f184231d41b780a91df21a9434183231f1902ce00d8025003202cc39e8901174217c457989031766230409285e70be63e4c0668327021e10242f68133816e2ba2087c94b14962924084cf55207a07ec23440cd8e7a24045798ba11212313448188550be217cc7c9832705fa0c943fd87bf170607d402580c194962e7c52440b3871e0fdc88c8193049a040403781e9019a02a41b7826d186a3e34341406f9d7604043b282dc809b0a2421585a5074d0096012801b024a00640038d870e7a240c460805b004e24245d88bb30eae01340f09159231a28645188bd715da2c4474e91cf00b33fbc242806e809b00640038d87004a179c11e873d1206230402d802712022bcc5d088550be23e4c6a882fd064e0c9442d87fb170607d4518810914950096003873d1206230402d80270032006c09285f1009a078450c802514610136003873d12022e840bc8409047a001c39e89011742) (ReplayFast.packedGroup 6 0x10242f740dd817e1a7c3e390010872074c07540d387ea1a12059c08701660784528800f15562a9c69c8687017e040a059c00f00b2034c561896b14521cf41028903121224045f88bb117423f2464b8b0d0165034e0f0808700b2034c39f890317e203743ac4077817e00dc34f87c7082a0a3403b40dd8d0e040c34a8693017e252c03dc73d120624046708ba115e601ea069c00f03c2002c04383db00b228b452d873d1206230406e82371e3a1cac55e846f036e02fc06987c70872160a06ec00f14b61a1c06cc0bf1579021e04385e7158a035e1118abe81831a1c70b8102813b17d454640879cc2003c02c800b0bce2b2c39e890317e21d640078acb145e1cf44818abf0c222b1436686870cfa13145f88c971f9225dc58682bb106e24245d882050ac2115c538873d120623045f88c971f922c3416787ff04d6223402d8f87040a2544024808f000606dc25f8c7680f7056c12c8ba50be20c9a037c1890ab9016651d8059001e354c5224059801e1e4c39e8901148e291469c800f14822bcc5d08a450c5e1a1c08186cd038e28c46c3801b881210d2005c01b02360314005814f001e051c49e813e80970f5c1038fd6804f0c9c09e85091f4d006e007800b017a003c00580270036257c5558a3b154e2a8c39d8167166e240c5d98bf116261d7478d829d04d6016407780070095016629d83408097003c553890b11722aac4818bf10eb2257c12c814510ea24045d08909165a367455693010be62ea42f8822505a23d2c017cb9305cd009e0138a3506fa003c0138a8114ee002c014cd5314f9009e005801b1476001c0078aab154e1cfc7c2890307722fc46708b311e36210c01381af1559009e4808ba10be217cc7c982248037001c014800b004e006a014c007001e002c0118903158625cc00d802f01de00a2017cb65111a016c5d988c10a7641a421f829b0bca3ccc623839f0d8e11e46ec8fcf069a0f343fe888704dd00a6007800b0036008c4818b6512022e84561897303d617c418785f31f260c9c2348d7d00f5006e0078a451b4a2902005c0070076003c017811b027e051c07e80c502da002c067806700b2161c1878eb90a7e14f404e804a8017003c0178389023608040a380fd061e002c32d815f003614dc01086110d9a2f9c72a8821043a1a1c17287590726246468789c08037003c32d80c5028e15946e188990c0605ec48c823b1042067447b82e48017003c08d8147061e0e2409f8201018a05c400580290726008414c85370a761844366801a8097003c0a3830f123e0f5c1e8806f07120314302816d256604dc043825103fe322c115882703c62102017c00f005e28d4540873b12063e04525804b005e29dc01d8a83001e2a0451a873b12062fc47e48b0d12a6325c7c08a4b12022e844848bb1025e287492c80b39e9a17cc1f8402f800e003c37a802f12be2aac51d8a650e7e240c480890b17662fc46708ba115e622e43ae875900760f5c3e28aad08f6428c2f985f10ada038c0ad83e4805f00ec06080d7004f1cfc4818bb300b62fc47e480b31182009c01740b38e5602ca06bc00f0e7e24045798903176603044b98acb14de35f45b285f3018e161c06b8125207a3ccc2f8853d08e9035e0078db71425031e00791128183003c01d8a45128e291c519873f1a7211fc81e8903120217cc34a869317d61cb45d98ba115e615b42f8818b04b2256419340b38e52182405940bf8d9a071a059c6071d3a047204ec0e301ca1a54349825904c21f9c5b2822b10920bc41b681b10225021e29f8467076209442b68bbd253d01be1ec80e5123d0166007812b0a720e240678605028e05b42fd8059119a24942fe8b5d05fa0c3c0f3880b123222fc7e48b0d253e094202cc8c117662fc45b2888f1f922c3418a83b1066615aa025c12f05a5011e2a1854500ca0944438833b09060faa01fc16f0f8e036201ac60500622e943cf402f8e82240c5b2873b12062fc47e488c1166e4a7c12884671fde0c541d88f2b1b810026004873a805300a4102897121c6182430382610d26055c74e4029840a1a541eb8df080130024481401b838e0b94259801987ea1192009cabd001f00d4007801b00962fbc00983890532179c0148bd10526006421592a907ea027200dcbef010d003e023811b005e05c401a83f7018a012c01f814f01ae0e2400782310726179c02c806f019e006c14c406f8d72344a02cc3f7007e035c1c4802f029e05c439485390256006c06786b91c3e3c2200dc02f02f9003e0258035005e0c8402c800f06f6047c3b184ad086e0e3c7e282130036317202cc035008e0fdc06b819080970084023c013007600d400984cf13c601ba01ac0350f1608e40234035806a011c01f804b0531011e0108035808e2fbc023806f008e00ec00385e715061cf429d8903085e4332017c0b300b200bc01a803b152500d602c8035005e00ec1ba4035816601643cb80ef089a0d840038abf01de01645f78a830f2e113452389770712088c0e6839714ba1d0401a8901045a101421240b38bce01bc02c408780260fdc06b405980260a64017c059005e1e5c1fb883d17b500be02c8bef00b200ec01780b3157d00be0178059007600fc04380b3155a29c45418e011766240c16c40b380b200bc2f3808782ba1e5c24e402f80b200ec0178389148e2a0c2178fe31429)))) (q (q (ReplayFast.packedGroup 6 0xc555873d12062fc40268aa31476002c2b09335001a0f5c3ad82ab17ad00360078aab0e7a240c4478901174217c43e98af31aa20bbc788832710221f845f88b0d121622e44848b2d00b608943ac8045041630cc05a80e90a96116485180eb0c6d000e007804d001a000c55a8d5300762ac2001c017006a013400682f90016003c39e890311822b0c1b3800301de1cf44818909165a016c302830f16520164447830503fe15241b981048007003c39e890311822b0c8d9836712122cb46ce860501de15840238311111e152400185290d16494c04140038e7a240c18883050c0a223c46091b3121622e44848b2d10aa016c135825903b621b40ff8229000618a424183071c4e07241934047918246cc30280ef061e2ca44478549008e14a4345808397e60efc7e58704808f0c3c302826b057612fc41781ff07f100d602680170e7a240c4608367001a0be4077873d12062fc45868605118203647c0890115e62424596811104d60aec41780dd0e5a12fc0ff822b1c960db43ec82d504f9005e01d800d801e01340068017156a354c5584017801e00340f5804d0e7a24045d08909165a2d7430280311b3a240c6df8017184e2b0c24385f305fa0bcc4198879061e2fd444782492539005e00781eb0e7a24045d08909165a240c460836715e62fc47e48b0d00690036026800b001a005c302873d120623045f8836701b203940808b0d0222020c54982bb11c60944135873d12022424596890300b6181437a85610116011c38084950005022e4478b7f0116023a041c73d120623041b3890115e60c3c04180ad95fa08b415140838c0a1cf448188c117e2036458681110576238c431826b04a23e0455f86050e7a240c447854d0b0e29744808af312122cb437a8083080605a41b68ca90a0a08ac05c86c91ce60d32041c08308260db4654822b017212fc1a6803f021e11440e2408396e6181437a81a501062cbc3648e230c6e392c22c84a1097e0cec14880ad0f8e0fd421c838682231a4c69c41018e7a240c460804d06ce0402087c43d0d3e0ed2080c73d12122cb44808ba1120618144608bf101b22bcc526803481cb003400b86050e7a240c4608bf101b201341b3890115e62e844848b2d00161584523803116ba040429b872d189e161c0728f131462210c3ae83cb0bce00fc2118d51064e0bbc08788111e2208f4104862908aa01842a5410f8e5a285c1dd822706e2116405c854a8203291c00b804d0e7a240c460836717e21814006800b111e0c34627854d01ca3c4c51888430eba0f2c2f380f7807e0f0c078c16908020afa072ca470c0a1cf448188c117e203644808ba112122cb405fc5f30881005e006804d156e2f340268a3d0e7a24045d08af302b617cc5f88fc9192e2c3438d400d801e1bd4026800b0ac2291455a8acb0c0a1cf44818909120223045968ba115e600c45ae80c70b0e153400b872d01ca0e8c05f8d5105de004c01f800d1a6e11542a580b516e20f2c2118061845e02b2006c00f0e7a24045d0860512122cb40188b5d15e61cb46a882f311ba0bbc788885d0fca240c460805b1f6e242c45c89730d3201841ee833f016a0ce4006845921463064075c1270eee32a205fc73d12062424596890117422d7430280310be602fa072c00f156a1cf448188c100b6005c3968fb712122cb44808ba116ba18140188af310aa296c2f982ef010a1ffc41791c313823b742f3822b014102fe2a380be802f003c00b8ab481c7163470740dd891a1a2419740d98d2a1d6c1548626817f003c02d88c10c0a25cc179832511ba023c4478fb7097e07fc73f8b5680b30c3c619818b067901360078059009a02fc55582f917d60f440d78a50817f2a9402cc0590e7a240c5f8886b001e1cf44808af3009a0be4005801300ee1534187807b09564b7c727407b9e8e08746e44077801e07f2031c00f10d1016602c804d05f21cf44818bf11f0200ec52b81af10850166007804d00762b0a026c077009a003c37a81ea809b01dc02c85e7009a02fc031873d120624244808bf11f0236745d08b31161a29442f88a650a5624c403d8d38817f354c552407b8d0e1a3c11281a500f5018e03b8da5009b003c2f380770dea01645558013017e29bc4a7800f047a1cf44808ba10be22bcc4848d9d1206215402d8973061e3e4c6a8808505de206441b87ff03ea296c06c870503de017c031804c81b31a1c34681c703de228205fc00f00ee2aac39e89010be2179c48180130c222bcc4848c4d1b3a016c37a800b07b601640f08a2d237a29bc054894f0bda2a4405f85a50b32124c293800f1da625cc1878d5117ae30cc193818b04b20a5c78240bf801e29bc51683bd0ede4322059c68f1a71021e5798ace80ef003c02c800b010e01dc5658ac514e21cec481890917e23e045d88b0d14ba035c0078acb155a3f244bb8ac5145e2afc1028c97057620dc22b80dd250d01ee0cd83de80ef021c0598077001e2a9c05f8aaa80ef02cc043805900ee02fc69c896b0d2a1a4c03d40bf8e7e240c5f887590612196c343810309de066c298835480ef003c02c8087016608f40058ac3018e1cfc481890101b223045d08af3001e056c2f9862f01c6296c00980bf00ee10e43e340e388122704605831908750366043805912022e84579800f0be61a1c561862f01c6036452d40e382b6) (q (ReplayFast.packedGroup 6 0x14dc2a080e304561c044078df716ae30143438103158a33b40bc403180ca4434018873d12022e844848b2d120623043028bf102dd00c62f383db00ca060c018910d0e7e24045d0890317e223644848b2d05be02fa053c3db087a131a032c0650b0e02da050c16b0eba0ff43f5406582d6028439f89031202242c5d98bf117422bcc45c806515462ab4528895f14ee102c2f986430be20c5c4e08edd0eba0ecc27380fe80cb1cfc4808af312122cb44818bf1118202840c58ab7150605344bb8a5d0c0a1bd47898111062e03640328251015a223c47280a708cd062e39f890115e62e844818bf10316294c46c8f130be604442f88317032d062e39f890117422424596890317e22304050860502df0b7c06c80bf02d61cf448588b912022e844848b2d12062fc45d9815d14a6292c52886f516ba1d642f88beb014617cc17e40a18b0e02dc050818302de2e9a0c1c73d120623041b3890115e624245968bf10306062c55b8361145e353c302831702223c4c4888d151636096428685ea83171cf448188c106ce24045798ba103162a8c0fc8a2283172fc446c81111e2617cc18b895907e1060e001873d120623041b3890b117230544808ba112122cb40ae8a5314ba28645288a550dea04dc1138911022217cc2f88b6d0f3e0bf435b817f11161f1c5f582a7079606240c58c21223227fc1db852c816f0354035802f00c2013406f8605062e04dc39e8903120221545d08af30bce1de460585f313823b7404282ef016e110c41787ff094e00f47bf8dc08143153401880a102df398439e890311820d9c4808af312122cb45f583d307aa179c55b814d0c0a0c5c37a8111015a223c13582bb097e238c05340a18a9a161c39e89031212240459680a1017723041b38df3154a2e840b740a1800605ac39e890311820d9c42a8bf112020e3411e856101422adc0a683610c0a0c5c0888f1301b2202c167826b057609447888813105e08245ab86290d0e129c0bc87df079602ec16640a18e7a240c460836712022bcc5d0885517e2060c551840b0be217cc18b89c11dba1024193822b05421fec41480a08307000c39e890115e62e844818bf111b22fac1e583d5049a1cdc1868183022217cc2f8819792b2258a0c1c73d12062fc446c890115e62e844848b2d1aa211020bdc00301f20c7c21c843d070900c60ae8a531296297452886050e7a240c484890111822fc45968ba101b200c42f9879f02fe2fac42183cb0f8e179c0bcc003071a093418487371c82308412783f5168a064c8624007887a001a0b7cbf111822abc55f80d9017d05ae196800282cf0f8c5a9416595fa3cd20b0cb8112a503f62f883271e360962003c3e9098d000e0038002817f2fc478980be80ab17d48e2404b846a0bfa013c03f057e0fd420085f70969005e21c843d00f100360b183aa80171a2443589190c92189c48d8d9d198e331416480168007000c0108003018a03f4005800d029e009c06780b5018a053c34480ef10d624640258775027e01544cc81af07250156435891b1b3a1a246628cc705920bd441988df0bca1b2a013c0ef016a1a2443589190c92246c6ce9253180a34a46858507027e005e2958054801b00ec005c0030532000c062800b01fa003405a8389029e1a240b882050ebe0f641eb816d0eb2246448d89130c9236745d08f1d1f2617cc013825908fa04fa006c0c5029e0c3c11e80b50d120e2409f87591232246c4898d0f009636745d08d51198e33147c986bf05ad002e00180210006002c1c480170006002c062800d019e0e2407e80b507263e0442481e10cb60a145f3400f801e0b0a0aec00f2585026e007809a8073003c01c410d801e04320adc00f1a21055e0078242829b003c0f5414b801e2d320a3c00f0865051600786ea827b003c1e44131801e253a094c00f0f79049e0078d7c823f003c49c411d801e066205ec00f0179044e00783b88203003c8e640f1801e23d2075c00f1b4103a600788ce8047003c01140e5801e068206fc00f23850376007898081ab003c4b940b9801e052a05ac00f028d023e0078a128117003c5404083801e2b0a035c00f156901860078aca80b7003c5374059801e2a42026c00f1555011e00786aa806b003c516402f801e296a006c0210712158400680178bce153400b803f01e10036007860501fa051c0b6839306223e041e888cd124a00c45ae85f3064a021419387e3105e0034017875b04361d7c48c89131efe20345bb90d703060ce2017c3d106221a540178b0d1226247c6158b7703061c32006c00f028e03f41c983d102da0034017875b04361d7c48c80d5040e19241df402f8d2a0e92006c3d10622037c48f400380060034553802f01de28ec005856114ca003c555873d12062fc44af8b3101662c34135886d04b2242c45c890115e62424626852b0bd2041469586010f7604a4195402f800628ec0268aa3001a2a9c5568b8f001e2ea4555873d12022e840da890317e22cc44848b2d1b3a257c2f885ed161a0594112826b1e960b445b9802e801b00ec0018aad001a443a00bc10f007e400493483c3050e17dc03c83f5087201aa006c003155a179c0078003155a2aac0268aa30e7a24045d085f11476240c7c08a5115e6002c2a6858712be2a94087803f2002108c99a800d0fa63544305860d064e01841b9400d801e) (ReplayFast.packedGroup 6 0x473a873b120623041b3837717e202ec4808ba1024a003c78980a3108601d435b801e80eb478c03b8778803f0fa403d8075003e12bc2d081191ba2277203ac3e900ea021404b40bb80060fa402985a520ea434479e8155087a3afc842807910862cbc48b4049801e000404c812500921cec4818bf11e2602ec2f380a28177000c2c3800106ee01b401e85a501f2434439981851d7e210c3ac8b2f122e1a1c18540998e7634c4481890912022cb45d083830be62fc47898a0b127e28242f8849880931cec4818bf11086003c02481250e76240c5f88f130132028e0b588c106ce2fc45d98ab7155a10bc541860501b21fe42b6929f05d1026639d890311820d9c4808ba117e2012400785f10132028c35b91e304ca1de2051c0030c32007c1f4807b012e12bc1f785990b4241b40a092e28133000c1f48075057e0b2c07481950eba1f1c1e58ee30e66185c076915280eb0fa41fa89e900e9025e15f82cb032a3972042c6170c3e01d203dc3e9012e100415f82eb01d206543e381f28093000c1f4800f00020ddc0bd873b1a62240c4848901165a2e8402880bb0092390490a805e80ef17c4132405f800630841fa873306123964069867d122e214c171869f023a1c4413940498006001c048403d80061694048907509fa4342007c16b0dea00045298a5d05da0e0c52889ff0c0a1cec2f881371206242c2f38be111822ecc45c817b0be6292c0e582fd0145000601e800100ee003c000803d00b600bc18b873d12022bcc4818bb30092223c29b8013000601ec86f8b168093000c2c3804d01de180c009803900da24ec86f807a807b0004024808300c200bc06a800f009a1cf4481890110aa2e845798f5701be0c5c57489c11dba354460586b705de021419287ff103220bc01e80990b6a12fc0ef83ae807b0c5c01e81df04f60a7c02f8fa48093000403086f5009200ba05fc16b0e7a240c5d98beb07fa15b2000c001021502b632d82b50561012639e890115e62e84071800e804b2e8c12d40018002012406e80248037184449d400180921cf44808af3121236744818bf11766009400092db02de1d6405e8beb062e3c4c45282ad0cea17942f48e010a56059411240018006003c2a686110e7a240457980011276474c1a3830d095201ea000c0490b0e1cf44808af31742240c5f88025001e18bc0a692db0bf2006c76e80ad00021032044ca830bea29ca024c00f009237941ba80248093009437a800f1bca012439e890312022ecc5d08af3011214ec05f8133155a40f453841338e7a24045798ba10dea038e317801a817f292458e8a508113003c3178a830036292a024c969001e395436680030a9a18448e9867f068e08641ce402581de0094024808880bb000c0718c208093000c012800f0c220fa402e8049000600140be405d80060fa400780250c2205d4001800f07d20094308805d017e3212082c00307d2184464240bf81de0f041c8849080bb000c1f480ef0c22029c0eb84a90782038c2ba8598809312cc00c8c84804b03bc00781050302061c01286870f8e04cc0bf874112062ecc05f890b182a24044308af317e223043ad818b14ba2ab45418a71145e285454983d30516326402481b300b9062e3a086f512022bcc5d0800f0c5e006c8d34025820a003c0c386cd0c2200920c3c00f0e7e240c5f88dd11ca9060600186cd002206043e380fb08723cf41af418180061844053867f054e0dbc610916501f62004046401180061b343088005002104164b4810482673cf400141058006003c1f486cd0c220a9c642401b862e006a061c00307d21b34308865b16be08ec75e8821215630846f1845f018503fe00183e90d9a18447208347073a20841fa865b04322d2204ec09d1589037639e890317e20da4059c7590d120daa04dc003039e08441334089829a0da469c8689221d015e2f3814c8063022450a400f81fe00c40078057005e023c03580830e86242c45c8909165a367448188c101aa03bc0268605013615242a3805b02620c1c1e38e2715c20724376868d195e376202bc0ff0e7a240c5f892db02de1cf448188c106ce24045798bf1006203bc78987590eba0ab402b80b310d6179412c8aa30bd61b54082405781fe1cf4481803101de23041b3890115e624245968775154e2ac43028349062e15242f4818115fa015a007c13301fe020c0178125006203bc06e808b0046003c48489011216367457988b90bca0c5c02d85e9026218040b2818707c9037600180f9071e03fc099803101de018c18f85a521a2061475f84fd0026421437380dc830718042f487ba82f325ac0048a7c8267049407f873d12062fc496d816f0306000c01880ff0e7a240c5f880ef071e04cc0bc41838e7a240c460836712022bcc4848d9d17e22ecc07f803101de1d7478980bd07a614ec0049083188e0c7429582590e560594082416f82de29920bcc73d02af240c5f885e302ad05be4358a6a8267000c07c85a51fce43440c284fd1086421437381468223096408240ff807600c2071c3f5059502fe2238952816f0fd464240ad92022bcc5d08903081204ca032c0a30fa60bf2018c065006201ac0178061009a016430283170e7a240c480858b111d00c60328d8902d601940188ab712ee2a4c52e8605062e1cf47df89031202261454188c117e2223c5798a2f01b2))) (q (q (ReplayFast.packedGroup 6 0x236c00140c1a0da000a05fd0d1000502f60b5855c816f3a1400140ad9c82000a055c9350005028e2ff8002814303ec001409781f2000a047c0f500050216575800280df0d3c001406586b6000a02dc35d000500f61ab800280730c84001403587c2000a019c38d0005008e1c780028013000c0008009006600f401c80612472022c041804d006a03540118903120223045d98ba10be2016c2f98f9302120c9a01ec003071e0f840778be90832067c1b7811706ba111407a81d1094900e600180090066000491c81250e76240c48588c117e222e442180bd007a012c0328038809705ac00083a312be2a9c3ac852b17c23c6c03786008073000c00080391ba2039a01cc367127a021401c403d812e29ac6a98a648067000c0009239025e012c026805b0066028c07740338096002400980610002016c041823d021a135401e80328097000c0009239025e0024092804b01de019600083a30e76327c0bc8da512061a3c348895f00bb2ecc5f880a080970024000873b12062fc4421804b00ae00f2025c003000248e4004873b12062fc448588b912022e844848d9d17660534097823d00ba1d642f98be100861a242698c111545010e0b585f100020e8c0328ab0807b000c1f0804301cd00e65f58d39055a00041d1869308fe02fa004c08f0072012c00180010156002201cc003000248e401e80ad009a016c39d8903176600e2056c003000200f4004d239024a002439d408f8006000491c80ab011e01343a189031766016c01cc0390026027e000800f018d023e0018001015648e409287410013240c5f88bb30dea210c017800916ea254a004c009007f179c541403d80060c241f08be908321e448f7402f800600041f0803f0846073c013400f80060fa41f0832101ed000600780010096003c000808f010a3694428400f800200f48bb800f005e369401d908a807b00f400780ef013e0134045805b014714ec81e409f811e049401e800f01de044c39d8179193e3694481890b0d1e1a444af8a6517e222e42958f13030500f6000808f007a422c8bb80011b4a00ba01ec08f001e03bc01e81570e7500f6001809f0b4a434401e8c2108ba238204cc0031e92426c62c408f8076003a012c103193d006650e838b1405003e0128019001e0004176808f0109025e1c08a1a811f012c1e7873b120624045d98bf11742058409c4085870228a203ac14d0bda047a012c0190002009473a401f803e496c1c58240804b0064000804b001e006400080750e7624045d0890317e223040a682ed1e2617cc1b480251eae3bfc07e40758006003c00c80011fce434475f84fd20da421402580cd03262d142c7405d825229c200cc019001e031c0a683691b4a443a02ac00301f2027c018c003014e02441c2843900b900660078001003200bc8bb8da5211500660078031029a08f409280550e76044c4848901189a2e8400c80df0116016c0938083026217cc6058f570d6a130a00cc003001e00c402a873b12062fc402b8843003201d43438dcd008501d61f7861112022e844818bf10cfa1adc0c74019892200640824055800615342d28407007900c60078001006201061c18144806704f40354031801e0534018873b12022e848998409234d00c62c3800f024a05340ae84090e76179c48189010be217cc0bd88c117e22e8457980f106ce03ac3bc8033171d003e007800100820f3c1c09314801f01040078001070600c2007c00f00aa00041bb804102e601d455f800f00020ddc020805502e601d4880407b8bea2afa03ac0030612196c72a87c701ea074c1a9815106f224ca02ac0030082003c063800106ee01d4184865b000a004403d87210d6e1b64001809f010a2afc0018103011e1224065843d00aa210a047c00301f2308408a911901a20f2c22f875b00ab2f6402a40858006040c8368d6708062f9455f407b8006027c07c8077070a14c40e9918706a501de00184f909ee032a020c003000201040258e75001e0ddc05283cf0e76240c2f38bf107d2210c36680b7012d012e1c080348093343c6e2404180020104007837700ea23dc184865b00a243a402582750092048403d801500ee23dc1ac8de280f712ac2cc407791ee091a024c00300ee01241a58c7d038206e42ff4077800623dc03b80498006001447b83090cb60244024864b0e6d0126001804911ee2084390808d09f245442c140498dae14bc3904041801e02b406b80030cb600041bb8075008223dc024807780ee3082020c119008249dc36c8dee809300041bb80750092179c061801280eb000c1198ad28093000c184865b01820124000837700ea1b6400a88210e3e0de411a80ed09c60d5c10a8429052a40da03ac8f700ea01de25485a080eb000c07680d102b206fc22f8d670eb20f2c48c891311322ddc70e80c88093196c36b81d8803f00d41c5808e801f0004007801f005f0e0c047401f801e00bc0358001070200d4026812500c2035439d85f10bce240c4808ba115e6031c2f685f302f600cc045400f801e012439d8903121223045f88b2d003e29c41b38ab714ba2a4c556849b1e260c5c302863b1fde0364826822b0291007e00f873a8093000404c838313fd007e4808ba1221a17c448588b9120621545f888c1024a0d9c8d38f13081617cc1f2813b07e20c5c387400f800201241e785e70092) (ReplayFast.packedGroup 6 0x3141f4801502e20dfc010800f072608c420480871eb222fc44a89131b063d54008853d0a7e07ec19d4007800203bc1c4815f0002008c00383e9002a029401086cd002e195c0768650802f001c3668023014a0864342867f07de1f1c35080c1011e426402d40158002001c0618020802700ec00083890bce057c000800701fe0082003c03b000206440008389000e0004006800f02bd00360008020800f000406783890726001c00080030012046c20480c50c0a04fc03385f104ee18c409b869507aa0032008c0010006031464b8001000600240628f1311b20942003c00104620e4c1c480cf000e05c4113801101b60a640008003012e008c1c985a50176014c0a98919020e0122008c001000600240628137044e10241bf88671242212436188c117e2244464b8f13001b17cc3e6400780020a64000802102f6014401983db001a035c05683f500be2cbc00382bf0182398c0df80a2801b029c0484009800205b2001c0b50003003400180110012000406e9029083200d401c804b002500460068013001a000c0088001009e005403085e701ce040401b80c6802b003400a801100250056006804d00d61814030800301160354041814b027a1cec5ce81b5120624242858b2d06ca2f12008c00d00c2179c04f4003801a000401c80350022005c00a8419003203d41b780650006018a00bc001002a106407a800d002200d401c801706de178c009806d0239005e000801d00c50056006810d00230034008801501de018400080390026006c2f68058802b01ac0778001006a002405c813d080603d40428c8908961124019811680230034009800d002200ec08640118002043c020400d8022005400680ef00ba327a00ac001001a00540088017020600243238019806a00e4019811f01a61cda00bc0ef0072184406686df0226056c71180df084211aa008c03b001b1cec4818095003e00340048011002e00ac00c802914ed005e00080150e76240c5f88016803f0054008873b12062fc4000812f0056210c00080179ba2039a008c011002e010a008c017003e004403d8a8a803f005c00680150002153401c8035006603e404880e901a600f40468489095211b41318257099613cc0b486ef0212111404980708023005c004801f002a005c008800d008e00041ed8039006a00cc07c8091019210f408481150af2109c03b8502802300440004017802e000401c80150036003439d890317e202cc04e4017802a000430880b0801b0094006803f005d003600680248023153401c80b1000603dc3098177002d003600080150012184436680111cea25a40b18069058e05a407d80a1001900560228015004e015a02ec02b1281015e0008009007200d406e84192052012e0b38e4701f5009e0138001002a00e401a84191c8e059c07982170239005600a8045804e010e004801f9cea042a00ac01500ae005400f807480830f6c01c8035016204741b78080803f0054013804101e21cec48188c106ce242c45c8901174224245968bf117662f8400487591cde007c15681450be6010c6a98f93031a03f4551804501c101060008039006a013c0208007006e1a1c21c807902ce0a1c0b480811311005600a804b005e00ac044403f805600fa00ac009004e000473a804f006a00e471b805d165e005469c8687058e03cc046811d015603ec1b781670d02144488d405d806a038c20b828e8097009c00480011cea1cf448188c106ce003c5f580091cea1cf400083a31a72398434980bd0312242c45c8c1512122cb42f386011a9e285453884b70fb5009e03980270002002401c803500660374814803c804f00940008073009604bc015802700e900ae39d890317e200ac3ac40278002002401980350136009a025c0250096327a020c0010012003c0208d38809f105414680f480970004039812f009600ae29d800107461cec5f08c4712060ab401584ed00b9012e0008073025e08f400483a3001e39bc0a280410e7a240c480890b11822ecc5f88ba1182a22e41b3807d0be617c46a98beb0d1e3e4c192804b017a1f0c02787da80fb17cc0218bea80e701fc01980731be6000401c807c80ff01fc000401d807224ec0778035006603e401d80b701ba046430d8123003901fe07c80e9015e032203ec099154901ce08180730d120344543873b120221840828a8701de15040008009007200d401980f90122037420c80c901ea047c08c811500fe01f427041058d124c02068c0d1020501ce081807301de00ec41f80d1800200e42a6893b0c2e186408280c981a203ea039c0730192179c73740c98206000406480f901d202bc07d407382061a1c00083db007200d40198091023210f48318072821f0f6c0008039021e0242066c0390c221b7c1638112802f033400b83db075902c601c83db0e6d020630c80b080070204001411f8386000a073c0e7000504761a1800280d301a40014119849a000a08ac2b700050296052800282271e8c00140af815e000a038c071000504261a88002820b32e400140fb89ca000a07cc143000503de8e9800281eb067c00140ed8f02000a075c1d7000503a6096800281c708fc00140df883a000a06ecbe9000503661918002811b023400140d79842000a069c2710005001600280028123024400140d18566000a066c3a10005032e7b980028193)) (q (ReplayFast.packedGroup 3 0x33142f281c907d9004e56e813e800b00040c880050002003c001813f018a24f408d400580120f6c0198055000a00c402880a701420244075807900de0a9c18180cb0c8a09d2008c00f0006000434480c4801718bc004c001019e002c00880c500120004016812a80130004001800f00121814344817101de04d443581d50cde080c48d891d023611bc92988b9017e036c09f852b08fa2b84088400b8002033c062823d0022000c00780010c0a1a24077886b1232246c6858d9d0a0e002c09f40118002001c072400f800e00040a74007800200ec1c485e700020a6400080030012004c003812101b6046c09f80ef0712) (ReplayFast.packedGroup 2 0xd000e003c0018001000a02a409f80c5053224f408d8009000a036400d40058006003c00080c5000a03bc005811b0a76004a005c009000e0004001800f0016001436f8611028e04fc06280ef0eea004414c886b0a563dac05f891b123a036c6ce88b90c02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h46 h47 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h114 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,(R Z4020 u100 100),Z856,Z856⟩,Z1532,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u7 Z293 7),Z3656,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1034,Z4121,Z1034,Z1034⟩,Z1710,(R Z2750 u125 125)⟩,⟨⟨Z471,Z3858,Z471,Z471⟩,(R u96 Z1198 96),(R u70 Z1951 70),(R Z2882 u52 52)⟩,⟨⟨(R u6 Z635 6),Z3942,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1384 27),(R Z2167 u122 122),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4039,Z902,Z902⟩,Z1576,Z2551⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3716,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z4139,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1768,Z2783⟩,⟨⟨(R Z525 u91 91),Z3880,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u121 Z1249 121),(R u48 Z2016 48),Z2908⟩,⟨⟨(R u70 Z679 70),Z3962,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1425 u91 91),(R (R Z2222 u111 111) u123 123),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z4059,Z953,Z953⟩,(R u96 Z1632 96),Z2623⟩,⟨⟨(R u65 Z399 65),Z3776,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z4162,Z1105,Z1105⟩,(R (R Z1824 u44 44) u52 52),Z2815⟩,⟨⟨Z557,Z3904,Z557,Z557⟩,(R Z1293 u58 58),(R u57 Z2076 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z729 71),Z3980,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),(R (R Z2323 u111 111) u125 125),Z3352⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3610,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z989,(R Z4103 u100 100),Z989,Z989⟩,(R u65 Z1675 65),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨Z434,Z3823,Z434,Z434⟩,(R u71 Z1148 71),(R Z1901 u69 69),Z2844⟩,⟨⟨Z599,(R Z3926 u114 114),Z599,Z599⟩,(R u27 Z1328 27),Z2117,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z811 1),(R Z4002 u114 114),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1508 96),(R Z2381 u112 112),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3479,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,(R Z4025 u114 114),Z866,Z866⟩,(R u27 Z1547 27),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z302 71),Z3670,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z4126,Z1041,Z1041⟩,Z1724,Z2764⟩,⟨⟨(R u27 Z477 27),Z3862,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u96 Z1207 96),(R u47 (R u7 Z1967 7) 47),Z2887⟩,⟨⟨(R u6 Z647 6),Z3946,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,(R u47 Z2181 47),Z3292⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3519,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z4044,Z911,Z911⟩,(R u96 Z1617 96),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3722,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),(R Z4150 u114 114),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1786,Z2794⟩,⟨⟨Z532,Z3884,Z532,Z532⟩,(R u121 Z1261 121),(R u48 Z2025 48),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z694 7),Z3968,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u61 61),Z2265,Z3323⟩⟩,⟨⟨⟨Z161,Z3574,Z161,Z161⟩,⟨Z972,(R Z4078 u100 100),Z972,Z972⟩,(R u96 Z1636 96),Z2632⟩,⟨⟨(R u65 Z408 65),Z3783,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z4166,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1876 u5 5) u53 53),(R Z2830 u53 53)⟩,⟨⟨Z568,Z3908,Z568,Z568⟩,Z1298,(R u57 Z2083 57),Z3097⟩,⟨⟨(R u48 Z746 48),Z3984,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1480 u125 125),(R (R Z2328 u111 111) u125 125),Z3375⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3629,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,(R (R Z4108 u53 53) u100 100),Z995,Z995⟩,(R u65 Z1682 65),Z2727⟩,⟨⟨Z443,Z3827,Z443,Z443⟩,(R u71 Z1155 71),(R u6 Z1918 6),Z2849⟩,⟨⟨Z610,(R Z3930 u53 53),Z610,Z610⟩,(R u27 Z1336 27),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z826 65),(R Z4006 u53 53),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,(R u48 (R u47 Z2386 47) 48),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4029,Z873,Z873⟩,(R u27 Z1553 27),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z310 71),Z3703,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z4130,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1745 u100 100) u114 114),Z2768⟩,⟨⟨(R u27 Z493 27),Z3868,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1223 57),(R u71 Z1988 71),Z2896⟩,⟨⟨(R u70 Z664 70),Z3952,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1414 96),(R (R Z2194 u44 44) u59 59),(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3536,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z4049,Z925,Z925⟩,(R u96 Z1622 96),Z2607⟩,⟨⟨(R u1 Z373 1),Z3756,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4154,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1796 u100 100),Z2803⟩,⟨⟨Z544,Z3896,Z544,Z544⟩,Z1275,(R (R Z2059 u100 100) u112 112),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z703 7),Z3972,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R (R Z2275 u100 100) u112 112),Z3328⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3579,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z976 u52 52),(R Z4083 u114 114),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1640,(R Z2642 u123 123)⟩,⟨⟨Z417,Z3789,Z417,Z417⟩,(R u7 Z1127 7),Z1883,Z2835⟩,⟨⟨Z576,(R Z3916 u100 100),Z576,Z576⟩,Z1309,(R u121 Z2098 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u96 Z771 96),(R Z3992 u100 100),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1488,Z2363,Z3382⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3641,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,(R Z4112 u100 100),Z1001,Z1001⟩,Z1695,Z2733⟩,⟨⟨Z453,Z3831,Z453,Z453⟩,Z1170,(R u70 Z1938 70),Z2857⟩,⟨⟨Z618,Z3934,Z618,Z618⟩,(R (R u27 Z1346 27) u59 59),Z2147,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4010,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,(R u48 (R u47 Z2390 47) 48),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z895 u114 114),Z4034,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1564 96),(R u121 Z2532 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3710,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,(R Z4135 u53 53),Z1057,Z1057⟩,Z1752,(R Z2777 u53 53)⟩,⟨⟨Z507,Z3876,Z507,Z507⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2000 71),Z2902⟩,⟨⟨(R u70 Z673 70),Z3958,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),(R (R Z2217 u111 111) u123 123),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3551,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z945 u91 91),Z4054,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1626 96),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u1 Z383 1),Z3762,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),(R Z4158 u53 53),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1812,Z2811⟩,⟨⟨(R Z553 u44 44),Z3900,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1286,(R u57 Z2067 57),Z3052⟩,⟨⟨(R u71 Z717 71),Z3976,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1465,Z2307,Z3337⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3596,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z982,Z4087,Z982,Z982⟩,(R u1 Z1655 1),Z2678⟩,⟨⟨Z427,Z3813,Z427,Z427⟩,(R u71 Z1139 71),Z1890,Z2839⟩,⟨⟨Z580,Z3920,Z580,Z580⟩,(R Z1319 u122 122),(R u121 Z2106 121),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3996,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,(R Z2376 u112 112),Z3388⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3651,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1009,Z4117,Z1009,Z1009⟩,Z1701,Z2742⟩,⟨⟨Z463,Z3839,Z463,Z463⟩,(R Z1189 u32 32),(R u70 Z1946 70),Z2863⟩,⟨⟨(R Z627 u69 69),Z3938,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1377 27),Z2158,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z847,Z4014,Z847,Z847⟩,(R u96 Z1522 96),(R u47 Z2398 47),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z4021,Z858,Z858⟩,Z1534,Z2488⟩,⟨⟨(R u7 Z296 7),Z3658,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4122,Z1035,Z1035⟩,Z1715,(R Z2751 u125 125)⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,(R u96 Z1200 96),Z1952,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3943,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1385 27),(R Z2168 u122 122),(R (R Z3262 u111 111) u123 123)⟩⟩,⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨(R u27 Z903 27),(R Z4041 u114 114),(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1586 u91 91),Z2560⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3718,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),(R Z4147 u114 114),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1772,Z2787⟩,⟨⟨(R Z526 u91 91),Z3881,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u121 Z1251 121),(R u48 Z2019 48),Z2909⟩,⟨⟨Z682,(R Z3965 u114 114),Z682,Z682⟩,Z1428,Z2252,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3569,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,Z4060,Z956,Z956⟩,(R u96 Z1633 96),Z2626⟩,⟨⟨(R u65 Z402 65),Z3778,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z4163,Z1110,Z1110⟩,(R (R Z1825 u44 44) u52 52),Z2823⟩,⟨⟨Z563,Z3905,Z563,Z563⟩,(R Z1294 u58 58),(R u57 Z2078 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z735 u111 111),Z3981,(R Z735 u111 111),(R Z735 u111 111)⟩,(R Z1477 u125 125),(R (R Z2325 u111 111) u125 125),Z3353⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3611,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,(R Z4104 u100 100),Z990,Z990⟩,(R u65 Z1676 65),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z437,Z3824,Z437,Z437⟩,(R u71 Z1150 71),(R Z1902 u69 69),Z2845⟩,⟨⟨(R Z601 u5 5),Z3927,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1330 27),Z2126,Z3198⟩,⟨⟨Z814,Z4003,Z814,Z814⟩,(R u96 Z1509 96),(R u48 (R u47 Z2383 47) 48),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3483,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z4026,Z868,Z868⟩,Z1549,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z303 71),Z3689,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,(R Z4127 u53 53),Z1043,Z1043⟩,(R (R Z1742 u100 100) u114 114),Z2765⟩,⟨⟨(R u27 Z480 27),Z3863,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1212,(R u47 (R u7 Z1976 7) 47),Z2889⟩,⟨⟨(R u6 Z650 6),Z3947,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,(R u47 Z2183 47),(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3521,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z913 27),Z4045,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1618 96),(R Z2566 u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3724,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),(R Z4151 u114 114),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,(R Z2800 u114 114)⟩,⟨⟨Z533,Z3885,Z533,Z533⟩,(R Z1263 u91 91),(R u48 Z2028 48),(R u57 Z2927 57)⟩,⟨⟨(R u47 (R u7 Z695 7) 47),(R Z3969 u53 53),(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,(R Z1452 u61 61),(R (R Z2270 u100 100) u112 112),Z3324⟩⟩,⟨⟨⟨Z162,Z3575,Z162,Z162⟩,⟨(R Z973 u52 52),Z4079,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1637 96),Z2633⟩,⟨⟨(R u65 Z409 65),Z3784,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1122 7),Z4167,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1879,(R Z2832 u53 53)⟩,⟨⟨Z569,Z3911,Z569,Z569⟩,Z1300,Z2086,Z3098⟩,⟨⟨(R u48 Z752 48),Z3987,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1481,Z2360,Z3376⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3632,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,(R Z4109 u100 100),Z998,Z998⟩,(R u65 Z1685 65),Z2729⟩,⟨⟨Z448,Z3828,Z448,Z448⟩,(R u71 Z1156 71),(R u6 Z1921 6),Z2850⟩,⟨⟨Z612,Z3931,Z612,Z612⟩,(R u27 Z1339 27),(R (R Z2141 u44 44) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4007,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,(R u48 (R u47 Z2387 47) 48),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z4030,Z876,Z876⟩,(R Z1558 u32 32),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z311 71),Z3706,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z4131,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,Z2770⟩,⟨⟨Z496,Z3873,Z496,Z496⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2898⟩,⟨⟨(R u70 Z667 70),(R Z3955 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2198,Z3301⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3545,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,(R Z4051 u100 100),Z928,Z928⟩,(R u96 Z1623 96),Z2610⟩,⟨⟨(R u1 Z376 1),Z3759,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z4155,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1797 u100 100),(R Z2804 u114 114)⟩,⟨⟨(R Z550 u44 44),Z3897,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1277,(R (R Z2062 u100 100) u112 112),(R u121 Z2943 121)⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z3973,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1459,Z2276,Z3331⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3589,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z977 u52 52),Z4084,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1644 1),(R Z2644 u123 123)⟩,⟨⟨Z421,Z3791,Z421,Z421⟩,(R u7 Z1129 7),Z1884,Z2836⟩,⟨⟨Z577,Z3917,Z577,Z577⟩,Z1312,(R u121 Z2100 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u96 Z777 96),Z3993,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1490,Z2365,Z3384⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3642,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z4113,Z1002,Z1002⟩,Z1696,Z2736⟩,⟨⟨Z457,Z3833,Z457,Z457⟩,Z1176,(R u70 Z1940 70),Z2858⟩,⟨⟨Z619,Z3935,Z619,Z619⟩,(R (R u27 Z1347 27) u59 59),Z2150,(R Z3210 u122 122)⟩,⟨⟨(R u65 Z837 65),Z4011,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1518 96),(R u48 (R u47 Z2392 47) 48),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z896 u114 114),(R Z4036 u100 100),(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1569 96),(R Z2537 u114 114)⟩,⟨⟨Z315,Z3712,Z315,Z315⟩,⟨(R u6 Z1060 6),Z4136,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1754,(R Z2778 u53 53)⟩,⟨⟨Z513,Z3877,Z513,Z513⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2003 71),Z2903⟩,⟨⟨(R u70 Z674 70),Z3959,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1419 96),(R (R Z2219 u111 111) u123 123),(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3563,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z950 u91 91),(R Z4056 u114 114),(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1628 96),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3763,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1100 70),(R Z4159 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1820 u44 44) u52 52),Z2812⟩,⟨⟨Z554,Z3901,Z554,Z554⟩,Z1290,(R u57 Z2070 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3977,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,Z2309,Z3339⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3598,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z4088,Z984,Z984⟩,Z1661,Z2680⟩,⟨⟨Z428,Z3816,Z428,Z428⟩,(R u71 Z1142 71),Z1892,Z2840⟩,⟨⟨Z586,Z3921,Z586,Z586⟩,(R Z1320 u122 122),(R u121 Z2107 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3997,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1502 u32 32),(R Z2377 u112 112),Z3390⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3652,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4118 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1704,Z2745⟩,⟨⟨Z466,Z3840,Z466,Z466⟩,(R u96 Z1191 96),(R u70 Z1947 70),Z2869⟩,⟨⟨(R Z628 u69 69),Z3939,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1378 27),Z2161,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z849,Z4015,Z849,Z849⟩,(R u96 Z1523 96),(R u47 Z2399 47),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z860,Z4022,Z860,Z860⟩,(R u27 Z1545 27),(R u57 Z2490 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3660,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z4123,Z1037,Z1037⟩,Z1716,(R Z2752 u125 125)⟩,⟨⟨Z473,Z3860,Z473,Z473⟩,Z1202,Z1958,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3944,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R Z2169 u122 122),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3515,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z4042,Z905,Z905⟩,(R u96 Z1614 96),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3719,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),(R (R Z4148 u53 53) u114 114),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1783,Z2788⟩,⟨⟨Z527,Z3882,Z527,Z527⟩,(R u121 Z1252 121),(R u48 Z2022 48),Z2910⟩,⟨⟨Z686,(R Z3966 u114 114),Z686,Z686⟩,Z1431,Z2253,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3570,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z962,Z4061,Z962,Z962⟩,(R u96 Z1634 96),Z2627⟩,⟨⟨(R u65 Z403 65),Z3780,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z4164,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,Z2824⟩,⟨⟨Z564,Z3906,Z564,Z564⟩,(R Z1295 u58 58),(R u57 Z2080 57),Z3095⟩,⟨⟨Z739,Z3982,Z739,Z739⟩,(R Z1478 u125 125),(R (R Z2326 u111 111) u125 125),Z3372⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3613,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,(R (R Z4106 u100 100) u114 114),Z992,Z992⟩,(R u65 Z1679 65),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z440,Z3825,Z440,Z440⟩,(R u71 Z1152 71),(R Z1903 u69 69),Z2846⟩,⟨⟨(R Z602 u5 5),Z3928,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1333 27),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3200⟩,⟨⟨(R u65 Z821 65),Z4004,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1510 96),(R u48 (R u47 Z2384 47) 48),Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3486,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,(R Z4027 u53 53),Z870,Z870⟩,Z1550,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z308 71),Z3697,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z4128,Z1045,Z1045⟩,(R (R Z1743 u100 100) u114 114),Z2766⟩,⟨⟨(R u27 Z484 27),Z3864,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1216,(R u7 Z1977 7),Z2890⟩,⟨⟨(R Z656 u46 46),Z3948,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u96 Z1412 96),Z2185,Z3295⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3522,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z916 27),Z4046,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1620 96),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z368,Z3733,Z368,Z368⟩,⟨(R u6 Z1077 6),(R Z4152 u114 114),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1794 u100 100),(R Z2801 u114 114)⟩,⟨⟨Z535,Z3886,Z535,Z535⟩,Z1269,Z2034,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z697 7),(R Z3970 u53 53),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),(R (R Z2271 u100 100) u112 112),Z3325⟩⟩,⟨⟨⟨Z163,Z3577,Z163,Z163⟩,⟨(R Z974 u52 52),Z4080,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1638 96),Z2639⟩,⟨⟨(R u65 Z411 65),Z3786,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1124 7),Z1880,Z2833⟩,⟨⟨Z574,Z3912,Z574,Z574⟩,Z1301,(R u121 Z2093 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z760 u32 32),Z3988,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1486,Z2361,Z3378⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3635,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,(R Z4110 u100 100),Z999,Z999⟩,Z1687,Z2730⟩,⟨⟨Z450,Z3829,Z450,Z450⟩,Z1158,(R u6 Z1924 6),Z2855⟩,⟨⟨Z613,Z3932,Z613,Z613⟩,(R (R u27 Z1344 27) u59 59),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4008,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R u48 (R u47 Z2388 47) 48),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4031,Z882,Z882⟩,(R u96 Z1562 96),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z312 71),Z3707,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1055 u69 69),(R Z4133 u114 114),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1748,Z2771⟩,⟨⟨Z501,Z3874,Z501,Z501⟩,(R u57 Z1226 57),(R u71 Z1994 71),Z2899⟩,⟨⟨(R u70 Z668 70),(R Z3956 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2205,(R u96 Z3303 96)⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨Z931,Z4052,Z931,Z931⟩,(R u96 Z1624 96),Z2613⟩,⟨⟨(R u1 Z377 1),Z3760,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z4156,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,(R Z2805 u114 114)⟩,⟨⟨(R Z551 u44 44),Z3898,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1281,(R (R Z2063 u100 100) u112 112),(R u121 Z2944 121)⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z3974,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1460,(R u47 Z2289 47),Z3333⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3591,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,(R Z4085 u53 53),Z978,Z978⟩,(R u1 Z1649 1),(R Z2645 u123 123)⟩,⟨⟨Z424,Z3792,Z424,Z424⟩,(R u7 Z1130 7),Z1886,Z2837⟩,⟨⟨Z578,Z3918,Z578,Z578⟩,(R Z1317 u122 122),(R u121 Z2102 121),(R Z3104 u122 122)⟩,⟨⟨(R Z787 u112 112),Z3994,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1491,Z2372,Z3385⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3644,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z4114,Z1003,Z1003⟩,Z1698,Z2738⟩,⟨⟨Z459,Z3835,Z459,Z459⟩,(R Z1184 u32 32),(R u70 Z1941 70),Z2859⟩,⟨⟨Z622,Z3936,Z622,Z622⟩,(R (R u27 Z1348 27) u59 59),Z2154,Z3211⟩,⟨⟨Z840,Z4012,Z840,Z840⟩,(R u96 Z1519 96),(R u47 Z2394 47),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4037,Z898,Z898⟩,(R u96 Z1570 96),Z2547⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3713,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4137,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1760,Z2781⟩,⟨⟨(R Z521 u91 91),Z3878,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1234 57),(R Z2005 u111 111),Z2906⟩,⟨⟨(R u70 Z676 70),Z3960,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1420 96),(R Z2220 u123 123),Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3564,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4057,Z951,Z951⟩,(R u96 Z1629 96),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z391,Z3767,Z391,Z391⟩,⟨(R u70 Z1102 70),(R Z4160 u53 53),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1821 u44 44),Z2813⟩,⟨⟨Z555,Z3902,Z555,Z555⟩,(R Z1291 u58 58),(R u57 Z2072 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3978,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,Z2311,Z3341⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3602,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,Z4089,Z986,Z986⟩,(R u65 Z1670 65),Z2682⟩,⟨⟨Z431,Z3817,Z431,Z431⟩,(R u71 Z1144 71),Z1895,Z2841⟩,⟨⟨Z590,Z3922,Z590,Z590⟩,(R Z1321 u122 122),(R u121 Z2109 121),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3998,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1505 u32 32),(R Z2378 u112 112),Z3401⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3653,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4119,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1705,(R Z2747 u125 125)⟩,⟨⟨Z468,Z3841,Z468,Z468⟩,(R u96 Z1194 96),(R u70 Z1949 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z632 u69 69),Z3940,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1379 27),(R Z2164 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z852,Z4016,Z852,Z852⟩,Z1525,(R u47 Z2401 47),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z4023,Z863,Z863⟩,(R u27 Z1546 27),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z301 71),Z3665,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,(R Z4125 u114 114),Z1039,Z1039⟩,Z1718,Z2753⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,(R u96 Z1204 96),(R u7 Z1965 7),Z2886⟩,⟨⟨(R u6 Z644 6),Z3945,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,Z2170,Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3517,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z907 27),(R Z4043 u53 53),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1615 96),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3721,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),(R Z4149 u114 114),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,Z2793⟩,⟨⟨Z528,Z3883,Z528,Z528⟩,(R u121 Z1260 121),Z2023,Z2911⟩,⟨⟨(R u7 Z691 7),Z3967,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1450 u61 61),Z2259,Z3322⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,⟨Z963,Z4062,Z963,Z963⟩,(R u96 Z1635 96),Z2630⟩,⟨⟨(R u65 Z405 65),Z3782,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4165,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1875 u5 5) u53 53),(R Z2829 u53 53)⟩,⟨⟨Z566,Z3907,Z566,Z566⟩,Z1297,(R u57 Z2081 57),Z3096⟩,⟨⟨(R u48 Z743 48),Z3983,(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1479 u125 125),(R Z2327 u125 125),Z3373⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3620,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,(R Z4107 u100 100),Z993,Z993⟩,(R u65 Z1681 65),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z442,Z3826,Z442,Z442⟩,(R u71 Z1153 71),Z1905,Z2847⟩,⟨⟨Z609,(R Z3929 u53 53),Z609,Z609⟩,(R u27 Z1334 27),(R (R Z2139 u44 44) u46 46),Z3204⟩,⟨⟨(R u65 Z824 65),(R Z4005 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1511 96),(R u48 (R u47 Z2385 47) 48),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z4028,Z872,Z872⟩,(R u27 Z1552 27),(R Z2511 u53 53)⟩,⟨⟨(R u71 Z309 71),Z3699,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z4129,Z1048,Z1048⟩,(R Z1744 u114 114),Z2767⟩,⟨⟨(R u27 Z490 27),Z3866,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 (R u27 Z1220 27) 57),(R u47 (R u7 Z1978 7) 47),Z2892⟩,⟨⟨(R u70 Z661 70),Z3951,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1413 96),(R u47 Z2188 47),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3524,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z4047,Z921,Z921⟩,(R u96 Z1621 96),Z2594⟩,⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),(R Z4153 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1795 u100 100),(R Z2802 u114 114)⟩,⟨⟨Z538,Z3895,Z538,Z538⟩,Z1274,Z2040,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3971,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,(R Z1454 u61 61),(R (R Z2274 u100 100) u112 112),Z3327⟩⟩,⟨⟨⟨Z164,Z3578,Z164,Z164⟩,⟨(R Z975 u52 52),Z4081,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1639 96),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z412 65),Z3787,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1126 7),Z1881,Z2834⟩,⟨⟨Z575,(R Z3915 u100 100),Z575,Z575⟩,Z1303,(R u121 Z2096 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u96 Z768 96),(R Z3991 u100 100),(R u96 Z768 96),(R u96 Z768 96)⟩,Z1487,Z2362,Z3380⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3639,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,(R Z4111 u100 100),Z1000,Z1000⟩,Z1693,Z2732⟩,⟨⟨Z451,Z3830,Z451,Z451⟩,Z1163,(R u70 Z1935 70),Z2856⟩,⟨⟨Z616,Z3933,Z616,Z616⟩,(R (R u27 Z1345 27) u59 59),Z2144,(R Z3208 u125 125)⟩,⟨⟨(R u65 Z832 65),Z4009,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R u48 (R u47 Z2389 47) 48),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z894 u114 114),Z4032,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1563 96),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z313 71),Z3708,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),Z4134,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1749,(R Z2776 u53 53)⟩,⟨⟨Z504,Z3875,Z504,Z504⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1997 71),Z2901⟩,⟨⟨(R u70 Z670 70),Z3957,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2211,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3550,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z4053,Z937,Z937⟩,(R u96 Z1625 96),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3761,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z4157,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1806,Z2806⟩,⟨⟨(R Z552 u44 44),Z3899,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1283,Z2064,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3975,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,(R (R Z2301 u46 46) u61 61),Z3335⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3593,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z981,Z4086,Z981,Z981⟩,(R u1 Z1650 1),(R Z2646 u123 123)⟩,⟨⟨Z425,Z3810,Z425,Z425⟩,Z1132,Z1889,Z2838⟩,⟨⟨Z579,Z3919,Z579,Z579⟩,(R Z1318 u122 122),(R u121 Z2104 121),Z3158⟩,⟨⟨Z792,Z3995,Z792,Z792⟩,Z1499,Z2374,Z3386⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,(R Z4116 u114 114),Z1004,Z1004⟩,Z1699,Z2739⟩,⟨⟨Z460,Z3837,Z460,Z460⟩,(R Z1187 u32 32),(R u70 Z1944 70),Z2862⟩,⟨⟨Z625,Z3937,Z625,Z625⟩,Z1375,Z2156,(R u47 Z3231 47)⟩,⟨⟨Z845,Z4013,Z845,Z845⟩,(R u96 Z1520 96),(R u47 Z2396 47),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z900 27),Z4038,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1575,Z2548⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3715,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z4138,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1763,Z2782⟩,⟨⟨(R Z524 u91 91),Z3879,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 Z1235 57),Z2011,Z2907⟩,⟨⟨(R u70 Z677 70),Z3961,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R (R Z2221 u111 111) u123 123),Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,(R Z4058 u53 53),Z952,Z952⟩,(R u96 Z1631 96),Z2621⟩,⟨⟨(R u65 Z396 65),Z3775,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),(R Z4161 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1823 u44 44) u52 52),Z2814⟩,⟨⟨Z556,Z3903,Z556,Z556⟩,(R Z1292 u58 58),(R u57 Z2074 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3979,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1471,Z2320,Z3351⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3603,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z987,(R Z4102 u100 100),Z987,Z987⟩,(R u65 Z1673 65),Z2691⟩,⟨⟨Z433,Z3818,Z433,Z433⟩,(R u71 Z1146 71),(R Z1900 u69 69),Z2843⟩,⟨⟨Z596,(R Z3925 u114 114),Z596,Z596⟩,(R u27 Z1327 27),Z2112,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u1 Z804 1),(R Z4001 u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1507 u32 32),(R Z2379 u112 112),Z3410⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3654,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z4120,Z1032,Z1032⟩,Z1707,(R Z2748 u125 125)⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,Z1196,(R u70 Z1950 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z633,Z3941,Z633,Z633⟩,(R u27 Z1383 27),(R Z2166 u122 122),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z854,Z4018,Z854,Z854⟩,Z1526,(R u48 (R u47 Z2444 47) 48),Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
